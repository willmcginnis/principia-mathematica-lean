import PM.Star35
/-!
  ✱36: relations with limited fields (1910 print, pp. 291–292; summary and first items p. 291).
  The print has 24 numbered items: the definition ✱36·01 (p. 291) and 23 propositions, ✱36·11 to ✱36·4. All 23 are
  proved here.

  "In this number we are concerned with the special case in which the same limitation is imposed upon the domain and
  the converse domain of a relation" (p. 291):
    ✱36·01  P ⥏ α = α ↿ P ↾ α   Df   (`QF.limFld P α`, `P ⥏ α`)
  It is a macro whose value is a relation, as in PM/Star35.lean. P relates terms of one type, that of the members of α.

  "The following propositions are obtained from those of ✱35 by means of ✱36·11, which, as it is used in each case, is
  not referred to again" (p. 291). Here P ⥏ α unfolds to α ↿ P ↾ α, so that the step is the definition ✱36·01, and
  no proof uses ✱36·11.

  Scope, as in PM/Star35.lean: C'P has as its scope the whole identity or inclusion in which it stands. In α ∩ C'P = β ∩
  C'P (✱36·32) it is printed twice, and there are two descriptions, the first with the larger scope. "Cnv'P ⥏ α" in
  ✱36·34 is read as Cnv'(P ⥏ α), which is what its hint, ✱35·53, is about; that (Cnv'P) ⥏ α = P̆ ⥏ α is proved too
  (`check_star36_34_other_reading`).

  Statements and Dem. lines were read from the page images of a scan of the 1910 print (pp. 291–292) and compared with
  the Gutenberg #78050 transcription, which has the sign ⥏ for the print's ⪽ in ✱36·22, ✱36·24, ✱36·241 (twice) and
  ✱36·35, and an italic a for α in ✱36·31. The print is followed. Neither the Errata page of Vol I nor Whitehead and
  Russell's "Additional Errata to Volume I" (Vol II, 1912, p. [viii]) has an entry for these two pages.

  Each proof is written from PM's Dem., with differences that its docstring describes in part, or, where PM gives only
  a bracketed hint, is built from the hint, not always in its order. `data/star36_ledger.json` records, per
  proposition, which cited propositions are used, which are not, and which further ones the proof uses. Steps done
  silently are those of PM/Star11.lean's header and of PM/Star14.lean's.

  Names: `q36_11` is ✱36·11, and so on; PM's relation S is `S'`, `S` being the system of rules.
-/
namespace PM
open QF

namespace QF
variable {V : Ty → Type}
/-- ✱36·01 `P ⥏ α = α ↿ P ↾ α` Df: the limitation to members of α "stated as being imposed on the field" (p. 278). -/
@[reducible] def limFld {a : Ty} (P : V a → V a → QF V) (α : V a → QF V) : V a → V a → QF V := limBoth α P α
end QF

/-- `P ⥏ α`: `limFld P α` (✱36·01). It binds more closely than ∩̇ and ⊍, as PM writes `P ⥏ α ∩̇ Q ⥏ β` (p. 291). -/
scoped notation:90 P:91 " ⥏ " α:91 => QF.limFld P α

variable {V : Ty → Type} {S : Sys V} {a : Ty}

/-- A check of the notation: the statement is the definition it names. -/
theorem check_notation_limFld (P : V a → V a → QF V) (α : V a → QF V) : (P ⥏ α) = α ↿ P ↾ α := rfl

/-! ## Further steps, each listed in the ledger where used -/

/-- ✱20·18 for an expression F of a class whose value is a relation (as `qclsEqCongr` for one whose value is a class):
    `⊢ :. α = β . ⊃ . F(α) = F(β)`. F(α) = F(β) . ≡ . F(β) = F(β) by ✱20·18 for that expression (`qcls20_18`), and
    F(β) = F(β) is ✱21·2. -/
theorem qrelEqOfCls [Reducibility S] {b c d : Ty}
    (F : (V b → QF V) → V c → V d → QF V) (ψ χ : V b → QF V) (hF : ∀ z w, ClsExpr fun α => F α z w) :
    QThm S (imp (clsEq ψ χ) (relEq (F ψ) (F χ))) :=
  qsyl (qcls20_18 (fun α => relEq (F α) (F χ)) (clsExpr_ext (.relEq hF fun _ _ => .const _)) ψ χ) (qiffElimOf (q21_2 _))

/-- `⊢ : C'P ∩ α = Λ . ⊃ . α' ∩ α = Λ`, α' being the class that D'P or ᗡ'P is: ✱33·161 (`h`) with ✱22·48, and ✱24·13,
    ✱22·44. -/
theorem qfldInterNull [Reducibility S] {P : V a → V a → QF V} {δ : V a → QF V} (h : QThm S (δ ⊂ fldCls P))
    (α : V a → QF V) : QThm S (imp (clsEq (fldCls P ∩ α) Λ) (clsEq (δ ∩ α) Λ)) :=
  calc clsEq (fldCls P ∩ α) Λ
      ⊃ (fldCls P ∩ α ⊂ Λ) := qiffMp (q24_13 _)
    _ ⊃ (δ ∩ α ⊂ Λ) := qsyl (QThm.mp (QThm.mp h (q22_48 _ _ _)) (QL.t3_2 _ _)) (q22_44 _ _ _)
    _ ⊃ clsEq (δ ∩ α) Λ := qiffMpr (q24_13 _)

/-! ## The propositions -/

/-- ✱36·11 `⊢ . P ⥏ α = α ↿ P ↾ α` [(✱36·01)]: P ⥏ α is α ↿ P ↾ α by definition, and the identity is ✱21·2. -/
theorem q36_11 [Reducibility S] (P : V a → V a → QF V) (α : V a → QF V) : QThm S (relEq (P ⥏ α) (α ↿ P ↾ α)) :=
  q21_2 _                                                                         -- (✱36·01)

/-- ✱36·13 `⊢ : x(P ⥏ α)y . ≡ . x, y ∈ α . xPy` [✱36·11 . ✱35·102]; x, y ∈ α is x ∈ α . y ∈ α (✱20·04), and the
    factors of ✱35·102 are regrouped. ✱36·11 is the definition here. -/
theorem q36_13 [Reducibility S] (P : V a → V a → QF V) (α : V a → QF V) (x y : V a) :
    QThm S (iff (relHolds x (P ⥏ α) y) (QF.and (mem2 x y α) (relHolds x P y))) :=
  qiffTrans (q35_102 α P α x y) (qandSwapR _ _ _)                                 -- ✱35·102

/-- ✱36·2 `⊢ . P ⥏ α ∩̇ Q ⥏ β = (P ∩̇ Q) ⥏ (α ∩ β)` [✱35·15] -/
theorem q36_2 [Reducibility S] (P Q : V a → V a → QF V) (α β : V a → QF V) :
    QThm S (relEq (P ⥏ α ∩̇ Q ⥏ β) ((P ∩̇ Q) ⥏ (α ∩ β))) :=
  q35_15 α β P Q α β                                                              -- ✱35·15

/-- ✱36·201 `⊢ . P ⥏ α ∩̇ P ⥏ β = P ⥏ (α ∩ β)` [✱36·2], P being put for P ∩̇ P by ✱23·5. -/
theorem q36_201 [Reducibility S] (P : V a → V a → QF V) (α β : V a → QF V) :
    QThm S (relEq (P ⥏ α ∩̇ P ⥏ β) (P ⥏ (α ∩ β))) :=
  show P ⥏ α ∩̇ P ⥏ β ≑ P ⥏ (α ∩ β) from
  calc P ⥏ α ∩̇ P ⥏ β
      ≑ (P ∩̇ P) ⥏ (α ∩ β) := q36_2 P P α β                                         -- ✱36·2
    _ ≑ P ⥏ (α ∩ β) := QThm.mp (q23_5 P) (qrelEqCongr (fun X => X ⥏ (α ∩ β)) _ _ (fun _ _ => by rel_expr))

/-- ✱36·202 `⊢ . P ⥏ α ∩̇ Q ⥏ α = (P ∩̇ Q) ⥏ α` [✱36·2], α being put for α ∩ α by ✱22·5. -/
theorem q36_202 [Reducibility S] (P Q : V a → V a → QF V) (α : V a → QF V) :
    QThm S (relEq (P ⥏ α ∩̇ Q ⥏ α) ((P ∩̇ Q) ⥏ α)) :=
  show P ⥏ α ∩̇ Q ⥏ α ≑ (P ∩̇ Q) ⥏ α from
  calc P ⥏ α ∩̇ Q ⥏ α
      ≑ (P ∩̇ Q) ⥏ (α ∩ α) := q36_2 P Q α α                                         -- ✱36·2
    _ ≑ (P ∩̇ Q) ⥏ α := QThm.mp (q22_5 α) (qrelEqOfCls (fun X => (P ∩̇ Q) ⥏ X) _ _ (fun _ _ => by cls_expr))

/-- ✱36·203 `⊢ . P ⥏ α ∩̇ Q = (P ∩̇ Q) ⥏ α` [✱35·18]: its first link. -/
theorem q36_203 [Reducibility S] (P Q : V a → V a → QF V) (α : V a → QF V) :
    QThm S (relEq (P ⥏ α ∩̇ Q) ((P ∩̇ Q) ⥏ α)) :=
  QThm.mp (q35_18 α P Q α) (QL.t3_26 _ _)                                         -- ✱35·18

/-- ✱36·21 `⊢ . (P ⥏ α) ⥏ β = P ⥏ (α ∩ β)` [✱35·33·34]. (P ⥏ α) ⥏ β is written {β ↿ (α ↿ P ↾ α)} ↾ β by ✱35·21; ✱35·34
    and ✱35·33 give (β ∩ α) ↿ P ↾ (α ∩ β), and α ∩ β is put for β ∩ α (✱22·51). -/
theorem q36_21 [Reducibility S] (P : V a → V a → QF V) (α β : V a → QF V) :
    QThm S (relEq ((P ⥏ α) ⥏ β) (P ⥏ (α ∩ β))) :=
  show (P ⥏ α) ⥏ β ≑ P ⥏ (α ∩ β) from
  calc (P ⥏ α) ⥏ β
      ≑ (β ↿ (P ⥏ α)) ↾ β := qlimBothL β (P ⥏ α) β
    _ ≑ ((β ∩ α) ↿ P ↾ α) ↾ β :=
        QThm.mp (q35_34 β α P α) (qrelEqCongr (fun X => X ↾ β) _ _ (fun _ _ => by rel_expr))  -- ✱35·34
    _ ≑ (β ∩ α) ↿ P ↾ (α ∩ β) := q35_33 (β ∩ α) P α β                              -- ✱35·33
    _ ≑ P ⥏ (α ∩ β) := QThm.mp (q22_51 β α) (qrelEqOfCls (fun X => X ↿ P ↾ (α ∩ β)) _ _ (fun _ _ => by cls_expr))

/-- ✱36·22 `⊢ . (P ⥏ α) | (Q ⥏ α) ⪽ (P | Q) ⥏ α`. PM's Dem., line by line. In its first line the two y ∈ α that ✱36·13
    gives are made one (✱4·24), and the products are grouped as (x, y, z ∈ α) . (xPy . yQz); for "[✱10·5]" y ∈ α is
    put last, and dropped. -/
theorem q36_22 [Reducibility S] (P Q : V a → V a → QF V) (α : V a → QF V) :
    QThm S ((P ⥏ α) ❘ (Q ⥏ α) ⪽ (P ❘ Q) ⥏ α) :=
  q11_11 fun x z =>
    calc relHolds x ((P ⥏ α) ❘ (Q ⥏ α)) z
        ≡ ex (fun y => QF.and (mem3 x y z α) (QF.and (relHolds x P y) (relHolds y Q z))) :=
          qiffTrans (q34_1 _ _ x z) (q10_11_281 fun y =>
            qiffTrans (qandIffCongr (q36_13 P α x y) (q36_13 Q α y z)) (qiffTrans (qandMid _ _ _ _)
              (qandCongrL _ (qiffTrans (qandJoinMid _ _ _ _)
                (qandCongrL _ (qandCongrR _ (qiffSymm (QL.t4_24 _))))))))          -- ✱36·13.✱34·1
      _ ⊃ ex (fun y => QF.and (mem2 x z α) (QF.and (relHolds x P y) (relHolds y Q z))) :=
          qsyl (qiffMp (q10_11_281 fun _ => qiffTrans (qandCongrL _ (qandSwapR _ _ _)) (qandSwapR _ _ _)))
            (qsyl (q10_5 _ _) (QL.t3_26 _ _))                                     -- [✱10·5] (1)
      _ ⊃ QF.and (mem2 x z α) (relHolds x (P ❘ Q) z) :=
          qsyl (qiffMp (q10_35 _ _)) (qiffMpr (qandCongrR _ (q34_1 P Q x z)))      -- (1).✱10·35.✱34·1
      _ ⊃ relHolds x ((P ❘ Q) ⥏ α) z := qiffMpr (q36_13 (P ❘ Q) α x z)

/-- ✱36·23 `⊢ . (P ⊍ Q) ⥏ α = P ⥏ α ⊍ Q ⥏ α` [✱35·422] -/
theorem q36_23 [Reducibility S] (P Q : V a → V a → QF V) (α : V a → QF V) :
    QThm S (relEq ((P ⊍ Q) ⥏ α) (P ⥏ α ⊍ Q ⥏ α)) :=
  q35_422 α P Q α                                                                 -- ✱35·422

/-- ✱36·24 `⊢ : α ⊂ β . ⊃ . P ⥏ α ⪽ P ⥏ β` [✱35·432], Hp being written twice (✱4·24). -/
theorem q36_24 [Reducibility S] (P : V a → V a → QF V) (α β : V a → QF V) :
    QThm S (imp (α ⊂ β) (P ⥏ α ⪽ P ⥏ β)) :=
  qsyl (qiffMp (QL.t4_24 _)) (q35_432 α β P α β)                                  -- ✱35·432

/-- ✱36·241 `⊢ : P ⪽ Q . ⊃ . P ⥏ α ⪽ Q ⥏ α` [✱35·462] -/
theorem q36_241 [Reducibility S] (P Q : V a → V a → QF V) (α : V a → QF V) :
    QThm S (imp (P ⪽ Q) (P ⥏ α ⪽ Q ⥏ α)) :=
  q35_462 α P Q α                                                                 -- ✱35·462

/-- ✱36·25 `⊢ : C'P ⊂ α . ≡ . P ⥏ α = P`. PM's Dem., line by line, from its second member. In the first line ✱36·13 is
    put in P ⥏ α = P read by ✱21·43; x, y ∈ α . xPy . ⊃ . xPy (✱3·27) is dropped from the equivalence, and ✱4·7 is
    used for the rest. -/
theorem q36_25 [Reducibility S] (P : V a → V a → QF V) (α : V a → QF V) :
    QThm S (iff (descCls (𝐂 ʻ P) fun γ => γ ⊂ α) (relEq (P ⥏ α) P)) :=
  have h : ∀ x y, QThm S (iff (iff (relHolds x (P ⥏ α) y) (relHolds x P y)) (imp (relHolds x P y) (mem2 x y α))) :=
    fun x y =>
    calc iff (relHolds x (P ⥏ α) y) (relHolds x P y)
        ≡ iff (QF.and (mem2 x y α) (relHolds x P y)) (relHolds x P y) := qiffIffCongr (q36_13 P α x y) (QL.t4_2 _)
                                                                                  -- ✱36·13
      _ ≡ imp (relHolds x P y) (QF.and (mem2 x y α) (relHolds x P y)) := qand_true_left (QL.t3_27 _ _)
      _ ≡ imp (relHolds x P y) (QF.and (relHolds x P y) (mem2 x y α)) := qimpIffCongr (QL.t4_2 _) (QL.t4_3 _ _)
      _ ≡ imp (relHolds x P y) (mem2 x y α) := qiffSymm (QL.t4_7 _ _)             -- ✱4·7
  qiffSymm (
    calc relEq (P ⥏ α) P
        ≡ fimp2 (fun x y => relHolds x P y) (fun x y => mem2 x y α) :=
          qiffTrans (q21_43 _ _) (QThm.mp (q11_11 h) (q11_33 _ _))                -- ✱36·13.✱4·7
      _ ≡ descCls (𝐂 ʻ P) (fun γ => γ ⊂ α) := qiffSymm (q33_352 P α))             -- [✱33·352]

/-- ✱36·26 `⊢ : C'P ∩ α = Λ . ⊃ . P | (Q ⥏ α) = Λ̇ . (Q ⥏ α) | P = Λ̇` [✱35·473·474]. Their hypotheses, ᗡ'P ∩ α = Λ
    and D'P ∩ α = Λ, follow from Hp by ✱33·161 (`qfldInterNull`). -/
theorem q36_26 [Reducibility S] (P Q : V a → V a → QF V) (α : V a → QF V) :
    QThm S (imp (descCls (𝐂 ʻ P) fun γ => clsEq (γ ∩ α) Λ)
      (QF.and (relEq (P ❘ (Q ⥏ α)) Λ̇) (relEq ((Q ⥏ α) ❘ P) Λ̇))) :=
  have e : ∀ {Φ : (V a → QF V) → QF V} {φ : V a → QF V}, QThm S (descCls Φ fun γ => clsEq γ φ) →
      QThm S (iff (descCls Φ fun γ => clsEq (γ ∩ α) Λ) (clsEq (φ ∩ α) Λ)) := fun h =>
    qdescClsAt h (fun γ => clsEq (γ ∩ α) Λ) (clsExpr_ext (.clsOf (fun _ => by cls_expr) fun _ => .const _))
  have hf := qiffMp (e (q33_112 P))
  qcomp (qsyl hf (qsyl (qfldInterNull (qcdomFld P) α) (qsyl (qiffMpr (e (q33_111 P))) (q35_473 P α Q α))))  -- ✱35·473
    (qsyl hf (qsyl (qfldInterNull (qdomFld P) α) (qsyl (qiffMpr (e (q33_11 P))) (q35_474 P α Q α))))  -- ✱35·474

/-- ✱36·27 `⊢ : P ⥏ Λ = Λ̇` [✱35·75]: its last link, α ↿ P ↾ Λ = Λ̇, for Λ. -/
theorem q36_27 [Reducibility S] (P : V a → V a → QF V) : QThm S (relEq (P ⥏ Λ) Λ̇) :=
  QThm.mp (QThm.mp (QThm.mp (q35_75 Λ P Λ) (QL.t3_27 _ _)) (QL.t3_27 _ _)) (QL.t3_27 _ _)  -- ✱35·75

/-- ✱36·28 `⊢ . P ⥏ V = P` [✱35·76]: its last link. -/
theorem q36_28 [Reducibility S] (P : V a → V a → QF V) : QThm S (relEq (P ⥏ 𝐕) P) :=
  QThm.mp (QThm.mp (q35_76 P) (QL.t3_27 _ _)) (QL.t3_27 _ _)                      -- ✱35·76

/-- ✱36·29 `⊢ . P ⥏ α = P ∩̇ α ↑ α` [✱35·822] -/
theorem q36_29 [Reducibility S] (P : V a → V a → QF V) (α : V a → QF V) : QThm S (relEq (P ⥏ α) (P ∩̇ α ⇡ α)) :=
  q35_822 α P α                                                                   -- ✱35·822

/-- ✱36·3 `⊢ . P ⥏ α = P ⥏ (α ∩ C'P)`, C'P having the identity as its scope. PM's Dem., line by line; "[Fact]" is on
    an equivalence and is ✱4·36 (the factor x, y ∈ α coming first: `qandCongrR`), and in "[✱22·33]" the class that C'P
    is is put for C'P, and the factors are regrouped (`qandMid`). -/
theorem q36_3 [Reducibility S] (P : V a → V a → QF V) (α : V a → QF V) :
    QThm S (descCls (𝐂 ʻ P) fun γ => relEq (P ⥏ α) (P ⥏ (α ∩ γ))) :=
  have h : ∀ x y, QThm S (iff (relHolds x (P ⥏ α) y) (relHolds x (P ⥏ (α ∩ fldCls P)) y)) := fun x y =>
    calc relHolds x (P ⥏ α) y
        ≡ QF.and (mem2 x y α) (relHolds x P y) := q36_13 P α x y                   -- ✱36·13
      _ ≡ QF.and (mem2 x y α) (QF.and (descCls (𝐂 ʻ P) fun γ => mem2 x y γ) (relHolds x P y)) :=
          qandCongrR _ (qiffTrans (QThm.mp (q33_17 P x y) (qiffMp (QL.t4_71 _ _))) (QL.t4_3 _ _))
                                                                                  -- ✱33·17.✱4·71 [Fact]
      _ ≡ QF.and (mem2 x y (α ∩ fldCls P)) (relHolds x P y) :=
          qiffTrans (qiffSymm (QL.t4_32 _ _ _)) (qandCongrL _
            (qiffTrans (qandCongrR _ (qiffTrans (qdescMem2 (q33_112 P) x y) (qandIffCongr
              (qdescClsAtCls (q33_112 P) fun ψ => mem x ψ) (qdescClsAtCls (q33_112 P) fun ψ => mem y ψ))))
              (qiffTrans (qandMid _ _ _ _) (qiffSymm (qandIffCongr (q22_33 _ _ x) (q22_33 _ _ y))))))  -- [✱22·33]
      _ ≡ relHolds x (P ⥏ (α ∩ fldCls P)) y := qiffSymm (q36_13 P (α ∩ fldCls P) x y)  -- [✱36·13] (1)
  QThm.mp (qrelEqI h) (qiffMpr (qdescClsAt (q33_112 P) (fun γ => relEq (P ⥏ α) (P ⥏ (α ∩ γ)))
    (clsExpr_ext (.relEq (fun _ _ => .const _) fun _ _ => by cls_expr))))          -- (1).✱36·13

/-- ✱36·3 with the class put for C'P, in which form later proofs use it. -/
theorem qlimFldInter [Reducibility S] (P : V a → V a → QF V) (α : V a → QF V) :
    QThm S (relEq (P ⥏ α) (P ⥏ (α ∩ fldCls P))) :=
  QThm.mp (q36_3 P α) (qiffMp (qdescClsAt (q33_112 P) (fun γ => relEq (P ⥏ α) (P ⥏ (α ∩ γ)))
    (clsExpr_ext (.relEq (fun _ _ => .const _) fun _ _ => by cls_expr))))

/-- ✱36·31 `⊢ : α ∩ C'P = Λ . ⊃ . P ⥏ α = Λ̇` [✱36·3·27]: Λ is put for α ∩ C'P in P ⥏ (α ∩ C'P) (`qrelEqOfCls`). -/
theorem q36_31 [Reducibility S] (P : V a → V a → QF V) (α : V a → QF V) :
    QThm S (imp (descCls (𝐂 ʻ P) fun γ => clsEq (α ∩ γ) Λ) (relEq (P ⥏ α) Λ̇)) :=
  have h : P ⥏ α ≑[clsEq (α ∩ fldCls P) Λ] Λ̇ :=
    calc P ⥏ α
        ≑ P ⥏ (α ∩ fldCls P) := qlimFldInter P α                                   -- ✱36·3
      _ ≑[clsEq (α ∩ fldCls P) Λ] P ⥏ Λ := qrelEqOfCls (fun X => P ⥏ X) _ _ (fun _ _ => by cls_expr)
      _ ≑ Λ̇ := q36_27 P                                                           -- ✱36·27
  qsyl (qiffMp (qdescInterRNullAt (q33_112 P) α)) h

/-- ✱36·32 `⊢ : α ∩ C'P = β ∩ C'P . ⊃ . P ⥏ α = P ⥏ β` [✱36·3], used for α and for β. -/
theorem q36_32 [Reducibility S] (P : V a → V a → QF V) (α β : V a → QF V) :
    QThm S (imp (descCls (𝐂 ʻ P) fun γ => descCls (𝐂 ʻ P) fun δ => clsEq (α ∩ γ) (β ∩ δ)) (relEq (P ⥏ α) (P ⥏ β))) :=
  have h : P ⥏ α ≑[clsEq (α ∩ fldCls P) (β ∩ fldCls P)] P ⥏ β :=
    calc P ⥏ α
        ≑ P ⥏ (α ∩ fldCls P) := qlimFldInter P α                                   -- ✱36·3
      _ ≑[clsEq (α ∩ fldCls P) (β ∩ fldCls P)] P ⥏ (β ∩ fldCls P) :=
          qrelEqOfCls (fun X => P ⥏ X) _ _ (fun _ _ => by cls_expr)
      _ ≑ P ⥏ β := qrelEqSymm (qlimFldInter P β)                                   -- ✱36·3
  qsyl (qiffMp (qdescClsAt2 (q33_112 P) (q33_112 P) (fun γ δ => clsEq (α ∩ γ) (β ∩ δ))
    (fun _ => clsExpr_ext (.clsOf (fun _ => by cls_expr) fun _ => .const _))
    (fun _ => clsExpr_ext (.clsEq_of _ fun _ => by cls_expr)))) h

/-- ✱36·33 `⊢ . P ⥏ C'P = P` [✱36·25], with C'P ⊂ C'P (✱22·42), for the class put for C'P. -/
theorem q36_33 [Reducibility S] (P : V a → V a → QF V) : QThm S (descCls (𝐂 ʻ P) fun γ => relEq (P ⥏ γ) P) :=
  have h : QThm S (relEq (P ⥏ fldCls P) P) :=
    QThm.mp (QThm.mp (q22_42 (fldCls P)) (qiffMpr (qdescClsAt (q33_112 P) (fun γ => γ ⊂ fldCls P)
      (clsExpr_ext (.clsSubset_left _))))) (qiffMp (q36_25 P (fldCls P)))          -- ✱36·25
  QThm.mp h (qiffMpr (qdescClsAt (q33_112 P) (fun γ => relEq (P ⥏ γ) P)
    (clsExpr_ext (.relEq (fun _ _ => by cls_expr) fun _ _ => .const _))))

/-- ✱36·34 `⊢ . Cnv'P ⥏ α = (P̆) ⥏ α` [✱35·53], read as Cnv'(P ⥏ α) = P̆ ⥏ α, Cnv'(P ⥏ α) having the identity as its
    scope (the file header). -/
theorem q36_34 [Reducibility S] (P : V a → V a → QF V) (α : V a → QF V) :
    QThm S (descRel (Cnv ʻ (P ⥏ α)) fun T => relEq T (P̆ ⥏ α)) :=
  q35_53 α P α                                                                    -- ✱35·53

/-- ✱36·34 read as (Cnv'P) ⥏ α = P̆ ⥏ α, Cnv'P having the identity as its scope: P̆ is put for Cnv'P by ✱31·12
    (`qcnvAt`). -/
theorem check_star36_34_other_reading [Reducibility S] (P : V a → V a → QF V) (α : V a → QF V) :
    QThm S (descRel (Cnv ʻ P) fun T => relEq (T ⥏ α) (P̆ ⥏ α)) :=
  QThm.mp (q21_2 (P̆ ⥏ α)) (qiffMpr (qcnvAt P (fun T => relEq (T ⥏ α) (P̆ ⥏ α))
    (relExpr_ext (.relOf (fun _ _ => by rel_expr) fun _ => .const _))))

/-- ✱36·35 `⊢ . (P ⥏ α)² ⪽ (P²) ⥏ α` [✱36·22] -/
theorem q36_35 [Reducibility S] (P : V a → V a → QF V) (α : V a → QF V) : QThm S ((P ⥏ α)² ⪽ (P²) ⥏ α) :=
  q36_22 P P α                                                                    -- ✱36·22

/-- ✱36·4 `⊢ :. α ∩ D'R = Λ . ∨ . α ∩ ᗡ'R = Λ : ⊃ . (R ⊍ S) ⥏ α = S ⥏ α`. PM's Dem., line by line; "Similarly" is
    ✱35·644 with the other form of ✱35·21, and (1) and (2) are joined by ✱3·44. -/
theorem q36_4 [Reducibility S] (R S' : V a → V a → QF V) (α : V a → QF V) :
    QThm S (imp (.or (descCls (𝐃 ʻ R) fun γ => clsEq (α ∩ γ) Λ) (descCls (ᗡ ʻ R) fun γ => clsEq (α ∩ γ) Λ))
      (relEq ((R ⊍ S') ⥏ α) (S' ⥏ α))) :=
  have h1 : (R ⊍ S') ⥏ α ≑[descCls (𝐃 ʻ R) fun γ => clsEq (α ∩ γ) Λ] S' ⥏ α :=
    calc (R ⊍ S') ⥏ α
        ≑ (α ↿ (R ⊍ S')) ↾ α := qlimBothL α (R ⊍ S') α                              -- [✱35·21]
      _ ≑[descCls (𝐃 ʻ R) fun γ => clsEq (α ∩ γ) Λ] (α ↿ S') ↾ α :=
          qsyl (q35_643 α R S') (qrelEqCongr (fun X => X ↾ α) _ _ (fun _ _ => by rel_expr))  -- ✱35·643
      _ ≑ S' ⥏ α := qrelEqSymm (qlimBothL α S' α)                                 -- [✱35·21] (1)
  have h2 : (R ⊍ S') ⥏ α ≑[descCls (ᗡ ʻ R) fun γ => clsEq (α ∩ γ) Λ] S' ⥏ α :=
    calc (R ⊍ S') ⥏ α
        ≑ α ↿ ((R ⊍ S') ↾ α) := qlimBothR α (R ⊍ S') α                              -- [✱35·21]
      _ ≑[descCls (ᗡ ʻ R) fun γ => clsEq (α ∩ γ) Λ] α ↿ (S' ↾ α) :=
          qsyl (q35_644 α R S') (qrelEqCongr (fun X => α ↿ X) _ _ (fun _ _ => by rel_expr))  -- ✱35·644
      _ ≑ S' ⥏ α := qrelEqSymm (qlimBothR α S' α)                                 -- [✱35·21] (2)
  QThm.mp (qandI h1 h2) (QL.t3_44 _ _ _)                                          -- (1).(2)

end PM

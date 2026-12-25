import PM.Star34
/-!
  ✱35: relations with limited domains and converse domains (1910 print, pp. 278–290; summary pp. 278–280, numbered
  items pp. 280–290). The print has 105 numbered items: the definitions ✱35·01 to ✱35·05 (p. 280),
  ✱35·24, ✱35·25 (p. 281) and ✱35·27 (p. 282), and 97 propositions, ✱35·1 to ✱35·942. All 97 are proved here, ✱35·89
  as Whitehead and Russell corrected it (below).

  "A relation R with its domain limited to members of α is written 'α ↿ R'; with its converse domain limited to
  members of β, it is written 'R ↾ β'; with both limitations, it is written 'α ↿ R ↾ β'" (p. 278). α ↑ β is "the
  relation between x and y which is constituted by x being a member of α and y being a member of β" (p. 278):
    ✱35·01  α ↿ R = x̂ŷ(x ∈ α . xRy)              Df   (`QF.limDom α R`, `α ↿ R`)
    ✱35·02  R ↾ β = x̂ŷ(xRy . y ∈ β)              Df   (`QF.limCdom R β`, `R ↾ β`)
    ✱35·03  α ↿ R ↾ β = x̂ŷ(x ∈ α . xRy . y ∈ β)    Df   (`QF.limBoth α R β`, `α ↿ R ↾ β`)
    ✱35·04  α ↑ β = x̂ŷ(x ∈ α . y ∈ β)            Df   (`QF.clsArrow α β`, `α ⇡ β`)
    ✱35·05  R'x ↑ β = (R'x) ↑ β                  Df   (`QF.descArrow Φ β f`, below)
    ✱35·24  α ↿ R | S = (α ↿ R) | S              Df   (`QF.limDomProd α R S`)
    ✱35·25  S | R ↾ β = (S | R) ↾ β              Df   (`QF.prodLimCdom S R β`)
    ✱35·27  α ↿ R | S ↾ β = (α ↿ R | S) ↾ β        Df   (`QF.limDomProdCdom α R S β`)
  Each but ✱35·05 is a macro whose value is a relation, a formula with two holes, as in PM/Star34.lean. ✱35·05,
  ✱35·24, ✱35·25 and ✱35·27 are about brackets. The precedences given to ↿, ↾ and the bar make Lean read the
  unbracketed forms of the last three as these definitions say (the checks of the notation), so that the macro and the
  bracketed form are one expression. In ✱35·05 R'x is a description of a class, and α ↑ β with a description for α has
  a scope: the macro takes the condition Φ of the description and the scope f, and is [(ια)(Φα)] . f{(ια)(Φα) ↑ β}. It
  is used in ✱35·881. PM's ↑ is written ⇡ in Lean, whose own sign for a coercion is ↑. Lean's printer leaves out the
  brackets of (α ↿ R) ↾ β, which it then prints as the other relation α ↿ R ↾ β; the source has them.

  Types. x ∈ α and y ∈ β may be of two types, and the relations have terms of any types except where PM's notation
  asks for one: in ✱35·68, ✱35·892 and ✱35·895 (a square), and in ✱35·9, ✱35·91, ✱35·92 and ✱35·932, ✱35·942 (a
  field). In ✱35·7 and ✱35·71 R'y is a description of a term (`desc`). PM illustrates the use of ✱35·7 with D, ᗡ and C
  (p. 280), whose descriptions D'R, ᗡ'R and C'R are of classes (`descCls`); that would be a separate analogue, not proved
  here. ✱35·93, ✱35·931, ✱35·94 and ✱35·941 are stated for relations of one type too, since ✱35·93's Dem. uses α ↑ α.
  The print does not ask for this, and the four are proved for relations between two types as well, given a term of the
  second (`check_star35_93_two_types` and the three after it); neither form has the other for a case. ✱35·641, ✱35·642
  and ✱35·75 cite ✱33·241, which contains C'R and so is stated for one type: the steps it takes for D'R and ᗡ'R alone
  are used (`qdomNull`, `qcdomNull`).

  Scope, as in PM/Star33.lean: the smallest printed proposition a description occurs in, and of several the one
  written first has the larger scope. So D'R in ✱35·35 has the whole identity, and in D'(α ↿ R) = α ∩ D'R each has it.
  In ✱35·671 and ✱35·672 a description stands inside the argument of another: in ✱35·671 D'S has the scope
  γD(R ↾ D'S), in ✱35·672 ᗡ'R has the scope γᗡ(ᗡ'R ↿ S), as Q'z in P'Q'z has xP(Q'z) (p. 248); each is proved with the
  identity as the scope of the inner description too (`check_star35_671_outer_scope`, `check_star35_672_outer_scope`).

  Premises. ✱35·93, ✱35·931 and ✱35·932 have a premise that PM does not print (`hφ`): φ, an expression of a class, is
  extensional. PM treats this as automatic (✱20·11, p. 200); `clsExpr_ext` proves it for every φ that `ClsExpr` builds. In
  these statements φ stands only at apparent classes, which are given by predicative functions; but D'(α ↑ α) and α,
  which are one class, may be given by two such functions, and part (2) of ✱35·93's Dem. passes from φ at the one to φ at
  the other. Without the premise the three are not theorems for every Lean φ (`not_qthm_star35_93_without_ext` and the two
  after it). ✱35·94, ✱35·941 and ✱35·942 have no such premise, and are not proved by PM's hint, "✱35·93 . Transp", which
  takes ✱35·93 for ∼φ, with its premise: `check_star35_94_transp` and the two after it are those proofs.

  Products and sums of more than two terms are grouped from the left (✱4·34, ✱23·71): `x ∈ α . xRy . y ∈ β` in
  ✱35·102, and the sums of ✱35·413, ✱35·831 and ✱35·832. In lines of a proof the grouping is that of the proposition
  used. A chain of identities A = B = C (✱35·16, ·17, ·18, ·21, ·26, ·75, ·76, ·9) is the product of its links, A = B
  . B = C, and a product of more than two links is grouped from the right, as in PM/Star33.lean.

  Statements and Dem. lines were read from the page images of a scan of the 1910 print (pp. 278–290) and compared with
  the Gutenberg #78050 transcription. The transcription has a bracket too many in the fifth member of ✱35·26, and in the
  summary (p. 278) ↾ for ↿ in ✱35·01; the print is followed. In the print itself:
  - ✱35·89 has (β ↑ γ) for the second member of its first identity (p. 289). Whitehead and Russell's own "Additional
    Errata to Volume I" (Vol II, 1912, p. [viii]) read α ↑ γ, which is followed here, as in the transcription.
  - In (1) of ✱35·9's Dem. (p. 289) D' stands for ᗡ' in the second identity; ✱35·86, which it cites, has ᗡ'.
  - ✱35·881 cites ✱4·73 (q . ⊃ : p . ≡ . p . q) for a step that is ✱4·71.
  - ✱35·832 is printed without the sign of assertion (p. 288).
  Neither the Errata page of Vol I nor the list in Vol II has an entry for the last three.

  Each proof is written from PM's Dem., with differences that its docstring describes in part, or, where PM gives only a
  bracketed hint, is built from the hint, not always in its order; ✱35·94, ✱35·941 and ✱35·942 are not proved by their hints
  (above). The comments give PM's lines and hints. For "Similar proof", "Proof similar to that of" and "Proof as in" the
  proof followed is that of the proposition named in the docstring. ✱35·101, ·102, ·103, ·472, ·473 and ·474 have no proof
  or hint in the print: the first three follow ✱35·1, ✱35·472 follows ✱35·471, and ✱35·473 and ✱35·474 are got from these
  two by ✱35·21. A step that PM takes on D'R, ᗡ'R or C'R as on a class is made by putting the class for the description
  (`qdescClsAt` and the lemmas after it, PM/Star32.lean, PM/Star33.lean and below). `data/star35_ledger.json` records, per
  proposition, which cited propositions are used, which are not and what stands in their place, and which further ones the
  proof uses. Steps done silently are those of PM/Star11.lean's header and of PM/Star14.lean's.

  Names: `q35_1` is ✱35·1, and so on. P, Q, R, S are relations and α, β, γ, δ classes, as in PM; the system of rules is
  `S`, so PM's relation S is `S'` in Lean statements, and PM's α' and β' are `α'` and `β'`.
-/
namespace PM
open QF

namespace QF
variable {V : Ty → Type}
/-- ✱35·01 `α ↿ R = x̂ŷ(x ∈ α . xRy)` Df: R "with its domain limited to members of α" (p. 278). -/
@[reducible] def limDom {a b : Ty} (α : V a → QF V) (R : V a → V b → QF V) : V a → V b → QF V :=
  fun x y => QF.and (x ∈ α) (relHolds x R y)
/-- ✱35·02 `R ↾ β = x̂ŷ(xRy . y ∈ β)` Df: R "with its converse domain limited to members of β" (p. 278). -/
@[reducible] def limCdom {a b : Ty} (R : V a → V b → QF V) (β : V b → QF V) : V a → V b → QF V :=
  fun x y => QF.and (relHolds x R y) (y ∈ β)
/-- ✱35·03 `α ↿ R ↾ β = x̂ŷ(x ∈ α . xRy . y ∈ β)` Df: R "with both limitations" (p. 278). -/
@[reducible] def limBoth {a b : Ty} (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) : V a → V b → QF V :=
  fun x y => QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β)
/-- ✱35·04 `α ↑ β = x̂ŷ(x ∈ α . y ∈ β)` Df: "the relation between x and y which is constituted by x being a member
    of α and y being a member of β" (p. 278). -/
@[reducible] def clsArrow {a b : Ty} (α : V a → QF V) (β : V b → QF V) : V a → V b → QF V :=
  fun x y => QF.and (x ∈ α) (y ∈ β)
/-- ✱35·05 `R'x ↑ β = (R'x) ↑ β` Df: "merely for the avoidance of brackets" (p. 280). R'x is a description of a class,
    given by its condition Φ, so the expression has a scope f: `[R'x] . f{(R'x) ↑ β}`. -/
@[reducible] def descArrow {a b : Ty} (Φ : (V a → QF V) → QF V) (β : V b → QF V) (f : (V a → V b → QF V) → QF V) :
    QF V :=
  descCls Φ fun α => f (clsArrow α β)
/-- ✱35·24 `α ↿ R | S = (α ↿ R) | S` Df -/
@[reducible] def limDomProd {a b c : Ty} (α : V a → QF V) (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    V a → V c → QF V :=
  relProd (limDom α R) S'
/-- ✱35·25 `S | R ↾ β = (S | R) ↾ β` Df -/
@[reducible] def prodLimCdom {a b c : Ty} (S' : V a → V b → QF V) (R : V b → V c → QF V) (β : V c → QF V) :
    V a → V c → QF V :=
  limCdom (relProd S' R) β
/-- ✱35·27 `α ↿ R | S ↾ β = (α ↿ R | S) ↾ β` Df -/
@[reducible] def limDomProdCdom {a b c : Ty} (α : V a → QF V) (R : V a → V b → QF V) (S' : V b → V c → QF V)
    (β : V c → QF V) : V a → V c → QF V :=
  limCdom (limDomProd α R S') β
/-- ✱30·01 for a relation Ψ of a class to a relation and an argument F((ιβ)(Φβ)) that contains a description of a
    class: Ψ'F((ιβ)(Φβ)) = (ια)[αΨF((ιβ)(Φβ))], the inner description having the scope αΨF((ιβ)(Φβ)), as Q'z has the
    scope xP(Q'z) in P'Q'z (p. 248, PM/Star30.lean). -/
@[reducible] def clsDescFunRDesc {a b c d : Ty} (Ψ : (V c → QF V) → (V a → V b → QF V) → QF V)
    (F : (V d → QF V) → V a → V b → QF V) (Φ : (V d → QF V) → QF V) : (V c → QF V) → QF V :=
  fun α => descCls Φ fun β => relCRHolds α Ψ (F β)
end QF

/-! PM's signs for the definitions (scoped to `PM`). Each unfolds to the macro it names. ↿ binds more closely than
    the bar of the relative product and ↾ less closely, so `α ↿ R ❘ S`, `S ❘ R ↾ β` and `α ↿ R ❘ S ↾ β` are read as
    ✱35·24, ✱35·25 and ✱35·27 say; both bind more closely than ∩̇ and ⊍, as PM writes `R ∩̇ S ↾ β` for R ∩̇ (S ↾ β)
    (p. 281) and `α ↿ R ⊍ α' ↿ R` for (α ↿ R) ⊍ (α' ↿ R) (p. 282). -/
/-- `α ↿ R`: `limDom α R` (✱35·01). -/
scoped notation:90 α:91 " ↿ " R:91 => QF.limDom α R
/-- `R ↾ β`: `limCdom R β` (✱35·02). -/
scoped infixl:72 " ↾ " => QF.limCdom
/-- `α ↿ R ↾ β`, without brackets: `limBoth α R β` (✱35·03). -/
scoped notation:90 α:91 " ↿ " R:91 " ↾ " β:91 => QF.limBoth α R β
/-- `α ⇡ β`: `clsArrow α β` (✱35·04). The sign is U+21E1, for PM's ↑, which is Lean's own sign for a coercion. -/
scoped notation:90 α:91 " ⇡ " β:91 => QF.clsArrow α β

variable {V : Ty → Type} {S : Sys V} {a b c d : Ty}

/-! Checks of the notation: each statement is the definition it names. -/
theorem check_notation_limDom (α : V a → QF V) (R : V a → V b → QF V) :
    (α ↿ R) = fun x y => QF.and (x ∈ α) (relHolds x R y) := rfl
theorem check_notation_limCdom (R : V a → V b → QF V) (β : V b → QF V) :
    (R ↾ β) = fun x y => QF.and (relHolds x R y) (y ∈ β) := rfl
theorem check_notation_limBoth (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    (α ↿ R ↾ β) = fun x y => QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β) := rfl
theorem check_notation_clsArrow (α : V a → QF V) (β : V b → QF V) :
    (α ⇡ β) = fun x y => QF.and (x ∈ α) (y ∈ β) := rfl
theorem check_notation_descArrow (Φ : (V a → QF V) → QF V) (β : V b → QF V) (f : (V a → V b → QF V) → QF V) :
    descArrow Φ β f = descCls Φ fun α => f (α ⇡ β) := rfl
theorem check_notation_limDomProd (α : V a → QF V) (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    (α ↿ R ❘ S') = limDomProd α R S' := rfl
theorem check_notation_prodLimCdom (S' : V a → V b → QF V) (R : V b → V c → QF V) (β : V c → QF V) :
    (S' ❘ R ↾ β) = prodLimCdom S' R β := rfl
theorem check_notation_limDomProdCdom (α : V a → QF V) (R : V a → V b → QF V) (S' : V b → V c → QF V)
    (β : V c → QF V) : (α ↿ R ❘ S' ↾ β) = limDomProdCdom α R S' β := rfl
theorem check_notation_inter_limCdom (R S' : V a → V b → QF V) (β : V b → QF V) :
    (R ∩̇ S' ↾ β) = R ∩̇ (S' ↾ β) := rfl

/-! ## Further steps, each listed in the ledger where used -/

/-! ### Products regrouped -/

/-- `⊢ : p . q . r . ≡ . p . r . q` (✱4·3 on two factors, under ✱4·32). -/
theorem qandSwapR (p q r : QF V) : QThm S (iff (QF.and (QF.and p q) r) (QF.and (QF.and p r) q)) :=
  qiffTrans (QL.t4_32 _ _ _) (qiffTrans (qandCongrR p (QL.t4_3 q r)) (qiffSymm (QL.t4_32 _ _ _)))

/-- `⊢ : p . q : r . s : ≡ : p : q . r : s`, a product of four factors with the middle two joined (✱4·32). -/
theorem qandJoinMid (p q r s : QF V) :
    QThm S (iff (QF.and (QF.and p q) (QF.and r s)) (QF.and (QF.and p (QF.and q r)) s)) :=
  qiffTrans (qiffSymm (QL.t4_32 _ _ _)) (qandCongrL s (QL.t4_32 _ _ _))

/-- `⊢ :. p ∨ q . r . ≡ : p . r . ∨ . q . r`: ✱4·4 with the sum as the first factor (✱4·3 before it and, on both
    terms, after it). -/
theorem qandOrL (p q r : QF V) : QThm S (iff (QF.and (.or p q) r) (.or (QF.and p r) (QF.and q r))) :=
  qiffTrans (QL.t4_3 _ _) (qiffTrans (QL.t4_4 _ _ _) (qorIffCongr (QL.t4_3 _ _) (QL.t4_3 _ _)))

/-! ### From lines on x and y to lines on relations -/

/-- ✱21·43 after ✱11·11, under Hp: from `Hp . ⊃ : xRy . ≡ . xTy` for all x, y, `Hp . ⊃ . R = T` (✱11·11·3, ✱21·43). -/
theorem qrelEqIH [Reducibility S] {H : QF V} {R T : V a → V b → QF V}
    (h : ∀ x y, QThm S (imp H (iff (relHolds x R y) (relHolds x T y)))) : QThm S (imp H (relEq R T)) :=
  qsyl (QThm.mp (q11_11 h) (qiffMpr (q11_3 H _))) (qiffMpr (q21_43 R T))

/-- The same for ⪽, which is its definiens (✱23·01): from `Hp . ⊃ : xRy . ⊃ . xTy` for all x, y, `Hp . ⊃ . R ⪽ T`
    (✱11·11·3). -/
theorem qrelSubIH {H : QF V} {R T : V a → V b → QF V}
    (h : ∀ x y, QThm S (imp H (imp (relHolds x R y) (relHolds x T y)))) : QThm S (imp H (R ⪽ T)) :=
  QThm.mp (q11_11 h) (qiffMpr (q11_3 H _))

/-- ✱21·23 for a chain `R = T = U`: from `⊢ . R = T` and `⊢ . R = U`, `⊢ . T = U`. -/
theorem qrelEqLink [Reducibility S] {R T U : V a → V b → QF V} (h1 : QThm S (relEq R T)) (h2 : QThm S (relEq R U)) :
    QThm S (relEq T U) :=
  QThm.mp (qandI h1 h2) (q21_23 _ _ _)

/-- `⊢ : R = R' . T = T'` gives `⊢ . R ∩̇ T = R' ∩̇ T'` (✱23·481, and ✱21·18 for the second factor: `qrelEqCongr`). -/
theorem qrelInterCongr [Reducibility S] {R R' T T' : V a → V b → QF V} (h1 : QThm S (relEq R R'))
    (h2 : QThm S (relEq T T')) : QThm S (relEq (R ∩̇ T) (R' ∩̇ T')) :=
  show R ∩̇ T ≑ R' ∩̇ T' from
  calc R ∩̇ T
      ≑ R' ∩̇ T := QThm.mp h1 (q23_481 _ _ _)
    _ ≑ R' ∩̇ T' := QThm.mp h2 (qrelEqCongr (fun X => R' ∩̇ X) _ _ (fun _ _ => by rel_expr))

/-- A product of four relations with its two middle factors exchanged, `(P ∩̇ Q) ∩̇ (R ∩̇ T) = (P ∩̇ R) ∩̇ (Q ∩̇ T)`:
    ✱23·33 for each product, and ✱4·3 for the middle factors (`qandMid`). -/
theorem qrelInterMid [Reducibility S] (P Q R T : V a → V b → QF V) :
    QThm S (relEq ((P ∩̇ Q) ∩̇ (R ∩̇ T)) ((P ∩̇ R) ∩̇ (Q ∩̇ T))) :=
  have k : ∀ (A B C D : V a → V b → QF V) x y, QThm S (iff (relHolds x ((A ∩̇ B) ∩̇ (C ∩̇ D)) y)
      (QF.and (QF.and (relHolds x A y) (relHolds x B y)) (QF.and (relHolds x C y) (relHolds x D y)))) :=
    fun A B C D x y => qiffTrans (q23_33 (A ∩̇ B) (C ∩̇ D) x y) (qandIffCongr (q23_33 A B x y) (q23_33 C D x y))
  qrelEqI fun x y => qiffTrans (k P Q R T x y) (qiffTrans (qandMid _ _ _ _) (qiffSymm (k P R Q T x y)))

/-! ### Expressions of a class whose value is a relation -/

namespace ClsExpr
/-- A relation x̂ŷG(x, y, α) whose defining function contains α, in a context that may contain α (✱21·01), as
    `clsOf` for a class. -/
theorem relOf {c d : Ty} {G : V c → V d → (V a → QF V) → QF V} {F : V (Ty.pred2 c d) → (V a → QF V) → QF V}
    (hG : ∀ z w, ClsExpr (G z w)) (hF : ∀ φ, ClsExpr (F φ)) :
    ClsExpr fun α => QF.rel (fun z w => G z w α) fun φ => F φ α :=
  ex fun _ => and (.all fun _ => .all fun _ => iff (.const _) (hG _ _)) (hF _)
/-- R(α) = T(α), R(α) and T(α) relations whose defining functions contain α. -/
theorem relEq {c d : Ty} {R T : (V a → QF V) → V c → V d → QF V} (hR : ∀ z w, ClsExpr fun α => R α z w)
    (hT : ∀ z w, ClsExpr fun α => T α z w) : ClsExpr fun α => QF.relEq (R α) (T α) :=
  relOf hR fun _ => relOf hT fun _ => .const _
/-- γΨR(α), Ψ a relation of a class to a relation, and R(α) a relation whose defining function contains α. -/
theorem relCRHolds {b c d : Ty} (γ : V d → QF V) (Ψ : (V d → QF V) → (V b → V c → QF V) → QF V)
    {R : (V a → QF V) → V b → V c → QF V} (hR : ∀ z w, ClsExpr fun α => R α z w) :
    ClsExpr fun α => QF.relCRHolds γ Ψ (R α) :=
  ex fun _ => and (.const _) (clsOf (fun _ => .const _) fun _ => relOf hR fun _ => .const _)
end ClsExpr

/-! ### Descriptions of classes: the further steps

  Φ and Φ' are conditions of descriptions of classes, and φ and φ' the classes they are shown to be, as in
  PM/Star32.lean and PM/Star33.lean. -/

section Desc
variable {Φ Φ' : (V a → QF V) → QF V} {φ φ' : V a → QF V}

/-- `x ∈ α ∩ (ιδ)(Φ'δ) . ≡ . x ∈ α . x ∈ (ιδ)(Φ'δ)`, α a class: ✱22·33 for the class put for the description. -/
theorem qdescInterR [Reducibility S] (h' : QThm S (descCls Φ' fun γ => clsEq γ φ')) (α : V a → QF V) (x : V a) :
    QThm S (iff (descCls Φ' fun δ => x ∈ α ∩ δ) (QF.and (x ∈ α) (descCls Φ' fun δ => x ∈ δ))) :=
  qiffTrans (qdescClsAt h' (fun δ => x ∈ α ∩ δ) (clsExpr_ext (.clsOf (fun _ => by cls_expr) fun _ => .const _)))
    (qiffTrans (q22_33 α φ' x) (qandCongrR _ (qiffSymm (qdescClsAtCls h' fun ψ => mem x ψ))))

/-- `(ιγ)(Φγ) = α ∩ (ιδ)(Φ'δ)`, the first with the larger scope, with the classes put for the descriptions. -/
theorem qdescEqInterRAt [Reducibility S] (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (h' : QThm S (descCls Φ' fun γ => clsEq γ φ')) (α : V a → QF V) :
    QThm S (iff (descCls Φ fun γ => descCls Φ' fun δ => clsEq γ (α ∩ δ)) (clsEq φ (α ∩ φ'))) :=
  qdescClsAt2 h h' (fun γ δ => clsEq γ (α ∩ δ)) (fun _ => clsExt_cls _)
    (fun γ => clsExpr_ext (.clsEq_of γ fun _ => by cls_expr))

/-- "(1) . ✱10·11 . ✱20·43" for `(ιγ)(Φγ) = α ∩ (ιδ)(Φ'δ)`: from `x ∈ (ιγ)(Φγ) . ≡ . x ∈ α ∩ (ιδ)(Φ'δ)` for all x. -/
theorem qdescEqInterRI [Reducibility S] (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (h' : QThm S (descCls Φ' fun γ => clsEq γ φ')) (α : V a → QF V)
    (k : ∀ x, QThm S (iff (descCls Φ fun γ => x ∈ γ) (descCls Φ' fun δ => x ∈ α ∩ δ))) :
    QThm S (descCls Φ fun γ => descCls Φ' fun δ => clsEq γ (α ∩ δ)) :=
  QThm.mp (QThm.mp (q10_11 fun x => qiffTrans (qiffSymm (qdescClsAtCls h fun ψ => mem x ψ)) (qiffTrans (k x)
      (qdescClsAt h' (fun δ => x ∈ α ∩ δ) (clsExpr_ext (.clsOf (fun _ => by cls_expr) fun _ => .const _)))))
    (qiffMpr (q20_43 φ (α ∩ φ')))) (qiffMpr (qdescEqInterRAt h h' α))

/-- ✱22·33 and ✱24·5 for a description and a class: `(∃y) . y ∈ (ιγ)(Φγ) . y ∈ β . ≡ . ∃!(ιγ)(Φγ) ∩ β`. -/
theorem qdescInterLEx [Reducibility S] (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (β : V a → QF V) :
    QThm S (iff (ex fun y => QF.and (descCls Φ fun γ => y ∈ γ) (y ∈ β)) (descCls Φ fun γ => clsNonempty (γ ∩ β))) :=
  qiffTrans (q10_11_281 fun y => qiffTrans (qandCongrL _ (qdescClsAtCls h fun ψ => mem y ψ)) (qiffSymm (q22_33 φ β y)))
    (qiffTrans (qiffSymm (q24_5 (φ ∩ β))) (qiffSymm (qdescClsAt h (fun γ => clsNonempty (γ ∩ β))
      (clsExpr_ext (.ex fun _ => .clsOf (fun _ => by cls_expr) fun _ => .const _)))))

/-- ✱24·51 for a description, shown to be a class (`h`), and a class: `∼∃!(ιγ)(Φγ) ∩ β . ≡ . (ιγ)(Φγ) ∩ β = Λ`. On the
    left the scope of the description is ∃!(ιγ)(Φγ) ∩ β, inside the ∼. -/
theorem qdescInterLNull [Reducibility S] (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (β : V a → QF V) :
    QThm S (iff (.neg (descCls Φ fun γ => clsNonempty (γ ∩ β))) (descCls Φ fun γ => clsEq (γ ∩ β) Λ)) :=
  qiffTrans (qiffNeg (qdescClsAt h (fun γ => clsNonempty (γ ∩ β))
      (clsExpr_ext (.ex fun _ => .clsOf (fun _ => by cls_expr) fun _ => .const _))))
    (qiffTrans (q24_51 (φ ∩ β)) (qiffSymm (qdescClsAt h (fun γ => clsEq (γ ∩ β) Λ)
      (clsExpr_ext (.clsOf (fun _ => by cls_expr) fun _ => .const _)))))

/-- `α ∩ (ιδ)(Φ'δ) = Λ` with the class put for the description. -/
theorem qdescInterRNullAt [Reducibility S] (h' : QThm S (descCls Φ' fun γ => clsEq γ φ')) (α : V a → QF V) :
    QThm S (iff (descCls Φ' fun δ => clsEq (α ∩ δ) Λ) (clsEq (α ∩ φ') Λ)) :=
  qdescClsAt h' (fun δ => clsEq (α ∩ δ) Λ) (clsExpr_ext (.clsOf (fun _ => by cls_expr) fun _ => .const _))

/-- ✱20·43 for a description and a class, under Hp: from `Hp . ⊃ : x ∈ (ιγ)(Φγ) . ≡ . x ∈ β` for all x, `Hp . ⊃ .
    (ιγ)(Φγ) = β` (✱10·11·21, ✱20·43). -/
theorem qdescEqIH [Reducibility S] {H : QF V} (h : QThm S (descCls Φ fun γ => clsEq γ φ)) {β : V a → QF V}
    (k : ∀ x, QThm S (imp H (iff (descCls Φ fun γ => x ∈ γ) (x ∈ β)))) :
    QThm S (imp H (descCls Φ fun γ => clsEq γ β)) :=
  qsyl (qsyl (q10_11_21 fun x => qimpIffTransL (qiffSymm (qdescClsAtCls h fun ψ => mem x ψ)) (k x))
    (qiffMpr (q20_43 φ β))) (qiffMpr (qdescEqL h β))
end Desc

/-! ### Domains and converse domains -/

/-- `x ∈ D'R . ≡ . x ∈ x̂{(∃y) . xRy}` (✱33·11 with ✱20·59 and ✱20·57). -/
theorem qdomMemAt [Reducibility S] (R : V a → V b → QF V) (x : V a) :
    QThm S (iff (descCls (𝐃 ʻ R) fun γ => x ∈ γ) (x ∈ domCls R)) :=
  qdescClsAtCls (q33_11 R) fun ψ => mem x ψ
/-- The same for ᗡ'R (✱33·111). -/
theorem qcdomMemAt [Reducibility S] (R : V a → V b → QF V) (y : V b) :
    QThm S (iff (descCls (ᗡ ʻ R) fun γ => y ∈ γ) (y ∈ cdomCls R)) :=
  qdescClsAtCls (q33_111 R) fun ψ => mem y ψ

/-- "✱33·14 . ✱4·71": `⊢ : xRy . ≡ . x ∈ D'R . xRy` (✱3·26 on ✱33·14, and ✱4·3). -/
theorem qdomFactor [Reducibility S] (R : V a → V b → QF V) (x : V a) (y : V b) :
    QThm S (iff (relHolds x R y) (QF.and (descCls (𝐃 ʻ R) fun γ => x ∈ γ) (relHolds x R y))) :=
  qiffTrans (QThm.mp (qsyl (q33_14 R x y) (QL.t3_26 _ _)) (qiffMp (QL.t4_71 _ _))) (QL.t4_3 _ _)
/-- "✱33·14 . ✱4·71": `⊢ : xRy . ≡ . y ∈ ᗡ'R . xRy` (✱3·27 on ✱33·14, and ✱4·3). -/
theorem qcdomFactor [Reducibility S] (R : V a → V b → QF V) (x : V a) (y : V b) :
    QThm S (iff (relHolds x R y) (QF.and (descCls (ᗡ ʻ R) fun γ => y ∈ γ) (relHolds x R y))) :=
  qiffTrans (QThm.mp (qsyl (q33_14 R x y) (QL.t3_27 _ _)) (qiffMp (QL.t4_71 _ _))) (QL.t4_3 _ _)

/-- `⊢ : R = T . ⊃ . x̂{(∃y) . xRy} = x̂{(∃y) . xTy}`, what ✱21·18 says of the class that D'R is, by ✱21·43, ✱10·281 and
    ✱20·15. -/
theorem qdomCongr [Reducibility S] (R T : V a → V b → QF V) :
    QThm S (imp (relEq R T) (clsEq (domCls R) (domCls T))) :=
  qsyl (qiffMp (q21_43 R T)) (qsyl (q10_11_27 fun _ => q10_281 _ _) (qiffMp (q20_15 (domCls R) (domCls T))))
/-- The same for ŷ{(∃x) . xRy}, with ✱11·2 to exchange x and y. -/
theorem qcdomCongr [Reducibility S] (R T : V a → V b → QF V) :
    QThm S (imp (relEq R T) (clsEq (cdomCls R) (cdomCls T))) :=
  qsyl (qiffMp (q21_43 R T)) (qsyl (qiffMp (q11_2 _)) (qsyl (q10_11_27 fun _ => q10_281 _ _)
    (qiffMp (q20_15 (cdomCls R) (cdomCls T)))))

/-! ## ✱35·1–✱35·18 -/

/-- ✱35·1 `⊢ : x(α ↿ R)y . ≡ . x ∈ α . xRy` [✱21·3 . (✱35·01)] -/
theorem q35_1 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (x : V a) (y : V b) :
    QThm S (iff (relHolds x (α ↿ R) y) (QF.and (x ∈ α) (relHolds x R y))) :=
  q21_3 (α ↿ R) x y                                                               -- ✱21·3 . (✱35·01)

/-- ✱35·101 `⊢ : x(R ↾ β)y . ≡ . xRy . y ∈ β`. PM prints no proof; it is ✱35·1's, with ✱35·02. -/
theorem q35_101 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (x : V a) (y : V b) :
    QThm S (iff (relHolds x (R ↾ β) y) (QF.and (relHolds x R y) (y ∈ β))) :=
  q21_3 (R ↾ β) x y                                                               -- ✱21·3 . (✱35·02)

/-- ✱35·102 `⊢ : x(α ↿ R ↾ β)y . ≡ . x ∈ α . xRy . y ∈ β`, the product grouped from the left (✱4·34). PM prints no
    proof; it is ✱35·1's, with ✱35·03. -/
theorem q35_102 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) (x : V a) (y : V b) :
    QThm S (iff (relHolds x (α ↿ R ↾ β) y) (QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β))) :=
  q21_3 (α ↿ R ↾ β) x y                                                           -- ✱21·3 . (✱35·03)

/-- ✱35·103 `⊢ : x(α ↑ β)y . ≡ . x ∈ α . y ∈ β`. PM prints no proof; it is ✱35·1's, with ✱35·04. -/
theorem q35_103 [Reducibility S] (α : V a → QF V) (β : V b → QF V) (x : V a) (y : V b) :
    QThm S (iff (relHolds x (α ⇡ β) y) (QF.and (x ∈ α) (y ∈ β))) :=
  q21_3 (α ⇡ β) x y                                                               -- ✱21·3 . (✱35·04)

/-- ✱35·11 `⊢ . α ↿ R ↾ β = (α ↿ R) ∩̇ (R ↾ β)`. PM's Dem., line by line; the four factors of its second line are
    grouped two and two (✱4·32). -/
theorem q35_11 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (relEq (α ↿ R ↾ β) ((α ↿ R) ∩̇ (R ↾ β))) :=
  qrelEqI fun x y =>
    calc relHolds x (α ↿ R ↾ β) y
        ≡ QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β) := q35_102 α R β x y    -- ✱35·102
      _ ≡ QF.and (QF.and (x ∈ α) (relHolds x R y)) (QF.and (relHolds x R y) (y ∈ β)) :=
          qiffTrans (qandCongrL _ (qandCongrR _ (QL.t4_24 _))) (qiffSymm (qandJoinMid _ _ _ _))  -- [✱4·24]
      _ ≡ QF.and (relHolds x (α ↿ R) y) (relHolds x (R ↾ β) y) :=
          qiffSymm (qandIffCongr (q35_1 α R x y) (q35_101 R β x y))               -- [✱35·1·101]
      _ ≡ relHolds x ((α ↿ R) ∩̇ (R ↾ β)) y := qiffSymm (q23_33 _ _ x y)            -- [✱23·33]

/-- ✱35·12 `⊢ . (α ↿ R) ∩̇ (S ↾ β) = α ↿ (R ∩̇ S) ↾ β`. PM's Dem., line by line. -/
theorem q35_12 [Reducibility S] (α : V a → QF V) (R S' : V a → V b → QF V) (β : V b → QF V) :
    QThm S (relEq ((α ↿ R) ∩̇ (S' ↾ β)) (α ↿ (R ∩̇ S') ↾ β)) :=
  qrelEqI fun x y =>
    calc relHolds x ((α ↿ R) ∩̇ (S' ↾ β)) y
        ≡ QF.and (relHolds x (α ↿ R) y) (relHolds x (S' ↾ β) y) := q23_33 _ _ x y   -- ✱23·33
      _ ≡ QF.and (QF.and (x ∈ α) (relHolds x R y)) (QF.and (relHolds x S' y) (y ∈ β)) :=
          qandIffCongr (q35_1 α R x y) (q35_101 S' β x y)                          -- [✱35·1·101]
      _ ≡ QF.and (QF.and (x ∈ α) (relHolds x (R ∩̇ S') y)) (y ∈ β) :=
          qiffTrans (qandJoinMid _ _ _ _) (qandCongrL _ (qandCongrR _ (qiffSymm (q23_33 R S' x y))))  -- [✱23·33]
      _ ≡ relHolds x (α ↿ (R ∩̇ S') ↾ β) y := qiffSymm (q35_102 α (R ∩̇ S') β x y)    -- [✱35·102]

/-- ✱35·13 `⊢ . (α ↿ R) ∩̇ (β ↿ S) = (α ∩ β) ↿ (R ∩̇ S)`. PM's Dem., line by line. The middle factors of the second line
    are exchanged for the third (✱4·3: `qandMid`). -/
theorem q35_13 [Reducibility S] (α β : V a → QF V) (R S' : V a → V b → QF V) :
    QThm S (relEq ((α ↿ R) ∩̇ (β ↿ S')) ((α ∩ β) ↿ (R ∩̇ S'))) :=
  qrelEqI fun x y =>
    calc relHolds x ((α ↿ R) ∩̇ (β ↿ S')) y
        ≡ QF.and (relHolds x (α ↿ R) y) (relHolds x (β ↿ S') y) := q23_33 _ _ x y   -- ✱23·33
      _ ≡ QF.and (QF.and (x ∈ α) (relHolds x R y)) (QF.and (x ∈ β) (relHolds x S' y)) :=
          qandIffCongr (q35_1 α R x y) (q35_1 β S' x y)                            -- [✱35·1]
      _ ≡ QF.and (x ∈ α ∩ β) (relHolds x (R ∩̇ S') y) :=
          qiffTrans (qandMid _ _ _ _) (qiffSymm (qandIffCongr (q22_33 α β x) (q23_33 R S' x y)))  -- [✱22·33.✱23·33]
      _ ≡ relHolds x ((α ∩ β) ↿ (R ∩̇ S')) y := qiffSymm (q35_1 (α ∩ β) (R ∩̇ S') x y)  -- [✱35·1]

/-- ✱35·14 `⊢ . (R ↾ α) ∩̇ (S ↾ β) = (R ∩̇ S) ↾ (α ∩ β)` [Similar proof to ✱35·13], with ✱35·101 for ✱35·1. -/
theorem q35_14 [Reducibility S] (R S' : V a → V b → QF V) (α β : V b → QF V) :
    QThm S (relEq ((R ↾ α) ∩̇ (S' ↾ β)) ((R ∩̇ S') ↾ (α ∩ β))) :=
  qrelEqI fun x y =>
    calc relHolds x ((R ↾ α) ∩̇ (S' ↾ β)) y
        ≡ QF.and (relHolds x (R ↾ α) y) (relHolds x (S' ↾ β) y) := q23_33 _ _ x y   -- ✱23·33
      _ ≡ QF.and (QF.and (relHolds x R y) (y ∈ α)) (QF.and (relHolds x S' y) (y ∈ β)) :=
          qandIffCongr (q35_101 R α x y) (q35_101 S' β x y)                        -- [✱35·101]
      _ ≡ QF.and (relHolds x (R ∩̇ S') y) (y ∈ α ∩ β) :=
          qiffTrans (qandMid _ _ _ _) (qiffSymm (qandIffCongr (q23_33 R S' x y) (q22_33 α β y)))  -- [✱22·33.✱23·33]
      _ ≡ relHolds x ((R ∩̇ S') ↾ (α ∩ β)) y := qiffSymm (q35_101 (R ∩̇ S') (α ∩ β) x y)  -- [✱35·101]

/-- ✱35·15 `⊢ . (α ↿ R ↾ β) ∩̇ (α' ↿ S ↾ β') = (α ∩ α') ↿ (R ∩̇ S) ↾ (β ∩ β')`. PM's Dem., line by line. The four
    factors of its first line, which PM prints without brackets, are grouped two and two, and the middle ones are
    exchanged for ✱35·13·14 (`qrelInterMid`). -/
theorem q35_15 [Reducibility S] (α α' : V a → QF V) (R S' : V a → V b → QF V) (β β' : V b → QF V) :
    QThm S (relEq ((α ↿ R ↾ β) ∩̇ (α' ↿ S' ↾ β')) ((α ∩ α') ↿ (R ∩̇ S') ↾ (β ∩ β'))) :=
  show (α ↿ R ↾ β) ∩̇ (α' ↿ S' ↾ β') ≑ (α ∩ α') ↿ (R ∩̇ S') ↾ (β ∩ β') from
  calc (α ↿ R ↾ β) ∩̇ (α' ↿ S' ↾ β')
      ≑ ((α ↿ R) ∩̇ (R ↾ β)) ∩̇ ((α' ↿ S') ∩̇ (S' ↾ β')) :=
        qrelInterCongr (q35_11 α R β) (q35_11 α' S' β')                           -- ✱35·11
    _ ≑ ((α ∩ α') ↿ (R ∩̇ S')) ∩̇ ((R ∩̇ S') ↾ (β ∩ β')) :=
        QThm.mp (qandI (qrelInterMid _ _ _ _) (qrelInterCongr (q35_13 α α' R S') (q35_14 R S' β β'))) (q21_22 _ _ _)
                                                                                  -- [✱35·13·14]
    _ ≑ (α ∩ α') ↿ (R ∩̇ S') ↾ (β ∩ β') := qrelEqSymm (q35_11 _ _ _)               -- [✱35·11]

/-- ✱35·16 `⊢ . (α ↿ R) ∩̇ S = α ↿ (R ∩̇ S) = R ∩̇ α ↿ S` [Similar proof to ✱35·13]. The chain is the product of its two
    links. Here xSy has no class with it, so ✱22·33 is not used; the factors x ∈ α, xRy, xSy are regrouped by ✱4·32
    and, for the second link, x ∈ α is put after xRy (`qandPerm`). -/
theorem q35_16 [Reducibility S] (α : V a → QF V) (R S' : V a → V b → QF V) :
    QThm S (QF.and (relEq ((α ↿ R) ∩̇ S') (α ↿ (R ∩̇ S'))) (relEq (α ↿ (R ∩̇ S')) (R ∩̇ α ↿ S'))) :=
  have h : ∀ x y, QThm S (iff (relHolds x (α ↿ (R ∩̇ S')) y)
      (QF.and (x ∈ α) (QF.and (relHolds x R y) (relHolds x S' y)))) := fun x y =>
    qiffTrans (q35_1 α (R ∩̇ S') x y) (qandCongrR _ (q23_33 R S' x y))              -- ✱35·1.✱23·33
  qandI
    (qrelEqI fun x y =>
      calc relHolds x ((α ↿ R) ∩̇ S') y
          ≡ QF.and (relHolds x (α ↿ R) y) (relHolds x S' y) := q23_33 _ _ x y        -- ✱23·33
        _ ≡ QF.and (QF.and (x ∈ α) (relHolds x R y)) (relHolds x S' y) := qandCongrL _ (q35_1 α R x y)  -- [✱35·1]
        _ ≡ QF.and (x ∈ α) (QF.and (relHolds x R y) (relHolds x S' y)) := QL.t4_32 _ _ _
        _ ≡ relHolds x (α ↿ (R ∩̇ S')) y := qiffSymm (h x y))                       -- [✱23·33] [✱35·1]
    (qrelEqI fun x y =>
      calc relHolds x (α ↿ (R ∩̇ S')) y
          ≡ QF.and (x ∈ α) (QF.and (relHolds x R y) (relHolds x S' y)) := h x y
        _ ≡ QF.and (relHolds x R y) (QF.and (x ∈ α) (relHolds x S' y)) := qandPerm _ _ _
        _ ≡ QF.and (relHolds x R y) (relHolds x (α ↿ S') y) := qandCongrR _ (qiffSymm (q35_1 α S' x y))  -- [✱35·1]
        _ ≡ relHolds x (R ∩̇ α ↿ S') y := qiffSymm (q23_33 _ _ x y))                 -- [✱23·33]

/-- ✱35·17 `⊢ . (R ↾ β) ∩̇ S = (R ∩̇ S) ↾ β = R ∩̇ S ↾ β` [Similar proof to ✱35·13], as ✱35·16 with ✱35·101 for ✱35·1.
    -/
theorem q35_17 [Reducibility S] (R S' : V a → V b → QF V) (β : V b → QF V) :
    QThm S (QF.and (relEq ((R ↾ β) ∩̇ S') ((R ∩̇ S') ↾ β)) (relEq ((R ∩̇ S') ↾ β) (R ∩̇ S' ↾ β))) :=
  have h : ∀ x y, QThm S (iff (relHolds x ((R ∩̇ S') ↾ β) y)
      (QF.and (QF.and (relHolds x R y) (relHolds x S' y)) (y ∈ β))) := fun x y =>
    qiffTrans (q35_101 (R ∩̇ S') β x y) (qandCongrL _ (q23_33 R S' x y))            -- ✱35·101.✱23·33
  qandI
    (qrelEqI fun x y =>
      calc relHolds x ((R ↾ β) ∩̇ S') y
          ≡ QF.and (relHolds x (R ↾ β) y) (relHolds x S' y) := q23_33 _ _ x y        -- ✱23·33
        _ ≡ QF.and (QF.and (relHolds x R y) (y ∈ β)) (relHolds x S' y) := qandCongrL _ (q35_101 R β x y)  -- [✱35·101]
        _ ≡ QF.and (QF.and (relHolds x R y) (relHolds x S' y)) (y ∈ β) := qandSwapR _ _ _
        _ ≡ relHolds x ((R ∩̇ S') ↾ β) y := qiffSymm (h x y))                       -- [✱23·33] [✱35·101]
    (qrelEqI fun x y =>
      calc relHolds x ((R ∩̇ S') ↾ β) y
          ≡ QF.and (QF.and (relHolds x R y) (relHolds x S' y)) (y ∈ β) := h x y
        _ ≡ QF.and (relHolds x R y) (QF.and (relHolds x S' y) (y ∈ β)) := QL.t4_32 _ _ _
        _ ≡ QF.and (relHolds x R y) (relHolds x (S' ↾ β) y) := qandCongrR _ (qiffSymm (q35_101 S' β x y))  -- [✱35·101]
        _ ≡ relHolds x (R ∩̇ S' ↾ β) y := qiffSymm (q23_33 _ _ x y))                 -- [✱23·33]

/-- ✱35·18 `⊢ . (α ↿ R ↾ β) ∩̇ S = α ↿ (R ∩̇ S) ↾ β = R ∩̇ α ↿ S ↾ β` [Similar proof to ✱35·15], the product of its
    two links. ✱35·15's lines, with ✱35·16·17 for ✱35·13·14: S is written S ∩̇ S (✱23·5), and one S goes with each of
    α ↿ R and R ↾ β; for the second link R is written R ∩̇ R. -/
theorem q35_18 [Reducibility S] (α : V a → QF V) (R S' : V a → V b → QF V) (β : V b → QF V) :
    QThm S (QF.and (relEq ((α ↿ R ↾ β) ∩̇ S') (α ↿ (R ∩̇ S') ↾ β)) (relEq (α ↿ (R ∩̇ S') ↾ β) (R ∩̇ α ↿ S' ↾ β))) :=
  have a1 := q35_16 α R S'
  have a2 := q35_17 R S' β
  have h1 : QThm S (relEq ((α ↿ R ↾ β) ∩̇ S') (α ↿ (R ∩̇ S') ↾ β)) :=
    show (α ↿ R ↾ β) ∩̇ S' ≑ α ↿ (R ∩̇ S') ↾ β from
    calc (α ↿ R ↾ β) ∩̇ S'
        ≑ ((α ↿ R) ∩̇ (R ↾ β)) ∩̇ (S' ∩̇ S') :=
          qrelInterCongr (q35_11 α R β) (qrelEqSymm (q23_5 S'))                   -- ✱35·11
      _ ≑ ((α ↿ R) ∩̇ S') ∩̇ ((R ↾ β) ∩̇ S') := qrelInterMid _ _ _ _
      _ ≑ (α ↿ (R ∩̇ S')) ∩̇ ((R ∩̇ S') ↾ β) :=
          qrelInterCongr (QThm.mp a1 (QL.t3_26 _ _)) (QThm.mp a2 (QL.t3_26 _ _))    -- [✱35·16·17]
      _ ≑ α ↿ (R ∩̇ S') ↾ β := qrelEqSymm (q35_11 _ _ _)                           -- [✱35·11]
  have h2 : QThm S (relEq (α ↿ (R ∩̇ S') ↾ β) (R ∩̇ α ↿ S' ↾ β)) :=
    show α ↿ (R ∩̇ S') ↾ β ≑ R ∩̇ α ↿ S' ↾ β from
    calc α ↿ (R ∩̇ S') ↾ β
        ≑ (α ↿ (R ∩̇ S')) ∩̇ ((R ∩̇ S') ↾ β) := q35_11 _ _ _                         -- ✱35·11
      _ ≑ (R ∩̇ α ↿ S') ∩̇ (R ∩̇ S' ↾ β) :=
          qrelInterCongr (QThm.mp a1 (QL.t3_27 _ _)) (QThm.mp a2 (QL.t3_27 _ _))    -- [✱35·16·17]
      _ ≑ (R ∩̇ R) ∩̇ ((α ↿ S') ∩̇ (S' ↾ β)) := qrelInterMid _ _ _ _
      _ ≑ R ∩̇ α ↿ S' ↾ β := qrelInterCongr (q23_5 R) (qrelEqSymm (q35_11 α S' β))   -- [✱35·11]
  qandI h1 h2

/-! ## ✱35·21–✱35·354 -/

/-- ✱35·21 `⊢ . α ↿ R ↾ β = (α ↿ R) ↾ β = α ↿ (R ↾ β)`, the product of its two links. PM's Dem., line by line; the
    second link is had from (1) and (2) by ✱21·23. -/
theorem q35_21 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (QF.and (relEq (α ↿ R ↾ β) ((α ↿ R) ↾ β)) (relEq ((α ↿ R) ↾ β) (α ↿ (R ↾ β)))) :=
  have h1 : ∀ x y, QThm S (iff (relHolds x (α ↿ R ↾ β) y) (relHolds x ((α ↿ R) ↾ β) y)) := fun x y =>
    calc relHolds x (α ↿ R ↾ β) y
        ≡ QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β) := q35_102 α R β x y    -- ✱35·102
      _ ≡ QF.and (relHolds x (α ↿ R) y) (y ∈ β) := qandCongrL _ (qiffSymm (q35_1 α R x y))  -- [✱35·1]
      _ ≡ relHolds x ((α ↿ R) ↾ β) y := qiffSymm (q35_101 (α ↿ R) β x y)           -- [✱35·101] (1)
  have h2 : ∀ x y, QThm S (iff (relHolds x (α ↿ R ↾ β) y) (relHolds x (α ↿ (R ↾ β)) y)) := fun x y =>
    calc relHolds x (α ↿ R ↾ β) y
        ≡ QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β) := q35_102 α R β x y    -- ✱35·102
      _ ≡ QF.and (x ∈ α) (relHolds x (R ↾ β) y) :=
          qiffTrans (QL.t4_32 _ _ _) (qandCongrR _ (qiffSymm (q35_101 R β x y)))   -- [✱35·101]
      _ ≡ relHolds x (α ↿ (R ↾ β)) y := qiffSymm (q35_1 α (R ↾ β) x y)             -- [✱35·1] (2)
  qandI (qrelEqI h1) (qrelEqLink (qrelEqI h1) (qrelEqI h2))                       -- (1).(2)

/-- ✱35·21, first and last members: `⊢ . α ↿ R ↾ β = α ↿ (R ↾ β)` (✱21·22). -/
theorem qlimBothR [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (relEq (α ↿ R ↾ β) (α ↿ (R ↾ β))) :=
  QThm.mp (q35_21 α R β) (q21_22 _ _ _)
/-- ✱35·21, first link: `⊢ . α ↿ R ↾ β = (α ↿ R) ↾ β`. -/
theorem qlimBothL [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (relEq (α ↿ R ↾ β) ((α ↿ R) ↾ β)) :=
  QThm.mp (q35_21 α R β) (QL.t3_26 _ _)

/-- ✱35·22 `⊢ . (α ↿ R) | S = α ↿ (R | S)`. PM's Dem., line by line. -/
theorem q35_22 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    QThm S (relEq ((α ↿ R) ❘ S') (α ↿ (R ❘ S'))) :=
  qrelEqI fun x y =>
    calc relHolds x ((α ↿ R) ❘ S') y
        ≡ ex (fun z => QF.and (relHolds x (α ↿ R) z) (relHolds z S' y)) := q34_1 (α ↿ R) S' x y  -- ✱34·1
      _ ≡ ex (fun z => QF.and (x ∈ α) (QF.and (relHolds x R z) (relHolds z S' y))) :=
          q10_11_281 fun z => qiffTrans (qandCongrL _ (q35_1 α R x z)) (QL.t4_32 _ _ _)  -- [✱35·1]
      _ ≡ QF.and (x ∈ α) (ex fun z => QF.and (relHolds x R z) (relHolds z S' y)) := q10_35 _ _  -- [✱10·35]
      _ ≡ QF.and (x ∈ α) (relHolds x (R ❘ S') y) := qandCongrR _ (qiffSymm (q34_1 R S' x y))  -- [✱34·1]
      _ ≡ relHolds x (α ↿ (R ❘ S')) y := qiffSymm (q35_1 α (R ❘ S') x y)           -- [✱35·1]

/-- ✱35·23 `⊢ . S | (R ↾ β) = (S | R) ↾ β` [Similar proof to ✱35·22], with ✱35·101 for ✱35·1; ✱10·35 is used with the
    constant factor y ∈ β second (`qex_and_perm`). -/
theorem q35_23 [Reducibility S] (S' : V a → V b → QF V) (R : V b → V c → QF V) (β : V c → QF V) :
    QThm S (relEq (S' ❘ (R ↾ β)) ((S' ❘ R) ↾ β)) :=
  qrelEqI fun x y =>
    calc relHolds x (S' ❘ (R ↾ β)) y
        ≡ ex (fun z => QF.and (relHolds x S' z) (relHolds z (R ↾ β) y)) := q34_1 S' (R ↾ β) x y  -- ✱34·1
      _ ≡ ex (fun z => QF.and (QF.and (relHolds x S' z) (relHolds z R y)) (y ∈ β)) :=
          q10_11_281 fun z => qiffTrans (qandCongrR _ (q35_101 R β z y)) (qiffSymm (QL.t4_32 _ _ _))  -- [✱35·101]
      _ ≡ QF.and (ex fun z => QF.and (relHolds x S' z) (relHolds z R y)) (y ∈ β) := qex_and_perm _ _  -- [✱10·35]
      _ ≡ QF.and (relHolds x (S' ❘ R) y) (y ∈ β) := qandCongrL _ (qiffSymm (q34_1 S' R x y))  -- [✱34·1]
      _ ≡ relHolds x ((S' ❘ R) ↾ β) y := qiffSymm (q35_101 (S' ❘ R) β x y)         -- [✱35·101]

/-- ✱35·26 `⊢ . (α ↿ R) | (S ↾ β) = α ↿ (R | S) ↾ β = {α ↿ (R | S)} ↾ β = α ↿ {(R | S) ↾ β} = {(α ↿ R) | S} ↾ β = α ↿
    {R | (S ↾ β)} = (α ↿ R | S) ↾ β = α ↿ (R | S ↾ β)`, the product of its seven links. (1) of PM's Dem. is the first
    link; `(1) . ✱35·21·22·23 . (✱35·24·25)`: ✱35·21 for R | S is the second and the third, and by ✱35·22 and ✱35·23,
    inside ↾ β and α ↿, the fifth and the sixth members are the third and the fourth; the seventh is the fifth by
    ✱35·24 (a macro), and the eighth the fourth by ✱35·25. -/
theorem q35_26 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (S' : V b → V c → QF V) (β : V c → QF V) :
    QThm S (QF.and (relEq ((α ↿ R) ❘ (S' ↾ β)) (α ↿ (R ❘ S') ↾ β))
      (QF.and (relEq (α ↿ (R ❘ S') ↾ β) ((α ↿ (R ❘ S')) ↾ β))
      (QF.and (relEq ((α ↿ (R ❘ S')) ↾ β) (α ↿ ((R ❘ S') ↾ β)))
      (QF.and (relEq (α ↿ ((R ❘ S') ↾ β)) (((α ↿ R) ❘ S') ↾ β))
      (QF.and (relEq (((α ↿ R) ❘ S') ↾ β) (α ↿ (R ❘ (S' ↾ β))))
      (QF.and (relEq (α ↿ (R ❘ (S' ↾ β))) (limDomProd α R S' ↾ β))
        (relEq (limDomProd α R S' ↾ β) (α ↿ prodLimCdom R S' β)))))))) :=
  have h1 : ∀ x y, QThm S (iff (relHolds x ((α ↿ R) ❘ (S' ↾ β)) y) (relHolds x (α ↿ (R ❘ S') ↾ β) y)) := fun x y =>
    calc relHolds x ((α ↿ R) ❘ (S' ↾ β)) y
        ≡ ex (fun z => QF.and (relHolds x (α ↿ R) z) (relHolds z (S' ↾ β) y)) := q34_1 _ _ x y  -- ✱34·1
      _ ≡ ex (fun z => QF.and (QF.and (x ∈ α) (relHolds x R z)) (QF.and (relHolds z S' y) (y ∈ β))) :=
          q10_11_281 fun z => qandIffCongr (q35_1 α R x z) (q35_101 S' β z y)      -- [✱35·1·101]
      _ ≡ QF.and (QF.and (x ∈ α) (y ∈ β)) (ex fun z => QF.and (relHolds x R z) (relHolds z S' y)) :=
          qiffTrans (q10_11_281 fun z => qiffTrans (qandCongrR _ (QL.t4_3 _ _)) (qandMid _ _ _ _)) (q10_35 _ _)
                                                                                  -- [✱10·35]
      _ ≡ QF.and (QF.and (x ∈ α) (relHolds x (R ❘ S') y)) (y ∈ β) :=
          qiffTrans (qandCongrR _ (qiffSymm (q34_1 R S' x y))) (qandSwapR _ _ _)   -- [✱34·1]
      _ ≡ relHolds x (α ↿ (R ❘ S') ↾ β) y := qiffSymm (q35_102 α (R ❘ S') β x y)    -- [✱35·102] (1)
  have h2 := q35_21 α (R ❘ S') β                                                   -- ✱35·21
  have h3 : QThm S (relEq (α ↿ ((R ❘ S') ↾ β)) (((α ↿ R) ❘ S') ↾ β)) :=
    QThm.mp (qandI (qrelEqSymm (QThm.mp h2 (QL.t3_27 _ _)))
      (QThm.mp (qrelEqSymm (q35_22 α R S')) (qrelEqCongr (fun X => X ↾ β) _ _ (fun _ _ => by rel_expr))))
      (q21_22 _ _ _)                                                              -- ✱35·22
  have h4 : QThm S (relEq (α ↿ (R ❘ (S' ↾ β))) (α ↿ ((R ❘ S') ↾ β))) :=
    QThm.mp (q35_23 R S' β) (qrelEqCongr (fun X => α ↿ X) _ _ (fun _ _ => by rel_expr))  -- ✱35·23
  have h5 : QThm S (relEq (α ↿ (R ❘ (S' ↾ β))) (((α ↿ R) ❘ S') ↾ β)) := QThm.mp (qandI h4 h3) (q21_22 _ _ _)
  qandI (qrelEqI h1) (qandI (QThm.mp h2 (QL.t3_26 _ _)) (qandI (QThm.mp h2 (QL.t3_27 _ _)) (qandI h3
    (qandI (qrelEqSymm h5) (qandI h5 (qrelEqSymm h3))))))                          -- (✱35·24·25)

/-- ✱35·31 `⊢ . (R ↾ α) ↾ β = R ↾ (α ∩ β)`. PM's Dem., line by line. -/
theorem q35_31 [Reducibility S] (R : V a → V b → QF V) (α β : V b → QF V) :
    QThm S (relEq ((R ↾ α) ↾ β) (R ↾ (α ∩ β))) :=
  qrelEqI fun x y =>
    calc relHolds x ((R ↾ α) ↾ β) y
        ≡ QF.and (relHolds x (R ↾ α) y) (y ∈ β) := q35_101 (R ↾ α) β x y           -- ✱35·101
      _ ≡ QF.and (relHolds x R y) (QF.and (y ∈ α) (y ∈ β)) :=
          qiffTrans (qandCongrL _ (q35_101 R α x y)) (QL.t4_32 _ _ _)             -- [✱35·101]
      _ ≡ QF.and (relHolds x R y) (y ∈ α ∩ β) := qandCongrR _ (qiffSymm (q22_33 α β y))  -- [✱22·33]
      _ ≡ relHolds x (R ↾ (α ∩ β)) y := qiffSymm (q35_101 R (α ∩ β) x y)           -- [✱35·101]

/-- ✱35·32 `⊢ . α ↿ (β ↿ R) = (α ∩ β) ↿ R` [Proof similar to that of ✱35·31], with ✱35·1 for ✱35·101. -/
theorem q35_32 [Reducibility S] (α β : V a → QF V) (R : V a → V b → QF V) :
    QThm S (relEq (α ↿ (β ↿ R)) ((α ∩ β) ↿ R)) :=
  qrelEqI fun x y =>
    calc relHolds x (α ↿ (β ↿ R)) y
        ≡ QF.and (x ∈ α) (relHolds x (β ↿ R) y) := q35_1 α (β ↿ R) x y              -- ✱35·1
      _ ≡ QF.and (QF.and (x ∈ α) (x ∈ β)) (relHolds x R y) :=
          qiffTrans (qandCongrR _ (q35_1 β R x y)) (qiffSymm (QL.t4_32 _ _ _))     -- [✱35·1]
      _ ≡ QF.and (x ∈ α ∩ β) (relHolds x R y) := qandCongrL _ (qiffSymm (q22_33 α β x))  -- [✱22·33]
      _ ≡ relHolds x ((α ∩ β) ↿ R) y := qiffSymm (q35_1 (α ∩ β) R x y)             -- [✱35·1]

/-- ✱35·33 `⊢ . (α ↿ R ↾ β) ↾ γ = {α ↿ R ↾ (β ∩ γ)}` [Proof similar to that of ✱35·31], with ✱35·102 for the relations
    with both limitations. -/
theorem q35_33 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β γ : V b → QF V) :
    QThm S (relEq ((α ↿ R ↾ β) ↾ γ) (α ↿ R ↾ (β ∩ γ))) :=
  qrelEqI fun x y =>
    calc relHolds x ((α ↿ R ↾ β) ↾ γ) y
        ≡ QF.and (relHolds x (α ↿ R ↾ β) y) (y ∈ γ) := q35_101 _ γ x y             -- ✱35·101
      _ ≡ QF.and (QF.and (x ∈ α) (relHolds x R y)) (QF.and (y ∈ β) (y ∈ γ)) :=
          qiffTrans (qandCongrL _ (q35_102 α R β x y)) (QL.t4_32 _ _ _)           -- [✱35·102]
      _ ≡ QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β ∩ γ) := qandCongrR _ (qiffSymm (q22_33 β γ y))  -- [✱22·33]
      _ ≡ relHolds x (α ↿ R ↾ (β ∩ γ)) y := qiffSymm (q35_102 α R (β ∩ γ) x y)     -- [✱35·102]

/-- ✱35·34 `⊢ . α ↿ (β ↿ R ↾ γ) = {(α ∩ β) ↿ R ↾ γ}` [Proof similar to that of ✱35·31], as ✱35·33 with ✱35·1 for
    ✱35·101. -/
theorem q35_34 [Reducibility S] (α β : V a → QF V) (R : V a → V b → QF V) (γ : V b → QF V) :
    QThm S (relEq (α ↿ (β ↿ R ↾ γ)) ((α ∩ β) ↿ R ↾ γ)) :=
  qrelEqI fun x y =>
    calc relHolds x (α ↿ (β ↿ R ↾ γ)) y
        ≡ QF.and (x ∈ α) (relHolds x (β ↿ R ↾ γ) y) := q35_1 α _ x y                -- ✱35·1
      _ ≡ QF.and (QF.and (QF.and (x ∈ α) (x ∈ β)) (relHolds x R y)) (y ∈ γ) :=
          qiffTrans (qandCongrR _ (q35_102 β R γ x y))
            (qiffTrans (qiffSymm (QL.t4_32 _ _ _)) (qandCongrL _ (qiffSymm (QL.t4_32 _ _ _))))  -- [✱35·102]
      _ ≡ QF.and (QF.and (x ∈ α ∩ β) (relHolds x R y)) (y ∈ γ) :=
          qandCongrL _ (qandCongrL _ (qiffSymm (q22_33 α β x)))                   -- [✱22·33]
      _ ≡ relHolds x ((α ∩ β) ↿ R ↾ γ) y := qiffSymm (q35_102 (α ∩ β) R γ x y)     -- [✱35·102]

/-- ✱35·35 `⊢ . α ↿ R = (α ∩ D'R) ↿ R`, D'R having the identity as its scope. PM's Dem., line by line; "[✱33·14]" is
    `qdomFactor` on the second factor. In its last line the class x̂{(∃y) . xRy} is put for D'R. -/
theorem q35_35 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) :
    QThm S (descCls (𝐃 ʻ R) fun γ => relEq (α ↿ R) ((α ∩ γ) ↿ R)) :=
  have h : ∀ x y, QThm S (iff (relHolds x (α ↿ R) y) (relHolds x ((α ∩ domCls R) ↿ R) y)) := fun x y =>
    calc relHolds x (α ↿ R) y
        ≡ QF.and (x ∈ α) (relHolds x R y) := q35_1 α R x y                          -- ✱35·1
      _ ≡ QF.and (QF.and (x ∈ α) (descCls (𝐃 ʻ R) fun γ => x ∈ γ)) (relHolds x R y) :=
          qiffTrans (qandCongrR _ (qdomFactor R x y)) (qiffSymm (QL.t4_32 _ _ _))  -- [✱33·14]
      _ ≡ QF.and (x ∈ α ∩ domCls R) (relHolds x R y) :=
          qandCongrL _ (qiffTrans (qandCongrR _ (qdomMemAt R x)) (qiffSymm (q22_33 α (domCls R) x)))  -- [✱22·33]
      _ ≡ relHolds x ((α ∩ domCls R) ↿ R) y := qiffSymm (q35_1 (α ∩ domCls R) R x y)  -- [✱35·1]
  QThm.mp (qrelEqI h) (qiffMpr (qdescClsAt (q33_11 R) (fun γ => relEq (α ↿ R) ((α ∩ γ) ↿ R))
    (clsExpr_ext (.relEq (fun _ _ => .const _) fun _ _ => by cls_expr))))

/-- ✱35·351 `⊢ . R ↾ β = R ↾ (β ∩ ᗡ'R)` [Proof as in ✱35·35], with ✱35·101 for ✱35·1; the factors are commuted (✱4·3)
    for "[✱33·14]". -/
theorem q35_351 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (descCls (ᗡ ʻ R) fun γ => relEq (R ↾ β) (R ↾ (β ∩ γ))) :=
  have h : ∀ x y, QThm S (iff (relHolds x (R ↾ β) y) (relHolds x (R ↾ (β ∩ cdomCls R)) y)) := fun x y =>
    calc relHolds x (R ↾ β) y
        ≡ QF.and (y ∈ β) (relHolds x R y) := qiffTrans (q35_101 R β x y) (QL.t4_3 _ _)  -- ✱35·101
      _ ≡ QF.and (QF.and (y ∈ β) (descCls (ᗡ ʻ R) fun γ => y ∈ γ)) (relHolds x R y) :=
          qiffTrans (qandCongrR _ (qcdomFactor R x y)) (qiffSymm (QL.t4_32 _ _ _))  -- [✱33·14]
      _ ≡ QF.and (relHolds x R y) (y ∈ β ∩ cdomCls R) :=
          qiffTrans (qandCongrL _ (qiffTrans (qandCongrR _ (qcdomMemAt R y)) (qiffSymm (q22_33 β (cdomCls R) y))))
            (QL.t4_3 _ _)                                                         -- [✱22·33]
      _ ≡ relHolds x (R ↾ (β ∩ cdomCls R)) y := qiffSymm (q35_101 R (β ∩ cdomCls R) x y)  -- [✱35·101]
  QThm.mp (qrelEqI h) (qiffMpr (qdescClsAt (q33_111 R) (fun γ => relEq (R ↾ β) (R ↾ (β ∩ γ)))
    (clsExpr_ext (.relEq (fun _ _ => .const _) fun _ _ => by cls_expr))))

/-- ✱35·352 `⊢ . α ↿ R ↾ β = (α ∩ D'R) ↿ R ↾ (β ∩ ᗡ'R)` [Proof as in ✱35·35], D'R and ᗡ'R having the identity as their
    scope. ✱35·35's lines, with ✱35·102 for ✱35·1; "[✱33·14]" is used for D'R, on x ∈ α . xRy, and for ᗡ'R. -/
theorem q35_352 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (descCls (𝐃 ʻ R) fun γ => descCls (ᗡ ʻ R) fun δ => relEq (α ↿ R ↾ β) ((α ∩ γ) ↿ R ↾ (β ∩ δ))) :=
  have h : ∀ x y, QThm S (iff (relHolds x (α ↿ R ↾ β) y)
      (relHolds x ((α ∩ domCls R) ↿ R ↾ (β ∩ cdomCls R)) y)) := fun x y =>
    let D : QF V := descCls (𝐃 ʻ R) fun γ => x ∈ γ
    let C : QF V := descCls (ᗡ ʻ R) fun γ => y ∈ γ
    calc relHolds x (α ↿ R ↾ β) y
        ≡ QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β) := q35_102 α R β x y    -- ✱35·102
      _ ≡ QF.and (QF.and (x ∈ α) (QF.and D (QF.and C (relHolds x R y)))) (y ∈ β) :=
          qandCongrL _ (qandCongrR _ (qiffTrans (qdomFactor R x y) (qandCongrR _ (qcdomFactor R x y))))  -- [✱33·14]
      _ ≡ QF.and (QF.and (QF.and (x ∈ α) D) (QF.and (relHolds x R y) C)) (y ∈ β) :=
          qandCongrL _ (qiffTrans (qiffSymm (QL.t4_32 _ _ _)) (qandCongrR _ (QL.t4_3 _ _)))
      _ ≡ QF.and (QF.and (QF.and (x ∈ α) D) (relHolds x R y)) (QF.and (y ∈ β) C) :=
          qiffTrans (qandCongrL _ (qiffSymm (QL.t4_32 _ _ _)))
            (qiffTrans (QL.t4_32 _ _ _) (qandCongrR _ (QL.t4_3 _ _)))
      _ ≡ QF.and (QF.and (x ∈ α ∩ domCls R) (relHolds x R y)) (y ∈ β ∩ cdomCls R) :=
          qandIffCongr (qandCongrL _ (qiffTrans (qandCongrR _ (qdomMemAt R x)) (qiffSymm (q22_33 α (domCls R) x))))
            (qiffTrans (qandCongrR _ (qcdomMemAt R y)) (qiffSymm (q22_33 β (cdomCls R) y)))  -- [✱22·33]
      _ ≡ relHolds x ((α ∩ domCls R) ↿ R ↾ (β ∩ cdomCls R)) y := qiffSymm (q35_102 _ R _ x y)  -- [✱35·102]
  QThm.mp (qrelEqI h) (qiffMpr (qdescClsAt2 (q33_11 R) (q33_111 R)
    (fun γ δ => relEq (α ↿ R ↾ β) ((α ∩ γ) ↿ R ↾ (β ∩ δ)))
    (fun _ => clsExpr_ext (.relEq (fun _ _ => .const _) fun _ _ => by cls_expr))
    (fun _ => clsExpr_ext (.relEq (fun _ _ => .const _) fun _ _ => by cls_expr))))

/-- ✱35·354 `⊢ . (R ↾ α) | S = R | α ↿ S`: "in a relative product it makes no difference whether we limit the converse
    domain of the first factor, or the domain of the second" (p. 279). PM's Dem., line by line. -/
theorem q35_354 [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) (S' : V b → V c → QF V) :
    QThm S (relEq ((R ↾ α) ❘ S') (R ❘ α ↿ S')) :=
  qrelEqI fun x z =>
    calc relHolds x ((R ↾ α) ❘ S') z
        ≡ ex (fun y => QF.and (relHolds x R y) (QF.and (y ∈ α) (relHolds y S' z))) :=
          qiffTrans (q34_1 (R ↾ α) S' x z) (q10_11_281 fun y =>
            qiffTrans (qandCongrL _ (q35_101 R α x y)) (QL.t4_32 _ _ _))           -- ✱34·1.✱35·101
      _ ≡ ex (fun y => QF.and (relHolds x R y) (relHolds y (α ↿ S') z)) :=
          q10_11_281 fun y => qandCongrR _ (qiffSymm (q35_1 α S' y z))             -- [✱35·1]
      _ ≡ relHolds x (R ❘ α ↿ S') z := qiffSymm (q34_1 R (α ↿ S') x z)             -- [✱34·1]

/-! ## ✱35·41–✱35·481 -/

/-- ✱35·41 `⊢ . (α ∪ α') ↿ R = α ↿ R ⊍ α' ↿ R` [✱35·1 . ✱22·34]. The sum is multiplied out by ✱4·4, and the second
    member read by ✱23·34. -/
theorem q35_41 [Reducibility S] (α α' : V a → QF V) (R : V a → V b → QF V) :
    QThm S (relEq ((α ∪ α') ↿ R) (α ↿ R ⊍ α' ↿ R)) :=
  qrelEqI fun x y =>
    calc relHolds x ((α ∪ α') ↿ R) y
        ≡ QF.and (.or (x ∈ α) (x ∈ α')) (relHolds x R y) :=
          qiffTrans (q35_1 (α ∪ α') R x y) (qandCongrL _ (q22_34 α α' x))          -- ✱35·1.✱22·34
      _ ≡ .or (QF.and (x ∈ α) (relHolds x R y)) (QF.and (x ∈ α') (relHolds x R y)) := qandOrL _ _ _
      _ ≡ .or (relHolds x (α ↿ R) y) (relHolds x (α' ↿ R) y) :=
          qiffSymm (qorIffCongr (q35_1 α R x y) (q35_1 α' R x y))                 -- ✱35·1
      _ ≡ relHolds x (α ↿ R ⊍ α' ↿ R) y := qiffSymm (q23_34 _ _ x y)

/-- ✱35·412 `⊢ . R ↾ (β ∪ β') = R ↾ β ⊍ R ↾ β'` [✱35·101 . ✱22·34], as ✱35·41. -/
theorem q35_412 [Reducibility S] (R : V a → V b → QF V) (β β' : V b → QF V) :
    QThm S (relEq (R ↾ (β ∪ β')) (R ↾ β ⊍ R ↾ β')) :=
  qrelEqI fun x y =>
    calc relHolds x (R ↾ (β ∪ β')) y
        ≡ QF.and (relHolds x R y) (.or (y ∈ β) (y ∈ β')) :=
          qiffTrans (q35_101 R (β ∪ β') x y) (qandCongrR _ (q22_34 β β' y))        -- ✱35·101.✱22·34
      _ ≡ .or (QF.and (relHolds x R y) (y ∈ β)) (QF.and (relHolds x R y) (y ∈ β')) := QL.t4_4 _ _ _
      _ ≡ .or (relHolds x (R ↾ β) y) (relHolds x (R ↾ β') y) :=
          qiffSymm (qorIffCongr (q35_101 R β x y) (q35_101 R β' x y))             -- ✱35·101
      _ ≡ relHolds x (R ↾ β ⊍ R ↾ β') y := qiffSymm (q23_34 _ _ x y)

/-- ✱35·413 `⊢ . (α ∪ α') ↿ R ↾ (β ∪ β') = (α ↿ R ↾ β) ⊍ (α ↿ R ↾ β') ⊍ (α' ↿ R ↾ β) ⊍ (α' ↿ R ↾ β')` [✱35·102 .
    ✱22·34], the sum of four terms grouped from the left, as ✱23·71 groups three. -/
theorem q35_413 [Reducibility S] (α α' : V a → QF V) (R : V a → V b → QF V) (β β' : V b → QF V) :
    QThm S (relEq ((α ∪ α') ↿ R ↾ (β ∪ β'))
      ((α ↿ R ↾ β) ⊍ (α ↿ R ↾ β') ⊍ (α' ↿ R ↾ β) ⊍ (α' ↿ R ↾ β'))) :=
  qrelEqI fun x y =>
    let A : (V a → QF V) → (V b → QF V) → QF V := fun γ δ => QF.and (QF.and (x ∈ γ) (relHolds x R y)) (y ∈ δ)
    calc relHolds x ((α ∪ α') ↿ R ↾ (β ∪ β')) y
        ≡ QF.and (QF.and (.or (x ∈ α) (x ∈ α')) (relHolds x R y)) (.or (y ∈ β) (y ∈ β')) :=
          qiffTrans (q35_102 (α ∪ α') R (β ∪ β') x y)
            (qandIffCongr (qandCongrL _ (q22_34 α α' x)) (q22_34 β β' y))         -- ✱35·102.✱22·34
      _ ≡ .or (.or (A α β) (A α β')) (.or (A α' β) (A α' β')) :=
          qiffTrans (qandCongrL _ (qandOrL _ _ _))
            (qiffTrans (qandOrL _ _ _) (qorIffCongr (QL.t4_4 _ _ _) (QL.t4_4 _ _ _)))
      _ ≡ .or (.or (.or (A α β) (A α β')) (A α' β)) (A α' β') := qiffSymm (QL.t4_33 _ _ _)
      _ ≡ .or (.or (relHolds x ((α ↿ R ↾ β) ⊍ (α ↿ R ↾ β')) y) (relHolds x (α' ↿ R ↾ β) y))
            (relHolds x (α' ↿ R ↾ β') y) :=
          qorIffCongr (qorIffCongr (qiffTrans (qorIffCongr (qiffSymm (q35_102 α R β x y))
              (qiffSymm (q35_102 α R β' x y))) (qiffSymm (q23_34 _ _ x y)))
            (qiffSymm (q35_102 α' R β x y))) (qiffSymm (q35_102 α' R β' x y))     -- ✱35·102
      _ ≡ relHolds x ((α ↿ R ↾ β) ⊍ (α ↿ R ↾ β') ⊍ (α' ↿ R ↾ β) ⊍ (α' ↿ R ↾ β')) y :=
          qiffSymm (qiffTrans (q23_34 _ _ x y) (qorIffCongr (q23_34 _ _ x y) (QL.t4_2 _)))

/-- ✱35·42 `⊢ . α ↿ (R ⊍ S) = (α ↿ R) ⊍ (α ↿ S)` [✱35·1 . ✱23·34], with ✱4·4. -/
theorem q35_42 [Reducibility S] (α : V a → QF V) (R S' : V a → V b → QF V) :
    QThm S (relEq (α ↿ (R ⊍ S')) ((α ↿ R) ⊍ (α ↿ S'))) :=
  qrelEqI fun x y =>
    calc relHolds x (α ↿ (R ⊍ S')) y
        ≡ QF.and (x ∈ α) (.or (relHolds x R y) (relHolds x S' y)) :=
          qiffTrans (q35_1 α (R ⊍ S') x y) (qandCongrR _ (q23_34 R S' x y))        -- ✱35·1.✱23·34
      _ ≡ .or (QF.and (x ∈ α) (relHolds x R y)) (QF.and (x ∈ α) (relHolds x S' y)) := QL.t4_4 _ _ _
      _ ≡ .or (relHolds x (α ↿ R) y) (relHolds x (α ↿ S') y) :=
          qiffSymm (qorIffCongr (q35_1 α R x y) (q35_1 α S' x y))                 -- ✱35·1
      _ ≡ relHolds x ((α ↿ R) ⊍ (α ↿ S')) y := qiffSymm (q23_34 _ _ x y)           -- ✱23·34

/-- ✱35·421 `⊢ . (R ⊍ S) ↾ β = (R ↾ β) ⊍ (S ↾ β)` [✱35·101 . ✱23·34], with ✱4·4. -/
theorem q35_421 [Reducibility S] (R S' : V a → V b → QF V) (β : V b → QF V) :
    QThm S (relEq ((R ⊍ S') ↾ β) ((R ↾ β) ⊍ (S' ↾ β))) :=
  qrelEqI fun x y =>
    calc relHolds x ((R ⊍ S') ↾ β) y
        ≡ QF.and (.or (relHolds x R y) (relHolds x S' y)) (y ∈ β) :=
          qiffTrans (q35_101 (R ⊍ S') β x y) (qandCongrL _ (q23_34 R S' x y))      -- ✱35·101.✱23·34
      _ ≡ .or (QF.and (relHolds x R y) (y ∈ β)) (QF.and (relHolds x S' y) (y ∈ β)) := qandOrL _ _ _
      _ ≡ .or (relHolds x (R ↾ β) y) (relHolds x (S' ↾ β) y) :=
          qiffSymm (qorIffCongr (q35_101 R β x y) (q35_101 S' β x y))             -- ✱35·101
      _ ≡ relHolds x ((R ↾ β) ⊍ (S' ↾ β)) y := qiffSymm (q23_34 _ _ x y)           -- ✱23·34

/-- ✱35·422 `⊢ . α ↿ (R ⊍ S) ↾ β = (α ↿ R ↾ β) ⊍ (α ↿ S ↾ β)` [✱35·102 . ✱23·34], with ✱4·4. -/
theorem q35_422 [Reducibility S] (α : V a → QF V) (R S' : V a → V b → QF V) (β : V b → QF V) :
    QThm S (relEq (α ↿ (R ⊍ S') ↾ β) ((α ↿ R ↾ β) ⊍ (α ↿ S' ↾ β))) :=
  qrelEqI fun x y =>
    calc relHolds x (α ↿ (R ⊍ S') ↾ β) y
        ≡ QF.and (QF.and (x ∈ α) (.or (relHolds x R y) (relHolds x S' y))) (y ∈ β) :=
          qiffTrans (q35_102 α (R ⊍ S') β x y) (qandCongrL _ (qandCongrR _ (q23_34 R S' x y)))  -- ✱35·102.✱23·34
      _ ≡ .or (QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β)) (QF.and (QF.and (x ∈ α) (relHolds x S' y)) (y ∈ β)) :=
          qiffTrans (qandCongrL _ (QL.t4_4 _ _ _)) (qandOrL _ _ _)
      _ ≡ .or (relHolds x (α ↿ R ↾ β) y) (relHolds x (α ↿ S' ↾ β) y) :=
          qiffSymm (qorIffCongr (q35_102 α R β x y) (q35_102 α S' β x y))         -- ✱35·102
      _ ≡ relHolds x ((α ↿ R ↾ β) ⊍ (α ↿ S' ↾ β)) y := qiffSymm (q23_34 _ _ x y)   -- ✱23·34

/-- ✱35·43 `⊢ : α ⊂ β . ⊃ . α ↿ R ⪽ β ↿ R`. PM's Dem., line by line; "[✱22·1]" is x ∈ α . ⊃ . x ∈ β, had from Hp by
    ✱10·1, on the first factor (Fact, ✱3·45). -/
theorem q35_43 [Reducibility S] (α β : V a → QF V) (R : V a → V b → QF V) :
    QThm S (imp (α ⊂ β) (α ↿ R ⪽ β ↿ R)) :=
  qrelSubIH fun x y =>
    calc (α ⊂ β)
        ⊃ imp (x ∈ α) (x ∈ β) := qsyl (qiffMp (q22_1 α β)) (q10_1 (fun x => imp (x ∈ α) (x ∈ β)) x)  -- ✱22·1
      _ ⊃ imp (QF.and (x ∈ α) (relHolds x R y)) (QF.and (x ∈ β) (relHolds x R y)) := QL.t3_45 _ _ _
      _ ≡ imp (relHolds x (α ↿ R) y) (relHolds x (β ↿ R) y) :=
          qiffSymm (qimpIffCongr (q35_1 α R x y) (q35_1 β R x y))                 -- ✱35·1 [✱35·1]

/-- ✱35·431 `⊢ : β ⊂ γ . ⊃ . R ↾ β ⪽ R ↾ γ` [Proof similar to that of ✱35·43], on the second factor (`qfactL`). -/
theorem q35_431 [Reducibility S] (R : V a → V b → QF V) (β γ : V b → QF V) :
    QThm S (imp (β ⊂ γ) (R ↾ β ⪽ R ↾ γ)) :=
  qrelSubIH fun x y =>
    calc (β ⊂ γ)
        ⊃ imp (y ∈ β) (y ∈ γ) := qsyl (qiffMp (q22_1 β γ)) (q10_1 (fun y => imp (y ∈ β) (y ∈ γ)) y)  -- ✱22·1
      _ ⊃ imp (QF.and (relHolds x R y) (y ∈ β)) (QF.and (relHolds x R y) (y ∈ γ)) := qfactL _ _ _
      _ ≡ imp (relHolds x (R ↾ β) y) (relHolds x (R ↾ γ) y) :=
          qiffSymm (qimpIffCongr (q35_101 R β x y) (q35_101 R γ x y))             -- ✱35·101

/-- ✱35·432 `⊢ : α ⊂ γ . β ⊂ δ . ⊃ . α ↿ R ↾ β ⪽ γ ↿ R ↾ δ` [Proof similar to that of ✱35·43]: ✱22·1 is used on each
    factor of Hp, x ∈ α . ⊃ . x ∈ γ is multiplied by xRy (✱3·45), and the two are joined by ✱3·47. -/
theorem q35_432 [Reducibility S] (α γ : V a → QF V) (R : V a → V b → QF V) (β δ : V b → QF V) :
    QThm S (imp (QF.and (α ⊂ γ) (β ⊂ δ)) (α ↿ R ↾ β ⪽ γ ↿ R ↾ δ)) :=
  qrelSubIH fun x y =>
    calc QF.and (α ⊂ γ) (β ⊂ δ)
        ⊃ QF.and (imp (x ∈ α) (x ∈ γ)) (imp (y ∈ β) (y ∈ δ)) :=
          QThm.mp (qandI (qsyl (qiffMp (q22_1 α γ)) (q10_1 (fun x => imp (x ∈ α) (x ∈ γ)) x))
            (qsyl (qiffMp (q22_1 β δ)) (q10_1 (fun y => imp (y ∈ β) (y ∈ δ)) y))) (QL.t3_47 _ _ _ _)  -- ✱22·1
      _ ⊃ QF.and (imp (QF.and (x ∈ α) (relHolds x R y)) (QF.and (x ∈ γ) (relHolds x R y))) (imp (y ∈ β) (y ∈ δ)) :=
          QThm.mp (QL.t3_45 _ _ _) (QL.t3_45 _ _ _)
      _ ⊃ imp (QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β)) (QF.and (QF.and (x ∈ γ) (relHolds x R y)) (y ∈ δ)) :=
          QL.t3_47 _ _ _ _
      _ ≡ imp (relHolds x (α ↿ R ↾ β) y) (relHolds x (γ ↿ R ↾ δ) y) :=
          qiffSymm (qimpIffCongr (q35_102 α R β x y) (q35_102 γ R δ x y))         -- ✱35·102

/-- ✱35·44 `⊢ . α ↿ R ⪽ R`. PM's Dem., line by line. -/
theorem q35_44 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) : QThm S (α ↿ R ⪽ R) :=
  q11_11 fun x y =>
    calc relHolds x (α ↿ R) y
        ⊃ QF.and (x ∈ α) (relHolds x R y) := qiffMp (q35_1 α R x y)                 -- ✱35·1
      _ ⊃ relHolds x R y := QL.t3_27 _ _                                          -- [✱3·27]

/-- ✱35·441 `⊢ . R ↾ β ⪽ R` [Proof similar to that of ✱35·44], with ✱3·26 for ✱3·27. -/
theorem q35_441 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) : QThm S (R ↾ β ⪽ R) :=
  q11_11 fun x y =>
    calc relHolds x (R ↾ β) y
        ⊃ QF.and (relHolds x R y) (y ∈ β) := qiffMp (q35_101 R β x y)              -- ✱35·101
      _ ⊃ relHolds x R y := QL.t3_26 _ _                                          -- [✱3·26]

/-- ✱35·442 `⊢ . α ↿ R ↾ β ⪽ R` [Proof similar to that of ✱35·44]. -/
theorem q35_442 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) : QThm S (α ↿ R ↾ β ⪽ R) :=
  q11_11 fun x y =>
    calc relHolds x (α ↿ R ↾ β) y
        ⊃ QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β) := qiffMp (q35_102 α R β x y)  -- ✱35·102
      _ ⊃ relHolds x R y := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)                     -- [✱3·27]

/-- ✱35·451's Dem. to its fourth line: `⊢ :. D'R ⊂ α . ⊃ : xRy . ≡ . xRy . x ∈ α`. In the first line x ∈ D'R . ⊃ . x ∈
    α is ✱22·1 for the description (`qdescSubsetL`) at x. -/
theorem qdomInFactor [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (x : V a) (y : V b) :
    QThm S (imp (descCls (𝐃 ʻ R) fun γ => γ ⊂ α) (iff (relHolds x R y) (QF.and (relHolds x R y) (x ∈ α)))) :=
  let H : QF V := descCls (𝐃 ʻ R) fun γ => γ ⊂ α
  let D : V a → QF V := fun x => descCls (𝐃 ʻ R) fun γ => x ∈ γ
  have h1 : QThm S (imp H (iff (QF.and (D x) (relHolds x R y)) (QF.and (QF.and (D x) (relHolds x R y)) (x ∈ α)))) :=
    calc H
        ⊃ imp (D x) (x ∈ α) := qsyl (qiffMp (qdescSubsetL (q33_11 R) α)) (q10_1 (fun x => imp (D x) (x ∈ α)) x)
      _ ⊃ iff (D x) (QF.and (D x) (x ∈ α)) := qiffMp (QL.t4_71 _ _)                -- ✱4·71
      _ ⊃ iff (QF.and (D x) (relHolds x R y)) (QF.and (QF.and (D x) (x ∈ α)) (relHolds x R y)) := QL.t4_36 _ _ _
                                                                                  -- [✱4·36]
      _ ⊃ iff (QF.and (D x) (relHolds x R y)) (QF.and (QF.and (D x) (relHolds x R y)) (x ∈ α)) :=
          qiffMp (qiffIffCongr (QL.t4_2 _) (qandSwapR _ _ _))                     -- (1)
  calc relHolds x R y
      ≡ QF.and (D x) (relHolds x R y) := qdomFactor R x y                          -- ✱33·14.✱4·71 (2)
    _ ≡[H] QF.and (QF.and (D x) (relHolds x R y)) (x ∈ α) := h1                    -- (1).(2)
    _ ≡ QF.and (relHolds x R y) (x ∈ α) := qandCongrL _ (qiffSymm (qdomFactor R x y))

/-- The same lines for ᗡ'R: `⊢ :. ᗡ'R ⊂ β . ⊃ : xRy . ≡ . xRy . y ∈ β`. -/
theorem qcdomInFactor [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (x : V a) (y : V b) :
    QThm S (imp (descCls (ᗡ ʻ R) fun γ => γ ⊂ β) (iff (relHolds x R y) (QF.and (relHolds x R y) (y ∈ β)))) :=
  let H : QF V := descCls (ᗡ ʻ R) fun γ => γ ⊂ β
  let C : V b → QF V := fun y => descCls (ᗡ ʻ R) fun γ => y ∈ γ
  have h1 : QThm S (imp H (iff (QF.and (C y) (relHolds x R y)) (QF.and (QF.and (C y) (relHolds x R y)) (y ∈ β)))) :=
    calc H
        ⊃ imp (C y) (y ∈ β) := qsyl (qiffMp (qdescSubsetL (q33_111 R) β)) (q10_1 (fun y => imp (C y) (y ∈ β)) y)
      _ ⊃ iff (C y) (QF.and (C y) (y ∈ β)) := qiffMp (QL.t4_71 _ _)                -- ✱4·71
      _ ⊃ iff (QF.and (C y) (relHolds x R y)) (QF.and (QF.and (C y) (y ∈ β)) (relHolds x R y)) := QL.t4_36 _ _ _
                                                                                  -- [✱4·36]
      _ ⊃ iff (QF.and (C y) (relHolds x R y)) (QF.and (QF.and (C y) (relHolds x R y)) (y ∈ β)) :=
          qiffMp (qiffIffCongr (QL.t4_2 _) (qandSwapR _ _ _))                     -- (1)
  calc relHolds x R y
      ≡ QF.and (C y) (relHolds x R y) := qcdomFactor R x y                         -- ✱33·14.✱4·71 (2)
    _ ≡[H] QF.and (QF.and (C y) (relHolds x R y)) (y ∈ β) := h1                    -- (1).(2)
    _ ≡ QF.and (relHolds x R y) (y ∈ β) := qandCongrL _ (qiffSymm (qcdomFactor R x y))

/-- ✱35·451 `⊢ : D'R ⊂ α . ⊃ . α ↿ R = R`. PM's Dem.: its first four lines are `qdomInFactor`, and the fifth is ✱35·1
    with the factors commuted. It ends in xRy . ≡ . x(α ↿ R)y, which is turned (✱4·21) for the statement. -/
theorem q35_451 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) :
    QThm S (imp (descCls (𝐃 ʻ R) fun γ => γ ⊂ α) (relEq (α ↿ R) R)) :=
  qrelEqIH fun x y => qimpIffSymm (qimpIffTransR (qdomInFactor α R x y)
    (qiffTrans (QL.t4_3 _ _) (qiffSymm (q35_1 α R x y))))                          -- [✱35·1]

/-- ✱35·452 `⊢ : ᗡ'R ⊂ β . ⊃ . R ↾ β = R` [Similar proof]: ✱35·451's, with `qcdomInFactor` and ✱35·101. -/
theorem q35_452 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (descCls (ᗡ ʻ R) fun γ => γ ⊂ β) (relEq (R ↾ β) R)) :=
  qrelEqIH fun x y => qimpIffSymm (qimpIffTransR (qcdomInFactor R β x y) (qiffSymm (q35_101 R β x y)))  -- [✱35·101]

/-- ✱35·453 `⊢ : D'R ⊂ α . ⊃ . α ↿ R ↾ β = R ↾ β` [Similar proof]: ✱35·451's lines, multiplied by y ∈ β (✱4·36), with
    ✱35·102 and ✱35·101 for ✱35·1. -/
theorem q35_453 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (descCls (𝐃 ʻ R) fun γ => γ ⊂ α) (relEq (α ↿ R ↾ β) (R ↾ β))) :=
  qrelEqIH fun x y =>
    calc relHolds x (α ↿ R ↾ β) y
        ≡ QF.and (QF.and (relHolds x R y) (x ∈ α)) (y ∈ β) :=
          qiffTrans (q35_102 α R β x y) (qandCongrL _ (QL.t4_3 _ _))              -- ✱35·102
      _ ≡[descCls (𝐃 ʻ R) fun γ => γ ⊂ α] QF.and (relHolds x R y) (y ∈ β) :=
          qsyl (qimpIffSymm (qdomInFactor α R x y)) (QL.t4_36 _ _ _)
      _ ≡ relHolds x (R ↾ β) y := qiffSymm (q35_101 R β x y)                       -- ✱35·101

/-- ✱35·454 `⊢ : ᗡ'R ⊂ β . ⊃ . α ↿ R ↾ β = α ↿ R` [Similar proof]: ✱35·452's lines, multiplied by x ∈ α. -/
theorem q35_454 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (descCls (ᗡ ʻ R) fun γ => γ ⊂ β) (relEq (α ↿ R ↾ β) (α ↿ R))) :=
  qrelEqIH fun x y =>
    calc relHolds x (α ↿ R ↾ β) y
        ≡ QF.and (x ∈ α) (QF.and (relHolds x R y) (y ∈ β)) :=
          qiffTrans (q35_102 α R β x y) (QL.t4_32 _ _ _)                          -- ✱35·102
      _ ≡[descCls (ᗡ ʻ R) fun γ => γ ⊂ β] QF.and (x ∈ α) (relHolds x R y) :=
          qsyl (qimpIffSymm (qcdomInFactor R β x y)) (qandCongrRImp _ _ _)
      _ ≡ relHolds x (α ↿ R) y := qiffSymm (q35_1 α R x y)                         -- ✱35·1

/-- ✱35·46 `⊢ : R ⪽ S . ⊃ . α ↿ R ⪽ α ↿ S`. PM's Dem., line by line: ✱23·1 is the definition of ⪽, used at x and y
    (✱11·1); Fact, for the second factor (`qfactL`); ✱35·1 in both members. -/
theorem q35_46 [Reducibility S] (α : V a → QF V) (R S' : V a → V b → QF V) :
    QThm S (imp (R ⪽ S') (α ↿ R ⪽ α ↿ S')) :=
  qrelSubIH fun x y =>
    calc (R ⪽ S')
        ⊃ imp (relHolds x R y) (relHolds x S' y) := q11_1 (fun x y => imp (relHolds x R y) (relHolds x S' y)) x y
                                                                                  -- ✱23·1
      _ ⊃ imp (QF.and (x ∈ α) (relHolds x R y)) (QF.and (x ∈ α) (relHolds x S' y)) := qfactL _ _ _  -- [Fact]
      _ ≡ imp (relHolds x (α ↿ R) y) (relHolds x (α ↿ S') y) :=
          qiffSymm (qimpIffCongr (q35_1 α R x y) (q35_1 α S' x y))                -- [✱35·1]

/-- ✱35·461 `⊢ : R ⪽ S . ⊃ . R ↾ β ⪽ S ↾ β` [Similar proof]: ✱35·46's, with ✱35·101. -/
theorem q35_461 [Reducibility S] (R S' : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (R ⪽ S') (R ↾ β ⪽ S' ↾ β)) :=
  qrelSubIH fun x y =>
    calc (R ⪽ S')
        ⊃ imp (relHolds x R y) (relHolds x S' y) := q11_1 (fun x y => imp (relHolds x R y) (relHolds x S' y)) x y
      _ ⊃ imp (QF.and (relHolds x R y) (y ∈ β)) (QF.and (relHolds x S' y) (y ∈ β)) := QL.t3_45 _ _ _  -- [Fact]
      _ ≡ imp (relHolds x (R ↾ β) y) (relHolds x (S' ↾ β) y) :=
          qiffSymm (qimpIffCongr (q35_101 R β x y) (q35_101 S' β x y))            -- [✱35·101]

/-- ✱35·462 `⊢ : R ⪽ S . ⊃ . α ↿ R ↾ β ⪽ α ↿ S ↾ β` [Similar proof]: ✱35·46's, with Fact twice and ✱35·102. -/
theorem q35_462 [Reducibility S] (α : V a → QF V) (R S' : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (R ⪽ S') (α ↿ R ↾ β ⪽ α ↿ S' ↾ β)) :=
  qrelSubIH fun x y =>
    calc (R ⪽ S')
        ⊃ imp (relHolds x R y) (relHolds x S' y) := q11_1 (fun x y => imp (relHolds x R y) (relHolds x S' y)) x y
      _ ⊃ imp (QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β)) (QF.and (QF.and (x ∈ α) (relHolds x S' y)) (y ∈ β)) :=
          qsyl (qfactL _ _ _) (QL.t3_45 _ _ _)                                    -- [Fact]
      _ ≡ imp (relHolds x (α ↿ R ↾ β) y) (relHolds x (α ↿ S' ↾ β) y) :=
          qiffSymm (qimpIffCongr (q35_102 α R β x y) (q35_102 α S' β x y))        -- [✱35·102]

/-- "(1) . Transp" with "[✱11·11·3] … [✱25·15]" of ✱35·471's Dem.: from `xTz . ⊃ . p` for all x, z, `⊢ : ∼p . ⊃ . T =
    Λ̇`. -/
theorem qrelNullOf [Reducibility S] {T : V a → V b → QF V} {p : QF V}
    (h : ∀ x z, QThm S (imp (relHolds x T z) p)) : QThm S (imp (.neg p) (relEq T Λ̇)) :=
  qsyl (QThm.mp (q11_11 fun x z => QThm.mp (h x z) (QL.t2_16 _ _)) (qiffMpr (q11_3 _ _))) (qiffMp (q25_15 T))

/-- ✱35·471 `⊢ : ᗡ'P ∩ α = Λ . ⊃ . P | (α ↿ R) = Λ̇`, ᗡ'P having ᗡ'P ∩ α = Λ as its scope. PM's Dem., line by line;
    the lines after (1) are `qrelNullOf`, ✱24·51 being used for ∼∃!ᗡ'P ∩ α (`qdescInterLNull`). -/
theorem q35_471 [Reducibility S] (P : V a → V b → QF V) (α : V b → QF V) (R : V b → V c → QF V) :
    QThm S (imp (descCls (ᗡ ʻ P) fun γ => clsEq (γ ∩ α) Λ) (relEq (P ❘ (α ↿ R)) Λ̇)) :=
  let C : V b → QF V := fun y => descCls (ᗡ ʻ P) fun γ => y ∈ γ
  have h1 : ∀ x z, QThm S (imp (relHolds x (P ❘ (α ↿ R)) z) (descCls (ᗡ ʻ P) fun γ => clsNonempty (γ ∩ α))) :=
    fun x z =>
    calc relHolds x (P ❘ (α ↿ R)) z
        ⊃ ex (fun y => QF.and (relHolds x P y) (relHolds y (α ↿ R) z)) := qiffMp (q34_1 P (α ↿ R) x z)  -- ✱34·1
      _ ⊃ ex (fun y => QF.and (QF.and (relHolds x P y) (y ∈ α)) (relHolds y R z)) :=
          qiffMp (q10_11_281 fun y => qiffTrans (qandCongrR _ (q35_1 α R y z)) (qiffSymm (QL.t4_32 _ _ _)))  -- [✱35·1]
      _ ⊃ ex (fun y => QF.and (QF.and (C y) (y ∈ α)) (relHolds y R z)) :=
          q10_11_28 fun y => QThm.mp (QThm.mp (qsyl (q33_14 P x y) (QL.t3_27 _ _)) (QL.t3_45 _ _ _)) (QL.t3_45 _ _ _)
                                                                                  -- [✱33·14]
      _ ⊃ ex (fun y => QF.and (C y) (y ∈ α)) := qsyl (q10_5 _ _) (QL.t3_26 _ _)     -- [✱10·5]
      _ ⊃ descCls (ᗡ ʻ P) (fun γ => clsNonempty (γ ∩ α)) := qiffMp (qdescInterLEx (q33_111 P) α)  -- [✱22·33.✱24·5] (1)
  qsyl (qiffMpr (qdescInterLNull (q33_111 P) α)) (qrelNullOf h1)                   -- (1).Transp.✱24·51 …

/-- ✱35·472 `⊢ : D'P ∩ α = Λ . ⊃ . (R ↾ α) | P = Λ̇`. PM prints no proof; it is ✱35·471's, with ✱35·101 for ✱35·1 and
    the other factor of ✱33·14, for which yPz is put first (✱4·3). -/
theorem q35_472 [Reducibility S] (P : V b → V c → QF V) (α : V b → QF V) (R : V a → V b → QF V) :
    QThm S (imp (descCls (𝐃 ʻ P) fun γ => clsEq (γ ∩ α) Λ) (relEq ((R ↾ α) ❘ P) Λ̇)) :=
  let D : V b → QF V := fun y => descCls (𝐃 ʻ P) fun γ => y ∈ γ
  have h1 : ∀ x z, QThm S (imp (relHolds x ((R ↾ α) ❘ P) z) (descCls (𝐃 ʻ P) fun γ => clsNonempty (γ ∩ α))) :=
    fun x z =>
    calc relHolds x ((R ↾ α) ❘ P) z
        ⊃ ex (fun y => QF.and (relHolds x (R ↾ α) y) (relHolds y P z)) := qiffMp (q34_1 (R ↾ α) P x z)  -- ✱34·1
      _ ⊃ ex (fun y => QF.and (QF.and (relHolds y P z) (y ∈ α)) (relHolds x R y)) :=
          qiffMp (q10_11_281 fun y => qiffTrans (qandCongrL _ (qiffTrans (q35_101 R α x y) (QL.t4_3 _ _)))
            (qiffTrans (qandSwapR _ _ _) (qandCongrL _ (QL.t4_3 _ _))))           -- [✱35·101]
      _ ⊃ ex (fun y => QF.and (QF.and (D y) (y ∈ α)) (relHolds x R y)) :=
          q10_11_28 fun y => QThm.mp (QThm.mp (qsyl (q33_14 P y z) (QL.t3_26 _ _)) (QL.t3_45 _ _ _)) (QL.t3_45 _ _ _)
                                                                                  -- [✱33·14]
      _ ⊃ ex (fun y => QF.and (D y) (y ∈ α)) := qsyl (q10_5 _ _) (QL.t3_26 _ _)     -- [✱10·5]
      _ ⊃ descCls (𝐃 ʻ P) (fun γ => clsNonempty (γ ∩ α)) := qiffMp (qdescInterLEx (q33_11 P) α)  -- [✱22·33.✱24·5] (1)
  qsyl (qiffMpr (qdescInterLNull (q33_11 P) α)) (qrelNullOf h1)                    -- (1).Transp.✱24·51 …

/-- ✱35·473 `⊢ : ᗡ'P ∩ α = Λ . ⊃ . P | (α ↿ R ↾ β) = Λ̇`. PM prints no proof; it is had here from ✱35·471 for R ↾ β,
    since α ↿ R ↾ β is α ↿ (R ↾ β) by ✱35·21 (put in P | by ✱34·28). -/
theorem q35_473 [Reducibility S] (P : V a → V b → QF V) (α : V b → QF V) (R : V b → V c → QF V) (β : V c → QF V) :
    QThm S (imp (descCls (ᗡ ʻ P) fun γ => clsEq (γ ∩ α) Λ) (relEq (P ❘ (α ↿ R ↾ β)) Λ̇)) :=
  show P ❘ (α ↿ R ↾ β) ≑[descCls (ᗡ ʻ P) fun γ => clsEq (γ ∩ α) Λ] Λ̇ from
  calc P ❘ (α ↿ R ↾ β)
      ≑ P ❘ (α ↿ (R ↾ β)) := QThm.mp (qlimBothR α R β) (q34_28 _ _ P)               -- ✱35·21
    _ ≑[descCls (ᗡ ʻ P) fun γ => clsEq (γ ∩ α) Λ] Λ̇ := q35_471 P α (R ↾ β)          -- ✱35·471

/-- ✱35·474 `⊢ : D'P ∩ β = Λ . ⊃ . (α ↿ R ↾ β) | P = Λ̇`. PM prints no proof; it is had here from ✱35·472 for α ↿ R,
    since α ↿ R ↾ β is (α ↿ R) ↾ β by ✱35·21 (put in | P by ✱34·27). -/
theorem q35_474 [Reducibility S] (P : V b → V c → QF V) (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (descCls (𝐃 ʻ P) fun γ => clsEq (γ ∩ β) Λ) (relEq ((α ↿ R ↾ β) ❘ P) Λ̇)) :=
  show (α ↿ R ↾ β) ❘ P ≑[descCls (𝐃 ʻ P) fun γ => clsEq (γ ∩ β) Λ] Λ̇ from
  calc (α ↿ R ↾ β) ❘ P
      ≑ ((α ↿ R) ↾ β) ❘ P := QThm.mp (qlimBothL α R β) (q34_27 _ _ P)               -- ✱35·21
    _ ≑[descCls (𝐃 ʻ P) fun γ => clsEq (γ ∩ β) Λ] Λ̇ := q35_472 P β (α ↿ R)          -- ✱35·472

/-- ✱35·48 `⊢ : ᗡ'P ⊂ α . ⊃ . P | (α ↿ R) = P | R`. PM's Dem., line by line, with y real to the line [✱35·1], where PM
    has ≡_y, and generalized under Hp (✱10·11·21) for ✱10·281; so ✱4·36 stands for ✱10·311. The lines to `xPy . y ∈ α
    . ≡_y . xPy` are `qcdomInFactor`. -/
theorem q35_48 [Reducibility S] (P : V a → V b → QF V) (α : V b → QF V) (R : V b → V c → QF V) :
    QThm S (imp (descCls (ᗡ ʻ P) fun γ => γ ⊂ α) (relEq (P ❘ (α ↿ R)) (P ❘ R))) :=
  let H : QF V := descCls (ᗡ ʻ P) fun γ => γ ⊂ α
  have h : ∀ x z y, QThm S (imp H (iff (QF.and (relHolds x P y) (relHolds y (α ↿ R) z))
      (QF.and (relHolds x P y) (relHolds y R z)))) := fun x z y =>
    calc QF.and (relHolds x P y) (relHolds y (α ↿ R) z)
        ≡ QF.and (QF.and (relHolds x P y) (y ∈ α)) (relHolds y R z) :=
          qiffTrans (qandCongrR _ (q35_1 α R y z)) (qiffSymm (QL.t4_32 _ _ _))     -- [✱35·1]
      _ ≡[H] QF.and (relHolds x P y) (relHolds y R z) :=
          qsyl (qimpIffSymm (qcdomInFactor P α x y)) (QL.t4_36 _ _ _)              -- (1).(2)
  qrelEqIH fun x z =>
    calc relHolds x (P ❘ (α ↿ R)) z
        ≡ ex (fun y => QF.and (relHolds x P y) (relHolds y (α ↿ R) z)) := q34_1 P (α ↿ R) x z  -- [✱34·1]
      _ ≡[H] ex (fun y => QF.and (relHolds x P y) (relHolds y R z)) := qsyl (q10_11_21 (h x z)) (q10_281 _ _)
                                                                                  -- [✱10·281]
      _ ≡ relHolds x (P ❘ R) z := qiffSymm (q34_1 P R x z)                         -- [✱34·1]

/-- ✱35·481 `⊢ : D'R ⊂ β . ⊃ . (P ↾ β) | R = P | R` [Similar proof]: ✱35·48's, with `qdomInFactor` for R and ✱35·101. -/
theorem q35_481 [Reducibility S] (P : V a → V b → QF V) (β : V b → QF V) (R : V b → V c → QF V) :
    QThm S (imp (descCls (𝐃 ʻ R) fun γ => γ ⊂ β) (relEq ((P ↾ β) ❘ R) (P ❘ R))) :=
  let H : QF V := descCls (𝐃 ʻ R) fun γ => γ ⊂ β
  have h : ∀ x z y, QThm S (imp H (iff (QF.and (relHolds x (P ↾ β) y) (relHolds y R z))
      (QF.and (relHolds x P y) (relHolds y R z)))) := fun x z y =>
    calc QF.and (relHolds x (P ↾ β) y) (relHolds y R z)
        ≡ QF.and (relHolds x P y) (QF.and (relHolds y R z) (y ∈ β)) :=
          qiffTrans (qandCongrL _ (q35_101 P β x y)) (qiffTrans (QL.t4_32 _ _ _) (qandCongrR _ (QL.t4_3 _ _)))
                                                                                  -- [✱35·101]
      _ ≡[H] QF.and (relHolds x P y) (relHolds y R z) :=
          qsyl (qimpIffSymm (qdomInFactor β R y z)) (qandCongrRImp _ _ _)          -- (1).(2)
  qrelEqIH fun x z =>
    calc relHolds x ((P ↾ β) ❘ R) z
        ≡ ex (fun y => QF.and (relHolds x (P ↾ β) y) (relHolds y R z)) := q34_1 (P ↾ β) R x z  -- [✱34·1]
      _ ≡[H] ex (fun y => QF.and (relHolds x P y) (relHolds y R z)) := qsyl (q10_11_21 (h x z)) (q10_281 _ _)
                                                                                  -- [✱10·281]
      _ ≡ relHolds x (P ❘ R) z := qiffSymm (q34_1 P R x z)                         -- [✱34·1]

/-! ## ✱35·51–✱35·53 -/

/-- ✱35·51 `⊢ . Cnv'(α ↿ R) = R̆ ↾ α`, Cnv'(α ↿ R) having the identity as its scope. PM's Dem., line by line; the
    factors are exchanged in the third line (✱4·3). -/
theorem q35_51 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) :
    QThm S (descRel (Cnv ʻ (α ↿ R)) fun T => relEq T (R̆ ↾ α)) :=
  qcnvEqI fun x y =>
    calc descRel (Cnv ʻ (α ↿ R)) (fun T => relHolds x T y)
        ≡ relHolds y (α ↿ R) x := q31_131 _ x y                                    -- ✱31·131
      _ ≡ QF.and (y ∈ α) (relHolds y R x) := q35_1 α R y x                          -- [✱35·1]
      _ ≡ QF.and (relHolds x R̆ y) (y ∈ α) :=
          qiffTrans (QL.t4_3 _ _) (qandCongrL _ (qiffSymm (q31_11 R x y)))         -- [✱31·11]
      _ ≡ relHolds x (R̆ ↾ α) y := qiffSymm (q35_101 R̆ α x y)                      -- [✱35·101]

/-- ✱35·52 `⊢ . Cnv'(R ↾ β) = β ↿ R̆` [Proof similar to that of ✱35·51], ✱35·1 and ✱35·101 changing places. -/
theorem q35_52 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (descRel (Cnv ʻ (R ↾ β)) fun T => relEq T (β ↿ R̆)) :=
  qcnvEqI fun x y =>
    calc descRel (Cnv ʻ (R ↾ β)) (fun T => relHolds x T y)
        ≡ relHolds y (R ↾ β) x := q31_131 _ x y                                    -- ✱31·131
      _ ≡ QF.and (relHolds y R x) (x ∈ β) := q35_101 R β y x                        -- [✱35·101]
      _ ≡ QF.and (x ∈ β) (relHolds x R̆ y) :=
          qiffTrans (QL.t4_3 _ _) (qandCongrR _ (qiffSymm (q31_11 R x y)))         -- [✱31·11]
      _ ≡ relHolds x (β ↿ R̆) y := qiffSymm (q35_1 β R̆ x y)                        -- [✱35·1]

/-- ✱35·53 `⊢ . Cnv'(α ↿ R ↾ β) = β ↿ R̆ ↾ α` [Proof similar to that of ✱35·51], with ✱35·102 for ✱35·1 and ✱35·101. -/
theorem q35_53 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (descRel (Cnv ʻ (α ↿ R ↾ β)) fun T => relEq T (β ↿ R̆ ↾ α)) :=
  qcnvEqI fun x y =>
    calc descRel (Cnv ʻ (α ↿ R ↾ β)) (fun T => relHolds x T y)
        ≡ relHolds y (α ↿ R ↾ β) x := q31_131 _ x y                                -- ✱31·131
      _ ≡ QF.and (QF.and (y ∈ α) (relHolds y R x)) (x ∈ β) := q35_102 α R β y x    -- [✱35·102]
      _ ≡ QF.and (QF.and (x ∈ β) (relHolds x R̆ y)) (y ∈ α) :=
          qiffTrans (QL.t4_3 _ _) (qiffTrans (qandCongrR _ (qiffTrans (QL.t4_3 _ _)
            (qandCongrL _ (qiffSymm (q31_11 R x y))))) (qiffSymm (QL.t4_32 _ _ _)))  -- [✱31·11]
      _ ≡ relHolds x (β ↿ R̆ ↾ α) y := qiffSymm (q35_102 β R̆ α x y)                -- [✱35·102]

/-! ## ✱35·61–✱35·68 -/

/-- ✱35·61 `⊢ . D'(α ↿ R) = α ∩ D'R`, both descriptions having the identity as their scope, the first with the larger.
    PM's Dem., line by line; ✱22·33 is used for the description D'R (`qdescInterR`), and "⊃ ⊢ . Prop" is ✱10·11 with
    ✱20·43. -/
theorem q35_61 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) :
    QThm S (descCls (𝐃 ʻ (α ↿ R)) fun γ => descCls (𝐃 ʻ R) fun δ => clsEq γ (α ∩ δ)) :=
  qdescEqInterRI (q33_11 (α ↿ R)) (q33_11 R) α fun x =>
    calc descCls (𝐃 ʻ (α ↿ R)) (fun γ => x ∈ γ)
        ≡ ex (fun y => relHolds x (α ↿ R) y) := q33_13 (α ↿ R) x                   -- ✱33·13
      _ ≡ ex (fun y => QF.and (x ∈ α) (relHolds x R y)) := q10_11_281 fun y => q35_1 α R x y  -- [✱35·1]
      _ ≡ QF.and (x ∈ α) (ex fun y => relHolds x R y) := q10_35 _ _                -- [✱10·35]
      _ ≡ QF.and (x ∈ α) (descCls (𝐃 ʻ R) fun δ => x ∈ δ) := qandCongrR _ (qiffSymm (q33_13 R x))  -- [✱33·13]
      _ ≡ descCls (𝐃 ʻ R) (fun δ => x ∈ α ∩ δ) := qiffSymm (qdescInterR (q33_11 R) α x)  -- [✱22·33]

/-- ✱35·61 with the classes put for the two descriptions, in which form later proofs use it. -/
theorem qdomLim [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) :
    QThm S (clsEq (domCls (α ↿ R)) (α ∩ domCls R)) :=
  QThm.mp (q35_61 α R) (qiffMp (qdescEqInterRAt (q33_11 (α ↿ R)) (q33_11 R) α))

/-- ✱35·62 `⊢ : α ⊂ D'R . ⊃ . D'(α ↿ R) = α` [✱35·61 . ✱22·621], used for the classes put for D'(α ↿ R) and D'R. -/
theorem q35_62 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) :
    QThm S (imp (descCls (𝐃 ʻ R) fun γ => α ⊂ γ) (descCls (𝐃 ʻ (α ↿ R)) fun γ => clsEq γ α)) :=
  have h : domCls (α ↿ R) ≐[α ⊂ domCls R] α :=
    calc domCls (α ↿ R)
        ≐ α ∩ domCls R := qdomLim α R                                             -- ✱35·61
      _ ≐[α ⊂ domCls R] α := qiffMp (q22_621 _ _)                                  -- ✱22·621
  qsyl (qiffMp (qdescClsAt (q33_11 R) (fun γ => α ⊂ γ) (clsExpr_ext (.clsSubset_right α))))
    (qsyl h (qiffMpr (qdescEqL (q33_11 (α ↿ R)) α)))

/-- ✱35·63 `⊢ : D'R ⊂ α . ≡ . α ↿ R = R`. PM's Dem., line by line: in (1), α ↿ R = R gives D'(α ↿ R) = D'R
    (`qdomCongr`), where ✱35·61 puts α ∩ D'R for D'(α ↿ R); ✱22·621 has the factors in the other order (✱22·51). -/
theorem q35_63 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) :
    QThm S (iff (descCls (𝐃 ʻ R) fun γ => γ ⊂ α) (relEq (α ↿ R) R)) :=
  have h1 : QThm S (imp (relEq (α ↿ R) R) (descCls (𝐃 ʻ R) fun γ => γ ⊂ α)) :=
    calc relEq (α ↿ R) R
        ⊃ clsEq (domCls (α ↿ R)) (domCls R) := qdomCongr _ _
      _ ⊃ clsEq (α ∩ domCls R) (domCls R) := qiffMp (QThm.mp (qdomLim α R) (qclsEqL _ _ _))  -- ✱35·61
      _ ⊃ clsEq (domCls R ∩ α) (domCls R) := qiffMp (QThm.mp (q22_51 _ _) (qclsEqL _ _ _))
      _ ⊃ (domCls R ⊂ α) := qiffMpr (q22_621 _ _)                                  -- [✱22·621]
      _ ⊃ descCls (𝐃 ʻ R) (fun γ => γ ⊂ α) :=
          qiffMpr (qdescClsAt (q33_11 R) (fun γ => γ ⊂ α) (clsExpr_ext (.clsSubset_left α)))  -- (1)
  qiffI (q35_451 α R) h1                                                          -- (1).✱35·451

/-- ✱35·64 `⊢ . ᗡ'(R ↾ β) = β ∩ ᗡ'R` [Proof as in ✱35·61], with ✱33·131 and ✱35·101; y ∈ β is put first by ✱4·3. -/
theorem q35_64 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (descCls (ᗡ ʻ (R ↾ β)) fun γ => descCls (ᗡ ʻ R) fun δ => clsEq γ (β ∩ δ)) :=
  qdescEqInterRI (q33_111 (R ↾ β)) (q33_111 R) β fun y =>
    calc descCls (ᗡ ʻ (R ↾ β)) (fun γ => y ∈ γ)
        ≡ ex (fun x => relHolds x (R ↾ β) y) := q33_131 (R ↾ β) y                  -- ✱33·131
      _ ≡ ex (fun x => QF.and (y ∈ β) (relHolds x R y)) :=
          q10_11_281 fun x => qiffTrans (q35_101 R β x y) (QL.t4_3 _ _)            -- [✱35·101]
      _ ≡ QF.and (y ∈ β) (ex fun x => relHolds x R y) := q10_35 _ _                -- [✱10·35]
      _ ≡ QF.and (y ∈ β) (descCls (ᗡ ʻ R) fun δ => y ∈ δ) := qandCongrR _ (qiffSymm (q33_131 R y))  -- [✱33·131]
      _ ≡ descCls (ᗡ ʻ R) (fun δ => y ∈ β ∩ δ) := qiffSymm (qdescInterR (q33_111 R) β y)  -- [✱22·33]

/-- ✱35·64 with the classes put for the two descriptions. -/
theorem qcdomLim [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (clsEq (cdomCls (R ↾ β)) (β ∩ cdomCls R)) :=
  QThm.mp (q35_64 R β) (qiffMp (qdescEqInterRAt (q33_111 (R ↾ β)) (q33_111 R) β))

/-- ✱35·641 `⊢ : α ∩ D'R = Λ . ⊃ . α ↿ R = Λ̇` [✱35·61 . ✱33·241]. For ✱33·241 see `qdomNull`. -/
theorem q35_641 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) :
    QThm S (imp (descCls (𝐃 ʻ R) fun γ => clsEq (α ∩ γ) Λ) (relEq (α ↿ R) Λ̇)) :=
  calc descCls (𝐃 ʻ R) (fun γ => clsEq (α ∩ γ) Λ)
      ⊃ clsEq (α ∩ domCls R) Λ := qiffMp (qdescInterRNullAt (q33_11 R) α)
    _ ⊃ clsEq (domCls (α ↿ R)) Λ := qiffMpr (QThm.mp (qdomLim α R) (qclsEqL _ _ _))  -- ✱35·61
    _ ⊃ descCls (𝐃 ʻ (α ↿ R)) (fun γ => clsEq γ Λ) := qiffMpr (qdescEqL (q33_11 (α ↿ R)) Λ)
    _ ⊃ relEq (α ↿ R) Λ̇ := qiffMp (qdomNull (α ↿ R))                               -- ✱33·241

/-- ✱35·642 `⊢ : α ∩ ᗡ'R = Λ . ⊃ . R ↾ α = Λ̇` [✱35·64 . ✱33·241], as ✱35·641. -/
theorem q35_642 [Reducibility S] (α : V b → QF V) (R : V a → V b → QF V) :
    QThm S (imp (descCls (ᗡ ʻ R) fun γ => clsEq (α ∩ γ) Λ) (relEq (R ↾ α) Λ̇)) :=
  calc descCls (ᗡ ʻ R) (fun γ => clsEq (α ∩ γ) Λ)
      ⊃ clsEq (α ∩ cdomCls R) Λ := qiffMp (qdescInterRNullAt (q33_111 R) α)
    _ ⊃ clsEq (cdomCls (R ↾ α)) Λ := qiffMpr (QThm.mp (qcdomLim R α) (qclsEqL _ _ _))  -- ✱35·64
    _ ⊃ descCls (ᗡ ʻ (R ↾ α)) (fun γ => clsEq γ Λ) := qiffMpr (qdescEqL (q33_111 (R ↾ α)) Λ)
    _ ⊃ relEq (R ↾ α) Λ̇ := qiffMp (qcdomNull (R ↾ α))                              -- ✱33·241

/-- ✱35·643 `⊢ : α ∩ D'R = Λ . ⊃ . α ↿ (R ⊍ S) = α ↿ S` [✱35·641·42]; Λ̇ is dropped from the sum by ✱25·36. -/
theorem q35_643 [Reducibility S] (α : V a → QF V) (R S' : V a → V b → QF V) :
    QThm S (imp (descCls (𝐃 ʻ R) fun γ => clsEq (α ∩ γ) Λ) (relEq (α ↿ (R ⊍ S')) (α ↿ S'))) :=
  show α ↿ (R ⊍ S') ≑[descCls (𝐃 ʻ R) fun γ => clsEq (α ∩ γ) Λ] α ↿ S' from
  calc α ↿ (R ⊍ S')
      ≑ (α ↿ R) ⊍ (α ↿ S') := q35_42 α R S'                                        -- ✱35·42
    _ ≑[descCls (𝐃 ʻ R) fun γ => clsEq (α ∩ γ) Λ] α ↿ S' := qsyl (q35_641 α R) (q25_36 _ _)  -- ✱35·641

/-- ✱35·644 `⊢ : α ∩ ᗡ'R = Λ . ⊃ . (R ⊍ S) ↾ α = S ↾ α` [✱35·642·421], as ✱35·643. -/
theorem q35_644 [Reducibility S] (α : V b → QF V) (R S' : V a → V b → QF V) :
    QThm S (imp (descCls (ᗡ ʻ R) fun γ => clsEq (α ∩ γ) Λ) (relEq ((R ⊍ S') ↾ α) (S' ↾ α))) :=
  show (R ⊍ S') ↾ α ≑[descCls (ᗡ ʻ R) fun γ => clsEq (α ∩ γ) Λ] S' ↾ α from
  calc (R ⊍ S') ↾ α
      ≑ (R ↾ α) ⊍ (S' ↾ α) := q35_421 R S' α                                       -- ✱35·421
    _ ≑[descCls (ᗡ ʻ R) fun γ => clsEq (α ∩ γ) Λ] S' ↾ α := qsyl (q35_642 α R) (q25_36 _ _)  -- ✱35·642

/-- ✱35·65 `⊢ : β ⊂ ᗡ'R . ⊃ . ᗡ'(R ↾ β) = β` [✱35·64 . ✱22·621], as ✱35·62. -/
theorem q35_65 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (descCls (ᗡ ʻ R) fun γ => β ⊂ γ) (descCls (ᗡ ʻ (R ↾ β)) fun γ => clsEq γ β)) :=
  have h : cdomCls (R ↾ β) ≐[β ⊂ cdomCls R] β :=
    calc cdomCls (R ↾ β)
        ≐ β ∩ cdomCls R := qcdomLim R β                                           -- ✱35·64
      _ ≐[β ⊂ cdomCls R] β := qiffMp (q22_621 _ _)                                 -- ✱22·621
  qsyl (qiffMp (qdescClsAt (q33_111 R) (fun γ => β ⊂ γ) (clsExpr_ext (.clsSubset_right β))))
    (qsyl h (qiffMpr (qdescEqL (q33_111 (R ↾ β)) β)))

/-- ✱35·66 `⊢ : ᗡ'R ⊂ β . ≡ . R ↾ β = R` [Proof as in ✱35·63], with ✱35·64 and ✱35·452. -/
theorem q35_66 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (iff (descCls (ᗡ ʻ R) fun γ => γ ⊂ β) (relEq (R ↾ β) R)) :=
  have h1 : QThm S (imp (relEq (R ↾ β) R) (descCls (ᗡ ʻ R) fun γ => γ ⊂ β)) :=
    calc relEq (R ↾ β) R
        ⊃ clsEq (cdomCls (R ↾ β)) (cdomCls R) := qcdomCongr _ _
      _ ⊃ clsEq (β ∩ cdomCls R) (cdomCls R) := qiffMp (QThm.mp (qcdomLim R β) (qclsEqL _ _ _))  -- ✱35·64
      _ ⊃ clsEq (cdomCls R ∩ β) (cdomCls R) := qiffMp (QThm.mp (q22_51 _ _) (qclsEqL _ _ _))
      _ ⊃ (cdomCls R ⊂ β) := qiffMpr (q22_621 _ _)                                 -- [✱22·621]
      _ ⊃ descCls (ᗡ ʻ R) (fun γ => γ ⊂ β) :=
          qiffMpr (qdescClsAt (q33_111 R) (fun γ => γ ⊂ β) (clsExpr_ext (.clsSubset_left β)))  -- (1)
  qiffI (q35_452 R β) h1                                                          -- (1).✱35·452

/-- Ψ'F((ιβ)(Φβ)), Ψ being any relation of a class to a relation (D or ᗡ below), and F((ιβ)(Φβ)) a relation that
    contains the description of a class. Its condition γΨF((ιβ)(Φβ)), in which (ιβ)(Φβ) has that as its scope, is
    γΨF(φ), φ the class that (ιβ)(Φβ) is shown to be (`h`); so G(Ψ'F((ιβ)(Φβ))) and G(Ψ'F(φ)) are equivalent. -/
theorem qdescFunRDesc [Reducibility S] {Ψ : (V c → QF V) → (V a → V b → QF V) → QF V} {Φ : (V d → QF V) → QF V}
    {φ : V d → QF V} (h : QThm S (descCls Φ fun γ => clsEq γ φ)) {F : (V d → QF V) → V a → V b → QF V}
    (hF : ∀ x y, ClsExpr fun β => F β x y) (G : (V c → QF V) → QF V) :
    QThm S (iff (descCls (clsDescFunRDesc Ψ F Φ) G) (descCls (Ψ ʻ F φ) G)) :=
  qdescClsCongr G fun θ => qdescClsAt h (fun β => relCRHolds (pf θ) Ψ (F β)) (clsExpr_ext (.relCRHolds _ Ψ hF))

/-- ✱35·671 `⊢ . D'(R | S) = D'(R ↾ D'S)`. D'(R ↾ D'S) is a description with a description inside its argument, and
    D'S has there the scope γD(R ↾ D'S), as Q'z has in P'Q'z the scope xP(Q'z) (p. 248; `QF.clsDescFunRDesc`); D'(R |
    S) and D'(R ↾ D'S) have the identity as their scope. The reading in which D'S too has it is
    `check_star35_671_outer_scope`. PM's Dem., line by line; in its last two lines, where the scope of D'S is wider than
    z ∈ D'S, the class that D'S is is put for it. -/
theorem q35_671 [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    QThm S (descCls (𝐃 ʻ (R ❘ S')) fun γ => descCls (clsDescFunRDesc 𝐃 (fun β => R ↾ β) (𝐃 ʻ S')) fun δ => clsEq γ δ) :=
  have hF : ∀ x y, ClsExpr fun β : V b → QF V => (R ↾ β) x y := fun _ _ => by cls_expr
  have hd : QThm S (descCls (clsDescFunRDesc 𝐃 (fun β => R ↾ β) (𝐃 ʻ S')) fun γ => clsEq γ (domCls (R ↾ domCls S'))) :=
    QThm.mp (q33_11 (R ↾ domCls S')) (qiffMpr (qdescFunRDesc (q33_11 S') hF _))
  qdescEqI2 (q33_11 (R ❘ S')) hd fun x =>
    calc descCls (𝐃 ʻ (R ❘ S')) (fun γ => x ∈ γ)
        ≡ ex (fun y => relHolds x (R ❘ S') y) := q33_13 (R ❘ S') x                 -- ✱33·13
      _ ≡ ex2 (fun y z => QF.and (relHolds x R z) (relHolds z S' y)) := q10_11_281 fun y => q34_1 R S' x y  -- [✱34·1]
      _ ≡ ex2 (fun z y => QF.and (relHolds x R z) (relHolds z S' y)) := q11_23 _   -- [✱11·23]
      _ ≡ ex (fun z => QF.and (relHolds x R z) (ex fun y => relHolds z S' y)) := q10_11_281 fun z => q10_35 _ _
                                                                                  -- [✱10·35]
      _ ≡ ex (fun z => QF.and (relHolds x R z) (descCls (𝐃 ʻ S') fun β => z ∈ β)) :=
          q10_11_281 fun z => qandCongrR _ (qiffSymm (q33_13 S' z))                -- [✱33·13]
      _ ≡ ex (fun z => relHolds x (R ↾ domCls S') z) :=
          q10_11_281 fun z => qiffTrans (qandCongrR _ (qdomMemAt S' z)) (qiffSymm (q35_101 R (domCls S') x z))
                                                                                  -- [✱35·101]
      _ ≡ descCls (𝐃 ʻ (R ↾ domCls S')) (fun δ => x ∈ δ) := qiffSymm (q33_13 (R ↾ domCls S') x)  -- [✱33·13]
      _ ≡ descCls (clsDescFunRDesc 𝐃 (fun β => R ↾ β) (𝐃 ʻ S')) (fun δ => x ∈ δ) :=
          qiffSymm (qdescFunRDesc (q33_11 S') hF _)

/-- An identity (ιγ)(Φγ) = Ψ'F(D'S) with D'S having the scope γΨF(D'S) is equivalent to the one in which D'S has the
    identity as its scope (second in order, after (ιγ)(Φγ)); D'S stands for any description that is a class. -/
theorem qdescFunRDescOuter [Reducibility S] {Ψ : (V c → QF V) → (V a → V b → QF V) → QF V} {Φ : (V d → QF V) → QF V}
    {φ : V d → QF V} (h : QThm S (descCls Φ fun γ => clsEq γ φ)) {F : (V d → QF V) → V a → V b → QF V}
    (hF : ∀ x y, ClsExpr fun β => F β x y) (Φ' : (V c → QF V) → QF V) :
    QThm S (iff (descCls Φ' fun γ => descCls (clsDescFunRDesc Ψ F Φ) fun δ => clsEq γ δ)
      (descCls Φ' fun γ => descCls Φ fun β => descCls (Ψ ʻ F β) fun δ => clsEq γ δ)) :=
  q10_11_281 fun θ => qandCongrR _ (qiffTrans (qdescFunRDesc h hF _)
    (qiffSymm (qdescClsAt h (fun β => descCls (Ψ ʻ F β) fun δ => clsEq (pf θ) δ)
      (clsExpr_ext (.clsEx fun _ => .and (.clsAll fun _ => .iff (.relCRHolds _ Ψ hF) (.const _)) (.const _))))))

/-- ✱35·671 with the identity as the scope of D'S too, after D'(R | S) and before D'(R ↾ D'S). -/
theorem check_star35_671_outer_scope [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    QThm S (descCls (𝐃 ʻ (R ❘ S')) fun γ => descCls (𝐃 ʻ S') fun β => descCls (𝐃 ʻ (R ↾ β)) fun δ => clsEq γ δ) :=
  QThm.mp (q35_671 R S') (qiffMp (qdescFunRDescOuter (q33_11 S') (fun _ _ => by cls_expr) _))

/-- ✱35·672 `⊢ . ᗡ'(R | S) = ᗡ'(ᗡ'R ↿ S)` [Similar proof]: ✱35·671's, with ✱33·131 and ✱35·1; ✱10·35 is used with the
    constant factor second (`qex_and_perm`). The scopes are as in ✱35·671. -/
theorem q35_672 [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    QThm S (descCls (ᗡ ʻ (R ❘ S')) fun γ => descCls (clsDescFunRDesc ᗡ (fun β => β ↿ S') (ᗡ ʻ R)) fun δ => clsEq γ δ) :=
  have hF : ∀ x y, ClsExpr fun β : V b → QF V => (β ↿ S') x y := fun _ _ => by cls_expr
  have hd : QThm S (descCls (clsDescFunRDesc ᗡ (fun β => β ↿ S') (ᗡ ʻ R)) fun γ =>
      clsEq γ (cdomCls (cdomCls R ↿ S'))) :=
    QThm.mp (q33_111 (cdomCls R ↿ S')) (qiffMpr (qdescFunRDesc (q33_111 R) hF _))
  qdescEqI2 (q33_111 (R ❘ S')) hd fun y =>
    calc descCls (ᗡ ʻ (R ❘ S')) (fun γ => y ∈ γ)
        ≡ ex (fun x => relHolds x (R ❘ S') y) := q33_131 (R ❘ S') y                -- ✱33·131
      _ ≡ ex2 (fun x z => QF.and (relHolds x R z) (relHolds z S' y)) := q10_11_281 fun x => q34_1 R S' x y  -- [✱34·1]
      _ ≡ ex2 (fun z x => QF.and (relHolds x R z) (relHolds z S' y)) := q11_23 _   -- [✱11·23]
      _ ≡ ex (fun z => QF.and (ex fun x => relHolds x R z) (relHolds z S' y)) := q10_11_281 fun z => qex_and_perm _ _
                                                                                  -- [✱10·35]
      _ ≡ ex (fun z => QF.and (descCls (ᗡ ʻ R) fun β => z ∈ β) (relHolds z S' y)) :=
          q10_11_281 fun z => qandCongrL _ (qiffSymm (q33_131 R z))                -- [✱33·131]
      _ ≡ ex (fun z => relHolds z (cdomCls R ↿ S') y) :=
          q10_11_281 fun z => qiffTrans (qandCongrL _ (qcdomMemAt R z)) (qiffSymm (q35_1 (cdomCls R) S' z y))
                                                                                  -- [✱35·1]
      _ ≡ descCls (ᗡ ʻ (cdomCls R ↿ S')) (fun δ => y ∈ δ) := qiffSymm (q33_131 (cdomCls R ↿ S') y)  -- [✱33·131]
      _ ≡ descCls (clsDescFunRDesc ᗡ (fun β => β ↿ S') (ᗡ ʻ R)) (fun δ => y ∈ δ) :=
          qiffSymm (qdescFunRDesc (q33_111 R) hF _)

/-- ✱35·672 with the identity as the scope of ᗡ'R too, as `check_star35_671_outer_scope`. -/
theorem check_star35_672_outer_scope [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    QThm S (descCls (ᗡ ʻ (R ❘ S')) fun γ => descCls (ᗡ ʻ R) fun β => descCls (ᗡ ʻ (β ↿ S')) fun δ => clsEq γ δ) :=
  QThm.mp (q35_672 R S') (qiffMp (qdescFunRDescOuter (q33_111 R) (fun _ _ => by cls_expr) _))

/-- The first line of ✱35·68's Dem., `⊢ . D'(α ↿ R ↾ β) ⊂ α . ᗡ'(α ↿ R ↾ β) ⊂ β` [✱35·61·64·21], for the classes: α ↿
    R ↾ β is α ↿ (R ↾ β) and (α ↿ R) ↾ β, whose D' and ᗡ' are α ∩ D'(R ↾ β) and β ∩ ᗡ'(α ↿ R), and these are ⊂ α and ⊂
    β by ✱22·43. -/
theorem qlimBothSub [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (QF.and (domCls (α ↿ R ↾ β) ⊂ α) (cdomCls (α ↿ R ↾ β) ⊂ β)) :=
  have h1 : QThm S (clsEq (domCls (α ↿ R ↾ β)) (α ∩ domCls (R ↾ β))) :=
    QThm.mp (qandI (QThm.mp (qlimBothR α R β) (qdomCongr _ _)) (qdomLim α (R ↾ β))) (q20_22 _ _ _)
  have h2 : QThm S (clsEq (cdomCls (α ↿ R ↾ β)) (β ∩ cdomCls (α ↿ R))) :=
    QThm.mp (qandI (QThm.mp (qlimBothL α R β) (qcdomCongr _ _)) (qcdomLim (α ↿ R) β)) (q20_22 _ _ _)
  qandI (QThm.mp (q22_43 _ _) (qiffMpr (QThm.mp h1 (q22_54 _ _ _))))
    (QThm.mp (q22_43 _ _) (qiffMpr (QThm.mp h2 (q22_54 _ _ _))))

/-- ✱35·68 `⊢ : α ∩ β = Λ . ⊃ . (α ↿ R ↾ β)² = Λ̇`, R being a relation between terms of one type. PM's Dem., line by
    line: the first is `qlimBothSub`; in the second, ✱22·49 gives D'(α ↿ R ↾ β) ∩ ᗡ'(α ↿ R ↾ β) ⊂ α ∩ β, which with Hp
    is ⊂ Λ (✱24·13, ✱22·44). -/
theorem q35_68 [Reducibility S] (α β : V a → QF V) (R : V a → V a → QF V) :
    QThm S (imp (clsEq (α ∩ β) Λ) (relEq (α ↿ R ↾ β)² Λ̇)) :=
  let T : V a → V a → QF V := α ↿ R ↾ β
  have h1 : QThm S (domCls T ∩ cdomCls T ⊂ α ∩ β) := QThm.mp (qlimBothSub α R β) (q22_49 _ _ _ _)
                                                                                  -- ✱35·61·64·21 [✱22·49]
  calc clsEq (α ∩ β) Λ
      ⊃ (α ∩ β ⊂ Λ) := qiffMp (q24_13 _)
    _ ⊃ (domCls T ∩ cdomCls T ⊂ Λ) := qsyl (QThm.mp h1 (QL.t3_2 _ _)) (q22_44 _ _ _)
    _ ⊃ clsEq (domCls T ∩ cdomCls T) Λ := qiffMpr (q24_13 _)                       -- [✱24·13]
    _ ⊃ descCls (𝐃 ʻ T) (fun γ => descCls (ᗡ ʻ T) fun δ => clsEq (γ ∩ δ) Λ) :=
        qiffMpr (qdescInterNull (q33_11 T) (q33_111 T))
    _ ⊃ relEq T² Λ̇ := qiffMp (q34_531 T)                                          -- [✱34·531]

/-! ## ✱35·7–✱35·76 -/

/-- ✱35·7 `⊢ : φ{(R ↾ β)'y} . ≡ . y ∈ β . φ(R'y)`, each description with the φ( ) it stands in as its scope: "very
    often used in the later parts of the work" (p. 286). PM's Dem., line by line. ✱33·43 is the first factor of its
    conclusion (✱3·26); ✱35·64 is used for the classes, at y (✱20·31, ✱22·33). R'y is a description of a term; for D, ᗡ
    and C, PM's examples of the use of this proposition (p. 280), see the file header. -/
theorem q35_7 [Reducibility S] (φ : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) (y : V b) :
    QThm S (iff (desc ((R ↾ β) ʻ y) φ) (QF.and (y ∈ β) (desc (R ʻ y) φ))) :=
  have h1 : QThm S (imp (desc ((R ↾ β) ʻ y) φ) (y ∈ β)) :=
    calc desc ((R ↾ β) ʻ y) φ
        ⊃ exists1 ((R ↾ β) ʻ y) := q14_21 _ _                                      -- ✱14·21
      _ ⊃ descCls (ᗡ ʻ (R ↾ β)) (fun γ => y ∈ γ) := qsyl (q33_43 (R ↾ β) y) (QL.t3_26 _ _)  -- [✱33·43]
      _ ⊃ (y ∈ β ∩ cdomCls R) := qsyl (qiffMp (qcdomMemAt (R ↾ β) y)) (qiffMp (QThm.mp (QThm.mp (qcdomLim R β)
          (qiffMp (q20_31 _ _))) (q10_1 (fun y => iff (y ∈ cdomCls (R ↾ β)) (y ∈ β ∩ cdomCls R)) y)))
      _ ⊃ (y ∈ β) := qsyl (qiffMp (q22_33 _ _ _)) (QL.t3_26 _ _)                   -- [✱35·64] (1)
  have h3 : QThm S (imp (y ∈ β) (iff (desc ((R ↾ β) ʻ y) φ) (desc (R ʻ y) φ))) :=
    calc (y ∈ β)
        ⊃ fiff ((R ↾ β) ʻ y) (R ʻ y) := q10_11_21 fun x =>
          qimpIffSymm (qimpIffTransR (QL.t4_73 _ _) (qiffSymm (q35_101 R β x y)))  -- ✱4·73.✱35·101
      _ ⊃ iff (desc ((R ↾ β) ʻ y) φ) (desc (R ʻ y) φ) := q14_272 _ _ _             -- [✱14·272] (3)
  calc desc ((R ↾ β) ʻ y) φ
      ≡ QF.and (y ∈ β) (desc ((R ↾ β) ʻ y) φ) :=
        qiffTrans (QThm.mp h1 (qiffMp (QL.t4_71 _ _))) (QL.t4_3 _ _)               -- (1).✱4·71 (2)
    _ ≡ QF.and (y ∈ β) (desc (R ʻ y) φ) := QThm.mp h3 (qiffMp (QL.t5_32 _ _ _))    -- (3).✱5·32 (4)

/-- ✱35·71 `⊢ :. y ∈ β . ⊃_y . R'y = S'y : ⊃ . R ↾ β = S ↾ β`. PM's Dem., line by line, at a real y up to the last
    line. "[✱35·7]" is used for R'y, and for S'y inside the scope of R'y (under (∃b), ✱10·11·281), the factor y ∈ β
    being doubled (✱4·24); in "[✱35·64]" y ∈ ᗡ'(R ↾ β) ∪ ᗡ'(S ↾ β) gives y ∈ β in both terms of the sum (✱3·44). -/
theorem q35_71 [Reducibility S] (R S' : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (fimp (fun y => y ∈ β) fun y => desc2 (R ʻ y) (S' ʻ y) fun u v => ident u v)
      (relEq (R ↾ β) (S' ↾ β))) :=
  have h7 : ∀ y : V b, QThm S (iff (desc2 ((R ↾ β) ʻ y) ((S' ↾ β) ʻ y) fun u v => ident u v)
      (QF.and (y ∈ β) (desc2 (R ʻ y) (S' ʻ y) fun u v => ident u v))) := fun y =>
    calc desc2 ((R ↾ β) ʻ y) ((S' ↾ β) ʻ y) (fun u v => ident u v)
        ≡ QF.and (y ∈ β) (desc (R ʻ y) fun u => desc ((S' ↾ β) ʻ y) fun v => ident u v) := q35_7 _ R β y  -- ✱35·7
      _ ≡ QF.and (y ∈ β) (desc (R ʻ y) fun u => QF.and (y ∈ β) (desc (S' ʻ y) fun v => ident u v)) :=
          qandCongrR _ (q10_11_281 fun _ => qandCongrR _ (q35_7 _ S' β y))         -- ✱35·7
      _ ≡ QF.and (y ∈ β) (QF.and (y ∈ β) (desc2 (R ʻ y) (S' ʻ y) fun u v => ident u v)) :=
          qandCongrR _ (qiffSymm (q14_34 _ _ _))
      _ ≡ QF.and (y ∈ β) (desc2 (R ʻ y) (S' ʻ y) fun u v => ident u v) :=
          qiffTrans (qiffSymm (QL.t4_32 _ _ _)) (qandCongrL _ (qiffSymm (QL.t4_24 _)))
  have hd : ∀ (T : V a → V b → QF V) y, QThm S (imp (descCls (ᗡ ʻ (T ↾ β)) fun γ => y ∈ γ) (y ∈ β)) := fun T y =>
    qsyl (qsyl (qiffMp (qcdomMemAt (T ↾ β) y)) (qiffMp (QThm.mp (QThm.mp (qcdomLim T β) (qiffMp (q20_31 _ _)))
      (q10_1 (fun y => iff (y ∈ cdomCls (T ↾ β)) (y ∈ β ∩ cdomCls T)) y))))
      (qsyl (qiffMp (q22_33 _ _ _)) (QL.t3_26 _ _))
  calc fimp (fun y => y ∈ β) (fun y => desc2 (R ʻ y) (S' ʻ y) fun u v => ident u v)
      ⊃ fimp (fun y => y ∈ β) (fun y => desc2 ((R ↾ β) ʻ y) ((S' ↾ β) ʻ y) fun u v => ident u v) :=
        q10_11_27 fun y => qsyl (qiffMp (QL.t4_7 _ _)) (QThm.mp (qiffMpr (h7 y)) (QL.t2_05 _ _ _))  -- ✱4·7 [✱35·7]
    _ ⊃ fimp (fun y => descCls (ᗡ ʻ (R ↾ β)) fun γ => descCls (ᗡ ʻ (S' ↾ β)) fun δ => y ∈ γ ∪ δ)
          (fun y => desc2 ((R ↾ β) ʻ y) ((S' ↾ β) ʻ y) fun u v => ident u v) :=
        q10_11_27 fun y => QThm.mp (qsyl (qiffMp (qdescUnion (q33_111 (R ↾ β)) (q33_111 (S' ↾ β)) y))
          (QThm.mp (qandI (hd R y) (hd S' y)) (QL.t3_44 _ _ _))) (QL.t2_06 _ _ _)  -- [✱35·64]
    _ ⊃ relEq (R ↾ β) (S' ↾ β) := q33_45 (R ↾ β) (S' ↾ β)                          -- [✱33·45]

/-- ✱35·75 `⊢ . Λ ↿ R = R ↾ Λ = Λ ↿ R ↾ β = α ↿ R ↾ Λ = Λ̇`, the product of its four links. PM's Dem., line by line,
    (1) to (4) giving each member = Λ̇, which for the fourth is the last link; the others are had by ✱21·24. D'(Λ ↿ R) = Λ
    is ✱35·61 with Λ ∩ D'R = Λ (✱24·34 with ✱20·2); for ✱33·241 see `qdomNull`. -/
theorem q35_75 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (QF.and (relEq (Λ ↿ R) (R ↾ Λ)) (QF.and (relEq (R ↾ Λ) (Λ ↿ R ↾ β))
      (QF.and (relEq (Λ ↿ R ↾ β) (α ↿ R ↾ Λ)) (relEq (α ↿ R ↾ Λ) Λ̇)))) :=
  have d : QThm S (descCls (𝐃 ʻ (Λ ↿ R)) fun γ => clsEq γ Λ) :=
    QThm.mp (QThm.mp (qandI (qdomLim Λ R) (QThm.mp (q20_2 Λ) (q24_34 Λ (domCls R)))) (q20_22 _ _ _))
      (qiffMpr (qdescEqL (q33_11 (Λ ↿ R)) Λ))                                      -- ✱35·61
  have h1 : QThm S (relEq (Λ ↿ R) Λ̇) := QThm.mp d (qiffMp (qdomNull (Λ ↿ R)))     -- [✱33·241] (1)
  have e : QThm S (descCls (ᗡ ʻ (R ↾ Λ)) fun γ => clsEq γ Λ) :=
    QThm.mp (QThm.mp (qandI (qcdomLim R Λ) (QThm.mp (q20_2 Λ) (q24_34 Λ (cdomCls R)))) (q20_22 _ _ _))
      (qiffMpr (qdescEqL (q33_111 (R ↾ Λ)) Λ))                                     -- ✱35·64
  have h2 : QThm S (relEq (R ↾ Λ) Λ̇) := QThm.mp e (qiffMp (qcdomNull (R ↾ Λ)))    -- [✱33·241] (2)
  have h3 : QThm S (relEq (Λ ↿ R ↾ β) Λ̇) :=
    QThm.mp (QThm.mp (QThm.mp (q35_441 (Λ ↿ R) β) (qiffMpr (QThm.mp (qlimBothL Λ R β) (q23_54 _ _ _))))  -- ✱35·441·21
      (qiffMp (QThm.mp h1 (q23_55 _ _ _)))) (qiffMpr (q25_13 _))                   -- [(1).✱25·13] (3)
  have h4 : QThm S (relEq (α ↿ R ↾ Λ) Λ̇) :=
    QThm.mp (QThm.mp (QThm.mp (q35_44 α (R ↾ Λ)) (qiffMpr (QThm.mp (qlimBothR α R Λ) (q23_54 _ _ _))))  -- ✱35·44·21
      (qiffMp (QThm.mp h2 (q23_55 _ _ _)))) (qiffMpr (q25_13 _))                   -- [(2).✱25·13] (4)
  have t : ∀ {T U : V a → V b → QF V}, QThm S (relEq T Λ̇) → QThm S (relEq U Λ̇) → QThm S (relEq T U) := fun h k =>
    QThm.mp (qandI h k) (q21_24 _ _ _)
  qandI (t h1 h2) (qandI (t h2 h3) (qandI (t h3 h4) h4))                           -- (1).(2).(3).(4)

/-- ✱35·76 `⊢ . V ↿ R = R ↾ V = V ↿ R ↾ V = R`, the product of its three links. PM's Dem., line by line, (1) to (3)
    giving each member = R, which for the third is the last link; the others are had by ✱21·24. x ∈ V and y ∈ V are
    ✱24·104 at x and at y (✱10·1). -/
theorem q35_76 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (QF.and (relEq (𝐕 ↿ R) (R ↾ 𝐕)) (QF.and (relEq (R ↾ 𝐕) (𝐕 ↿ R ↾ 𝐕)) (relEq (𝐕 ↿ R ↾ 𝐕) R))) :=
  have vx : ∀ x : V a, QThm S (x ∈ 𝐕) := fun x => QThm.mp q24_104 (q10_1 (fun x : V a => x ∈ 𝐕) x)
  have vy : ∀ y : V b, QThm S (y ∈ 𝐕) := fun y => QThm.mp q24_104 (q10_1 (fun y : V b => y ∈ 𝐕) y)
  have l : ∀ {p q : QF V}, QThm S p → QThm S (iff (QF.and p q) q) := fun h =>
    qiffTrans (QL.t4_3 _ _) (qiffSymm (QThm.mp h (QL.t4_73 _ _)))
  have r : ∀ {p q : QF V}, QThm S p → QThm S (iff (QF.and q p) q) := fun h => qiffSymm (QThm.mp h (QL.t4_73 _ _))
  have h1 : QThm S (relEq (𝐕 ↿ R) R) := qrelEqI fun x y =>
    calc relHolds x (𝐕 ↿ R) y
        ≡ QF.and (x ∈ 𝐕) (relHolds x R y) := q35_1 𝐕 R x y                         -- ✱35·1
      _ ≡ relHolds x R y := l (vx x)                                              -- [✱24·104.✱4·73] (1)
  have h2 : QThm S (relEq (R ↾ 𝐕) R) := qrelEqI fun x y =>
    calc relHolds x (R ↾ 𝐕) y
        ≡ QF.and (relHolds x R y) (y ∈ 𝐕) := q35_101 R 𝐕 x y                       -- ✱35·101
      _ ≡ relHolds x R y := r (vy y)                                              -- [✱24·104.✱4·73] (2)
  have h3 : QThm S (relEq (𝐕 ↿ R ↾ 𝐕) R) := qrelEqI fun x y =>
    calc relHolds x (𝐕 ↿ R ↾ 𝐕) y
        ≡ QF.and (QF.and (x ∈ 𝐕) (relHolds x R y)) (y ∈ 𝐕) := q35_102 𝐕 R 𝐕 x y    -- ✱35·102
      _ ≡ relHolds x R y := qiffTrans (r (vy y)) (l (vx x))                       -- [✱24·104.✱4·73] (3)
  have t : ∀ {T U : V a → V b → QF V}, QThm S (relEq T R) → QThm S (relEq U R) → QThm S (relEq T U) := fun h k =>
    QThm.mp (qandI h k) (q21_24 _ _ _)
  qandI (t h1 h2) (qandI (t h2 h3) h3)                                            -- (1).(2).(3)

/-! ## ✱35·81–✱35·895: the relation α ↑ β -/

/-- ✱35·81 `⊢ : x(α ↿ V̇)y . ≡ . x ∈ α` [✱35·1 . ✱25·104]: xV̇y is dropped from the product by ✱4·73. -/
theorem q35_81 [Reducibility S] (α : V a → QF V) (x : V a) (y : V b) :
    QThm S (iff (relHolds x (α ↿ (𝐕̇ : V a → V b → QF V)) y) (x ∈ α)) :=
  qiffTrans (q35_1 α 𝐕̇ x y)                                                       -- ✱35·1
    (qiffSymm (QThm.mp (QThm.mp q25_104 (q11_1 (fun x y => relHolds x 𝐕̇ y) x y)) (QL.t4_73 _ _)))  -- ✱25·104

/-- ✱35·812 `⊢ : x(V̇ ↾ β)y . ≡ . y ∈ β` [✱35·101 . ✱25·104], as ✱35·81, xV̇y being the first factor (✱4·3). -/
theorem q35_812 [Reducibility S] (β : V b → QF V) (x : V a) (y : V b) :
    QThm S (iff (relHolds x ((𝐕̇ : V a → V b → QF V) ↾ β) y) (y ∈ β)) :=
  qiffTrans (qiffTrans (q35_101 𝐕̇ β x y) (QL.t4_3 _ _))                           -- ✱35·101
    (qiffSymm (QThm.mp (QThm.mp q25_104 (q11_1 (fun x y => relHolds x 𝐕̇ y) x y)) (QL.t4_73 _ _)))  -- ✱25·104

/-- ✱35·82 `⊢ . α ↑ β = α ↿ V̇ ↾ β`: "the properties of α ↑ β can be deduced from the already proved properties of α ↿
    R ↾ β, by putting R = V̇" (p. 280). PM's Dem., line by line. -/
theorem q35_82 [Reducibility S] (α : V a → QF V) (β : V b → QF V) : QThm S (relEq (α ⇡ β) (α ↿ 𝐕̇ ↾ β)) :=
  qrelEqI fun x y =>
    calc relHolds x (α ⇡ β) y
        ≡ QF.and (x ∈ α) (y ∈ β) := q35_103 α β x y                                -- ✱35·103
      _ ≡ QF.and (QF.and (x ∈ α) (relHolds x 𝐕̇ y)) (y ∈ β) :=
          qandCongrL _ (QThm.mp (QThm.mp q25_104 (q11_1 (fun x y => relHolds x 𝐕̇ y) x y)) (QL.t4_73 _ _))  -- [✱25·104]
      _ ≡ relHolds x (α ↿ 𝐕̇ ↾ β) y := qiffSymm (q35_102 α 𝐕̇ β x y)                -- [✱35·102]

/-- ✱35·822 `⊢ . α ↿ R ↾ β = R ∩̇ (α ↑ β)`. PM's Dem., line by line. -/
theorem q35_822 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (relEq (α ↿ R ↾ β) (R ∩̇ (α ⇡ β))) :=
  qrelEqI fun x y =>
    calc relHolds x (α ↿ R ↾ β) y
        ≡ QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β) := q35_102 α R β x y    -- ✱35·102
      _ ≡ QF.and (relHolds x R y) (QF.and (x ∈ α) (y ∈ β)) :=
          qiffTrans (qandCongrL _ (QL.t4_3 _ _)) (QL.t4_32 _ _ _)                 -- [✱4·3]
      _ ≡ QF.and (relHolds x R y) (relHolds x (α ⇡ β) y) := qandCongrR _ (qiffSymm (q35_103 α β x y))  -- [✱35·103]
      _ ≡ relHolds x (R ∩̇ (α ⇡ β)) y := qiffSymm (q23_33 _ _ x y)                 -- [✱23·33]

/-- ✱35·83 `⊢ : D'R ⊂ α . ᗡ'R ⊂ β . ≡ . R ⪽ α ↑ β`. PM's Dem., line by line. In (1), ✱22·46 is used for each of D'R
    and ᗡ'R, and the two are joined by ✱3·47, the factors x ∈ D'R . y ∈ ᗡ'R and D'R ⊂ α . ᗡ'R ⊂ β being paired (✱4·3:
    `qandMid`) and exported (✱3·3). In (3), xRy . ⊃_{x,y} . x ∈ α . y ∈ β is divided by ✱11·391 for ✱33·35·351. -/
theorem q35_83 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (β : V b → QF V) :
    QThm S (iff (QF.and (descCls (𝐃 ʻ R) fun γ => γ ⊂ α) (descCls (ᗡ ʻ R) fun γ => γ ⊂ β)) (R ⪽ α ⇡ β)) :=
  let H : QF V := QF.and (descCls (𝐃 ʻ R) fun γ => γ ⊂ α) (descCls (ᗡ ʻ R) fun γ => γ ⊂ β)
  have d : ∀ x, QThm S (imp (QF.and (descCls (𝐃 ʻ R) fun γ => x ∈ γ) (descCls (𝐃 ʻ R) fun γ => γ ⊂ α)) (x ∈ α)) :=
    fun x =>
    qsyl (qiffMp (qandIffCongr (qdomMemAt R x)
      (qdescClsAt (q33_11 R) (fun γ => γ ⊂ α) (clsExpr_ext (.clsSubset_left α))))) (q22_46 _ _ x)
  have c : ∀ y, QThm S (imp (QF.and (descCls (ᗡ ʻ R) fun γ => y ∈ γ) (descCls (ᗡ ʻ R) fun γ => γ ⊂ β)) (y ∈ β)) :=
    fun y =>
    qsyl (qiffMp (qandIffCongr (qcdomMemAt R y)
      (qdescClsAt (q33_111 R) (fun γ => γ ⊂ β) (clsExpr_ext (.clsSubset_left β))))) (q22_46 _ _ y)
  have h1 : ∀ x y, QThm S (imp (relHolds x R y) (imp H (QF.and (x ∈ α) (y ∈ β)))) := fun x y =>
    calc relHolds x R y
        ⊃ QF.and (descCls (𝐃 ʻ R) fun γ => x ∈ γ) (descCls (ᗡ ʻ R) fun γ => y ∈ γ) := q33_14 R x y  -- ✱33·14
      _ ⊃ imp H (QF.and (x ∈ α) (y ∈ β)) :=
          QThm.mp (qsyl (qiffMp (qandMid _ _ _ _)) (QThm.mp (qandI (d x) (c y)) (QL.t3_47 _ _ _ _))) (QL.t3_3 _ _ _)
                                                                                  -- [✱22·46] (1)
  have h2 : ∀ x y, QThm S (imp H (imp (relHolds x R y) (relHolds x (α ⇡ β) y))) := fun x y =>
    qimpImpTransR (QThm.mp (h1 x y) (QL.t2_04 _ _ _)) (qiffMpr (q35_103 α β x y))  -- (1).Comm [✱35·103] (2)
  have h3 : QThm S (imp (R ⪽ α ⇡ β) H) :=
    calc (R ⪽ α ⇡ β)
        ≡ fimp2 (fun x y => relHolds x R y) (fun x y => QF.and (x ∈ α) (y ∈ β)) :=
          qfimp2Congr (fun _ _ => QL.t4_2 _) fun x y => q35_103 α β x y            -- ✱35·103
      _ ⊃ QF.and (fimp2 (fun x y => relHolds x R y) fun x _ => x ∈ α)
            (fimp2 (fun x y => relHolds x R y) fun _ y => y ∈ β) :=
          qiffMpr (q11_391 _ _ _)
      _ ⊃ H := qiffMpr (qandIffCongr (q33_35 R α) (q33_351 R β))                   -- [✱33·35·351] (3)
  qiffI (qrelSubIH h2) h3                                                         -- (2).(3)

/-- "[✱4·42]" as ✱35·831's Dem. uses it: `⊢ :. r . ≡ : r : s . ∨ . ∼s` (✱4·42 with ✱4·4, read from right to left). -/
theorem qandExcl (r s : QF V) : QThm S (iff r (QF.and r (.or s (.neg s)))) :=
  qiffTrans (QL.t4_42 r s) (qiffSymm (QL.t4_4 _ _ _))

/-- "[✱4·25·31·37]" of ✱35·831's Dem.: `⊢ :. p ∨ r . ∨ . q ∨ r . ≡ . p ∨ q . ∨ . r`, r being once in the second member
    (✱4·25), with the terms exchanged by ✱4·31 and regrouped by ✱4·33. -/
theorem qorMerge (p q r : QF V) : QThm S (iff (.or (.or p r) (.or q r)) (.or (.or p q) r)) :=
  calc QF.or (.or p r) (.or q r)
      ≡ .or (.or r p) (.or r q) := qorIffCongr (QL.t4_31 _ _) (QL.t4_31 _ _)
    _ ≡ .or r (.or p (.or r q)) := QL.t4_33 _ _ _
    _ ≡ .or r (.or r (.or p q)) := qorIffCongr (QL.t4_2 _)
        (qiffTrans (qiffSymm (QL.t4_33 _ _ _)) (qiffTrans (QThm.mp (QL.t4_31 p r) (QL.t4_37 _ _ _)) (QL.t4_33 _ _ _)))
    _ ≡ .or (.or r r) (.or p q) := qiffSymm (QL.t4_33 _ _ _)
    _ ≡ .or r (.or p q) := QThm.mp (qiffSymm (QL.t4_25 r)) (QL.t4_37 _ _ _)
    _ ≡ .or (.or p q) r := QL.t4_31 _ _

/-- ✱35·831 `⊢ . ∸(α ↑ β) = (−α ↑ β) ⊍ (α ↑ −β) ⊍ (−α ↑ −β)`, the sum grouped from the left (✱23·71). PM's Dem., line
    by line; the four terms of its fifth line are grouped two and two, as they arise. -/
theorem q35_831 [Reducibility S] (α : V a → QF V) (β : V b → QF V) :
    QThm S (relEq (∸(α ⇡ β)) ((−α ⇡ β) ⊍ (α ⇡ −β) ⊍ (−α ⇡ −β))) :=
  qrelEqI fun x y =>
    let p : QF V := x ∈ α
    let q : QF V := y ∈ β
    calc relHolds x (∸(α ⇡ β)) y
        ≡ .neg (relHolds x (α ⇡ β) y) := q23_35 _ x y                              -- ✱23·35
      _ ≡ .neg (QF.and p q) := qiffNeg (q35_103 α β x y)                           -- [✱35·103]
      _ ≡ .or (.neg p) (.neg q) := QL.t4_51 _ _                                   -- [✱4·51]
      _ ≡ .or (QF.and (.neg p) (.or q (.neg q))) (QF.and (.or p (.neg p)) (.neg q)) :=
          qorIffCongr (qandExcl _ _) (qiffTrans (qandExcl _ _) (QL.t4_3 _ _))      -- [✱4·42]
      _ ≡ .or (.or (QF.and (.neg p) q) (QF.and (.neg p) (.neg q)))
            (.or (QF.and p (.neg q)) (QF.and (.neg p) (.neg q))) :=
          qorIffCongr (QL.t4_4 _ _ _) (qandOrL _ _ _)                             -- [✱4·4]
      _ ≡ .or (.or (QF.and (.neg p) q) (QF.and p (.neg q))) (QF.and (.neg p) (.neg q)) := qorMerge _ _ _
                                                                                  -- [✱4·25·31·37]
      _ ≡ .or (.or (QF.and (x ∈ −α) (y ∈ β)) (QF.and (x ∈ α) (y ∈ −β))) (QF.and (x ∈ −α) (y ∈ −β)) :=
          qiffSymm (qorIffCongr (qorIffCongr (qandCongrL _ (q22_35 α x)) (qandCongrR _ (q22_35 β y)))
            (qandIffCongr (q22_35 α x) (q22_35 β y)))                             -- [✱22·35]
      _ ≡ .or (.or (relHolds x (−α ⇡ β) y) (relHolds x (α ⇡ −β) y)) (relHolds x (−α ⇡ −β) y) :=
          qiffSymm (qorIffCongr (qorIffCongr (q35_103 _ _ x y) (q35_103 _ _ x y)) (q35_103 _ _ x y))  -- [✱35·103]
      _ ≡ relHolds x ((−α ⇡ β) ⊍ (α ⇡ −β) ⊍ (−α ⇡ −β)) y :=
          qiffSymm (qiffTrans (q23_34 _ _ x y) (qorIffCongr (q23_34 _ _ x y) (QL.t4_2 _)))  -- [✱23·34]

/-- ✱35·832 `∸(α ↿ R ↾ β) = (−α ↑ β) ⊍ (α ↑ −β) ⊍ (−α ↑ −β) ⊍ ∸R` [✱35·822·831 . Transp . ✱23·84], the sum grouped
    from the left. PM prints it without the sign of assertion (p. 288), but with a hint of its proof, which is followed;
    it is asserted here. Transp is ✱23·83; ✱23·84 has ∸R first (✱23·57). -/
theorem q35_832 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (relEq (∸(α ↿ R ↾ β)) ((−α ⇡ β) ⊍ (α ⇡ −β) ⊍ (−α ⇡ −β) ⊍ ∸R)) :=
  show ∸(α ↿ R ↾ β) ≑ (−α ⇡ β) ⊍ (α ⇡ −β) ⊍ (−α ⇡ −β) ⊍ ∸R from
  calc ∸(α ↿ R ↾ β)
      ≑ ∸(R ∩̇ (α ⇡ β)) := QThm.mp (q35_822 α R β) (qiffMp (q23_83 _ _))            -- ✱35·822 . Transp
    _ ≑ ∸R ⊍ ∸(α ⇡ β) := q23_84 _ _                                               -- ✱23·84
    _ ≑ ∸(α ⇡ β) ⊍ ∸R := q23_57 _ _
    _ ≑ (−α ⇡ β) ⊍ (α ⇡ −β) ⊍ (−α ⇡ −β) ⊍ ∸R := QThm.mp (q35_831 α β) (q23_551 _ _ _)  -- ✱35·831

/-- ✱35·834 `⊢ . (α ↑ β) ∩̇ (γ ↑ δ) = (α ∩ γ) ↑ (β ∩ δ)`. PM's Dem., line by line; its first line uses ✱23·33 with
    ✱35·103, and in the second the middle factors are exchanged (✱4·3: `qandMid`). -/
theorem q35_834 [Reducibility S] (α γ : V a → QF V) (β δ : V b → QF V) :
    QThm S (relEq ((α ⇡ β) ∩̇ (γ ⇡ δ)) ((α ∩ γ) ⇡ (β ∩ δ))) :=
  qrelEqI fun x y =>
    calc relHolds x ((α ⇡ β) ∩̇ (γ ⇡ δ)) y
        ≡ QF.and (QF.and (x ∈ α) (y ∈ β)) (QF.and (x ∈ γ) (y ∈ δ)) :=
          qiffTrans (q23_33 _ _ x y) (qandIffCongr (q35_103 α β x y) (q35_103 γ δ x y))  -- ✱35·103
      _ ≡ relHolds x ((α ∩ γ) ⇡ (β ∩ δ)) y :=
          qiffTrans (qandMid _ _ _ _) (qiffTrans (qiffSymm (qandIffCongr (q22_33 α γ x) (q22_33 β δ y)))
            (qiffSymm (q35_103 _ _ x y)))                                         -- [✱22·33.✱35·103]

/-- ✱35·84 `⊢ . Cnv'(α ↑ β) = β ↑ α` [✱35·103 . ✱31·131], as ✱35·51. -/
theorem q35_84 [Reducibility S] (α : V a → QF V) (β : V b → QF V) :
    QThm S (descRel (Cnv ʻ (α ⇡ β)) fun T => relEq T (β ⇡ α)) :=
  qcnvEqI fun x y =>
    calc descRel (Cnv ʻ (α ⇡ β)) (fun T => relHolds x T y)
        ≡ relHolds y (α ⇡ β) x := q31_131 _ x y                                    -- ✱31·131
      _ ≡ QF.and (x ∈ β) (y ∈ α) := qiffTrans (q35_103 α β y x) (QL.t4_3 _ _)      -- ✱35·103
      _ ≡ relHolds x (β ⇡ α) y := qiffSymm (q35_103 β α x y)                       -- ✱35·103

/-- ✱35·85 `⊢ : ∃!β . ⊃ . D'(α ↑ β) = α`. PM's Dem., line by line. For "(1) . ✱33·13 . ✱10·35", the factor ∃!β is
    dropped under Hp by ✱4·73, and ✱20·43 is used under Hp (`qdescEqIH`); ✱10·35 is not used a second time. -/
theorem q35_85 [Reducibility S] (α : V a → QF V) (β : V b → QF V) :
    QThm S (imp (clsNonempty β) (descCls (𝐃 ʻ (α ⇡ β)) fun γ => clsEq γ α)) :=
  have h1 : ∀ x, QThm S (iff (ex fun y => relHolds x (α ⇡ β) y) (QF.and (x ∈ α) (clsNonempty β))) := fun x =>
    calc ex (fun y => relHolds x (α ⇡ β) y)
        ≡ ex (fun y => QF.and (x ∈ α) (y ∈ β)) := q10_11_281 fun y => q35_103 α β x y  -- ✱35·103.✱10·281
      _ ≡ QF.and (x ∈ α) (ex fun y => y ∈ β) := q10_35 _ _                         -- [✱10·35]
      _ ≡ QF.and (x ∈ α) (clsNonempty β) := qandCongrR _ (qiffSymm (q24_5 β))      -- [✱24·5] (1)
  qdescEqIH (q33_11 (α ⇡ β)) fun x => qimpIffTransL (qiffTrans (q33_13 (α ⇡ β) x) (h1 x))
    (qimpIffSymm (QL.t4_73 _ _))                                                  -- (1).✱33·13

/-- ✱35·86 `⊢ : ∃!α . ⊃ . ᗡ'(α ↑ β) = β` [Similar proof]: ✱35·85's, with ✱33·131; ✱10·35 is used with the constant
    factor second. -/
theorem q35_86 [Reducibility S] (α : V a → QF V) (β : V b → QF V) :
    QThm S (imp (clsNonempty α) (descCls (ᗡ ʻ (α ⇡ β)) fun γ => clsEq γ β)) :=
  have h1 : ∀ y, QThm S (iff (ex fun x => relHolds x (α ⇡ β) y) (QF.and (y ∈ β) (clsNonempty α))) := fun y =>
    calc ex (fun x => relHolds x (α ⇡ β) y)
        ≡ ex (fun x => QF.and (x ∈ α) (y ∈ β)) := q10_11_281 fun x => q35_103 α β x y  -- ✱35·103.✱10·281
      _ ≡ QF.and (ex fun x => x ∈ α) (y ∈ β) := qex_and_perm _ _                   -- [✱10·35]
      _ ≡ QF.and (y ∈ β) (clsNonempty α) := qiffTrans (qandCongrL _ (qiffSymm (q24_5 α))) (QL.t4_3 _ _)  -- [✱24·5] (1)
  qdescEqIH (q33_111 (α ⇡ β)) fun y => qimpIffTransL (qiffTrans (q33_131 (α ⇡ β) y) (h1 y))
    (qimpIffSymm (QL.t4_73 _ _))                                                  -- (1).✱33·131

/-- ✱35·87 `⊢ : ∃̇!(α ↑ β) . ≡ . ∃!α . ∃!β`. PM's Dem., line by line; its first line uses ✱25·5 with ✱35·103. -/
theorem q35_87 [Reducibility S] (α : V a → QF V) (β : V b → QF V) :
    QThm S (iff (relNonempty (α ⇡ β)) (QF.and (clsNonempty α) (clsNonempty β))) :=
  calc relNonempty (α ⇡ β)
      ≡ ex2 (fun x y => QF.and (x ∈ α) (y ∈ β)) :=
        qiffTrans (q25_5 _) (q10_11_281 fun x => q10_11_281 fun y => q35_103 α β x y)  -- ✱35·103
    _ ≡ QF.and (ex fun x => x ∈ α) (ex fun y => y ∈ β) := q11_54 (fun x => x ∈ α) fun y => y ∈ β  -- [✱11·54]
    _ ≡ QF.and (clsNonempty α) (clsNonempty β) := qiffSymm (qandIffCongr (q24_5 α) (q24_5 β))  -- [✱24·5]

/-- ✱35·88 `⊢ :. α ↑ β = Λ̇ . ≡ : α = Λ . ∨ . β = Λ` [✱35·87 . Transp . ✱24·51 . ✱25·51]; ∼(∃!α . ∃!β) is ∼∃!α . ∨ .
    ∼∃!β by ✱4·51. -/
theorem q35_88 [Reducibility S] (α : V a → QF V) (β : V b → QF V) :
    QThm S (iff (relEq (α ⇡ β) Λ̇) (.or (clsEq α Λ) (clsEq β Λ))) :=
  calc relEq (α ⇡ β) Λ̇
      ≡ .neg (relNonempty (α ⇡ β)) := qiffSymm (q25_51 _)                          -- ✱25·51
    _ ≡ .neg (QF.and (clsNonempty α) (clsNonempty β)) := qiffNeg (q35_87 α β)      -- ✱35·87 . Transp
    _ ≡ .or (.neg (clsNonempty α)) (.neg (clsNonempty β)) := QL.t4_51 _ _
    _ ≡ .or (clsEq α Λ) (clsEq β Λ) := qorIffCongr (q24_51 α) (q24_51 β)           -- ✱24·51

/-- "✱33·14 . ⊃ ⊢ :. ᗡ'R ⊂ α . ⊃ : xRz . ⊃ . z ∈ α" (✱35·881's Dem.): ✱3·27 on ✱33·14, and ✱22·1 for the description. -/
theorem qcdomIn [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) (x : V a) (z : V b) :
    QThm S (imp (descCls (ᗡ ʻ R) fun γ => γ ⊂ α) (imp (relHolds x R z) (z ∈ α))) :=
  qsyl (qsyl (qiffMp (qdescSubsetL (q33_111 R) α)) (q10_1 (fun z => imp (descCls (ᗡ ʻ R) fun γ => z ∈ γ) (z ∈ α)) z))
    (QThm.mp (qsyl (q33_14 R x z) (QL.t3_27 _ _)) (QL.t2_06 _ _ _))
/-- The same for D'R: `⊢ :. D'R ⊂ α . ⊃ : zRy . ⊃ . z ∈ α`. -/
theorem qdomIn [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (z : V a) (y : V b) :
    QThm S (imp (descCls (𝐃 ʻ R) fun γ => γ ⊂ α) (imp (relHolds z R y) (z ∈ α))) :=
  qsyl (qsyl (qiffMp (qdescSubsetL (q33_11 R) α)) (q10_1 (fun z => imp (descCls (𝐃 ʻ R) fun γ => z ∈ γ) (z ∈ α)) z))
    (QThm.mp (qsyl (q33_14 R z y) (QL.t3_26 _ _)) (QL.t2_06 _ _ _))

/-- ✱35·881 `⊢ : ᗡ'R ⊂ α . ⊃ . R | (α ↑ β) = D'R ↑ β`. D'R ↑ β is (D'R) ↑ β (✱35·05: `QF.descArrow`), and D'R has the
    identity as its scope. PM's Dem., line by line, with z real in (2) and generalized under Hp (✱10·11·21); ✱4·73,
    which it cites for (2), is q ⊃ (p ≡ p . q), and the step from xRz . ⊃ . z ∈ α is ✱4·71. In its last two lines the
    class that D'R is is put for D'R. -/
theorem q35_881 [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) (β : V c → QF V) :
    QThm S (imp (descCls (ᗡ ʻ R) fun γ => γ ⊂ α) (descArrow (𝐃 ʻ R) β fun T => relEq (R ❘ (α ⇡ β)) T)) :=
  let H : QF V := descCls (ᗡ ʻ R) fun γ => γ ⊂ α
  have h2 : ∀ x z, QThm S (imp H (iff (relHolds x R z) (QF.and (relHolds x R z) (z ∈ α)))) := fun x z =>
    qsyl (qcdomIn R α x z) (qiffMp (QL.t4_71 _ _))                                -- ✱33·14 [✱4·71] (2)
  have h : ∀ x y, QThm S (imp H (iff (relHolds x (R ❘ (α ⇡ β)) y) (relHolds x (domCls R ⇡ β) y))) := fun x y =>
    calc relHolds x (R ❘ (α ⇡ β)) y
        ≡ ex (fun z => QF.and (QF.and (relHolds x R z) (z ∈ α)) (y ∈ β)) :=
          qiffTrans (q34_1 R (α ⇡ β) x y) (q10_11_281 fun z =>
            qiffTrans (qandCongrR _ (q35_103 α β z y)) (qiffSymm (QL.t4_32 _ _ _)))  -- ✱34·1.✱35·103 (1)
      _ ≡[H] ex (fun z => QF.and (relHolds x R z) (y ∈ β)) :=
          qsyl (q10_11_21 fun z => qsyl (qimpIffSymm (h2 x z)) (QL.t4_36 _ _ (y ∈ β))) (q10_281 _ _)  -- (1).(2)
      _ ≡ QF.and (ex fun z => relHolds x R z) (y ∈ β) := qex_and_perm _ _          -- [✱10·35]
      _ ≡ QF.and (x ∈ domCls R) (y ∈ β) :=
          qandCongrL _ (qiffTrans (qiffSymm (q33_13 R x)) (qdomMemAt R x))        -- [✱33·13]
      _ ≡ relHolds x (domCls R ⇡ β) y := qiffSymm (q35_103 _ β x y)                -- [✱35·103]
  qsyl (qrelEqIH h) (qiffMpr (qdescClsAt (q33_11 R) (fun γ => relEq (R ❘ (α ⇡ β)) (γ ⇡ β))
    (clsExpr_ext (.relEq (fun _ _ => .const _) fun _ _ => by cls_expr))))

/-- ✱35·882 `⊢ : D'R ⊂ β . ⊃ . (α ↑ β) | R = α ↑ ᗡ'R` [Similar proof]: ✱35·881's, with `qdomIn` and ✱33·131. -/
theorem q35_882 [Reducibility S] (α : V a → QF V) (β : V b → QF V) (R : V b → V c → QF V) :
    QThm S (imp (descCls (𝐃 ʻ R) fun γ => γ ⊂ β) (descCls (ᗡ ʻ R) fun δ => relEq ((α ⇡ β) ❘ R) (α ⇡ δ))) :=
  let H : QF V := descCls (𝐃 ʻ R) fun γ => γ ⊂ β
  have h2 : ∀ z y, QThm S (imp H (iff (relHolds z R y) (QF.and (relHolds z R y) (z ∈ β)))) := fun z y =>
    qsyl (qdomIn R β z y) (qiffMp (QL.t4_71 _ _))                                 -- ✱33·14 [✱4·71] (2)
  have h : ∀ x y, QThm S (imp H (iff (relHolds x ((α ⇡ β) ❘ R) y) (relHolds x (α ⇡ cdomCls R) y))) := fun x y =>
    calc relHolds x ((α ⇡ β) ❘ R) y
        ≡ ex (fun z => QF.and (x ∈ α) (QF.and (relHolds z R y) (z ∈ β))) :=
          qiffTrans (q34_1 (α ⇡ β) R x y) (q10_11_281 fun z => qiffTrans (qandCongrL _ (q35_103 α β x z))
            (qiffTrans (QL.t4_32 _ _ _) (qandCongrR _ (QL.t4_3 _ _))))            -- ✱34·1.✱35·103 (1)
      _ ≡[H] ex (fun z => QF.and (x ∈ α) (relHolds z R y)) :=
          qsyl (q10_11_21 fun z => qsyl (qimpIffSymm (h2 z y)) (qandCongrRImp _ _ (x ∈ α))) (q10_281 _ _)  -- (1).(2)
      _ ≡ QF.and (x ∈ α) (ex fun z => relHolds z R y) := q10_35 _ _                -- [✱10·35]
      _ ≡ QF.and (x ∈ α) (y ∈ cdomCls R) :=
          qandCongrR _ (qiffTrans (qiffSymm (q33_131 R y)) (qcdomMemAt R y))      -- [✱33·131]
      _ ≡ relHolds x (α ⇡ cdomCls R) y := qiffSymm (q35_103 α _ x y)               -- [✱35·103]
  qsyl (qrelEqIH h) (qiffMpr (qdescClsAt (q33_111 R) (fun δ => relEq ((α ⇡ β) ❘ R) (α ⇡ δ))
    (clsExpr_ext (.relEq (fun _ _ => .const _) fun _ _ => by cls_expr))))

/-- ✱35·89 `⊢ : ∃!β . ⊃ . (α ↑ β) | (β ↑ γ) = (α ↑ γ) : ∼∃!β . ⊃ . (α ↑ β) | (β ↑ γ) = Λ̇`. The print has (β ↑ γ) for
    the second member of the first identity (p. 289, first line); Whitehead and Russell's own "Additional Errata to
    Volume I" (Vol II, 1912, p. [viii]) read α ↑ γ, which is what the Dem. proves, and what is written here, as in the
    transcription. PM's Dem., line by line; ∃!β is (∃y) . y ∈ β by definition (✱24·03), and "⊃ ⊢ . Prop" is ✱11·11·3
    with ✱21·43 and with ✱25·15 (`qrelNullOf`). -/
theorem q35_89 [Reducibility S] (α : V a → QF V) (β : V b → QF V) (γ : V c → QF V) :
    QThm S (QF.and (imp (clsNonempty β) (relEq ((α ⇡ β) ❘ (β ⇡ γ)) (α ⇡ γ)))
      (imp (.neg (clsNonempty β)) (relEq ((α ⇡ β) ❘ (β ⇡ γ)) Λ̇))) :=
  have h1 : ∀ x z, QThm S (iff (relHolds x ((α ⇡ β) ❘ (β ⇡ γ)) z) (QF.and (clsNonempty β) (relHolds x (α ⇡ γ) z))) :=
    fun x z =>
    calc relHolds x ((α ⇡ β) ❘ (β ⇡ γ)) z
        ≡ ex (fun y => QF.and (relHolds x (α ⇡ β) y) (relHolds y (β ⇡ γ) z)) := q34_1 _ _ x z  -- ✱34·1
      _ ≡ ex (fun y => QF.and (QF.and (x ∈ α) (y ∈ β)) (QF.and (y ∈ β) (z ∈ γ))) :=
          q10_11_281 fun y => qandIffCongr (q35_103 α β x y) (q35_103 β γ y z)     -- [✱35·103]
      _ ≡ ex (fun y => QF.and (QF.and (x ∈ α) (y ∈ β)) (z ∈ γ)) :=
          q10_11_281 fun _ => qiffTrans (qandJoinMid _ _ _ _) (qandCongrL _ (qandCongrR _ (qiffSymm (QL.t4_24 _))))
                                                                                  -- [✱4·24]
      _ ≡ QF.and (clsNonempty β) (QF.and (x ∈ α) (z ∈ γ)) :=
          qiffTrans (q10_11_281 fun _ => qiffTrans (qandCongrL _ (QL.t4_3 _ _)) (QL.t4_32 _ _ _)) (qex_and_perm _ _)
                                                                                  -- [✱10·35]
      _ ≡ QF.and (clsNonempty β) (relHolds x (α ⇡ γ) z) := qandCongrR _ (qiffSymm (q35_103 α γ x z))  -- [✱35·103] (1)
  qandI (qrelEqIH fun x z => qimpIffTransL (qiffTrans (h1 x z) (QL.t4_3 _ _)) (qimpIffSymm (QL.t4_73 _ _)))
    (qrelNullOf fun x z => qsyl (qiffMp (h1 x z)) (QL.t3_26 _ _))                  -- (1)

/-- ✱35·891 `⊢ :. ∃!β . ∨ . ∼∃!α : ⊃ . (α ↑ β) | (β ↑ α) = (α ↑ α)`. PM's Dem., line by line; ✱35·88 is used with
    ✱24·51 for ∼∃!α, and (1) and ✱35·89 are joined by ✱3·44. -/
theorem q35_891 [Reducibility S] (α : V a → QF V) (β : V b → QF V) :
    QThm S (imp (.or (clsNonempty β) (.neg (clsNonempty α))) (relEq ((α ⇡ β) ❘ (β ⇡ α)) (α ⇡ α))) :=
  have h1 : QThm S (imp (.neg (clsNonempty α)) (relEq ((α ⇡ β) ❘ (β ⇡ α)) (α ⇡ α))) :=
    calc QF.neg (clsNonempty α)
        ⊃ clsEq α Λ := qiffMp (q24_51 α)
      _ ⊃ QF.and (relEq (α ⇡ β) Λ̇) (relEq (α ⇡ α) Λ̇) :=
          qcomp (qsyl (QL.t2_2 _ _) (qiffMpr (q35_88 α β))) (qsyl (QL.t2_2 _ _) (qiffMpr (q35_88 α α)))  -- ✱35·88
      _ ⊃ QF.and (relEq ((α ⇡ β) ❘ (β ⇡ α)) Λ̇) (relEq (α ⇡ α) Λ̇) :=
          QThm.mp (qsyl (QL.t2_2 _ _) (q34_32 (α ⇡ β) (β ⇡ α))) (QL.t3_45 _ _ _)   -- [✱34·32]
      _ ⊃ relEq ((α ⇡ β) ❘ (β ⇡ α)) (α ⇡ α) := q21_24 _ _ _                        -- [✱21·24] (1)
  QThm.mp (qandI (QThm.mp (q35_89 α β α) (QL.t3_26 _ _)) h1) (QL.t3_44 _ _ _)      -- (1).✱35·89

/-- ✱35·892 `⊢ : (α ↑ α)² = (α ↑ α)` [✱35·891 α/β]: the hypothesis is then ∃!α . ∨ . ∼∃!α, which is ✱2·11. -/
theorem q35_892 [Reducibility S] (α : V a → QF V) : QThm S (relEq (α ⇡ α)² (α ⇡ α)) :=
  QThm.mp (QL.t2_11 _) (q35_891 α α)                                              -- ✱35·891 α/β

/-- ✱35·895 `⊢ : α ∩ β = Λ . ⊃ . (α ↑ β)² = Λ̇` [✱35·68·82]: ✱35·68 for V̇, α ↿ V̇ ↾ β being put for α ↑ β in (α ↑ β)²
    (✱21·18: `qrelEqCongr`). -/
theorem q35_895 [Reducibility S] (α β : V a → QF V) :
    QThm S (imp (clsEq (α ∩ β) Λ) (relEq (α ⇡ β)² Λ̇)) :=
  show (α ⇡ β)² ≑[clsEq (α ∩ β) Λ] Λ̇ from
  calc (α ⇡ β)²
      ≑ (α ↿ 𝐕̇ ↾ β)² := QThm.mp (q35_82 α β) (qrelEqCongr (fun X => X²) _ _ (fun _ _ => by rel_expr))  -- ✱35·82
    _ ≑[clsEq (α ∩ β) Λ] Λ̇ := q35_68 α β 𝐕̇                                        -- ✱35·68

/-! ## ✱35·9–✱35·942 -/

/-- D'Λ̇ = Λ and ᗡ'Λ̇ = Λ, for the classes: the first and the second links of ✱33·29 joined with its last (✱20·22). -/
theorem qdomNullRel [Reducibility S] :
    QThm S (QF.and (clsEq (domCls (Λ̇ : V a → V a → QF V)) Λ) (clsEq (cdomCls (Λ̇ : V a → V a → QF V)) Λ)) :=
  let U : V a → V a → QF V := Λ̇
  have h := q33_29 (S := S) (V := V) (a := a) (b := a) (c := a)
  have d := QThm.mp (QThm.mp h (QL.t3_26 _ _)) (qiffMp (qdescEq2 (q33_11 U) (q33_111 U)))
  have h' := QThm.mp h (QL.t3_27 _ _)
  have e := QThm.mp (QThm.mp h' (QL.t3_26 _ _)) (qiffMp (qdescEq2 (q33_111 U) (q33_112 U)))
  have f := QThm.mp (QThm.mp h' (QL.t3_27 _ _)) (qiffMp (qdescEqL (q33_112 U) Λ))
  have c : QThm S (clsEq (cdomCls U) Λ) := QThm.mp (qandI e f) (q20_22 _ _ _)
  qandI (QThm.mp (qandI d c) (q20_22 _ _ _)) c

/-- ✱35·9's Dem. to its last line, for the classes: `⊢ . D'(α ↑ α) = α . ᗡ'(α ↑ α) = α`. (1) is ✱35·85·86; in (2),
    ∼∃!α gives α ↑ α = Λ̇ by ✱35·88 (with ✱24·51), and D'Λ̇ = Λ, ᗡ'Λ̇ = Λ by ✱33·29, which with α = Λ (✱24·51) give
    D'(α ↑ α) = α and ᗡ'(α ↑ α) = α by ✱20·24; (1) and (2) are joined by ✱4·83. The print has D' for ᗡ' in the second
    identity of (1) (p. 289); ✱35·86 and (2) have ᗡ'. -/
theorem qdomArrowSelf [Reducibility S] (α : V a → QF V) :
    QThm S (QF.and (clsEq (domCls (α ⇡ α)) α) (clsEq (cdomCls (α ⇡ α)) α)) :=
  let T : V a → V a → QF V := α ⇡ α
  let G : QF V := QF.and (clsEq (domCls T) α) (clsEq (cdomCls T) α)
  have h1 : QThm S (imp (clsNonempty α) G) :=
    qcomp (qsyl (q35_85 α α) (qiffMp (qdescEqL (q33_11 T) α))) (qsyl (q35_86 α α) (qiffMp (qdescEqL (q33_111 T) α)))
                                                                                  -- ✱35·85·86 (1)
  have hl : QThm S (imp (.neg (clsNonempty α)) (clsEq α Λ)) := qiffMp (q24_51 α)
  have ht : QThm S (imp (.neg (clsNonempty α)) (relEq T Λ̇)) :=
    qsyl hl (qsyl (QL.t2_2 _ _) (qiffMpr (q35_88 α α)))                           -- ✱35·88
  have hd : QThm S (imp (.neg (clsNonempty α)) (clsEq (domCls T) Λ)) :=
    qsyl (qcomp (qsyl ht (qdomCongr T Λ̇)) (QThm.mp (QThm.mp qdomNullRel (QL.t3_26 _ _)) (QL.t2_02 _ _))) (q20_22 _ _ _)
  have hc : QThm S (imp (.neg (clsNonempty α)) (clsEq (cdomCls T) Λ)) :=
    qsyl (qcomp (qsyl ht (qcdomCongr T Λ̇))
      (QThm.mp (QThm.mp qdomNullRel (QL.t3_27 _ _)) (QL.t2_02 _ _))) (q20_22 _ _ _)
                                                                                  -- [✱33·29]
  have h2 : QThm S (imp (.neg (clsNonempty α)) G) :=
    qcomp (qsyl (qcomp hd hl) (q20_24 _ _ _)) (qsyl (qcomp hc hl) (q20_24 _ _ _))  -- [✱24·51] (2)
  QThm.mp (qandI h1 h2) (qiffMp (QL.t4_83 _ _))                                   -- (1).(2).✱4·83

/-- C'(α ↑ α) = α, for the class that C'(α ↑ α) is: D'(α ↑ α) ∪ ᗡ'(α ↑ α) = α ∪ α = α (✱33·16, ✱22·56). -/
theorem qfldArrowSelf [Reducibility S] (α : V a → QF V) : QThm S (clsEq (fldCls (α ⇡ α)) α) :=
  show fldCls (α ⇡ α) ≐ α from
  calc fldCls (α ⇡ α)
      ≐ domCls (α ⇡ α) ∪ cdomCls (α ⇡ α) := qfldUnion _
    _ ≐ α ∪ α := qclsUnionCongr (QThm.mp (qdomArrowSelf α) (QL.t3_26 _ _)) (QThm.mp (qdomArrowSelf α) (QL.t3_27 _ _))
    _ ≐ α := q22_56 _

/-- ✱35·9 `⊢ . D'(α ↑ α) = ᗡ'(α ↑ α) = C'(α ↑ α) = α`, the product of its three links, each identity being the scope
    of the descriptions in it. PM's Dem. gives D'(α ↑ α) = α and ᗡ'(α ↑ α) = α (`qdomArrowSelf`); for "⊃ ⊢ . Prop",
    C'(α ↑ α) = α, the last link, is had by ✱33·16 and ✱22·56 (`qfldArrowSelf`), and the other two by ✱20·24. -/
theorem q35_9 [Reducibility S] (α : V a → QF V) :
    QThm S (QF.and (descCls (𝐃 ʻ (α ⇡ α)) fun γ => descCls (ᗡ ʻ (α ⇡ α)) fun δ => clsEq γ δ)
      (QF.and (descCls (ᗡ ʻ (α ⇡ α)) fun γ => descCls (𝐂 ʻ (α ⇡ α)) fun δ => clsEq γ δ)
        (descCls (𝐂 ʻ (α ⇡ α)) fun γ => clsEq γ α))) :=
  let T : V a → V a → QF V := α ⇡ α
  have d := QThm.mp (qdomArrowSelf (S := S) α) (QL.t3_26 _ _)
  have c := QThm.mp (qdomArrowSelf (S := S) α) (QL.t3_27 _ _)
  have f := qfldArrowSelf (S := S) α
  qandI (QThm.mp (QThm.mp (qandI d c) (q20_24 _ _ _)) (qiffMpr (qdescEq2 (q33_11 T) (q33_111 T))))
    (qandI (QThm.mp (QThm.mp (qandI c f) (q20_24 _ _ _)) (qiffMpr (qdescEq2 (q33_111 T) (q33_112 T))))
      (QThm.mp f (qiffMpr (qdescEqL (q33_112 T) α))))

/-- ✱35·9 as three identities with α, the classes being put for the descriptions: D'(α ↑ α) = α, ᗡ'(α ↑ α) = α and
    C'(α ↑ α) = α (its links joined by ✱20·22). -/
theorem qarrowSelfCls [Reducibility S] (α : V a → QF V) :
    QThm S (QF.and (clsEq (domCls (α ⇡ α)) α) (QF.and (clsEq (cdomCls (α ⇡ α)) α) (clsEq (fldCls (α ⇡ α)) α))) :=
  let T : V a → V a → QF V := α ⇡ α
  have h := q35_9 (S := S) α
  have h' := QThm.mp h (QL.t3_27 _ _)
  have d := QThm.mp (QThm.mp h (QL.t3_26 _ _)) (qiffMp (qdescEq2 (q33_11 T) (q33_111 T)))
  have c := QThm.mp (QThm.mp h' (QL.t3_26 _ _)) (qiffMp (qdescEq2 (q33_111 T) (q33_112 T)))
  have f := QThm.mp (QThm.mp h' (QL.t3_27 _ _)) (qiffMp (qdescEqL (q33_112 T) α))
  have c' : QThm S (clsEq (cdomCls T) α) := QThm.mp (qandI c f) (q20_22 _ _ _)
  qandI (QThm.mp (qandI d c') (q20_22 _ _ _)) (qandI c' f)

/-- ✱35·91 `⊢ : R ⪽ α ↑ α . ≡ . C'R ⊂ α`. PM's Dem., line by line; x, y ∈ α is x ∈ α . y ∈ α (✱20·04). -/
theorem q35_91 [Reducibility S] (R : V a → V a → QF V) (α : V a → QF V) :
    QThm S (iff (R ⪽ α ⇡ α) (descCls (𝐂 ʻ R) fun γ => γ ⊂ α)) :=
  calc (R ⪽ α ⇡ α)
      ≡ fimp2 (fun x y => relHolds x R y) (fun x y => mem2 x y α) :=
        qfimp2Congr (fun _ _ => QL.t4_2 _) fun x y => q35_103 α α x y              -- ✱35·103
    _ ≡ descCls (𝐂 ʻ R) (fun γ => γ ⊂ α) := qiffSymm (q33_352 R α)                 -- [✱33·352]

/-- `⊢ : R = T . ⊃ . x̂{(∃y) : xRy . ∨ . yRx} = x̂{(∃y) : xTy . ∨ . yTx}`, what ✱21·18 says of the class that C'R is, by
    `qdomCongr` and `qcdomCongr` with ✱33·16 and ✱22·73. -/
theorem qfldCongr [Reducibility S] (R T : V a → V a → QF V) : QThm S (imp (relEq R T) (clsEq (fldCls R) (fldCls T))) :=
  show fldCls R ≐[relEq R T] fldCls T from
  calc fldCls R
      ≐ domCls R ∪ cdomCls R := qfldUnion R
    _ ≐[relEq R T] domCls T ∪ cdomCls T := qsyl (qcomp (qdomCongr R T) (qcdomCongr R T)) (q22_73 _ _ _ _)
    _ ≐ fldCls T := qclsEqSymm (qfldUnion T)

/-- ✱35·92 `⊢ :. (∃α) . P = α ↑ α . ⊃ : R ⪽ P . ≡ . C'R ⊂ C'P` [✱35·9·91]. From P = α ↑ α: R ⪽ P is R ⪽ α ↑ α
    (✱23·55), that is C'R ⊂ α by ✱35·91, and α is C'P by ✱35·9 (✱22·55); (∃α) is then removed by ✱10·11·23 for the
    apparent class. -/
theorem q35_92 [Reducibility S] (P R : V a → V a → QF V) :
    QThm S (imp (clsEx fun α : V a → QF V => relEq P (α ⇡ α))
      (iff (R ⪽ P) (descCls (𝐂 ʻ R) fun γ => descCls (𝐂 ʻ P) fun δ => γ ⊂ δ))) :=
  have h : ∀ θ : V (Ty.pred1 a), QThm S (imp (relEq P (pf θ ⇡ pf θ))
      (iff (R ⪽ P) (descCls (𝐂 ʻ R) fun γ => descCls (𝐂 ʻ P) fun δ => γ ⊂ δ))) := fun θ =>
    let α : V a → QF V := pf θ
    have hP : fldCls P ≐[relEq P (α ⇡ α)] α :=
      calc fldCls P
          ≐[relEq P (α ⇡ α)] fldCls (α ⇡ α) := qfldCongr _ _
        _ ≐ α := QThm.mp (QThm.mp (qarrowSelfCls α) (QL.t3_27 _ _)) (QL.t3_27 _ _)   -- ✱35·9
    calc (R ⪽ P)
        ≡[relEq P (α ⇡ α)] (R ⪽ α ⇡ α) := q23_55 _ _ _
      _ ≡ descCls (𝐂 ʻ R) (fun γ => γ ⊂ α) := q35_91 R α                          -- ✱35·91
      _ ≡ (fldCls R ⊂ α) := qdescClsAt (q33_112 R) (fun γ => γ ⊂ α) (clsExpr_ext (.clsSubset_left α))
      _ ≡[relEq P (α ⇡ α)] (fldCls R ⊂ fldCls P) := qimpIffSymm (qsyl hP (q22_55 _ _ _))
      _ ≡ descCls (𝐂 ʻ R) (fun γ => descCls (𝐂 ʻ P) fun δ => γ ⊂ δ) := qiffSymm (qdescSubsetAt (q33_112 R) (q33_112 P))
  QThm.mp (q10_11 h) (qiffMp (q10_23 _ _))

/-- ✱14·18 for a description of a class: `⊢ :. (α) . Gα . ⊃ : E!(ια)(Φα) . ⊃ . G(ια)(Φα)`, by ✱14·18's lines: ✱10·1 at
    the class described, joined with Φα ≡_α α = γ under (∃γ) (✱3·21, ✱10·28). -/
theorem qdescClsAll (Φ G : (V a → QF V) → QF V) : QThm S (imp (clsAll G) (imp (exists1Cls Φ) (descCls Φ G))) :=
  qsyl (q10_11_21 fun θ => qsyl (q10_1 (fun θ : V (Ty.pred1 a) => G (pf θ)) θ) (QL.t3_21 _ _)) (q10_28 _ _)

/-- ✱35·93's Dem., for D, ᗡ and C together. Φ R is the condition of D'R (or of ᗡ'R, C'R), K R the class that it is,
    and A α a relation for which K (A α) = α. (1): `(α) . φα . ⊃ . φ(D'R)` by ✱14·18 (`qdescClsAll`) with E!D'R, and
    ✱10·11·21. (2): (R) . φ(D'R) . ⊃ . φ{D'(A α)} by ✱10·1 for an apparent relation, at a relation that need not be
    predicative (`qrelAllAtExt`), which is φα by ✱20·18 for φ (`qcls20_18`); and ✱10·11·21. -/
theorem qallDesc [Reducibility S] {Φ : (V a → V b → QF V) → (V c → QF V) → QF V} {K : (V a → V b → QF V) → V c → QF V}
    (h : ∀ R, QThm S (descCls (Φ R) fun γ => clsEq γ (K R))) (hE : ∀ R, QThm S (exists1Cls (Φ R)))
    (hK : ∀ R T, QThm S (imp (relEq R T) (clsEq (K R) (K T)))) (A : (V c → QF V) → V a → V b → QF V)
    (hA : ∀ α, QThm S (clsEq (K (A α)) α)) (φ : (V c → QF V) → QF V) (hφ : ClsExt S φ) :
    QThm S (iff (relAll fun R => descCls (Φ R) φ) (clsAll φ)) :=
  have h1 : QThm S (imp (clsAll φ) (relAll fun R => descCls (Φ R) φ)) := q10_11_21 fun θ =>
    qimpMpH (QThm.mp (hE (pf2 θ)) (QL.t2_02 _ _)) (qdescClsAll (Φ (pf2 θ)) φ)      -- ✱33·12.✱14·18 [✱10·11·21] (1)
  have hG : RelExt S fun R => φ (K R) := fun ψ χ =>
    qsyl (qiffMp (q21_15 ψ χ)) (qsyl (hK ψ χ) (qcls20_18 φ hφ _ _))
  have h2 : QThm S (imp (relAll fun R => descCls (Φ R) φ) (clsAll φ)) := q10_11_21 fun θ =>
    calc relAll (fun R => descCls (Φ R) φ)
        ≡ relAll (fun R => φ (K R)) := q10_11_271 fun η => qdescClsAt (h (pf2 η)) φ hφ
      _ ⊃ φ (K (A (pf θ))) := qrelAllAtExt (fun R => φ (K R)) hG (A (pf θ))         -- ✱10·1
      _ ⊃ φ (pf θ) := qiffMp (QThm.mp (hA (pf θ)) (qcls20_18 φ hφ _ _))            -- [✱35·9] [✱10·11·21] (2)
  qiffI h2 h1                                                                     -- (1).(2)

/-- "✱35·93 . Transp", for D, ᗡ and C together: from ✱35·93 for ∼φ, `(∃R) . φ(D'R) . ≡ . (∃α) . φα` (✱21·6 and ✱20·6;
    ✱4·11). ∼φ(D'R) is read with φ(D'R) as the scope of D'R in one place and ∼φ(D'R) in the other, which are
    equivalent, since D'R is a class (`h`); ✱14·32 says the like of a description of a term. -/
theorem qexDesc [Reducibility S] {Φ : (V a → V b → QF V) → (V c → QF V) → QF V} {K : (V a → V b → QF V) → V c → QF V}
    (h : ∀ R, QThm S (descCls (Φ R) fun γ => clsEq γ (K R))) (φ : (V c → QF V) → QF V) (hφ : ClsExt S φ)
    (h93 : QThm S (iff (relAll fun R => descCls (Φ R) fun α => .neg (φ α)) (clsAll fun α => .neg (φ α)))) :
    QThm S (iff (relEx fun R => descCls (Φ R) φ) (clsEx φ)) :=
  calc relEx (fun R => descCls (Φ R) φ)
      ≡ .neg (relAll fun R => .neg (descCls (Φ R) φ)) := q21_6 _
    _ ≡ .neg (relAll fun R => descCls (Φ R) fun α => .neg (φ α)) :=
        qiffNeg (q10_11_271 fun η => qiffTrans (qiffNeg (qdescClsAt (h (pf2 η)) φ hφ))
          (qiffSymm (qdescClsAt (h (pf2 η)) (fun α => .neg (φ α)) (clsExt_neg hφ))))
    _ ≡ .neg (clsAll fun α => .neg (φ α)) := qiffNeg h93                          -- ✱35·93 . Transp
    _ ≡ clsEx φ := qiffSymm (q20_6 _)

/-- ✱35·93 `⊢ : (R) . φ(D'R) . ≡ . (α) . φα`, for an expression φ of a class that is extensional (`hφ`, a premise that
    PM does not print; without it the statement does not hold for every Lean φ, `not_qthm_star35_93_without_ext`;
    `clsExpr_ext` proves it for the φ that `ClsExpr` builds); D'R has φ(D'R) as its scope. R relates terms of one
    type, that of the members of α, since the Dem. uses D'(α ↑ α). For a relation between two types, given a term of the
    second, see `check_star35_93_two_types`. PM's Dem., line by line (`qallDesc`). -/
theorem q35_93 [Reducibility S] (φ : (V a → QF V) → QF V) (hφ : ClsExt S φ) :
    QThm S (iff (relAll fun R : V a → V a → QF V => descCls (𝐃 ʻ R) φ) (clsAll φ)) :=
  qallDesc (fun R => q33_11 R) (fun R => q33_12 R) (fun R T => qdomCongr R T) (fun α => α ⇡ α)
    (fun α => QThm.mp (qarrowSelfCls α) (QL.t3_26 _ _)) φ hφ

/-- ✱35·931 `⊢ : (R) . φ(ᗡ'R) . ≡ . (α) . φα` [Proof as in ✱35·93]. φ and R are as there; for two types see
    `check_star35_931_two_types`. -/
theorem q35_931 [Reducibility S] (φ : (V a → QF V) → QF V) (hφ : ClsExt S φ) :
    QThm S (iff (relAll fun R : V a → V a → QF V => descCls (ᗡ ʻ R) φ) (clsAll φ)) :=
  qallDesc (fun R => q33_111 R) (fun R => q33_121 R) (fun R T => qcdomCongr R T) (fun α => α ⇡ α)
    (fun α => QThm.mp (QThm.mp (qarrowSelfCls α) (QL.t3_27 _ _)) (QL.t3_26 _ _)) φ hφ

/-- ✱35·932 `⊢ : (R) . φ(C'R) . ≡ . (α) . φα` [Proof as in ✱35·93]. φ is as there. -/
theorem q35_932 [Reducibility S] (φ : (V a → QF V) → QF V) (hφ : ClsExt S φ) :
    QThm S (iff (relAll fun R : V a → V a → QF V => descCls (𝐂 ʻ R) φ) (clsAll φ)) :=
  qallDesc (fun R => q33_112 R) (fun R => q33_122 R) (fun R T => qfldCongr R T) (fun α => α ⇡ α)
    (fun α => QThm.mp (QThm.mp (qarrowSelfCls α) (QL.t3_27 _ _)) (QL.t3_27 _ _)) φ hφ

/-- A class put for a description of it, in an expression φ of a class that need not be extensional: from
    `⊢ . (ια)(Φα) = K`, `⊢ :. φ(ια)(Φα) . ≡ : (∃γ) . γ = K . φγ`, γ apparent. The first factor of φ(ια)(Φα),
    Φα ≡_α α = γ, is γ = (ια)(Φα) by ✱20·54 (`qdescClsEq`), that is γ = K (`qdescClsAt`). For an extensional φ the
    right-hand side is φK (`qdescClsAt`). -/
theorem qdescClsSome [Reducibility S] {Φ : (V a → QF V) → QF V} {K : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ K)) (φ : (V a → QF V) → QF V) :
    QThm S (iff (descCls Φ φ) (clsEx fun γ => QF.and (clsEq γ K) (φ γ))) :=
  q10_11_281 fun θ => qandCongrL (φ (pf θ)) (qiffTrans (qiffSymm (qdescClsEq Φ (pf θ)))
    (qdescClsAt h (fun γ => clsEq (pf θ) γ) (clsExpr_ext (.clsEq_right (pf θ)))))

/-- `(∃R) . φ(D'R) . ≡ . (∃α) . φα` for D, ᗡ and C together, φ any expression of a class, Φ, K and A as in `qallDesc`.
    From left to right φ(D'R) gives (∃γ) . γ = D'R . φγ (`qdescClsSome`), whose first factor is dropped (✱3·27, ✱10·28);
    from right to left, α being predicative, A α is identical with a predicative R (✱21·151), so that α = D'R, and α itself
    is the γ of (∃γ) . γ = D'R . φγ. φ is put only at an apparent class, so that nothing is supposed of it. This is not
    PM's Transp (`qexDesc`). -/
theorem qexDescAny [Reducibility S] {Φ : (V a → V b → QF V) → (V c → QF V) → QF V} {K : (V a → V b → QF V) → V c → QF V}
    (h : ∀ R, QThm S (descCls (Φ R) fun γ => clsEq γ (K R)))
    (hK : ∀ R T, QThm S (imp (relEq R T) (clsEq (K R) (K T)))) (A : (V c → QF V) → V a → V b → QF V)
    (hA : ∀ α, QThm S (clsEq (K (A α)) α)) (φ : (V c → QF V) → QF V) :
    QThm S (iff (relEx fun R => descCls (Φ R) φ) (clsEx φ)) :=
  have h1 : QThm S (imp (relEx fun R => descCls (Φ R) φ) (clsEx φ)) :=
    QThm.mp (q10_11 fun _ => qsyl (qiffMp (qdescClsSome (h _) φ))
      (QThm.mp (q10_11 fun _ => QL.t3_27 _ _) (q10_28 _ _))) (qiffMp (q10_23 _ _))
  have hk : ∀ θ η, QThm S (imp (relEq (A (pf θ)) (pf2 η)) (clsEq (pf θ) (K (pf2 η)))) := fun θ _ =>
    qsyl (qcomp (QThm.mp (hA (pf θ)) (QL.t2_02 _ _)) (hK _ _)) (q20_23 _ _ _)
  have h2 : QThm S (imp (clsEx φ) (relEx fun R => descCls (Φ R) φ)) :=
    QThm.mp (q10_11 fun θ => QThm.mp (q21_151 (A (pf θ))) (QThm.mp (q10_11 fun η =>
        QThm.mp (qsyl (QThm.mp (hk θ η) (QL.t3_45 _ _ (φ (pf θ))))
          (qsyl (q10_24 (fun θ => QF.and (clsEq (pf θ) (K (pf2 η))) (φ (pf θ))) θ)
            (qsyl (qiffMpr (qdescClsSome (h (pf2 η)) φ))
              (q10_24 (fun η => descCls (Φ (pf2 η)) φ) η)))) (QL.t3_3 _ _ _))
      (qiffMp (q10_23 _ _)))) (qiffMp (q10_23 _ _))
  qiffI h1 h2

/-- ✱35·94 `⊢ : (∃R) . φ(D'R) . ≡ . (∃α) . φα` [✱35·93 . Transp], for any expression φ of a class; R is as in ✱35·93. The
    hint is not followed: ✱35·93 has a premise about φ, which this statement does without, both its members putting φ
    only at an apparent class (`qexDescAny`). The proof by the hint is `check_star35_94_transp`; for two types see
    `check_star35_94_two_types`. -/
theorem q35_94 [Reducibility S] (φ : (V a → QF V) → QF V) :
    QThm S (iff (relEx fun R : V a → V a → QF V => descCls (𝐃 ʻ R) φ) (clsEx φ)) :=
  qexDescAny (fun R => q33_11 R) (fun R T => qdomCongr R T) (fun α => α ⇡ α)
    (fun α => QThm.mp (qarrowSelfCls α) (QL.t3_26 _ _)) φ

/-- ✱35·941 `⊢ : (∃R) . φ(ᗡ'R) . ≡ . (∃α) . φα` [✱35·931 . Transp], as ✱35·94; for two types see
    `check_star35_941_two_types`. -/
theorem q35_941 [Reducibility S] (φ : (V a → QF V) → QF V) :
    QThm S (iff (relEx fun R : V a → V a → QF V => descCls (ᗡ ʻ R) φ) (clsEx φ)) :=
  qexDescAny (fun R => q33_111 R) (fun R T => qcdomCongr R T) (fun α => α ⇡ α)
    (fun α => QThm.mp (QThm.mp (qarrowSelfCls α) (QL.t3_27 _ _)) (QL.t3_26 _ _)) φ

/-- ✱35·942 `⊢ : (∃R) . φ(C'R) . ≡ . (∃α) . φα` [✱35·932 . Transp], as ✱35·94. -/
theorem q35_942 [Reducibility S] (φ : (V a → QF V) → QF V) :
    QThm S (iff (relEx fun R : V a → V a → QF V => descCls (𝐂 ʻ R) φ) (clsEx φ)) :=
  qexDescAny (fun R => q33_112 R) (fun R T => qfldCongr R T) (fun α => α ⇡ α)
    (fun α => QThm.mp (QThm.mp (qarrowSelfCls α) (QL.t3_27 _ _)) (QL.t3_27 _ _)) φ

/-- ✱35·94 by PM's hint, "✱35·93 . Transp", for an extensional φ (`hφ`), as ✱35·93 is stated here. -/
theorem check_star35_94_transp [Reducibility S] (φ : (V a → QF V) → QF V) (hφ : ClsExt S φ) :
    QThm S (iff (relEx fun R : V a → V a → QF V => descCls (𝐃 ʻ R) φ) (clsEx φ)) :=
  qexDesc (fun R => q33_11 R) φ hφ (q35_93 _ (clsExt_neg hφ))                      -- ✱35·93 . Transp

/-- ✱35·941 by PM's hint, "✱35·931 . Transp", for an extensional φ. -/
theorem check_star35_941_transp [Reducibility S] (φ : (V a → QF V) → QF V) (hφ : ClsExt S φ) :
    QThm S (iff (relEx fun R : V a → V a → QF V => descCls (ᗡ ʻ R) φ) (clsEx φ)) :=
  qexDesc (fun R => q33_111 R) φ hφ (q35_931 _ (clsExt_neg hφ))                    -- ✱35·931 . Transp

/-- ✱35·942 by PM's hint, "✱35·932 . Transp", for an extensional φ. -/
theorem check_star35_942_transp [Reducibility S] (φ : (V a → QF V) → QF V) (hφ : ClsExt S φ) :
    QThm S (iff (relEx fun R : V a → V a → QF V => descCls (𝐂 ʻ R) φ) (clsEx φ)) :=
  qexDesc (fun R => q33_112 R) φ hφ (q35_932 _ (clsExt_neg hφ))                    -- ✱35·932 . Transp

/-- D'(α ↑ V) = α and ᗡ'(V ↑ α) = α, for the classes, V being of another type of which a term y is given (✱24·52): from
    ✱35·85 and ✱35·86. -/
theorem qdomArrowUniv [Reducibility S] (y : V b) (α : V a → QF V) :
    QThm S (clsEq (domCls (α ⇡ (𝐕 : V b → QF V))) α) :=
  QThm.mp (QThm.mp (q24_52 y) (q35_85 α 𝐕)) (qiffMp (qdescEqL (q33_11 _) α))
theorem qcdomUnivArrow [Reducibility S] (y : V b) (α : V a → QF V) :
    QThm S (clsEq (cdomCls ((𝐕 : V b → QF V) ⇡ α)) α) :=
  QThm.mp (QThm.mp (q24_52 y) (q35_86 𝐕 α)) (qiffMp (qdescEqL (q33_111 _) α))

/-- ✱35·93 for relations between terms of two types, given a term y of the second (as ✱24·52 is given one): α ↑ V,
    whose domain is α by ✱35·85, takes the place of α ↑ α. If there were nothing of the second type, the only D'R would
    be Λ. `q35_93` is for one type, and wants no term. -/
theorem check_star35_93_two_types [Reducibility S] (y : V b) (φ : (V a → QF V) → QF V) (hφ : ClsExt S φ) :
    QThm S (iff (relAll fun R : V a → V b → QF V => descCls (𝐃 ʻ R) φ) (clsAll φ)) :=
  qallDesc (fun R => q33_11 R) (fun R => q33_12 R) (fun R T => qdomCongr R T) (fun α => α ⇡ 𝐕) (qdomArrowUniv y) φ hφ

/-- ✱35·931 likewise, by V ↑ α and ✱35·86; `q35_931` is for one type, and wants no term. -/
theorem check_star35_931_two_types [Reducibility S] (y : V b) (φ : (V a → QF V) → QF V) (hφ : ClsExt S φ) :
    QThm S (iff (relAll fun R : V b → V a → QF V => descCls (ᗡ ʻ R) φ) (clsAll φ)) :=
  qallDesc (fun R => q33_111 R) (fun R => q33_121 R) (fun R T => qcdomCongr R T) (fun α => 𝐕 ⇡ α)
    (qcdomUnivArrow y) φ hφ

/-- ✱35·94 likewise; `q35_94` is for one type, and wants no term. -/
theorem check_star35_94_two_types [Reducibility S] (y : V b) (φ : (V a → QF V) → QF V) :
    QThm S (iff (relEx fun R : V a → V b → QF V => descCls (𝐃 ʻ R) φ) (clsEx φ)) :=
  qexDescAny (fun R => q33_11 R) (fun R T => qdomCongr R T) (fun α => α ⇡ 𝐕) (qdomArrowUniv y) φ

/-- ✱35·941 likewise; `q35_941` is for one type, and wants no term. -/
theorem check_star35_941_two_types [Reducibility S] (y : V b) (φ : (V a → QF V) → QF V) :
    QThm S (iff (relEx fun R : V b → V a → QF V => descCls (ᗡ ʻ R) φ) (clsEx φ)) :=
  qexDescAny (fun R => q33_111 R) (fun R T => qcdomCongr R T) (fun α => 𝐕 ⇡ α) (qcdomUnivArrow y) φ

/-! ## ✱35·93, ✱35·931 and ✱35·932 without the premise that φ is extensional -/

/-- What `(R) . φ(D'R) . ≡ . (α) . φα` says of φ, for D, ᗡ and C together: `⊢ :. (α) : (∃γ) . γ = α . φγ : ⊃ . (α) . φα`.
    For D'R is a class (`h`), and φ(D'R) is (∃γ) . γ = D'R . φγ (`qdescClsSome`), which is an instance of the
    hypothesis, at the class D'R (`qclsAllAtExt`). -/
theorem qallDescGives [Reducibility S] {Φ : (V a → V b → QF V) → (V c → QF V) → QF V} {K : (V a → V b → QF V) → V c → QF V}
    (h : ∀ R, QThm S (descCls (Φ R) fun γ => clsEq γ (K R))) (φ : (V c → QF V) → QF V)
    (h93 : QThm S (iff (relAll fun R => descCls (Φ R) φ) (clsAll φ))) :
    QThm S (imp (clsAll fun α => clsEx fun γ => QF.and (clsEq γ α) (φ γ)) (clsAll φ)) :=
  qsyl (q10_11_21 fun η => qsyl
      (qclsAllAtExt (fun α => clsEx fun γ => QF.and (clsEq γ α) (φ γ))
        (clsExpr_ext (.ex fun θ => .and (.clsEq_right (pf θ)) (.const _))) (K (pf2 η)))
      (qiffMpr (qdescClsSome (h (pf2 η)) φ)))
    (qiffMp h93)

/-- An expression of a class of individuals that is not extensional, at the variables of `tagModel`
    (PM/Models/Finite.lean): of the class that a predicative function f!ẑ determines it says g!(f!ẑ), the predicative
    g being true of the functions whose tag is `false`. It is asked only at classes so given; elsewhere it is "φ". -/
def tagExpr (α : tagModel.den .ind → QF tagModel.den) : QF tagModel.den :=
  match α () with
  | .app1 f _ => .app1 (a := Ty.pred1 _) (k := 0) (tagModel.lam1 fun f => !f.2) f
  | .atom .. | .app2 .. | .neg _ | .or .. | .all _ => .atom "φ" []

/-- What `qallDescGives` derives is false in `tagModel` for `tagExpr`: each class of individuals is determined by a
    function with either tag, so that (α) : (∃γ) . γ = α . φγ is true and (α) . φα false. -/
theorem not_qthm_tagExpr (S : Sys tagModel.den) :
    ¬ QThm S (imp (clsAll fun α => clsEx fun γ => QF.and (clsEq γ α) (tagExpr γ)) (clsAll tagExpr)) :=
  not_qthm_of_countermodel tagModel rfl

/-- A theorem of S is one of S with ✱12·1 and ✱12·11 added. -/
theorem qthm_withRed {S : Sys V} {p : QF V} (h : QThm S p) : QThm ⟨S.compr, true, S.style⟩ p :=
  QThm.mono (S := S) (S' := ⟨S.compr, true, S.style⟩) (fun x => x) (fun _ => rfl) (fun _ x => x) (fun _ x => x) h

/-- ✱35·93 as printed is not a theorem for every Lean expression φ of a class, in any system: without its premise
    `hφ` it would give (α) . φα from (α) : (∃γ) . γ = α . φγ (`qallDescGives`), which fails for `tagExpr`. The premise is
    used for one half, `(R) . φ(D'R) . ⊃ . (α) . φα`; part (1) of the Dem. does without it (`qallDesc`). -/
theorem not_qthm_star35_93_without_ext {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (φ : (V .ind → QF V) → QF V),
      QThm (S V) (iff (relAll fun R : V .ind → V .ind → QF V => descCls (𝐃 ʻ R) φ) (clsAll φ)) := fun h =>
  haveI : Reducibility (⟨(S tagModel.den).compr, true, (S tagModel.den).style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr _ (qallDescGives (fun R => q33_11 R) tagExpr (qthm_withRed (h _ tagExpr)))

/-- The same for ✱35·931. -/
theorem not_qthm_star35_931_without_ext {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (φ : (V .ind → QF V) → QF V),
      QThm (S V) (iff (relAll fun R : V .ind → V .ind → QF V => descCls (ᗡ ʻ R) φ) (clsAll φ)) := fun h =>
  haveI : Reducibility (⟨(S tagModel.den).compr, true, (S tagModel.den).style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr _ (qallDescGives (fun R => q33_111 R) tagExpr (qthm_withRed (h _ tagExpr)))

/-- The same for ✱35·932. -/
theorem not_qthm_star35_932_without_ext {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (φ : (V .ind → QF V) → QF V),
      QThm (S V) (iff (relAll fun R : V .ind → V .ind → QF V => descCls (𝐂 ʻ R) φ) (clsAll φ)) := fun h =>
  haveI : Reducibility (⟨(S tagModel.den).compr, true, (S tagModel.den).style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr _ (qallDescGives (fun R => q33_112 R) tagExpr (qthm_withRed (h _ tagExpr)))

end PM

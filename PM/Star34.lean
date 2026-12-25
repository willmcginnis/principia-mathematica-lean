import PM.Star33
/-!
  ✱34: the relative product of two relations (1910 print, pp. 269–277; summary p. 269, numbered items
  pp. 270–277). The print has 57 numbered items: the definitions ✱34·01, ✱34·02, ✱34·03 and ✱34·22 (p. 270) and
  53 propositions, ✱34·1 to ✱34·85. All 53 are proved here, ✱34·12 with S⃗'z where the print has S⃗'x (below).

  "The relative product of two relations R and S is the relation which holds between x and z when there is an
  intermediate term y such that x has the relation R to y and y has the relation S to z" (p. 269):
    ✱34·01  R | S = x̂ẑ{(∃y) . xRy . ySz}   Df   (`QF.relProd R S`, `R ❘ S`)
    ✱34·02  R² = R | R                     Df   (`QF.relSq R`, `R²`)
    ✱34·03  R³ = R² | R                    Df   (`QF.relCube R`, `R³`)
    ✱34·22  P | Q | R = (P | Q) | R        Df   (`QF.relProd3 P Q R`, `P ❘ Q ❘ R`)
  Each is a macro whose value is a relation, a formula with two holes, as in PM/Star23.lean. ✱34·01 "is only
  significant when ᗡ'R and D'S belong to the same type" (p. 269): here R is `V a → V b → QF V`, S is
  `V b → V c → QF V`, and R | S is `V a → V c → QF V`. R² and R³ take a relation whose terms are of one type, and so
  does C'R (PM/Star33.lean): C'(P | Q) in ✱34·37 takes P and Q between the same two types in opposite orders.

  Scope. In R | S = (Cnv'R̆) | S (✱34·202) the description Cnv'R̆ has the identity as its scope, the smallest printed
  proposition in which it occurs (p. 246), since (Cnv'R̆) | S is a relation and not a proposition; so also in ✱34·203
  and ✱34·63, as in ✱31·14 (PM/Star31.lean's header). For these three another reading is proved too, in which ✱34·01
  (and ✱34·02) is eliminated first: each description inside the relative product then has as its scope the
  x(Cnv'R̆)y, or the like, that it occurs in, and in ✱34·63 the description on the left keeps the identity as its
  scope (`check_star34_202_inner_scope` and the two like it). ᗡ'P and D'Q in ∃!(ᗡ'P ∩ D'Q) and in ᗡ'P ∩ D'Q = Λ, and
  D'(P | Q) and D'P in D'(P | Q) ⊂ D'P, have the whole of that proposition as their scope, as in PM/Star33.lean, and
  R⃖'x and R⃖'y in R⃖'x = R⃖'y the identity (PM/Star32.lean).

  Products and sums of more than two terms are grouped from the left (✱4·34; ✱23·71 for ⊍): `xRz . zRw . wRy` in
  ✱34·51, `R² ⊍ R | S ⊍ S | R ⊍ S²` in ✱34·62, the three factors of ✱34·56, and the hypotheses of ✱34·361, ✱34·83, ✱34·84
  and ✱34·841. In lines of a proof the grouping is that of the proposition used. `R = R² = R | R̆` in ✱34·8 is
  `R = R² . R² = R | R̆`.

  Statements and Dem. lines were read from the page images of a scan of the 1910 print (pp. 269–277) and compared with
  the Gutenberg #78050 transcription. The statements here follow the print where the two differ: in ✱34·34 the
  transcription drops the bar of P | Q, and in ✱34·7 and ✱34·701 the inverted comma of Cnv'. In the print itself:
  - ✱34·12 has S⃗'x in the braces of x̂ẑ{∃!(R⃖'x ∩ S⃗'x)}, where ✱34·11, which its hint cites, has S⃗'z; the
    statement here has S⃗'z.
  - ✱34·301 and ✱34·32 (twice) have Λ without the dot of Λ̇ (✱25·02) for the null relation, and so has the last line of
    ✱34·302's Dem.; Λ̇ is what is written here. The Errata page bound into Vol I corrects Λ to Λ̇ on p. 218 and adds that,
    "owing to brittleness of the type, the same error is liable to occur elsewhere".
  - ✱34·6: the fourth line of the Dem. has `(∃z) . xRz . zSy`. Whitehead and Russell's own "Additional Errata to
    Volume I" (Vol II, 1912, p. [viii]) correct its first S to R, which is followed here, as in the transcription.
  - Citations: ✱34·34 cites ✱10·41 for a step on a product, ✱34·37 cites ✱33·161 where ✱33·16 is used here, and ✱34·51
    cites ✱11·2 for a step on (∃z, w); line (2) of ✱34·36's Dem. ends in ᗡ'P where the statement has ᗡ'Q. The
    docstrings say what is used. Neither the Errata page bound into Vol I nor the "Additional Errata" in Vol II has
    an entry for these places or for ✱34·12.

  Each proof is written from PM's Dem., with differences that its docstring describes in part (✱34·73, for example, takes PM's identities
  from the other end), or, where PM gives only a bracketed hint, is built from the hint, not always in its order; the comments give PM's
  lines and hints. For "Similar proof" (✱34·203, ✱34·24, ✱34·26, ✱34·28, ✱34·703) the proof followed is that of the proposition before,
  named in the docstring, and for "Proof as in ✱34·35" (✱34·351) that of ✱34·35. A step that PM takes on D'R, ᗡ'R, C'R or R⃖'x as on a
  class is made by putting the class for the description (`qdescClsAt` and the lemmas after it, PM/Star32.lean and PM/Star33.lean).
  `data/star34_ledger.json` records, per proposition, which cited propositions are used, which are not and what stands in their place, and
  which further ones the proof uses. Steps done silently are those of PM/Star11.lean's header and of PM/Star14.lean's.

  Names: `q34_1` is ✱34·1, and so on. P, Q, R, S are relations, as in PM; the system of rules is `S`, so PM's
  relation S is `S'` in Lean statements, and PM's R' is `R'`.
-/
namespace PM
open QF

namespace QF
variable {V : Ty → Type}
/-- ✱34·01 `R | S = x̂ẑ{(∃y) . xRy . ySz}` Df: the relative product. "This definition is only significant when
    ᗡ'R and D'S belong to the same type" (p. 269): the type `b` of y. -/
@[reducible] def relProd {a b c : Ty} (R : V a → V b → QF V) (S' : V b → V c → QF V) : V a → V c → QF V :=
  fun x z => ex fun y => QF.and (relHolds x R y) (relHolds y S' z)
/-- ✱34·02 `R² = R | R` Df -/
@[reducible] def relSq {a : Ty} (R : V a → V a → QF V) : V a → V a → QF V := relProd R R
/-- ✱34·03 `R³ = R² | R` Df -/
@[reducible] def relCube {a : Ty} (R : V a → V a → QF V) : V a → V a → QF V := relProd (relSq R) R
/-- ✱34·22 `P | Q | R = (P | Q) | R` Df: "merely for the avoidance of brackets" (p. 270). -/
@[reducible] def relProd3 {a b c d : Ty} (P : V a → V b → QF V) (Q : V b → V c → QF V) (R : V c → V d → QF V) :
    V a → V d → QF V :=
  relProd (relProd P Q) R
end QF

/-! PM's signs for the definitions (scoped to `PM`). Each unfolds to the macro it names. -/
/-- `R ❘ S`: `relProd R S` (✱34·01). The sign is U+2758, for PM's upright bar: the bar of the keyboard is Lean's
    own. It binds more closely than ∩̇ and ⊍. For ⊍ PM writes so too: `P | Q ⊍ P | R` for (P | Q) ⊍ (P | R)
    (p. 271). -/
scoped infixl:75 " ❘ " => QF.relProd
/-- `R²`: `relSq R` (✱34·02). -/
scoped postfix:max "²" => QF.relSq
/-- `R³`: `relCube R` (✱34·03). -/
scoped postfix:max "³" => QF.relCube

variable {V : Ty → Type} {S : Sys V} {a b c d : Ty}

/-! Checks of the notation: each statement is the definition it names. -/
theorem check_notation_relProd (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    (R ❘ S') = fun x z => ex fun y => QF.and (relHolds x R y) (relHolds y S' z) := rfl
theorem check_notation_relSq (R : V a → V a → QF V) : R² = R ❘ R := rfl
theorem check_notation_relCube (R : V a → V a → QF V) : R³ = R² ❘ R := rfl
theorem check_notation_relProd3 (P : V a → V b → QF V) (Q : V b → V c → QF V) (R : V c → V d → QF V) :
    (P ❘ Q ❘ R) = relProd3 P Q R := rfl

/-! ## Further steps, each listed in the ledger where used -/

/-- "(1) . ✱11·11 . ✱21·43 . ⊃ ⊢ . Prop" for an identity whose first member is Cnv'M: from
    `⊢ : x(Cnv'M)y . ≡ . xRy` for all x, y, `⊢ . Cnv'M = R`. ✱21·43 is used for M̆ (`qrelEqI`), put for Cnv'M in the
    premise and in the conclusion by `qcnvAtRel` (✱31·12 with ✱21·57). -/
theorem qcnvEqI [Reducibility S] {M : V a → V b → QF V} {R : V b → V a → QF V}
    (h : ∀ x y, QThm S (iff (descRel (Cnv ʻ M) fun T => relHolds x T y) (relHolds x R y))) :
    QThm S (descRel (Cnv ʻ M) fun T => relEq T R) :=
  QThm.mp (qrelEqI fun x y => qiffTrans (qiffSymm (qcnvAtRel M _)) (h x y)) (qiffMpr (qcnvAtRel M _))

/-- The same for an identity with Cnv'P inside the second member, F(Cnv'P), F an expression whose value is a
    relation, x{F(T)}y being an expression of T that `RelExpr` generates: from `⊢ : xRy . ≡ . x{F(Cnv'P)}y`
    for all x, y, `⊢ . R = F(Cnv'P)`. The scope of Cnv'P is x{F(Cnv'P)}y in the premise and the identity in
    the conclusion. P̆ is put for Cnv'P by `qcnvAt`. -/
theorem qcnvEqR [Reducibility S] {P : V a → V b → QF V} {R : V c → V d → QF V}
    (F : (V b → V a → QF V) → V c → V d → QF V) (hF : ∀ x y, RelExpr fun T => F T x y)
    (h : ∀ x y, QThm S (iff (relHolds x R y) (descRel (Cnv ʻ P) fun T => relHolds x (F T) y))) :
    QThm S (descRel (Cnv ʻ P) fun T => relEq R (F T)) :=
  QThm.mp (qrelEqI fun x y => qiffTrans (h x y)
      (qcnvAt P (fun T => relHolds x (F T) y) (relExpr_ext (.relOf hF fun _ => .const _))))
    (qiffMpr (qcnvAt P (fun T => relEq R (F T))
      (relExpr_ext (.ex fun _ => .and (.const _) (.relOf hF fun _ => .const _)))))

/-- A product of two products with its two middle factors exchanged: `⊢ : p . q . r . s . ≡ . p . r . q . s`
    (✱4·3 under ✱4·32). -/
theorem qandMid (p q r s : QF V) :
    QThm S (iff (QF.and (QF.and p q) (QF.and r s)) (QF.and (QF.and p r) (QF.and q s))) :=
  qiffTrans (QL.t4_32 _ _ _) (qiffTrans (qandCongrR p (qandPerm q r s)) (qiffSymm (QL.t4_32 _ _ _)))

/-- Fact (✱3·45) for the second factor: `⊢ :. q ⊃ r . ⊃ : p . q . ⊃ . p . r` (✱3·45 with ✱4·3 for both members). -/
theorem qfactL (p q r : QF V) : QThm S (imp (imp q r) (imp (QF.and p q) (QF.and p r))) :=
  qsyl (QL.t3_45 q r p) (qiffMp (qimpIffCongr (QL.t4_3 _ _) (QL.t4_3 _ _)))

/-! ### Descriptions of classes: the further steps

  Φ and Φ' are conditions of descriptions of classes, and φ and φ' the classes they are shown to be, as in
  PM/Star32.lean and PM/Star33.lean. -/

section Desc
variable {Φ Φ' : (V a → QF V) → QF V} {φ φ' : V a → QF V}

/-- ∃!(ιγ)(Φγ) ∩ (ιδ)(Φ'δ) with the classes put for the descriptions (`qdescClsAt2`). -/
theorem qdescInterNonemptyAt [Reducibility S] (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (h' : QThm S (descCls Φ' fun γ => clsEq γ φ')) :
    QThm S (iff (descCls Φ fun γ => descCls Φ' fun δ => clsNonempty (γ ∩ δ)) (clsNonempty (φ ∩ φ'))) :=
  qdescClsAt2 h h' (fun γ δ => clsNonempty (γ ∩ δ))
    (fun _ => clsExpr_ext (.ex fun _ => .clsOf (fun _ => by cls_expr) fun _ => .const _))
    (fun _ => clsExpr_ext (.ex fun _ => .clsOf (fun _ => by cls_expr) fun _ => .const _))

/-- ✱24·5 for the product of two descriptions: `(∃y) . y ∈ (ιγ)(Φγ) ∩ (ιδ)(Φ'δ) . ≡ . ∃!(ιγ)(Φγ) ∩ (ιδ)(Φ'δ)`. On the
    left the scope of both is y ∈ (ιγ)(Φγ) ∩ (ιδ)(Φ'δ), on the right the whole proposition. -/
theorem qdescInterNonempty [Reducibility S] (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (h' : QThm S (descCls Φ' fun γ => clsEq γ φ')) :
    QThm S (iff (ex fun y => descCls Φ fun γ => descCls Φ' fun δ => y ∈ γ ∩ δ)
      (descCls Φ fun γ => descCls Φ' fun δ => clsNonempty (γ ∩ δ))) :=
  qiffTrans (q10_11_281 fun y => qdescOpMem (· ∩ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr) h h' y)
    (qiffTrans (qiffSymm (q24_5 _)) (qiffSymm (qdescInterNonemptyAt h h')))

/-- ✱24·51 for the product of two descriptions, each shown to be a class (`h`, `h'`):
    `(ιγ)(Φγ) ∩ (ιδ)(Φ'δ) = Λ . ≡ . ∼∃!(ιγ)(Φγ) ∩ (ιδ)(Φ'δ)`. On the right the scope of both is
    ∃!(ιγ)(Φγ) ∩ (ιδ)(Φ'δ), inside the ∼. -/
theorem qdescInterNullIff [Reducibility S] (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (h' : QThm S (descCls Φ' fun γ => clsEq γ φ')) :
    QThm S (iff (descCls Φ fun γ => descCls Φ' fun δ => clsEq (γ ∩ δ) Λ)
      (.neg (descCls Φ fun γ => descCls Φ' fun δ => clsNonempty (γ ∩ δ)))) :=
  qiffTrans (qdescInterNull h h')
    (qiffTrans (qiffSymm (q24_51 _)) (qiffNeg (qiffSymm (qdescInterNonemptyAt h h'))))

/-- ∃!(α ∩ β) with the factors exchanged (✱22·51, with ✱20·18 for ∃!α). -/
theorem qnonemptyInterComm [Reducibility S] (α β : V a → QF V) :
    QThm S (iff (clsNonempty (α ∩ β)) (clsNonempty (β ∩ α))) :=
  QThm.mp (q22_51 α β) (qcls20_18 (fun γ => clsNonempty γ) (clsExpr_ext (.ex fun x => .clsMem x)) _ _)

/-- An inclusion of one description in the sum of two, with the classes put for the descriptions. -/
theorem qdescSubsetUnionAt [Reducibility S] {Φ'' : (V a → QF V) → QF V} {φ'' : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (h' : QThm S (descCls Φ' fun γ => clsEq γ φ'))
    (h'' : QThm S (descCls Φ'' fun γ => clsEq γ φ'')) :
    QThm S (iff (descCls Φ fun γ => descCls Φ' fun α => descCls Φ'' fun β => γ ⊂ α ∪ β) (φ ⊂ φ' ∪ φ'')) :=
  qdescClsAt3 h h' h'' (fun γ α β => γ ⊂ α ∪ β) (fun _ _ => clsExpr_ext (.clsSubset_left _))
    (fun _ _ => clsExpr_ext (.all fun _ => .or (.neg (.const _)) (.clsOf (fun _ => by cls_expr) fun _ => .const _)))
    (fun _ _ => clsExpr_ext (.all fun _ => .or (.neg (.const _)) (.clsOf (fun _ => by cls_expr) fun _ => .const _)))
end Desc

/-- Line (1) of ✱33·24's Dem., `⊢ : ∃!D'R . ≡ . ∃̇!R`, for a relation R whose terms may be of two types: ✱33·24
    contains C'R, and so is stated for one type (PM/Star33.lean). The steps are that line's: ✱33·13, ✱25·5. -/
theorem qdomNonempty [Reducibility S] (R : V a → V b → QF V) :
    QThm S (iff (descCls (𝐃 ʻ R) fun α => clsNonempty α) (relNonempty R)) :=
  qiffTrans (qdescNonempty (q33_11 R)) (qiffTrans (q10_11_281 fun x => q33_13 R x) (qiffSymm (q25_5 R)))
/-- Line (2), `⊢ : ∃!ᗡ'R . ≡ . ∃̇!R`, in the same way: ✱33·131, ✱11·23, ✱25·5. -/
theorem qcdomNonempty [Reducibility S] (R : V a → V b → QF V) :
    QThm S (iff (descCls (ᗡ ʻ R) fun β => clsNonempty β) (relNonempty R)) :=
  qiffTrans (qdescNonempty (q33_111 R))
    (qiffTrans (q10_11_281 fun y => q33_131 R y) (qiffTrans (q11_23 _) (qiffSymm (q25_5 R))))
/-- `⊢ . D'R ⊂ C'R`, `⊢ . ᗡ'R ⊂ C'R` (✱33·161) with the classes put for the descriptions. -/
theorem qdomFld [Reducibility S] (R : V a → V a → QF V) : QThm S (domCls R ⊂ fldCls R) :=
  QThm.mp (QThm.mp (q33_161 R) (QL.t3_26 _ _)) (qiffMp (qdescSubsetAt (q33_11 R) (q33_112 R)))
/-- The same for ᗡ'R. -/
theorem qcdomFld [Reducibility S] (R : V a → V a → QF V) : QThm S (cdomCls R ⊂ fldCls R) :=
  QThm.mp (QThm.mp (q33_161 R) (QL.t3_27 _ _)) (qiffMp (qdescSubsetAt (q33_111 R) (q33_112 R)))

/-! ## ✱34·1–✱34·21 -/

/-- ✱34·1 `⊢ : x(R | S)z . ≡ . (∃y) . xRy . ySz` [✱21·3 . (✱34·01)] -/
theorem q34_1 [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) (x : V a) (z : V c) :
    QThm S (iff (relHolds x (R ❘ S') z) (ex fun y => QF.and (relHolds x R y) (relHolds y S' z))) :=
  q21_3 (R ❘ S') x z                                                              -- ✱21·3 . (✱34·01)

/-- ✱34·11 `⊢ : x(R | S)z . ≡ . ∃!(R⃖'x ∩ S⃗'z)`, R⃖'x and S⃗'z with the scope ∃!(R⃖'x ∩ S⃗'z). PM's Dem., line by line. In
    its first line each description has as its scope the factor it occurs in, in the second y ∈ R⃖'x ∩ S⃗'z, and in the
    third ∃!(R⃖'x ∩ S⃗'z): the changes are made by putting ŷ(xRy) and ŷ(ySz) for them (`qdescInter`,
    `qdescInterNonempty`). -/
theorem q34_11 [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) (x : V a) (z : V c) :
    QThm S (iff (relHolds x (R ❘ S') z)
      (descCls (R⃖ ʻ x) fun γ => descCls (S'⃗ ʻ z) fun δ => clsNonempty (γ ∩ δ))) :=
  calc relHolds x (R ❘ S') z
      ≡ ex (fun y => QF.and (relHolds x R y) (relHolds y S' z)) := q34_1 R S' x z    -- ✱34·1
    _ ≡ ex (fun y => QF.and (descCls (R⃖ ʻ x) fun γ => y ∈ γ) (descCls (S'⃗ ʻ z) fun δ => y ∈ δ)) :=
        q10_11_281 fun y => qandIffCongr (qiffSymm (q32_181 R x y)) (qiffSymm (q32_18 S' y z))  -- ✱32·18·181
    _ ≡ ex (fun y => descCls (R⃖ ʻ x) fun γ => descCls (S'⃗ ʻ z) fun δ => y ∈ γ ∩ δ) :=
        q10_11_281 fun y => qiffSymm (qdescInter (q32_131 R x) (q32_13 S' z) y)    -- [✱22·33]
    _ ≡ descCls (R⃖ ʻ x) (fun γ => descCls (S'⃗ ʻ z) fun δ => clsNonempty (γ ∩ δ)) :=
        qdescInterNonempty (q32_131 R x) (q32_13 S' z)                            -- [✱24·5]

/-- ✱34·12 `⊢ . R | S = x̂ẑ{∃!(R⃖'x ∩ S⃗'z)}` [✱21·33 . ✱34·11]. The print has S⃗'x for S⃗'z (p. 270; the transcription
    follows it). z is what ✱34·11, cited in the hint, gives, and with S⃗'x the braces do not contain z; the statement
    here has z. -/
theorem q34_12 [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    QThm S (relEq (R ❘ S') fun x z => descCls (R⃖ ʻ x) fun γ => descCls (S'⃗ ʻ z) fun δ => clsNonempty (γ ∩ δ)) :=
  QThm.mp (q11_11 fun x z => q34_11 R S' x z) (qiffMpr (q21_33 _ _))                -- ✱21·33 . ✱34·11

/-- ✱34·2 `⊢ . Cnv'(R | S) = S̆ | R̆`, Cnv'(R | S) having the identity as its scope. PM's Dem., line by line; the
    third cites ✱31·11 (p. 270; the transcription has ✱34·11 there). ✱34·1 for S̆ | R̆ has the factors in the
    other order (✱4·3, under (∃y)). -/
theorem q34_2 [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    QThm S (descRel (Cnv ʻ (R ❘ S')) fun T => relEq T (S'̆ ❘ R̆)) :=
  qcnvEqI fun x z =>                                                              -- (1).✱11·11.✱21·43
    calc descRel (Cnv ʻ (R ❘ S')) (fun T => relHolds x T z)
        ≡ relHolds z (R ❘ S') x := q31_131 _ x z                                   -- ✱31·131
      _ ≡ ex (fun y => QF.and (relHolds z R y) (relHolds y S' x)) := q34_1 R S' z x  -- [✱34·1]
      _ ≡ ex (fun y => QF.and (relHolds y R̆ z) (relHolds x S'̆ y)) :=
          q10_11_281 fun y => qandIffCongr (qiffSymm (q31_11 R y z)) (qiffSymm (q31_11 S' x y))  -- [✱31·11]
      _ ≡ relHolds x (S'̆ ❘ R̆) z :=
          qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _) (qiffSymm (q34_1 S'̆ R̆ x z))  -- [✱34·1] (1)

/-- (1) of ✱34·202's Dem.: `✱31·131 . ⊃ ⊢ : x(Cnv'R̆)y . ySz . ≡ . yR̆x . ySz . [✱31·11] ≡ . xRy . ySz`, Cnv'R̆ having the
    scope x(Cnv'R̆)y. -/
theorem qcnvProdStepL [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) (x : V a) (y : V b) (z : V c) :
    QThm S (iff (QF.and (descRel (Cnv ʻ R̆) fun T => relHolds x T y) (relHolds y S' z))
      (QF.and (relHolds x R y) (relHolds y S' z))) :=
  calc QF.and (descRel (Cnv ʻ R̆) fun T => relHolds x T y) (relHolds y S' z)
      ≡ QF.and (relHolds y R̆ x) (relHolds y S' z) := qandCongrL _ (q31_131 R̆ x y)  -- ✱31·131
    _ ≡ QF.and (relHolds x R y) (relHolds y S' z) := qandCongrL _ (q31_11 R y x)  -- [✱31·11] (1)

/-- ✱34·202 `⊢ . R | S = (Cnv'R̆) | S`, Cnv'R̆ having the identity as its scope ((Cnv'R̆) | S is a relation, not a
    proposition: PM/Star31.lean's header on ✱31·14). PM's Dem.: (1) is `qcnvProdStepL`; `(1) . ✱10·11·281 . ✱34·1 . ⊃ ⊢ :
    x{(Cnv'R̆) | S}z . ≡ . x(R | S)z` (2); `(2) . ✱11·11 . ✱21·43 . ⊃ ⊢ . Prop`. In (2) the scope of Cnv'R̆ is
    x{(Cnv'R̆) | S}z, and in (1) it is x(Cnv'R̆)y: the change is made by putting R̆̆ for Cnv'R̆ (`qcnvAt`,
    `qcnvAtRel`: ✱31·12 with ✱21·57). -/
theorem q34_202 [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    QThm S (descRel (Cnv ʻ R̆) fun T => relEq (R ❘ S') (T ❘ S')) :=
  have h2 : ∀ x z, QThm S (iff (descRel (Cnv ʻ R̆) fun T => relHolds x (T ❘ S') z) (relHolds x (R ❘ S') z)) :=
    fun x z =>
    calc descRel (Cnv ʻ R̆) (fun T => relHolds x (T ❘ S') z)
        ≡ relHolds x (R̆̆ ❘ S') z :=
          qcnvAt R̆ (fun T => relHolds x (T ❘ S') z) (relExpr_ext (by rel_expr))
      _ ≡ ex (fun y => QF.and (relHolds x R̆̆ y) (relHolds y S' z)) := q34_1 R̆̆ S' x z  -- ✱34·1
      _ ≡ ex (fun y => QF.and (descRel (Cnv ʻ R̆) fun T => relHolds x T y) (relHolds y S' z)) :=
          q10_11_281 fun y => qandCongrL _ (qiffSymm (qcnvAtRel R̆ _))
      _ ≡ ex (fun y => QF.and (relHolds x R y) (relHolds y S' z)) :=
          q10_11_281 fun y => qcnvProdStepL R S' x y z                                -- (1).✱10·11·281
      _ ≡ relHolds x (R ❘ S') z := qiffSymm (q34_1 R S' x z)                       -- ✱34·1 (2)
  qcnvEqR (fun T => T ❘ S') (fun _ _ => by rel_expr) fun x z => qiffSymm (h2 x z)  -- (2).✱11·11.✱21·43

/-- ✱34·202 with (✱34·01) used before the description is eliminated: Cnv'R̆ has the scope x(Cnv'R̆)y in
    R | S = x̂ẑ{(∃y) . x(Cnv'R̆)y . ySz}. This expands ✱34·01 before assigning the scopes p. 246 describes; the numbered
    theorem assigns them first (the file header). -/
theorem check_star34_202_inner_scope [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    QThm S (relEq (R ❘ S') fun x z =>
      ex fun y => QF.and (descRel (Cnv ʻ R̆) fun T => relHolds x T y) (relHolds y S' z)) :=
  QThm.mp (q11_11 fun x z => q10_11_281 fun y => qiffSymm (qcnvProdStepL R S' x y z)) (qiffMp (q21_15 _ _))

/-- (1) of ✱34·203's proof: `⊢ : xRy . y(Cnv'S̆)z . ≡ . xRy . zS̆y . ≡ . xRy . ySz`, as `qcnvProdStepL`. -/
theorem qcnvProdStepR [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) (x : V a) (y : V b) (z : V c) :
    QThm S (iff (QF.and (relHolds x R y) (descRel (Cnv ʻ S'̆) fun T => relHolds y T z))
      (QF.and (relHolds x R y) (relHolds y S' z))) :=
  calc QF.and (relHolds x R y) (descRel (Cnv ʻ S'̆) fun T => relHolds y T z)
      ≡ QF.and (relHolds x R y) (relHolds z S'̆ y) := qandCongrR _ (q31_131 S'̆ y z)  -- ✱31·131
    _ ≡ QF.and (relHolds x R y) (relHolds y S' z) := qandCongrR _ (q31_11 S' z y)  -- [✱31·11] (1)

/-- ✱34·203 `⊢ . R | S = R | (Cnv'S̆)` [Similar proof]: ✱34·202's, with the second factor for the first. The scope is
    ✱34·202's. -/
theorem q34_203 [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    QThm S (descRel (Cnv ʻ S'̆) fun T => relEq (R ❘ S') (R ❘ T)) :=
  have h2 : ∀ x z, QThm S (iff (descRel (Cnv ʻ S'̆) fun T => relHolds x (R ❘ T) z) (relHolds x (R ❘ S') z)) :=
    fun x z =>
    calc descRel (Cnv ʻ S'̆) (fun T => relHolds x (R ❘ T) z)
        ≡ relHolds x (R ❘ S'̆̆) z :=
          qcnvAt S'̆ (fun T => relHolds x (R ❘ T) z) (relExpr_ext (by rel_expr))
      _ ≡ ex (fun y => QF.and (relHolds x R y) (relHolds y S'̆̆ z)) := q34_1 R S'̆̆ x z  -- ✱34·1
      _ ≡ ex (fun y => QF.and (relHolds x R y) (descRel (Cnv ʻ S'̆) fun T => relHolds y T z)) :=
          q10_11_281 fun y => qandCongrR _ (qiffSymm (qcnvAtRel S'̆ _))
      _ ≡ ex (fun y => QF.and (relHolds x R y) (relHolds y S' z)) :=
          q10_11_281 fun y => qcnvProdStepR R S' x y z                                -- (1).✱10·11·281
      _ ≡ relHolds x (R ❘ S') z := qiffSymm (q34_1 R S' x z)                       -- ✱34·1 (2)
  qcnvEqR (fun T => R ❘ T) (fun _ _ => by rel_expr) fun x z => qiffSymm (h2 x z)  -- (2).✱11·11.✱21·43

/-- ✱34·203 with the other reading of the scope, as `check_star34_202_inner_scope`. -/
theorem check_star34_203_inner_scope [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) :
    QThm S (relEq (R ❘ S') fun x z =>
      ex fun y => QF.and (relHolds x R y) (descRel (Cnv ʻ S'̆) fun T => relHolds y T z)) :=
  QThm.mp (q11_11 fun x z => q10_11_281 fun y => qiffSymm (qcnvProdStepR R S' x y z)) (qiffMp (q21_15 _ _))

/-- ✱34·21 `⊢ . (P | Q) | R = P | (Q | R)`: "the relative product obeys the associative law" (p. 269). PM's Dem., line
    by line. ✱34·1 acts on a factor under the quantifier (✱4·36, with ✱4·3 for the second); ✱11·6 is used for the
    product yQz . xPy, and gives (∃z) . yQz . zRw : xPy (✱4·3 before and after it). -/
theorem q34_21 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) (R : V c → V d → QF V) :
    QThm S (relEq ((P ❘ Q) ❘ R) (P ❘ (Q ❘ R))) :=
  have h1 : ∀ x w, QThm S (iff (ex fun z => QF.and (relHolds x (P ❘ Q) z) (relHolds z R w))
      (ex fun y => QF.and (relHolds x P y) (relHolds y (Q ❘ R) w))) := fun x w =>
    calc ex (fun z => QF.and (relHolds x (P ❘ Q) z) (relHolds z R w))
        ≡ ex (fun z => QF.and (ex fun y => QF.and (relHolds x P y) (relHolds y Q z)) (relHolds z R w)) :=
          q10_11_281 fun z => qandCongrL _ (q34_1 P Q x z)                        -- ✱34·1.✱10·281
      _ ≡ ex (fun y => QF.and (relHolds x P y) (ex fun z => QF.and (relHolds y Q z) (relHolds z R w))) :=
          qiffTrans (q10_11_281 fun _ => qandCongrL _ (q10_11_281 fun _ => QL.t4_3 _ _))
            (qiffTrans (q11_6 (fun z y => relHolds y Q z) (fun y => relHolds x P y) fun z => relHolds z R w)
              (q10_11_281 fun _ => QL.t4_3 _ _))                                  -- [✱11·6]
      _ ≡ ex (fun y => QF.and (relHolds x P y) (relHolds y (Q ❘ R) w)) :=
          q10_11_281 fun y => qandCongrR _ (qiffSymm (q34_1 Q R y w))             -- [✱34·1.✱10·281] (1)
  qrelEqI fun x w => qiffTrans (q34_1 (P ❘ Q) R x w)                               -- (1).✱11·11.✱34·1.✱21·43
    (qiffTrans (h1 x w) (qiffSymm (q34_1 P (Q ❘ R) x w)))

/-! ## ✱34·23–✱34·29 -/

/-- ✱34·23 `⊢ . P | (Q ∩̇ R) ⪽ (P | Q) ∩̇ (P | R)`. PM's Dem., line by line. The product xPz . zQy . zRy is grouped from
    the right, as ✱23·33 gives it. For ✱10·5 it is first written xPz . zQy : xPz . zRy (✱3·26 and ✱3·27 on the second
    factor, joined by Comp, ✱3·43), under (∃z) by ✱10·11·28. -/
theorem q34_23 [Reducibility S] (P : V a → V b → QF V) (Q R : V b → V c → QF V) :
    QThm S (P ❘ (Q ∩̇ R) ⪽ (P ❘ Q) ∩̇ (P ❘ R)) :=
  q11_11 fun x y =>                                                               -- (1).✱11·11
    calc relHolds x (P ❘ (Q ∩̇ R)) y
        ≡ ex (fun z => QF.and (relHolds x P z) (relHolds z (Q ∩̇ R) y)) := q34_1 P (Q ∩̇ R) x y  -- ✱34·1
      _ ≡ ex (fun z => QF.and (relHolds x P z) (QF.and (relHolds z Q y) (relHolds z R y))) :=
          q10_11_281 fun z => qandCongrR _ (q23_33 Q R z y)                       -- [✱23·33]
      _ ⊃ QF.and (ex fun z => QF.and (relHolds x P z) (relHolds z Q y))
            (ex fun z => QF.and (relHolds x P z) (relHolds z R y)) :=
          qsyl (q10_11_28 fun _ => qcomp (qandR (QL.t3_26 _ _)) (qandR (QL.t3_27 _ _))) (q10_5 _ _)  -- [✱10·5]
      _ ⊃ QF.and (relHolds x (P ❘ Q) y) (relHolds x (P ❘ R) y) :=
          qiffMpr (qandIffCongr (q34_1 P Q x y) (q34_1 P R x y))                  -- [✱34·1]
      _ ⊃ relHolds x ((P ❘ Q) ∩̇ (P ❘ R)) y := qiffMpr (q23_33 (P ❘ Q) (P ❘ R) x y)  -- [✱23·33] (1)

/-- ✱34·24 `⊢ . (P ∩̇ Q) | R ⪽ (P | R) ∩̇ (Q | R)` [Similar proof]: ✱34·23's. The product xPz . xQz . zRy is written
    xPz . zRy . xQz . zRy by ✱3·26 and ✱3·27 on the first factor (Fact, ✱3·45) and Comp. -/
theorem q34_24 [Reducibility S] (P Q : V a → V b → QF V) (R : V b → V c → QF V) :
    QThm S ((P ∩̇ Q) ❘ R ⪽ (P ❘ R) ∩̇ (Q ❘ R)) :=
  q11_11 fun x y =>                                                               -- (1).✱11·11
    calc relHolds x ((P ∩̇ Q) ❘ R) y
        ≡ ex (fun z => QF.and (relHolds x (P ∩̇ Q) z) (relHolds z R y)) := q34_1 (P ∩̇ Q) R x y  -- ✱34·1
      _ ≡ ex (fun z => QF.and (QF.and (relHolds x P z) (relHolds x Q z)) (relHolds z R y)) :=
          q10_11_281 fun z => qandCongrL _ (q23_33 P Q x z)                       -- [✱23·33]
      _ ⊃ QF.and (ex fun z => QF.and (relHolds x P z) (relHolds z R y))
            (ex fun z => QF.and (relHolds x Q z) (relHolds z R y)) :=
          qsyl (q10_11_28 fun _ => qcomp (QThm.mp (QL.t3_26 _ _) (QL.t3_45 _ _ _))
            (QThm.mp (QL.t3_27 _ _) (QL.t3_45 _ _ _))) (q10_5 _ _)                -- [✱10·5]
      _ ⊃ QF.and (relHolds x (P ❘ R) y) (relHolds x (Q ❘ R) y) :=
          qiffMpr (qandIffCongr (q34_1 P R x y) (q34_1 Q R x y))                  -- [✱34·1]
      _ ⊃ relHolds x ((P ❘ R) ∩̇ (Q ❘ R)) y := qiffMpr (q23_33 (P ❘ R) (Q ❘ R) x y)  -- [✱23·33] (1)

/-- ✱34·25 `⊢ . P | (Q ⊍ R) = (P | Q) ⊍ (P | R)`. PM's Dem., line by line; ✱21·43 is used in the last step, which
    PM does not cite here (for its later omission see p. 272). -/
theorem q34_25 [Reducibility S] (P : V a → V b → QF V) (Q R : V b → V c → QF V) :
    QThm S (relEq (P ❘ (Q ⊍ R)) ((P ❘ Q) ⊍ (P ❘ R))) :=
  have h1 : ∀ x y, QThm S (iff (ex fun z => QF.and (relHolds x P z) (relHolds z (Q ⊍ R) y))
      (relHolds x (P ❘ Q ⊍ P ❘ R) y)) := fun x y =>
    calc ex (fun z => QF.and (relHolds x P z) (relHolds z (Q ⊍ R) y))
        ≡ ex (fun z => QF.and (relHolds x P z) (.or (relHolds z Q y) (relHolds z R y))) :=
          q10_11_281 fun z => qandCongrR _ (q23_34 Q R z y)                       -- ✱23·34.✱10·281
      _ ≡ ex (fun z => .or (QF.and (relHolds x P z) (relHolds z Q y)) (QF.and (relHolds x P z) (relHolds z R y))) :=
          q10_11_281 fun _ => QL.t4_4 _ _ _                                       -- [✱4·4.✱10·281]
      _ ≡ .or (ex fun z => QF.and (relHolds x P z) (relHolds z Q y))
            (ex fun z => QF.and (relHolds x P z) (relHolds z R y)) := qiffSymm (q10_42 _ _)  -- [✱10·42]
      _ ≡ .or (relHolds x (P ❘ Q) y) (relHolds x (P ❘ R) y) :=
          qiffSymm (qorIffCongr (q34_1 P Q x y) (q34_1 P R x y))                  -- [✱34·1]
      _ ≡ relHolds x (P ❘ Q ⊍ P ❘ R) y := qiffSymm (q23_34 (P ❘ Q) (P ❘ R) x y)     -- [✱23·34] (1)
  qrelEqI fun x y => qiffTrans (q34_1 P (Q ⊍ R) x y) (h1 x y)                      -- (1).✱11·11.✱34·1

/-- ✱34·26 `⊢ . (P ⊍ Q) | R = (P | R) ⊍ (Q | R)` [Similar proof]: ✱34·25's. ✱4·4 has the sum as the second factor, so the
    factors are commuted by ✱4·3 before and after it. -/
theorem q34_26 [Reducibility S] (P Q : V a → V b → QF V) (R : V b → V c → QF V) :
    QThm S (relEq ((P ⊍ Q) ❘ R) ((P ❘ R) ⊍ (Q ❘ R))) :=
  have h1 : ∀ x y, QThm S (iff (ex fun z => QF.and (relHolds x (P ⊍ Q) z) (relHolds z R y))
      (relHolds x (P ❘ R ⊍ Q ❘ R) y)) := fun x y =>
    calc ex (fun z => QF.and (relHolds x (P ⊍ Q) z) (relHolds z R y))
        ≡ ex (fun z => QF.and (.or (relHolds x P z) (relHolds x Q z)) (relHolds z R y)) :=
          q10_11_281 fun z => qandCongrL _ (q23_34 P Q x z)                       -- ✱23·34.✱10·281
      _ ≡ ex (fun z => .or (QF.and (relHolds x P z) (relHolds z R y)) (QF.and (relHolds x Q z) (relHolds z R y))) :=
          q10_11_281 fun _ => qiffTrans (QL.t4_3 _ _)
            (qiffTrans (QL.t4_4 _ _ _) (qorIffCongr (QL.t4_3 _ _) (QL.t4_3 _ _)))  -- [✱4·4.✱10·281]
      _ ≡ .or (ex fun z => QF.and (relHolds x P z) (relHolds z R y))
            (ex fun z => QF.and (relHolds x Q z) (relHolds z R y)) := qiffSymm (q10_42 _ _)  -- [✱10·42]
      _ ≡ .or (relHolds x (P ❘ R) y) (relHolds x (Q ❘ R) y) :=
          qiffSymm (qorIffCongr (q34_1 P R x y) (q34_1 Q R x y))                  -- [✱34·1]
      _ ≡ relHolds x (P ❘ R ⊍ Q ❘ R) y := qiffSymm (q23_34 (P ❘ R) (Q ❘ R) x y)     -- [✱23·34] (1)
  qrelEqI fun x y => qiffTrans (q34_1 (P ⊍ Q) R x y) (h1 x y)                      -- (1).✱11·11.✱34·1

/-- ✱34·27 `⊢ : R = R' . ⊃ . R | P = R' | P`. PM's Dem., line by line: ✱21·43; ✱11·401; ✱10·281, under (x) by
    ✱10·11·27; ✱21·15. PM's lines two and three have ≡_z, z apparent: here z is real in both, and is generalized
    (✱10·11·21) before the last line, (z, x) being turned into (x, z) by ✱11·2. -/
theorem q34_27 [Reducibility S] (R R' : V a → V b → QF V) (P : V b → V c → QF V) :
    QThm S (imp (relEq R R') (relEq (R ❘ P) (R' ❘ P))) :=
  have h : ∀ z, QThm S (imp (relEq R R') (fiff (fun x => ex fun y => QF.and (relHolds x R y) (relHolds y P z))
      fun x => ex fun y => QF.and (relHolds x R' y) (relHolds y P z))) := fun z =>
    calc relEq R R'
        ⊃ fiff2 (fun x y => relHolds x R y) (fun x y => relHolds x R' y) := qiffMp (q21_43 R R')  -- ✱21·43
      _ ⊃ fiff2 (fun x y => QF.and (relHolds x R y) (relHolds y P z))
            (fun x y => QF.and (relHolds x R' y) (relHolds y P z)) := q11_401 _ _ _  -- [✱11·401]
      _ ⊃ fiff (fun x => ex fun y => QF.and (relHolds x R y) (relHolds y P z))
            (fun x => ex fun y => QF.and (relHolds x R' y) (relHolds y P z)) :=
          q10_11_27 fun _ => q10_281 _ _                                          -- [✱10·281]
  calc relEq R R'
      ⊃ all2 (fun z x => iff ((R ❘ P) x z) ((R' ❘ P) x z)) := q10_11_21 h
    _ ⊃ fiff2 (R ❘ P) (R' ❘ P) := qiffMp (q11_2 _)
    _ ⊃ relEq (R ❘ P) (R' ❘ P) := qiffMp (q21_15 _ _)                              -- [✱21·15]

/-- ✱34·28 `⊢ : R = R' . ⊃ . P | R = P | R'` [Similar proof]: ✱34·27's. ✱11·401 adds a factor on the right, so xPy is put
    first by ✱4·3 (`qfiff2Congr`), and (y, z) is turned into (z, y) by ✱11·2 for ✱10·281; x is the variable kept
    real. -/
theorem q34_28 [Reducibility S] (R R' : V b → V c → QF V) (P : V a → V b → QF V) :
    QThm S (imp (relEq R R') (relEq (P ❘ R) (P ❘ R'))) :=
  have h : ∀ x, QThm S (imp (relEq R R') (fiff (fun z => ex fun y => QF.and (relHolds x P y) (relHolds y R z))
      fun z => ex fun y => QF.and (relHolds x P y) (relHolds y R' z))) := fun x =>
    calc relEq R R'
        ⊃ fiff2 (fun y z => relHolds y R z) (fun y z => relHolds y R' z) := qiffMp (q21_43 R R')  -- ✱21·43
      _ ⊃ fiff2 (fun y z => QF.and (relHolds y R z) (relHolds x P y))
            (fun y z => QF.and (relHolds y R' z) (relHolds x P y)) := q11_401 _ _ _  -- [✱11·401]
      _ ≡ fiff2 (fun y z => QF.and (relHolds x P y) (relHolds y R z))
            (fun y z => QF.and (relHolds x P y) (relHolds y R' z)) :=
          qfiff2Congr (fun _ _ => QL.t4_3 _ _) fun _ _ => QL.t4_3 _ _
      _ ≡ all2 (fun z y => iff (QF.and (relHolds x P y) (relHolds y R z))
            (QF.and (relHolds x P y) (relHolds y R' z))) := q11_2 _
      _ ⊃ fiff (fun z => ex fun y => QF.and (relHolds x P y) (relHolds y R z))
            (fun z => ex fun y => QF.and (relHolds x P y) (relHolds y R' z)) :=
          q10_11_27 fun _ => q10_281 _ _                                          -- [✱10·281]
  qsyl (q10_11_21 h) (qiffMp (q21_15 (P ❘ R) (P ❘ R')))                            -- [✱21·15]

/-- ✱34·29 `⊢ : R = R' . ⊃ . P | R | Q = P | R' | Q`. PM's Dem.: `✱34·27 . ⊃ ⊢ : Hp . ⊃ . R | Q = R' | Q .
    [✱34·28] ⊃ . P | R | Q = P | R' | Q`. ✱34·28 gives P | (R | Q) = P | (R' | Q); P | R | Q is (P | R) | Q by
    ✱34·22, so ✱34·21 is used at both ends. -/
theorem q34_29 [Reducibility S] (R R' : V b → V c → QF V) (P : V a → V b → QF V) (Q : V c → V d → QF V) :
    QThm S (imp (relEq R R') (relEq (relProd3 P R Q) (relProd3 P R' Q))) :=
  have h1 : QThm S (imp (relEq R R') (relEq (R ❘ Q) (R' ❘ Q))) := q34_27 R R' Q    -- ✱34·27
  show (P ❘ R) ❘ Q ≑[relEq R R'] (P ❘ R') ❘ Q from
  calc (P ❘ R) ❘ Q
      ≑ P ❘ (R ❘ Q) := q34_21 P R Q
    _ ≑[relEq R R'] P ❘ (R' ❘ Q) := qsyl h1 (q34_28 (R ❘ Q) (R' ❘ Q) P)            -- [✱34·28]
    _ ≑ (P ❘ R') ❘ Q := qrelEqSymm (q34_21 P R' Q)

/-! ## ✱34·3–✱34·32: when P | Q is null -/

/-- ✱34·3 `⊢ : ∃̇!(P | Q) . ≡ . ∃!(ᗡ'P ∩ D'Q)`. PM's Dem., line by line; both links of ✱11·27 are used on the third
    line. The scopes of ᗡ'P and D'Q change in the last two lines as in ✱34·11. -/
theorem q34_3 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (iff (relNonempty (P ❘ Q))
      (descCls (ᗡ ʻ P) fun γ => descCls (𝐃 ʻ Q) fun δ => clsNonempty (γ ∩ δ))) :=
  let F : V b → V a → V c → QF V := fun z x y => QF.and (relHolds x P z) (relHolds z Q y)
  calc relNonempty (P ❘ Q)
      ≡ ex2 (fun x y => relHolds x (P ❘ Q) y) := q25_5 _                           -- ✱25·5
    _ ≡ ex2 (fun x y => ex fun z => F z x y) :=
        q10_11_281 fun x => q10_11_281 fun y => q34_1 P Q x y                     -- [✱34·1]
    _ ≡ ex3 (fun x y z => F z x y) :=
        qiffTrans (QThm.mp (q11_27 _) (QL.t3_26 _ _)) (QThm.mp (q11_27 _) (QL.t3_27 _ _))  -- [✱11·27]
    _ ≡ ex3 F := qiffSymm (q11_24 F)                                              -- [✱11·24]
    _ ≡ ex (fun z => ex2 (F z)) := qiffSymm (QThm.mp (q11_27 F) (QL.t3_27 _ _))    -- [✱11·27]
    _ ≡ ex (fun z => QF.and (ex fun x => relHolds x P z) (ex fun y => relHolds z Q y)) :=
        q10_11_281 fun z => q11_54 (fun x => relHolds x P z) fun y => relHolds z Q y  -- [✱11·54]
    _ ≡ ex (fun z => QF.and (descCls (ᗡ ʻ P) fun γ => z ∈ γ) (descCls (𝐃 ʻ Q) fun δ => z ∈ δ)) :=
        q10_11_281 fun z => qandIffCongr (qiffSymm (q33_131 P z)) (qiffSymm (q33_13 Q z))  -- [✱33·13·131]
    _ ≡ ex (fun z => descCls (ᗡ ʻ P) fun γ => descCls (𝐃 ʻ Q) fun δ => z ∈ γ ∩ δ) :=
        q10_11_281 fun z => qiffSymm (qdescInter (q33_111 P) (q33_11 Q) z)        -- [✱22·33]
    _ ≡ descCls (ᗡ ʻ P) (fun γ => descCls (𝐃 ʻ Q) fun δ => clsNonempty (γ ∩ δ)) :=
        qdescInterNonempty (q33_111 P) (q33_11 Q)                                 -- [✱24·5]

/-- ✱34·301 `⊢ : ᗡ'P ∩ D'Q = Λ . ≡ . P | Q = Λ̇` [✱34·3 . Transp]. The print has the second Λ without the dot (p. 272;
    the file header); P | Q is a relation, so it is Λ̇ here. Transp is ✱4·11; ∼∃! and ∼∃̇! are = Λ and = Λ̇ by ✱24·51
    (`qdescInterNullIff`) and ✱25·51. -/
theorem q34_301 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (iff (descCls (ᗡ ʻ P) fun γ => descCls (𝐃 ʻ Q) fun δ => clsEq (γ ∩ δ) Λ) (relEq (P ❘ Q) Λ̇)) :=
  qiffTrans (qdescInterNullIff (q33_111 P) (q33_11 Q))
    (qiffTrans (qiffNeg (qiffSymm (q34_3 P Q))) (q25_51 _))                       -- ✱34·3 . Transp

/-- `C'P ∩ C'Q = Λ . ⊃ . ᗡ'P ∩ D'Q = Λ`, for the classes: the first line of ✱34·302's Dem. with only the first of the
    two factors after its ⊃. ᗡ'P ⊂ C'P and D'Q ⊂ C'Q, by ✱33·16 (`qfldUnion`) with ✱22·58 and ✱22·55, give
    ᗡ'P ∩ D'Q ⊂ C'P ∩ C'Q (✱22·49), which with Hp is ⊂ Λ (✱24·13, ✱22·44). -/
theorem qfldNull [Reducibility S] (P Q : V a → V a → QF V) :
    QThm S (imp (clsEq (fldCls P ∩ fldCls Q) Λ) (clsEq (cdomCls P ∩ domCls Q) Λ)) :=
  have hP : QThm S (cdomCls P ⊂ fldCls P) :=
    QThm.mp (QThm.mp (q22_58 (domCls P) (cdomCls P)) (QL.t3_27 _ _))
      (qiffMpr (QThm.mp (qfldUnion P) (q22_55 _ _ _)))                            -- ✱33·16
  have hQ : QThm S (domCls Q ⊂ fldCls Q) :=
    QThm.mp (QThm.mp (q22_58 (domCls Q) (cdomCls Q)) (QL.t3_26 _ _))
      (qiffMpr (QThm.mp (qfldUnion Q) (q22_55 _ _ _)))                            -- ✱33·16
  calc clsEq (fldCls P ∩ fldCls Q) Λ
      ⊃ (fldCls P ∩ fldCls Q ⊂ Λ) := qiffMp (q24_13 _)
    _ ⊃ QF.and (cdomCls P ∩ domCls Q ⊂ fldCls P ∩ fldCls Q) (fldCls P ∩ fldCls Q ⊂ Λ) :=
        QThm.mp (QThm.mp (qandI hP hQ) (q22_49 _ _ _ _)) (QL.t3_2 _ _)
    _ ⊃ (cdomCls P ∩ domCls Q ⊂ Λ) := q22_44 _ _ _
    _ ⊃ clsEq (cdomCls P ∩ domCls Q) Λ := qiffMpr (q24_13 _)

/-- ✱34·302 `⊢ : C'P ∩ C'Q = Λ . ⊃ . P | Q = Λ̇ . Q | P = Λ̇`. PM's Dem., line by line: ✱33·16 is `qfldNull`, used for
    P, Q and, the factors of Hp being exchanged (✱22·51), for Q, P. (The Dem.'s last line has the first Λ̇ without its
    dot, p. 272: the file header.) -/
theorem q34_302 [Reducibility S] (P Q : V a → V a → QF V) :
    QThm S (imp (descCls (𝐂 ʻ P) fun γ => descCls (𝐂 ʻ Q) fun δ => clsEq (γ ∩ δ) Λ)
      (QF.and (relEq (P ❘ Q) Λ̇) (relEq (Q ❘ P) Λ̇))) :=
  let H : QF V := descCls (𝐂 ʻ P) fun γ => descCls (𝐂 ʻ Q) fun δ => clsEq (γ ∩ δ) Λ
  have hc : QThm S (imp H (clsEq (fldCls P ∩ fldCls Q) Λ)) := qiffMp (qdescInterNull (q33_112 P) (q33_112 Q))
  have hc' : QThm S (imp H (clsEq (fldCls Q ∩ fldCls P) Λ)) :=
    qsyl hc (qiffMp (QThm.mp (q22_51 _ _) (qclsEqL _ _ Λ)))
  calc H
      ⊃ QF.and (descCls (ᗡ ʻ P) fun γ => descCls (𝐃 ʻ Q) fun δ => clsEq (γ ∩ δ) Λ)
          (descCls (ᗡ ʻ Q) fun γ => descCls (𝐃 ʻ P) fun δ => clsEq (γ ∩ δ) Λ) :=
        qcomp (qsyl hc (qsyl (qfldNull P Q) (qiffMpr (qdescInterNull (q33_111 P) (q33_11 Q)))))
          (qsyl hc' (qsyl (qfldNull Q P) (qiffMpr (qdescInterNull (q33_111 Q) (q33_11 P)))))  -- ✱33·16
    _ ⊃ QF.and (relEq (P ❘ Q) Λ̇) (relEq (Q ❘ P) Λ̇) :=
        qiffMp (qandIffCongr (q34_301 P Q) (q34_301 Q P))                         -- [✱34·301]

/-- ✱34·31 `⊢ : ∃̇!(P | Q) . ⊃ . ∃̇!P . ∃̇!Q`. PM's Dem., line by line. ✱24·561 is used for the classes put for ᗡ'P and
    D'Q; for [✱33·24] see `qdomNonempty`. -/
theorem q34_31 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (imp (relNonempty (P ❘ Q)) (QF.and (relNonempty P) (relNonempty Q))) :=
  calc relNonempty (P ❘ Q)
      ≡ descCls (ᗡ ʻ P) (fun γ => descCls (𝐃 ʻ Q) fun δ => clsNonempty (γ ∩ δ)) := q34_3 P Q  -- ✱34·3
    _ ⊃ QF.and (descCls (ᗡ ʻ P) fun γ => clsNonempty γ) (descCls (𝐃 ʻ Q) fun δ => clsNonempty δ) :=
        qsyl (qiffMp (qdescInterNonemptyAt (q33_111 P) (q33_11 Q)))
          (qsyl (q24_561 _ _) (qiffMpr (qandIffCongr
            (qdescClsAt (q33_111 P) (fun γ => clsNonempty γ) (clsExpr_ext (.ex fun x => .clsMem x)))
            (qdescClsAt (q33_11 Q) (fun γ => clsNonempty γ) (clsExpr_ext (.ex fun x => .clsMem x))))))  -- [✱24·561]
    _ ⊃ QF.and (relNonempty P) (relNonempty Q) :=
        qiffMp (qandIffCongr (qcdomNonempty P) (qdomNonempty Q))                  -- [✱33·24]

/-- ✱34·32 `⊢ :. P = Λ̇ . ∨ . Q = Λ̇ : ⊃ . P | Q = Λ̇` [✱34·31 . Transp . ✱25·51]. The print has the first and the last Λ
    without the dot (p. 272); P and P | Q are relations, so they are Λ̇ here. Transp is ✱2·16, and ∼(∃̇!P . ∃̇!Q) is ∼∃̇!P
    . ∨ . ∼∃̇!Q by ✱4·51. -/
theorem q34_32 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (imp (.or (relEq P Λ̇) (relEq Q Λ̇)) (relEq (P ❘ Q) Λ̇)) :=
  calc QF.or (relEq P Λ̇) (relEq Q Λ̇)
      ≡ .or (.neg (relNonempty P)) (.neg (relNonempty Q)) :=
        qiffSymm (qorIffCongr (q25_51 P) (q25_51 Q))                              -- ✱25·51
    _ ≡ .neg (QF.and (relNonempty P) (relNonempty Q)) := qiffSymm (QL.t4_51 _ _)
    _ ⊃ .neg (relNonempty (P ❘ Q)) := QThm.mp (q34_31 P Q) (QL.t2_16 _ _)          -- ✱34·31 . Transp
    _ ≡ relEq (P ❘ Q) Λ̇ := q25_51 _                                               -- ✱25·51

/-! ## ✱34·33–✱34·38 -/

/-- ✱34·33 `⊢ : x ∈ D'R . ≡ . x(R | R̆)x`. PM's Dem., line by line. -/
theorem q34_33 [Reducibility S] (R : V a → V b → QF V) (x : V a) :
    QThm S (iff (descCls (𝐃 ʻ R) fun α => x ∈ α) (relHolds x (R ❘ R̆) x)) :=
  calc descCls (𝐃 ʻ R) (fun α => x ∈ α)
      ≡ ex (fun y => relHolds x R y) := q33_13 R x                                 -- ✱33·13
    _ ≡ ex (fun y => QF.and (relHolds x R y) (relHolds x R y)) := q10_11_281 fun _ => QL.t4_24 _  -- [✱4·24]
    _ ≡ ex (fun y => QF.and (relHolds x R y) (relHolds y R̆ x)) :=
        q10_11_281 fun y => qandCongrR _ (qiffSymm (q31_11 R y x))                 -- [✱31·11]
    _ ≡ relHolds x (R ❘ R̆) x := qiffSymm (q34_1 R R̆ x x)                          -- [✱34·1]

/-- ✱34·34 `⊢ : R ⪽ P . S ⪽ Q . ⊃ . R | S ⪽ P | Q`. PM's Dem., line by line. The first line is (✱23·01). The second
    cites "✱11·2 . ✱10·1·41": ✱11·2 brings (y) first in xRy . ⊃_{x,y} . xPy; both hypotheses are taken at y by ✱10·14
    (the form of ✱10·1 for a product), and at x and at z by ✱10·1. ✱10·41 is about a sum of two (x)-propositions and
    is not used. -/
theorem q34_34 [Reducibility S] (R P : V a → V b → QF V) (S' Q : V b → V c → QF V) :
    QThm S (imp (QF.and (R ⪽ P) (S' ⪽ Q)) (R ❘ S' ⪽ P ❘ Q)) :=
  let H : QF V := QF.and (R ⪽ P) (S' ⪽ Q)
  let F : V b → V a → QF V := fun y x => imp (relHolds x R y) (relHolds x P y)
  let G : V b → V c → QF V := fun y z => imp (relHolds y S' z) (relHolds y Q z)
  have h1 : ∀ x y z, QThm S (imp H (imp (QF.and (relHolds x R y) (relHolds y S' z))
      (QF.and (relHolds x P y) (relHolds y Q z)))) := fun x y z =>
    calc H
        ⊃ QF.and (.all fun y => .all (F y)) (.all fun y => .all (G y)) :=
          QThm.mp (qiffMp (q11_2 _)) (QL.t3_45 _ _ _)                             -- ✱23·1 [✱11·2]
      _ ⊃ QF.and (.all (F y)) (.all (G y)) := q10_14 _ _ y                         -- [✱10·1]
      _ ⊃ QF.and (F y x) (G y z) := QThm.mp (qandI (q10_1 (F y) x) (q10_1 (G y) z)) (QL.t3_47 _ _ _ _)  -- [✱10·1]
      _ ⊃ imp (QF.and (relHolds x R y) (relHolds y S' z)) (QF.and (relHolds x P y) (relHolds y Q z)) :=
          QL.t3_47 _ _ _ _                                                        -- [✱3·47] (1)
  have h2 : ∀ x z, QThm S (imp H (imp (relHolds x (R ❘ S') z) (relHolds x (P ❘ Q) z))) := fun x z =>
    calc H
        ⊃ imp (ex fun y => QF.and (relHolds x R y) (relHolds y S' z))
            (ex fun y => QF.and (relHolds x P y) (relHolds y Q z)) :=
          qsyl (q10_11_21 fun y => h1 x y z) (q10_28 _ _)                         -- (1).✱10·11·21·28
      _ ≡ imp (relHolds x (R ❘ S') z) (relHolds x (P ❘ Q) z) :=
          qiffSymm (qimpIffCongr (q34_1 R S' x z) (q34_1 P Q x z))                -- [✱34·1] (2)
  QThm.mp (q11_11 h2) (qiffMpr (q11_3 H _))                                       -- (2).✱11·11·3

/-- `∃!α : α ⊂ β : ⊃ . ∃!(α ∩ β)`: lines (2) and "(1).(2)" of ✱34·35's Dem., for the classes. ✱22·621 gives α ∩ β = α,
    and ✱20·18 for ∃!γ puts α ∩ β for α (`qcls20_18`). -/
theorem qnonemptySubset [Reducibility S] (α β : V a → QF V) :
    QThm S (imp (QF.and (clsNonempty α) (α ⊂ β)) (clsNonempty (α ∩ β))) :=
  qimpMpH (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsyl (qiffMp (q22_621 α β))
    (qsyl (qcls20_18 (fun γ => clsNonempty γ) (clsExpr_ext (.ex fun x => .clsMem x)) _ _) (QL.t3_27 _ _))))

/-- ✱34·35 `⊢ : ∃̇!R . ᗡ'R ⊂ D'P . ⊃ . ∃̇!R | P`. PM's Dem.: (1) by line (2) of the proof of ✱33·24
    (`qcdomNonempty`), since R may relate things of two types; (2) and "(1).(2)" are `qnonemptySubset`, the classes being
    put for ᗡ'R and D'P; `[✱34·3] ⊃ . ∃̇!R | P`. -/
theorem q34_35 [Reducibility S] (R : V a → V b → QF V) (P : V b → V c → QF V) :
    QThm S (imp (QF.and (relNonempty R) (descCls (ᗡ ʻ R) fun β => descCls (𝐃 ʻ P) fun α => β ⊂ α))
      (relNonempty (R ❘ P))) :=
  calc QF.and (relNonempty R) (descCls (ᗡ ʻ R) fun β => descCls (𝐃 ʻ P) fun α => β ⊂ α)
      ≡ QF.and (clsNonempty (cdomCls R)) (cdomCls R ⊂ domCls P) :=
        qandIffCongr (qiffTrans (qiffSymm (qcdomNonempty R))
            (qdescClsAt (q33_111 R) (fun γ => clsNonempty γ) (clsExpr_ext (.ex fun x => .clsMem x))))
          (qdescSubsetAt (q33_111 R) (q33_11 P))                                  -- ✱33·24 (1)
    _ ⊃ clsNonempty (cdomCls R ∩ domCls P) := qnonemptySubset _ _                 -- ✱22·621 (2) . (1).(2)
    _ ≡ descCls (ᗡ ʻ R) (fun γ => descCls (𝐃 ʻ P) fun δ => clsNonempty (γ ∩ δ)) :=
        qiffSymm (qdescInterNonemptyAt (q33_111 R) (q33_11 P))
    _ ≡ relNonempty (R ❘ P) := qiffSymm (q34_3 R P)                                -- [✱34·3]

/-- ✱34·351 `⊢ : ∃̇!R . D'R ⊂ ᗡ'P . ⊃ . ∃̇!P | R` [Proof as in ✱34·35]: ✱34·35's, with D'R for ᗡ'R and ᗡ'P for D'P.
    ✱34·3 for P | R has ᗡ'P ∩ D'R, the factors in the other order (✱22·51). -/
theorem q34_351 [Reducibility S] (R : V b → V c → QF V) (P : V a → V b → QF V) :
    QThm S (imp (QF.and (relNonempty R) (descCls (𝐃 ʻ R) fun β => descCls (ᗡ ʻ P) fun α => β ⊂ α))
      (relNonempty (P ❘ R))) :=
  calc QF.and (relNonempty R) (descCls (𝐃 ʻ R) fun β => descCls (ᗡ ʻ P) fun α => β ⊂ α)
      ≡ QF.and (clsNonempty (domCls R)) (domCls R ⊂ cdomCls P) :=
        qandIffCongr (qiffTrans (qiffSymm (qdomNonempty R))
            (qdescClsAt (q33_11 R) (fun γ => clsNonempty γ) (clsExpr_ext (.ex fun x => .clsMem x))))
          (qdescSubsetAt (q33_11 R) (q33_111 P))                                  -- ✱33·24 (1)
    _ ⊃ clsNonempty (domCls R ∩ cdomCls P) := qnonemptySubset _ _                 -- ✱22·621 (2) . (1).(2)
    _ ≡ clsNonempty (cdomCls P ∩ domCls R) := qnonemptyInterComm _ _
    _ ≡ descCls (ᗡ ʻ P) (fun γ => descCls (𝐃 ʻ R) fun δ => clsNonempty (γ ∩ δ)) :=
        qiffSymm (qdescInterNonemptyAt (q33_111 P) (q33_11 R))
    _ ≡ relNonempty (P ❘ R) := qiffSymm (q34_3 P R)                                -- [✱34·3]

/-- ✱34·36 `⊢ . D'(P | Q) ⊂ D'P . ᗡ'(P | Q) ⊂ ᗡ'Q`. PM's Dem., line by line. Its line (2), "Similarly", is printed `z
    ∈ ᗡ'(P | Q) . ⊃ : z ∈ ᗡ'P` (p. 273); the statement has ᗡ'Q, and that is what the lines like those of (1) give:
    ✱33·131 for ✱33·13, and yQz put first (✱4·3) for ✱11·55. In "(1).(2).✱10·11", ✱22·1 is used for descriptions
    (`qdescSubset`). -/
theorem q34_36 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (QF.and (descCls (𝐃 ʻ (P ❘ Q)) fun α => descCls (𝐃 ʻ P) fun β => α ⊂ β)
      (descCls (ᗡ ʻ (P ❘ Q)) fun α => descCls (ᗡ ʻ Q) fun β => α ⊂ β)) :=
  have h1 : ∀ x, QThm S (imp (descCls (𝐃 ʻ (P ❘ Q)) fun α => x ∈ α) (descCls (𝐃 ʻ P) fun β => x ∈ β)) := fun x =>
    calc descCls (𝐃 ʻ (P ❘ Q)) (fun α => x ∈ α)
        ⊃ ex (fun z => relHolds x (P ❘ Q) z) := qiffMp (q33_13 (P ❘ Q) x)          -- ✱33·13
      _ ⊃ ex2 (fun z y => QF.and (relHolds x P y) (relHolds y Q z)) :=
          qiffMp (q10_11_281 fun z => q34_1 P Q x z)                              -- [✱34·1]
      _ ⊃ ex2 (fun y z => QF.and (relHolds x P y) (relHolds y Q z)) := qiffMp (q11_23 _)  -- [✱11·23]
      _ ⊃ ex (fun y => relHolds x P y) :=
          qsyl (qiffMp (q11_55 (fun y => relHolds x P y) fun y z => relHolds y Q z))
            (qsyl (q10_5 _ _) (QL.t3_26 _ _))                                     -- [✱11·55.✱10·5]
      _ ⊃ descCls (𝐃 ʻ P) (fun β => x ∈ β) := qiffMpr (q33_13 P x)                 -- [✱33·13] (1)
  have h2 : ∀ z, QThm S (imp (descCls (ᗡ ʻ (P ❘ Q)) fun α => z ∈ α) (descCls (ᗡ ʻ Q) fun β => z ∈ β)) := fun z =>
    calc descCls (ᗡ ʻ (P ❘ Q)) (fun α => z ∈ α)
        ⊃ ex (fun x => relHolds x (P ❘ Q) z) := qiffMp (q33_131 (P ❘ Q) z)
      _ ⊃ ex2 (fun x y => QF.and (relHolds y Q z) (relHolds x P y)) :=
          qiffMp (q10_11_281 fun x => qiffTrans (q34_1 P Q x z) (q10_11_281 fun _ => QL.t4_3 _ _))
      _ ⊃ ex2 (fun y x => QF.and (relHolds y Q z) (relHolds x P y)) := qiffMp (q11_23 _)
      _ ⊃ ex (fun y => relHolds y Q z) :=
          qsyl (qiffMp (q11_55 (fun y => relHolds y Q z) fun y x => relHolds x P y))
            (qsyl (q10_5 _ _) (QL.t3_26 _ _))
      _ ⊃ descCls (ᗡ ʻ Q) (fun β => z ∈ β) := qiffMpr (q33_131 Q z)                -- Similarly (2)
  qandI (QThm.mp (q10_11 h1) (qiffMpr (qdescSubset (q33_11 _) (q33_11 P))))
    (QThm.mp (q10_11 h2) (qiffMpr (qdescSubset (q33_111 _) (q33_111 Q))))         -- (1).(2).✱10·11

/-- ✱34·361 `⊢ : ∃̇!R . D'R ⊂ ᗡ'P . ᗡ'R ⊂ D'Q . ⊃ . ∃̇!P | R | Q`, the three factors of Hp grouped from the left
    (✱4·34). PM's Dem.: (1) by ✱34·35; (2) by ✱34·36, whose D'(R | Q) ⊂ D'R is joined with D'R ⊂ ᗡ'P by ✱22·44;
    "(1).(2).✱34·351". ✱34·351 gives ∃̇!P | (R | Q), and P | R | Q is (P | R) | Q by ✱34·22: ✱34·21 is used, with
    ✱21·18 to pass from ∃̇!P | (R | Q) to ∃̇!(P | R) | Q (`qrel21_18`). -/
theorem q34_361 [Reducibility S] (P : V a → V b → QF V) (R : V b → V c → QF V) (Q : V c → V d → QF V) :
    QThm S (imp (QF.and (QF.and (relNonempty R) (descCls (𝐃 ʻ R) fun β => descCls (ᗡ ʻ P) fun α => β ⊂ α))
        (descCls (ᗡ ʻ R) fun β => descCls (𝐃 ʻ Q) fun α => β ⊂ α))
      (relNonempty (relProd3 P R Q))) :=
  let H : QF V := QF.and (QF.and (relNonempty R) (descCls (𝐃 ʻ R) fun β => descCls (ᗡ ʻ P) fun α => β ⊂ α))
    (descCls (ᗡ ʻ R) fun β => descCls (𝐃 ʻ Q) fun α => β ⊂ α)
  have h1 : QThm S (imp H (relNonempty (R ❘ Q))) :=
    qsyl (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _)) (q34_35 R Q)  -- ✱34·35 (1)
  have k : QThm S (domCls (R ❘ Q) ⊂ domCls R) :=
    QThm.mp (QThm.mp (q34_36 R Q) (QL.t3_26 _ _)) (qiffMp (qdescSubsetAt (q33_11 _) (q33_11 R)))
  have h2 : QThm S (imp H (descCls (𝐃 ʻ (R ❘ Q)) fun β => descCls (ᗡ ʻ P) fun α => β ⊂ α)) :=
    qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsyl (qiffMp (qdescSubsetAt (q33_11 R) (q33_111 P)))
      (qsyl (QThm.mp k (QL.t3_2 _ _)) (qsyl (q22_44 _ _ _)
        (qiffMpr (qdescSubsetAt (q33_11 (R ❘ Q)) (q33_111 P))))))                  -- ✱34·36 (2)
  qsyl (qcomp h1 h2) (qsyl (q34_351 (R ❘ Q) P)                                     -- (1).(2).✱34·351
    (qiffMpr (QThm.mp (q34_21 P R Q)
      (qrel21_18 (fun X => relNonempty X) (relExpr_ext (.ex fun _ => .ex fun _ => .relHolds _ _)) _ _))))

/-- ✱34·37 `⊢ . C'(P | Q) ⊂ D'P ∪ ᗡ'Q`, P relating terms of the types of Q's in the other order, so that P | Q has a
    field. The hint is [✱34·36 . ✱33·161 . ✱22·72] (p. 274). ✱33·161 is D'R ⊂ C'R . ᗡ'R ⊂ C'R, and is not used: C'(P |
    Q) is put for D'(P | Q) ∪ ᗡ'(P | Q), which ✱22·72 gives, by ✱33·16 (`qfldUnion`, with ✱22·54). -/
theorem q34_37 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V a → QF V) :
    QThm S (descCls (𝐂 ʻ (P ❘ Q)) fun γ => descCls (𝐃 ʻ P) fun α => descCls (ᗡ ʻ Q) fun β => γ ⊂ α ∪ β) :=
  have h : QThm S (domCls (P ❘ Q) ∪ cdomCls (P ❘ Q) ⊂ domCls P ∪ cdomCls Q) :=
    QThm.mp (QThm.mp (q34_36 P Q) (qiffMp (qandIffCongr (qdescSubsetAt (q33_11 _) (q33_11 P))
      (qdescSubsetAt (q33_111 _) (q33_111 Q))))) (q22_72 _ _ _ _)                 -- ✱34·36 . ✱22·72
  QThm.mp (QThm.mp h (qiffMpr (QThm.mp (qfldUnion (P ❘ Q)) (q22_54 _ _ _))))       -- ✱33·16
    (qiffMpr (qdescSubsetUnionAt (q33_112 _) (q33_11 P) (q33_111 Q)))

/-- ✱34·38 `⊢ . C'(P | Q) ⊂ C'P ∪ C'Q` [✱34·37 . ✱33·161 . ✱22·72]. ✱33·161 and ✱22·72 give D'P ∪ ᗡ'Q ⊂ C'P ∪ C'Q,
    joined with ✱34·37 by ✱22·44. -/
theorem q34_38 [Reducibility S] (P Q : V a → V a → QF V) :
    QThm S (descCls (𝐂 ʻ (P ❘ Q)) fun γ => descCls (𝐂 ʻ P) fun α => descCls (𝐂 ʻ Q) fun β => γ ⊂ α ∪ β) :=
  have h1 := QThm.mp (q34_37 P Q) (qiffMp (qdescSubsetUnionAt (q33_112 _) (q33_11 P) (q33_111 Q)))  -- ✱34·37
  have h2 := QThm.mp (qandI (qdomFld P) (qcdomFld Q)) (q22_72 _ _ _ _)             -- ✱33·161 . ✱22·72
  QThm.mp (QThm.mp (qandI h1 h2) (q22_44 _ _ _))
    (qiffMpr (qdescSubsetUnionAt (q33_112 _) (q33_112 P) (q33_112 Q)))

/-! ## ✱34·4–✱34·42: the relative product and descriptive functions -/

/-- ✱34·4 `⊢ : b = P'c . c = Q'z . ⊃ . b = (P | Q)'z`. PM's Dem., line by line; b, c are `u`, `w`. ✱30·31 is used for
    each factor of Hp, and the factors, of Hp and of ✱30·31, are taken by ✱3·26 and ✱3·27. PM's lines (2) to (4) have
    ⊃_{x,y} and ⊃ₓ; x and y are kept real here and generalized under Hp (✱10·11·21) for ✱10·23 and at (4). (2) and (3)
    are joined under Hp by ✱2·83. -/
theorem q34_4 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) (u : V a) (w : V b) (z : V c) :
    QThm S (imp (QF.and (desc (P ʻ w) fun v => ident u v) (desc (Q ʻ z) fun v => ident w v))
      (desc ((P ❘ Q) ʻ z) fun v => ident u v)) :=
  let H : QF V := QF.and (desc (P ʻ w) fun v => ident u v) (desc (Q ʻ z) fun v => ident w v)
  have hP : QThm S (imp H (QF.and (relHolds u P w) (fimp (fun x => relHolds x P w) fun x => ident x u))) :=
    qsyl (QL.t3_26 _ _) (qiffMp (q30_31 P u w))
  have hQ : QThm S (imp H (QF.and (relHolds w Q z) (fimp (fun y => relHolds y Q z) fun y => ident y w))) :=
    qsyl (QL.t3_27 _ _) (qiffMp (q30_31 Q w z))
  have h1 : QThm S (imp H (relHolds u (P ❘ Q) z)) :=
    calc H
        ⊃ QF.and (relHolds u P w) (relHolds w Q z) :=
          qcomp (qsyl hP (QL.t3_26 _ _)) (qsyl hQ (QL.t3_26 _ _))                 -- ✱30·31
      _ ⊃ ex (fun y => QF.and (relHolds u P y) (relHolds y Q z)) :=
          q10_24 (fun y => QF.and (relHolds u P y) (relHolds y Q z)) w
      _ ≡ relHolds u (P ❘ Q) z := qiffSymm (q34_1 P Q u z)                         -- [✱34·1] (1)
  have h2 : ∀ x y, QThm S (imp H (imp (QF.and (relHolds x P y) (relHolds y Q z)) (relHolds x P w))) := fun x y =>
    calc H
        ⊃ imp (relHolds y Q z) (ident y w) :=
          qsyl hQ (qsyl (QL.t3_27 _ _) (q10_1 (fun y => imp (relHolds y Q z) (ident y w)) y))  -- ✱30·31
      _ ⊃ imp (QF.and (relHolds x P y) (relHolds y Q z)) (QF.and (relHolds x P y) (ident y w)) :=
          qfactL _ _ _                                                            -- [Fact]
      _ ⊃ imp (QF.and (relHolds x P y) (relHolds y Q z)) (relHolds x P w) :=
          QThm.mp (q13_13 (fun y => relHolds x P y) y w) (QL.t2_05 _ _ _)         -- [✱13·13] (2)
  have h3 : ∀ x, QThm S (imp H (imp (relHolds x P w) (ident x u))) := fun x =>
    qsyl hP (qsyl (QL.t3_27 _ _) (q10_1 (fun x => imp (relHolds x P w) (ident x u)) x))  -- ✱30·31 (3)
  have h4 : QThm S (imp H (fimp (fun x => relHolds x (P ❘ Q) z) fun x => ident x u)) := q10_11_21 fun x =>
    calc H
        ⊃ imp (ex fun y => QF.and (relHolds x P y) (relHolds y Q z)) (ident x u) :=
          qsyl (q10_11_21 fun y => qimpImpTrans (h2 x y) (h3 x)) (qiffMp (q10_23 _ _))  -- (2).(3) [✱10·23]
      _ ⊃ imp (relHolds x (P ❘ Q) z) (ident x u) :=
          QThm.mp (qiffMp (q34_1 P Q x z)) (QL.t2_06 _ _ _)                       -- [✱34·1] (4)
  qsyl (qcomp h1 h4) (qiffMpr (q30_31 (P ❘ Q) u z))                                -- (1).(4).✱30·31

/-- ✱34·41 `⊢ : E!P'Q'z . ⊃ . P'Q'z = (P | Q)'z`, the two descriptions with the scope of the identity, the first with
    the larger (p. 182). PM's Dem., line by line. In the second line (∃c) is removed for ✱34·4 by ✱10·11·23, and
    the two results are joined by Comp; the second and third act under (∃b) (✱10·11·28, ✱10·11·23). -/
theorem q34_41 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) (z : V c) :
    QThm S (imp (exists1 (P ʻ Q ʻ z)) (desc2 (P ʻ Q ʻ z) ((P ❘ Q) ʻ z) fun u v => ident u v)) :=
  calc exists1 (P ʻ Q ʻ z)
      ≡ ex2 (fun u w => QF.and (desc (P ʻ w) fun v => ident u v) (desc (Q ʻ z) fun v => ident w v)) :=
        q30_52 P Q z                                                              -- ✱30·52
    _ ⊃ ex (fun u => QF.and (desc (P ʻ Q ʻ z) fun v => ident u v) (desc ((P ❘ Q) ʻ z) fun v => ident u v)) :=
        q10_11_28 fun u => qcomp (qiffMpr (q30_51 P Q u z))
          (QThm.mp (q10_11 fun w => q34_4 P Q u w z) (qiffMp (q10_23 _ _)))       -- [✱30·51.✱34·4]
    _ ⊃ desc2 (P ʻ Q ʻ z) ((P ❘ Q) ʻ z) (fun u v => ident u v) :=
        QThm.mp (q10_11 fun u => q14_145 _ _ u) (qiffMp (q10_23 _ _))             -- [✱14·145]

/-- ✱34·42 `⊢ : (z) . R'z = P'Q'z . ⊃ . R = P | Q`. PM's Dem., line by line, the first two at a real z, carried
    under (z) by ✱10·11·27. For (z) . E!P'Q'z in (1), ✱14·21 is used on P'Q'z = R'z, which ✱14·131 gives. In the second
    line R'z = P'Q'z and P'Q'z = (P | Q)'z give R'z = (P | Q)'z by ✱14·144, and in the last ✱30·42 is applied to (1) by
    ✱3·35. -/
theorem q34_42 [Reducibility S] (R : V a → V c → QF V) (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (imp (.all fun z => desc2 (R ʻ z) (P ʻ Q ʻ z) fun u v => ident u v) (relEq R (P ❘ Q))) :=
  let E : V c → QF V := fun z => desc2 (R ʻ z) (P ʻ Q ʻ z) fun u v => ident u v
  have h1 : ∀ z, QThm S (imp (E z) (exists1 (R ʻ z))) := fun z =>
    q14_21 (R ʻ z) fun u => desc (P ʻ Q ʻ z) fun v => ident u v                     -- ✱14·21 (1)
  have h1' : ∀ z, QThm S (imp (E z) (exists1 (P ʻ Q ʻ z))) := fun z =>
    qsyl (qiffMp (q14_131 (R ʻ z) (P ʻ Q ʻ z)))
      (q14_21 (P ʻ Q ʻ z) fun v => desc (R ʻ z) fun u => ident v u)                 -- ✱14·21 (1)
  have h2 : QThm S (imp (.all E) (.all fun z => desc2 (R ʻ z) ((P ❘ Q) ʻ z) fun u v => ident u v)) :=
    q10_11_27 fun z => qsyl (qcomp (QL.t2_08 _) (qsyl (h1' z) (q34_41 P Q z))) (q14_144 _ _ _)  -- (1).✱34·41
  qsyl (qcomp h2 (qsyl (q10_11_27 h1) (qsyl (q30_42 R (P ❘ Q)) (QL.t3_26 _ _)))) (QL.t3_35 _ _)  -- [✱30·42.(1)]

/-! ## ✱34·5–✱34·56: R² and R³ -/

/-- ✱34·5 `⊢ : xR²y . ≡ . (∃z) . xRz . zRy` [✱34·1 . (✱34·02)] -/
theorem q34_5 [Reducibility S] (R : V a → V a → QF V) (x y : V a) :
    QThm S (iff (relHolds x R² y) (ex fun z => QF.and (relHolds x R z) (relHolds z R y))) :=
  q34_1 R R x y                                                                   -- ✱34·1 . (✱34·02)

/-- ✱34·51 `⊢ : xR³y . ≡ . (∃z, w) . xRz . zRw . wRy`, the product of three factors grouped from the left (✱4·34). PM's
    Dem., line by line. ✱11·55 has the factor without z first: the products are commuted before and after it (✱4·3). The
    last line cites ✱11·2, which is about (x, y), where the step is ✱11·23, its form for (∃x, y). -/
theorem q34_51 [Reducibility S] (R : V a → V a → QF V) (x y : V a) :
    QThm S (iff (relHolds x R³ y) (ex2 fun z w =>
      QF.and (QF.and (relHolds x R z) (relHolds z R w)) (relHolds w R y))) :=
  calc relHolds x R³ y
      ≡ ex (fun w => QF.and (relHolds x R² w) (relHolds w R y)) := q34_1 R² R x y  -- ✱34·1.(✱34·03)
    _ ≡ ex (fun w => QF.and (ex fun z => QF.and (relHolds x R z) (relHolds z R w)) (relHolds w R y)) :=
        q10_11_281 fun w => qandCongrL _ (q34_5 R x w)                            -- [✱34·5]
    _ ≡ ex2 (fun w z => QF.and (QF.and (relHolds x R z) (relHolds z R w)) (relHolds w R y)) :=
        qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _)
          (qiffTrans (qiffSymm (q11_55 (fun w => relHolds w R y)
              fun w z => QF.and (relHolds x R z) (relHolds z R w)))
            (q10_11_281 fun _ => q10_11_281 fun _ => QL.t4_3 _ _))                -- [✱11·55]
    _ ≡ ex2 (fun z w => QF.and (QF.and (relHolds x R z) (relHolds z R w)) (relHolds w R y)) := q11_23 _  -- [✱11·2]

/-- ✱34·52 `⊢ . R³ = R | R²` [✱34·21] -/
theorem q34_52 [Reducibility S] (R : V a → V a → QF V) : QThm S (relEq R³ (R ❘ R²)) :=
  q34_21 R R R                                                                    -- ✱34·21

/-- ✱34·53 `⊢ : ∃̇!R² . ≡ . ∃!D'R ∩ ᗡ'R` [✱34·3]. ✱34·3 for R | R has ᗡ'R ∩ D'R; the factors are exchanged by ✱22·51. -/
theorem q34_53 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (iff (relNonempty R²) (descCls (𝐃 ʻ R) fun α => descCls (ᗡ ʻ R) fun β => clsNonempty (α ∩ β))) :=
  qiffTrans (q34_3 R R) (qiffTrans (qdescInterNonemptyAt (q33_111 R) (q33_11 R))   -- ✱34·3
    (qiffTrans (qnonemptyInterComm _ _) (qiffSymm (qdescInterNonemptyAt (q33_11 R) (q33_111 R)))))

/-- ✱34·531 `⊢ : D'R ∩ ᗡ'R = Λ . ≡ . R² = Λ̇` [✱34·53 . Transp], as ✱34·301. -/
theorem q34_531 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (iff (descCls (𝐃 ʻ R) fun α => descCls (ᗡ ʻ R) fun β => clsEq (α ∩ β) Λ) (relEq R² Λ̇)) :=
  qiffTrans (qdescInterNullIff (q33_11 R) (q33_111 R))
    (qiffTrans (qiffNeg (qiffSymm (q34_53 R))) (q25_51 _))                        -- ✱34·53 . Transp

/-- ✱34·54 `⊢ : xRx . ⊃ . xR²x`. PM's Dem., line by line. -/
theorem q34_54 [Reducibility S] (R : V a → V a → QF V) (x : V a) :
    QThm S (imp (relHolds x R x) (relHolds x R² x)) :=
  calc relHolds x R x
      ⊃ QF.and (relHolds x R x) (relHolds x R x) := qiffMp (QL.t4_24 _)            -- ✱4·24
    _ ⊃ ex (fun y => QF.and (relHolds x R y) (relHolds y R x)) :=
        q10_24 (fun y => QF.and (relHolds x R y) (relHolds y R x)) x              -- [✱10·24]
    _ ≡ relHolds x R² x := qiffSymm (q34_5 R x x)                                  -- [✱34·5]

/-- ✱34·55 `⊢ :. R² ⪽ S . ≡ : xRy . yRz . ⊃_{x,y,z} . xSz` [✱34·5 . ✱10·23]. ✱34·5 is put for xR²z in R² ⪽ S by ✱4·84,
    under (x, z) by ✱11·11·33 (`qfimp2Congr`); ✱10·23 turns (∃y) . xRy . yRz . ⊃ . xSz into a proposition on (y), and
    (z, y) becomes (y, z) by ✱11·2, under (x) by ✱10·11·271. -/
theorem q34_55 [Reducibility S] (R S' : V a → V a → QF V) :
    QThm S (iff (R² ⪽ S') (all3 fun x y z =>
      imp (QF.and (relHolds x R y) (relHolds y R z)) (relHolds x S' z))) :=
  calc (R² ⪽ S')
      ≡ fimp2 (fun x z => ex fun y => QF.and (relHolds x R y) (relHolds y R z)) (fun x z => relHolds x S' z) :=
        qfimp2Congr (fun x z => q34_5 R x z) fun _ _ => QL.t4_2 _                  -- ✱34·5
    _ ≡ all3 (fun x z y => imp (QF.and (relHolds x R y) (relHolds y R z)) (relHolds x S' z)) :=
        QThm.mp (q11_11 fun _ _ => qiffSymm (q10_23 _ _)) (q11_33 _ _)            -- ✱10·23
    _ ≡ all3 (fun x y z => imp (QF.and (relHolds x R y) (relHolds y R z)) (relHolds x S' z)) :=
        q10_11_271 fun _ => q11_2 _

/-- ✱34·56 `⊢ . D'R² ⊂ D'R . ᗡ'R² ⊂ ᗡ'R . C'R² ⊂ C'R` [✱34·36·38], the three factors grouped from the left (✱4·34).
    ✱34·38 gives C'R² ⊂ C'R ∪ C'R, and C'R is put for C'R ∪ C'R by ✱22·56 with ✱22·55. -/
theorem q34_56 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (QF.and (QF.and (descCls (𝐃 ʻ R²) fun α => descCls (𝐃 ʻ R) fun β => α ⊂ β)
        (descCls (ᗡ ʻ R²) fun α => descCls (ᗡ ʻ R) fun β => α ⊂ β))
      (descCls (𝐂 ʻ R²) fun α => descCls (𝐂 ʻ R) fun β => α ⊂ β)) :=
  have h := QThm.mp (q34_38 R R) (qiffMp (qdescSubsetUnionAt (q33_112 _) (q33_112 R) (q33_112 R)))  -- ✱34·38
  qandI (q34_36 R R)                                                              -- ✱34·36
    (QThm.mp (QThm.mp h (qiffMp (QThm.mp (q22_56 _) (q22_55 _ _ _))))
      (qiffMpr (qdescSubsetAt (q33_112 _) (q33_112 R))))

/-! ## ✱34·6–✱34·73 -/

/-- ✱34·6 `⊢ . (R ∩̇ S)² ⪽ R² ∩̇ S²`. PM's Dem., line by line, the fourth as PM corrected it. The print has there
    `(∃z) . xRz . zSy : (∃z) . xSz . zSy` (p. 275); Whitehead and Russell's own "Additional Errata to Volume I"
    (Vol II, 1912, p. [viii]) read R for its first S, `(∃z) . xRz . zRy : (∃z) . xSz . zSy`, which is what ✱10·5 gives
    and the next line uses. In the third line the middle factors are exchanged by ✱4·3 (`qandMid`, with ✱4·32). -/
theorem q34_6 [Reducibility S] (R S' : V a → V a → QF V) : QThm S ((R ∩̇ S')² ⪽ R² ∩̇ S'²) :=
  q11_11 fun x y =>                                                               -- (1).✱11·11
    calc relHolds x (R ∩̇ S')² y
        ≡ ex (fun z => QF.and (relHolds x (R ∩̇ S') z) (relHolds z (R ∩̇ S') y)) := q34_5 (R ∩̇ S') x y  -- ✱34·5
      _ ≡ ex (fun z => QF.and (QF.and (relHolds x R z) (relHolds x S' z)) (QF.and (relHolds z R y) (relHolds z S' y))) :=
          q10_11_281 fun z => qandIffCongr (q23_33 R S' x z) (q23_33 R S' z y)    -- [✱23·33.✱10·281]
      _ ≡ ex (fun z => QF.and (QF.and (relHolds x R z) (relHolds z R y)) (QF.and (relHolds x S' z) (relHolds z S' y))) :=
          q10_11_281 fun _ => qandMid _ _ _ _                                     -- [✱4·3.✱10·281]
      _ ⊃ QF.and (ex fun z => QF.and (relHolds x R z) (relHolds z R y))
            (ex fun z => QF.and (relHolds x S' z) (relHolds z S' y)) := q10_5 _ _  -- [✱10·5]
      _ ⊃ QF.and (relHolds x R² y) (relHolds x S'² y) :=
          qiffMpr (qandIffCongr (q34_5 R x y) (q34_5 S' x y))                     -- [✱34·5]
      _ ⊃ relHolds x (R² ∩̇ S'²) y := qiffMpr (q23_33 R² S'² x y)                   -- [✱23·33] (1)

/-- ✱34·62 `⊢ . (R ⊍ S)² = R² ⊍ R | S ⊍ S | R ⊍ S²`, the sum of four terms grouped from the left, as ✱23·71 groups three.
    PM's Dem.: `✱34·26 . ⊃ ⊢ . (R ⊍ S)² = R | (R ⊍ S) ⊍ S | (R ⊍ S) [✱34·25] = R² ⊍ R | S ⊍ S | R ⊍ S²`. ✱34·25 is put
    in each term of the sum by ✱23·551, with ✱23·57 for the second, and the result regrouped by ✱23·7. -/
theorem q34_62 [Reducibility S] (R S' : V a → V a → QF V) :
    QThm S (relEq (R ⊍ S')² (R² ⊍ R ❘ S' ⊍ S' ❘ R ⊍ S'²)) :=
  show (R ⊍ S')² ≑ R² ⊍ R ❘ S' ⊍ S' ❘ R ⊍ S'² from
  calc (R ⊍ S')²
      ≑ R ❘ (R ⊍ S') ⊍ S' ❘ (R ⊍ S') := q34_26 R S' (R ⊍ S')                       -- ✱34·26
    _ ≑ (R² ⊍ R ❘ S') ⊍ S' ❘ (R ⊍ S') := QThm.mp (q34_25 R R S') (q23_551 _ _ _)    -- [✱34·25]
    _ ≑ S' ❘ (R ⊍ S') ⊍ (R² ⊍ R ❘ S') := q23_57 _ _
    _ ≑ (S' ❘ R ⊍ S'²) ⊍ (R² ⊍ R ❘ S') := QThm.mp (q34_25 S' R S') (q23_551 _ _ _)  -- [✱34·25]
    _ ≑ (R² ⊍ R ❘ S') ⊍ (S' ❘ R ⊍ S'²) := q23_57 _ _
    _ ≑ R² ⊍ R ❘ S' ⊍ S' ❘ R ⊍ S'² := qrelEqSymm (q23_7 _ _ _)

/-- ✱34·63's Dem., to its third line: `⊢ :. x{Cnv'(R²)}y . ≡ : (∃z) . xR̆z . zR̆y`. The third line cites ✱31·131, which
    gives z(Cnv'R)y for yRz; R̆ is put for Cnv'R by `qcnvAtRel` (✱31·12 with ✱21·57), and the factors are commuted
    (✱4·3). -/
theorem qcnvSqStep [Reducibility S] (R : V a → V a → QF V) (x y : V a) :
    QThm S (iff (descRel (Cnv ʻ R²) fun T => relHolds x T y)
      (ex fun z => QF.and (relHolds x R̆ z) (relHolds z R̆ y))) :=
  have k : ∀ u v, QThm S (iff (relHolds u R v) (relHolds v R̆ u)) := fun u v =>
    qiffTrans (qiffSymm (q31_131 R v u)) (qcnvAtRel R _)                          -- ✱31·131
  calc descRel (Cnv ʻ R²) (fun T => relHolds x T y)
      ≡ relHolds y R² x := q31_131 R² x y                                          -- ✱31·131
    _ ≡ ex (fun z => QF.and (relHolds y R z) (relHolds z R x)) := q34_5 R y x     -- [✱34·5]
    _ ≡ ex (fun z => QF.and (relHolds x R̆ z) (relHolds z R̆ y)) :=
        q10_11_281 fun z => qiffTrans (QL.t4_3 _ _) (qandIffCongr (k z x) (k y z))  -- [✱31·131.✱10·281]

/-- ✱34·63 `⊢ . Cnv'(R²) = (Cnv'R)²`, both descriptions with the identity as their scope, in the order in which they
    are written. PM's Dem.: its first three lines are `qcnvSqStep`; the last, `[✱31·131 . ✱34·5] ≡ : x(Cnv'R)²y`, is
    ✱34·5 for R̆, with Cnv'R for R̆ (`qcnvAt`: ✱31·12). "⊃ ⊢ . Prop" is ✱11·11 with ✱21·43, as p. 272 says. (Cnv'R)² is
    written with one Cnv'R, which is eliminated once; for the reading with ✱34·02 used first, which has two, see
    `check_star34_63_inner_scope`. -/
theorem q34_63 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (descRel (Cnv ʻ R²) fun T => descRel (Cnv ʻ R) fun U => relEq T U²) :=
  have h : ∀ x y, QThm S (iff (descRel (Cnv ʻ R²) fun T => relHolds x T y)
      (descRel (Cnv ʻ R) fun U => relHolds x U² y)) := fun x y =>
    calc descRel (Cnv ʻ R²) (fun T => relHolds x T y)
        ≡ ex (fun z => QF.and (relHolds x R̆ z) (relHolds z R̆ y)) := qcnvSqStep R x y
      _ ≡ descRel (Cnv ʻ R) (fun U => relHolds x U² y) :=
          qiffTrans (qiffSymm (q34_5 R̆ x y))                                      -- [✱31·131.✱34·5]
            (qiffSymm (qcnvAt R (fun U => relHolds x U² y) (relExpr_ext (by rel_expr))))
  QThm.mp (qcnvEqR (R := (R²)̆) (fun U => U²) (fun _ _ => by rel_expr)
      fun x y => qiffTrans (qiffSymm (qcnvAtRel R² _)) (h x y))
    (qiffMpr (qcnvAt R² (fun T => descRel (Cnv ʻ R) fun U => relEq T U²)
      (relExpr_ext (.descRel _ fun _ => .relEq_left _))))

/-- ✱34·63 with (✱34·02) and (✱34·01) used before the descriptions are eliminated: the two occurrences of Cnv'R have
    the scopes x(Cnv'R)z and z(Cnv'R)y, and Cnv'(R²) keeps the identity as its scope. -/
theorem check_star34_63_inner_scope [Reducibility S] (R : V a → V a → QF V) :
    QThm S (descRel (Cnv ʻ R²) fun T => relEq T fun x y =>
      ex fun z => QF.and (descRel (Cnv ʻ R) fun U => relHolds x U z) (descRel (Cnv ʻ R) fun U => relHolds z U y)) :=
  QThm.mp (QThm.mp (q11_11 fun x y => qiffTrans (qiffTrans (qiffSymm (q21_3 (R²)̆ x y))
        (qiffTrans (qiffSymm (qcnvAtRel R² _)) (qcnvSqStep R x y)))
      (q10_11_281 fun _ => qandIffCongr (qiffSymm (qcnvAtRel R _)) (qiffSymm (qcnvAtRel R _))))
    (qiffMp (q21_15 (R²)̆ _))) (qiffMpr (qcnvAtRel R² _))

/-- M = R | T is an extensional expression of R (`relExpr_ext`). -/
theorem relExt_eqProdL (M : V a → V c → QF V) (T : V b → V c → QF V) :
    RelExt S fun R : V a → V b → QF V => relEq M (R ❘ T) :=
  relExpr_ext (.ex fun _ => .and (.const _) (.relOf (fun _ _ => by rel_expr) fun _ => .const _))
/-- M = T | R is an extensional expression of R. -/
theorem relExt_eqProdR (M : V a → V c → QF V) (T : V a → V b → QF V) :
    RelExt S fun R : V b → V c → QF V => relEq M (T ❘ R) :=
  relExpr_ext (.ex fun _ => .and (.const _) (.relOf (fun _ _ => by rel_expr) fun _ => .const _))

/-- ✱34·7 `⊢ . Cnv'(S | S̆) = S | S̆`: "S | S̆ is always a symmetrical relation" (p. 276). PM's Dem.:
    `✱34·2 . ⊃ ⊢ . Cnv'(S | S̆) = (Cnv'S̆) | S̆ [✱34·202] = S | S̆`. The two lines are identities
    between descriptions and are joined for the converses:
    in each, the converse of a relation is put for its Cnv (`qcnvAtRel`, `qcnvAt`), ✱34·202 is turned (✱21·21), and
    Cnv is put back. -/
theorem q34_7 [Reducibility S] (S' : V a → V b → QF V) :
    QThm S (descRel (Cnv ʻ (S' ❘ S'̆)) fun T => relEq T (S' ❘ S'̆)) :=
  have h : QThm S (relEq (S' ❘ S'̆)̆ (S' ❘ S'̆)) :=
    show (S' ❘ S'̆)̆ ≑ S' ❘ S'̆ from
    calc (S' ❘ S'̆)̆
        ≑ S'̆̆ ❘ S'̆ := QThm.mp (q34_2 S' S'̆) (qiffMp (qcnvAtRel (S' ❘ S'̆) _))       -- ✱34·2
      _ ≑ S' ❘ S'̆ := qrelEqSymm (QThm.mp (q34_202 S' S'̆)
          (qiffMp (qcnvAt S'̆ (fun T => relEq (S' ❘ S'̆) (T ❘ S'̆)) (relExt_eqProdL _ _))))  -- [✱34·202]
  QThm.mp h (qiffMpr (qcnvAtRel (S' ❘ S'̆) _))

/-- ✱34·701 `⊢ . Cnv'(S̆ | S) = S̆ | S` [✱34·2·203], as ✱34·7. -/
theorem q34_701 [Reducibility S] (S' : V a → V b → QF V) :
    QThm S (descRel (Cnv ʻ (S'̆ ❘ S')) fun T => relEq T (S'̆ ❘ S')) :=
  have h : QThm S (relEq (S'̆ ❘ S')̆ (S'̆ ❘ S')) :=
    show (S'̆ ❘ S')̆ ≑ S'̆ ❘ S' from
    calc (S'̆ ❘ S')̆
        ≑ S'̆ ❘ S'̆̆ := QThm.mp (q34_2 S'̆ S') (qiffMp (qcnvAtRel (S'̆ ❘ S') _))       -- ✱34·2
      _ ≑ S'̆ ❘ S' := qrelEqSymm (QThm.mp (q34_203 S'̆ S')
          (qiffMp (qcnvAt S'̆ (fun T => relEq (S'̆ ❘ S') (S'̆ ❘ T)) (relExt_eqProdR _ _))))  -- ✱34·203
  QThm.mp h (qiffMpr (qcnvAtRel (S'̆ ❘ S') _))

/-- "(1).(2).✱10·11" of ✱34·702's Dem.: from `⊢ . C'M ⊂ α` for the class put for C'M, and `⊢ : x ∈ (ιγ)(Φγ) . ⊃ . x ∈
    C'M` for all x, `⊢ . C'M = (ιγ)(Φγ)` (✱22·41), α being the class (ιγ)(Φγ) is shown to be. -/
theorem qfldEqI [Reducibility S] {M : V a → V a → QF V} {Φ : (V a → QF V) → QF V} {α : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ α)) (h1 : QThm S (fldCls M ⊂ α))
    (h2 : ∀ x, QThm S (imp (descCls Φ fun γ => x ∈ γ) (descCls (𝐂 ʻ M) fun γ => x ∈ γ))) :
    QThm S (descCls (𝐂 ʻ M) fun γ => descCls Φ fun δ => clsEq γ δ) :=
  have h3 : QThm S (α ⊂ fldCls M) := QThm.mp (QThm.mp (q10_11 h2) (qiffMpr (qdescSubset h (q33_112 M))))
    (qiffMp (qdescSubsetAt h (q33_112 M)))
  QThm.mp (QThm.mp (qandI h1 h3) (qiffMp (q22_41 _ _))) (qiffMpr (qdescEq2 (q33_112 M) h))

/-- `⊢ : x(M)x . ⊃ . x ∈ C'M` [✱33·17]: x ∈ C'M taken from x, x ∈ C'M (`qdescMem2`, ✱3·26). -/
theorem qfldSelf [Reducibility S] (M : V a → V a → QF V) (x : V a) :
    QThm S (imp (relHolds x M x) (descCls (𝐂 ʻ M) fun γ => x ∈ γ)) :=
  qsyl (q33_17 M x x) (qsyl (qiffMp (qdescMem2 (q33_112 M) x x)) (QL.t3_26 _ _))

/-- ✱34·702 `⊢ . C'(S | S̆) = D'S`. PM's Dem., line by line. In (1), ᗡ'S̆ is D'S by ✱33·21 (`qdomConv`), which gives
    C'(S | S̆) ⊂ D'S ∪ D'S, that is ⊂ D'S by ✱22·56. In (2) the line [✱31·11] writes xSy twice (✱4·24) and turns one.
    -/
theorem q34_702 [Reducibility S] (S' : V a → V b → QF V) :
    QThm S (descCls (𝐂 ʻ (S' ❘ S'̆)) fun γ => descCls (𝐃 ʻ S') fun α => clsEq γ α) :=
  have e : QThm S (clsEq (domCls S' ∪ cdomCls S'̆) (domCls S')) :=
    show domCls S' ∪ cdomCls S'̆ ≐ domCls S' from
    calc domCls S' ∪ cdomCls S'̆
        ≐ domCls S' ∪ domCls S' :=
          QThm.mp (qclsEqSymm (qdomConv S')) (qclsEqCongr (fun X => domCls S' ∪ X) _ _ (by cls_expr))  -- [✱33·21]
      _ ≐ domCls S' := q22_56 _
  have h1 : QThm S (fldCls (S' ❘ S'̆) ⊂ domCls S') :=
    QThm.mp (QThm.mp (q34_37 S' S'̆) (qiffMp (qdescSubsetUnionAt (q33_112 _) (q33_11 S') (q33_111 S'̆))))
      (qiffMp (QThm.mp e (q22_55 _ _ _)))                                         -- ✱34·37 (1)
  have h2 : ∀ x, QThm S (imp (descCls (𝐃 ʻ S') fun α => x ∈ α) (descCls (𝐂 ʻ (S' ❘ S'̆)) fun γ => x ∈ γ)) := fun x =>
    calc descCls (𝐃 ʻ S') (fun α => x ∈ α)
        ⊃ ex (fun y => relHolds x S' y) := qiffMp (q33_13 S' x)                    -- ✱33·13
      _ ⊃ ex (fun y => QF.and (relHolds x S' y) (relHolds y S'̆ x)) :=
          qiffMp (q10_11_281 fun y => qiffTrans (QL.t4_24 _) (qandCongrR _ (qiffSymm (q31_11 S' y x))))  -- [✱31·11]
      _ ⊃ relHolds x (S' ❘ S'̆) x := qiffMpr (q34_1 S' S'̆ x x)                     -- [✱34·1]
      _ ⊃ descCls (𝐂 ʻ (S' ❘ S'̆)) (fun γ => x ∈ γ) := qfldSelf _ x                -- [✱33·17] (2)
  qfldEqI (q33_11 S') h1 h2                                                       -- (1).(2).✱10·11

/-- ✱34·703 `⊢ . C'(S̆ | S) = ᗡ'S` [Similar proof]: ✱34·702's, with ✱33·2 (ᗡ'S = D'S̆, `qcdomConv`) for ✱33·21, ✱33·131
    for ✱33·13, and the first of the two factors xSy turned. -/
theorem q34_703 [Reducibility S] (S' : V a → V b → QF V) :
    QThm S (descCls (𝐂 ʻ (S'̆ ❘ S')) fun γ => descCls (ᗡ ʻ S') fun α => clsEq γ α) :=
  have e : QThm S (clsEq (domCls S'̆ ∪ cdomCls S') (cdomCls S')) :=
    show domCls S'̆ ∪ cdomCls S' ≐ cdomCls S' from
    calc domCls S'̆ ∪ cdomCls S'
        ≐ cdomCls S' ∪ cdomCls S' :=
          QThm.mp (qclsEqSymm (qcdomConv S')) (qclsEqCongr (fun X => X ∪ cdomCls S') _ _ (by cls_expr))  -- [✱33·2]
      _ ≐ cdomCls S' := q22_56 _
  have h1 : QThm S (fldCls (S'̆ ❘ S') ⊂ cdomCls S') :=
    QThm.mp (QThm.mp (q34_37 S'̆ S') (qiffMp (qdescSubsetUnionAt (q33_112 _) (q33_11 S'̆) (q33_111 S'))))
      (qiffMp (QThm.mp e (q22_55 _ _ _)))                                         -- ✱34·37 (1)
  have h2 : ∀ y, QThm S (imp (descCls (ᗡ ʻ S') fun α => y ∈ α) (descCls (𝐂 ʻ (S'̆ ❘ S')) fun γ => y ∈ γ)) := fun y =>
    calc descCls (ᗡ ʻ S') (fun α => y ∈ α)
        ⊃ ex (fun x => relHolds x S' y) := qiffMp (q33_131 S' y)                   -- ✱33·131
      _ ⊃ ex (fun x => QF.and (relHolds y S'̆ x) (relHolds x S' y)) :=
          qiffMp (q10_11_281 fun x => qiffTrans (QL.t4_24 _) (qandCongrL _ (qiffSymm (q31_11 S' y x))))  -- [✱31·11]
      _ ⊃ relHolds y (S'̆ ❘ S') y := qiffMpr (q34_1 S'̆ S' y y)                     -- [✱34·1]
      _ ⊃ descCls (𝐂 ʻ (S'̆ ❘ S')) (fun γ => y ∈ γ) := qfldSelf _ y                -- [✱33·17] (2)
  qfldEqI (q33_111 S') h1 h2                                                      -- (1).(2).✱10·11

/-- ✱34·73 `⊢ : C'P ∩ C'Q = Λ . ⊃ . (P ⊍ Q)² = P² ⊍ Q²`. PM's Dem. goes from P² ⊍ Q² to (P ⊍ Q)², and the chain here
    from (P ⊍ Q)² to P² ⊍ Q², its steps being PM's: ✱34·62; Λ̇ for P | Q and for Q | P (✱34·302, with ✱21·18 for the
    sum, `qrelEqCongr`); ✱25·24, for each Λ̇. -/
theorem q34_73 [Reducibility S] (P Q : V a → V a → QF V) :
    QThm S (imp (descCls (𝐂 ʻ P) fun γ => descCls (𝐂 ʻ Q) fun δ => clsEq (γ ∩ δ) Λ)
      (relEq (P ⊍ Q)² (P² ⊍ Q²))) :=
  let H : QF V := descCls (𝐂 ʻ P) fun γ => descCls (𝐂 ʻ Q) fun δ => clsEq (γ ∩ δ) Λ
  have h1 : QThm S (imp H (relEq (P ❘ Q) Λ̇)) := qsyl (q34_302 P Q) (QL.t3_26 _ _)  -- ✱34·302
  have h2 : QThm S (imp H (relEq (Q ❘ P) Λ̇)) := qsyl (q34_302 P Q) (QL.t3_27 _ _)  -- ✱34·302
  show (P ⊍ Q)² ≑[H] P² ⊍ Q² from
  calc (P ⊍ Q)²
      ≑ P² ⊍ P ❘ Q ⊍ Q ❘ P ⊍ Q² := q34_62 P Q                                      -- [✱34·62]
    _ ≑[H] P² ⊍ Λ̇ ⊍ Q ❘ P ⊍ Q² :=
        qsyl h1 (qrelEqCongr (fun X => P² ⊍ X ⊍ Q ❘ P ⊍ Q²) _ _ (fun _ _ => by rel_expr))
    _ ≑[H] P² ⊍ Λ̇ ⊍ Λ̇ ⊍ Q² :=
        qsyl h2 (qrelEqCongr (fun X => P² ⊍ Λ̇ ⊍ X ⊍ Q²) _ _ (fun _ _ => by rel_expr))
    _ ≑ P² ⊍ Λ̇ ⊍ Q² := QThm.mp (q25_24 _) (q23_551 _ _ _)                         -- [✱25·24]
    _ ≑ P² ⊍ Q² := QThm.mp (q25_24 _) (q23_551 _ _ _)                             -- [✱25·24]

/-! ## ✱34·8–✱34·85: symmetrical and transitive relations -/

/-- R = T used at one couple: `⊢ : R = T . ⊃ : xRy . ≡ . xTy` (✱21·43, ✱11·1). -/
theorem qrelEqAt2 [Reducibility S] (R T : V a → V b → QF V) (x : V a) (y : V b) :
    QThm S (imp (relEq R T) (iff (relHolds x R y) (relHolds x T y))) :=
  qsyl (qiffMp (q21_43 R T)) (q11_1 (fun x y => iff (relHolds x R y) (relHolds x T y)) x y)

/-- ✱34·8 `⊢ : R = R̆ . R² ⪽ R . ⊃ . R = R² = R | R̆`, the conclusion being R = R² . R² = R | R̆. PM's Dem., line by
    line, x and y real up to (4). In (2), ✱33·14 gives x ∈ D'R . y ∈ ᗡ'R, whose first factor is taken (✱3·26). In
    "[✱4·7]" the factors xRy . xRx are put in the order xRx . xRy (✱3·22). For ✱23·1 we use the definition ✱23·01 at (x, x)
    by ✱11·1. -/
theorem q34_8 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (imp (QF.and (relEq R R̆) (R² ⪽ R)) (QF.and (relEq R R²) (relEq R² (R ❘ R̆)))) :=
  let H : QF V := QF.and (relEq R R̆) (R² ⪽ R)
  have h1 : QThm S (imp (relEq R R̆) (relEq R² (R ❘ R̆))) := q34_28 R R̆ R            -- ✱34·28 (1)
  have h2 : ∀ x y, QThm S (imp (relHolds x R y) (relHolds x (R ❘ R̆) x)) := fun x y =>
    qsyl (qsyl (q33_14 R x y) (QL.t3_26 _ _)) (qiffMp (q34_33 R x))                -- ✱34·33.✱33·14 (2)
  have h3 : ∀ x y, QThm S (imp (relEq R R̆) (imp (relHolds x R y) (relHolds x R² x))) := fun x y =>
    qsyl (qsyl h1 (qsyl (qrelEqAt2 R² (R ❘ R̆) x x) (QL.t3_27 _ _)))
      (QThm.mp (h2 x y) (QL.t2_06 _ _ _))                                         -- (1).(2) (3)
  have h4 : ∀ x y, QThm S (imp H (imp (relHolds x R y) (relHolds x R² y))) := fun x y =>
    calc H
        ⊃ imp (relHolds x R y) (relHolds x R x) :=
          qimpImpTrans (qsyl (QL.t3_26 _ _) (h3 x y))
            (qsyl (QL.t3_27 _ _) (q11_1 (fun x y => imp (relHolds x R² y) (relHolds x R y)) x x))  -- (3).✱23·1
      _ ⊃ imp (relHolds x R y) (QF.and (relHolds x R x) (relHolds x R y)) :=
          qsyl (qiffMp (QL.t4_7 _ _)) (QThm.mp (QL.t3_22 _ _) (QL.t2_05 _ _ _))    -- [✱4·7]
      _ ⊃ imp (relHolds x R y) (relHolds x R² y) :=
          QThm.mp (qsyl (q10_24 (fun z => QF.and (relHolds x R z) (relHolds z R y)) x) (qiffMpr (q34_5 R x y)))
            (QL.t2_05 _ _ _)                                                      -- [✱10·24.✱34·5] (4)
  have h5 : QThm S (imp H (R ⪽ R²)) := QThm.mp (q11_11 h4) (qiffMpr (q11_3 H _))   -- (4).✱11·11·3 (5)
  have h6 : QThm S (imp H (R² ⪽ R)) := QL.t3_27 _ _                               -- ✱3·27 (6)
  have h7 : QThm S (imp H (relEq R R²)) := qsyl (qcomp h5 h6) (qiffMp (q23_41 _ _))  -- (5).(6).✱23·41 (7)
  qcomp h7 (qsyl (QL.t3_26 _ _) h1)                                               -- (1).(7)

/-- ✱34·81 `⊢ : R = R̆ . R² ⪽ R . ≡ . R = R̆ . R² = R` [✱34·8 . ✱4·71]. ✱4·71 is used twice: for ✱34·8's R = R² (turned
    by ✱21·21), which adds the factor R² = R on the left, and for R² = R . ⊃ . R² ⪽ R (✱23·41), which takes the factor
    R² ⪽ R away; between the two the factors are regrouped (✱4·32, ✱4·3). -/
theorem q34_81 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (iff (QF.and (relEq R R̆) (R² ⪽ R)) (QF.and (relEq R R̆) (relEq R² R))) :=
  have h1 : QThm S (imp (QF.and (relEq R R̆) (R² ⪽ R)) (relEq R² R)) :=
    qsyl (qsyl (q34_8 R) (QL.t3_26 _ _)) (qiffMp (q21_21 _ _))                     -- ✱34·8
  have h2 : QThm S (imp (relEq R² R) (R² ⪽ R)) := qsyl (qiffMpr (q23_41 _ _)) (QL.t3_26 _ _)
  calc QF.and (relEq R R̆) (R² ⪽ R)
      ≡ QF.and (QF.and (relEq R R̆) (R² ⪽ R)) (relEq R² R) := QThm.mp h1 (qiffMp (QL.t4_71 _ _))  -- ✱4·71
    _ ≡ QF.and (relEq R R̆) (QF.and (relEq R² R) (R² ⪽ R)) :=
        qiffTrans (QL.t4_32 _ _ _) (qandCongrR _ (QL.t4_3 _ _))
    _ ≡ QF.and (relEq R R̆) (relEq R² R) :=
        qandCongrR _ (qiffSymm (QThm.mp h2 (qiffMp (QL.t4_71 _ _))))              -- ✱4·71

/-- ✱34·82 `⊢ :. R = R̆ . R² ⪽ R . ⊃ : x ∈ D'R . ≡ . xRx`. PM's Dem., line by line. In (2), ✱34·8 gives R = R | R̆
    (✱21·22), used at (x, x) (`qrelEqAt2`). -/
theorem q34_82 [Reducibility S] (R : V a → V a → QF V) (x : V a) :
    QThm S (imp (QF.and (relEq R R̆) (R² ⪽ R)) (iff (descCls (𝐃 ʻ R) fun α => x ∈ α) (relHolds x R x))) :=
  calc descCls (𝐃 ʻ R) (fun α => x ∈ α)
      ≡ relHolds x (R ❘ R̆) x := q34_33 R x                                        -- ✱34·33 (1)
    _ ≡[QF.and (relEq R R̆) (R² ⪽ R)] relHolds x R x :=
        qimpIffSymm (qsyl (q34_8 R) (qsyl (q21_22 _ _ _) (qrelEqAt2 _ _ x x)))     -- ✱34·8 (2) . (1).(2)

/-- `⊢ :. R = R̆ . ⊃ : xRy . ⊃ . yRx`: R = R̆ at (x, y), with ✱31·11. -/
theorem qsymAt [Reducibility S] (R : V a → V a → QF V) (x y : V a) :
    QThm S (imp (relEq R R̆) (imp (relHolds x R y) (relHolds y R x))) :=
  qsyl (qsyl (qrelEqAt2 R R̆ x y) (QL.t3_26 _ _)) (QThm.mp (qiffMp (q31_11 R x y)) (QL.t2_05 _ _ _))

/-- ✱34·83 `⊢ : R = R̆ . R² ⪽ R . xRy . ⊃ . R⃖'x = R⃖'y`, the three factors of Hp grouped from the left (✱4·34). PM's
    Dem., line by line, z real up to the last line; "[✱34·55.Hp]" is ✱34·55 for S = R at three real terms (✱10·1,
    ✱11·1), its hypothesis R² ⪽ R being the second factor of Hp. For "✱32·111" the classes are put for the
    descriptions by ✱32·131, which is the same identity turned (`qdescEq2`). -/
theorem q34_83 [Reducibility S] (R : V a → V a → QF V) (x y : V a) :
    QThm S (imp (QF.and (QF.and (relEq R R̆) (R² ⪽ R)) (relHolds x R y))
      (descCls (R⃖ ʻ x) fun γ => descCls (R⃖ ʻ y) fun δ => clsEq γ δ)) :=
  let H : QF V := QF.and (QF.and (relEq R R̆) (R² ⪽ R)) (relHolds x R y)
  have hs : QThm S (imp H (relEq R R̆)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have hx : QThm S (imp H (relHolds x R y)) := QL.t3_27 _ _
  have ht : ∀ u v w, QThm S (imp H (imp (QF.and (relHolds u R v) (relHolds v R w)) (relHolds u R w))) := fun u v w =>
    qsyl (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qiffMp (q34_55 R R)))
      (qsyl (q10_1 (fun u => all2 fun v w =>
          imp (QF.and (relHolds u R v) (relHolds v R w)) (relHolds u R w)) u)
        (q11_1 (fun v w => imp (QF.and (relHolds u R v) (relHolds v R w)) (relHolds u R w)) v w))  -- ✱34·55.Hp
  have hy : QThm S (imp H (relHolds y R x)) := qimpMpH hx (qsyl hs (qsymAt R x y))  -- ✱31·11
  have h1 : ∀ z, QThm S (imp H (imp (relHolds x R z) (relHolds y R z))) := fun z =>
    qimpImpTrans (qsyl hy (QL.t3_2 _ _)) (ht y x z)                               -- [✱3·2] [✱34·55.Hp] (1)
  have h2 : ∀ z, QThm S (imp H (imp (relHolds y R z) (relHolds x R z))) := fun z =>
    qimpImpTrans (qsyl hx (QL.t3_2 _ _)) (ht x y z)                               -- ✱3·2 [✱34·55.Hp] (2)
  calc H
      ⊃ fiff (fun z => relHolds x R z) (fun z => relHolds y R z) :=
        q10_11_21 fun z => qcomp (h1 z) (h2 z)                                    -- (1).(2) [✱10·11·21]
    _ ⊃ clsEq (fun z => relHolds x R z) (fun z => relHolds y R z) := qiffMp (q20_15 _ _)  -- [✱20·15]
    _ ⊃ descCls (R⃖ ʻ x) (fun γ => descCls (R⃖ ʻ y) fun δ => clsEq γ δ) :=
        qiffMpr (qdescEq2 (q32_131 R x) (q32_131 R y))                            -- [✱32·111]

/-- ✱34·84 `⊢ : R = R̆ . R² ⪽ R . y ∈ D'R . R⃖'x = R⃖'y . ⊃ . xRy`, the four factors of Hp grouped from the left. PM's
    Dem., line by line. In (2), ✱20·31 is used for the classes put for R⃖'x and R⃖'y, and z ∈ R⃖'x . ≡ . xRz is ✱32·181.
    -/
theorem q34_84 [Reducibility S] (R : V a → V a → QF V) (x y : V a) :
    QThm S (imp (QF.and (QF.and (QF.and (relEq R R̆) (R² ⪽ R)) (descCls (𝐃 ʻ R) fun α => y ∈ α))
        (descCls (R⃖ ʻ x) fun γ => descCls (R⃖ ʻ y) fun δ => clsEq γ δ)) (relHolds x R y)) :=
  let H : QF V := QF.and (QF.and (QF.and (relEq R R̆) (R² ⪽ R)) (descCls (𝐃 ʻ R) fun α => y ∈ α))
    (descCls (R⃖ ʻ x) fun γ => descCls (R⃖ ʻ y) fun δ => clsEq γ δ)
  have h1 : QThm S (imp H (relHolds y R y)) :=
    qsyl (QL.t3_26 _ _) (QThm.mp (qsyl (q34_82 R y) (QL.t3_26 _ _)) (QL.t3_31 _ _ _))  -- ✱34·82 (1)
  have k : ∀ u z, QThm S (iff (z ∈ fun w => relHolds u R w) (relHolds u R z)) := fun u z =>
    qiffTrans (qiffSymm (qdescClsAtCls (q32_131 R u) fun φ => mem z φ)) (q32_181 R u z)  -- ✱32·181
  have h2 : QThm S (imp H (iff (relHolds x R y) (relHolds y R y))) :=
    calc H
        ⊃ clsEq (fun z => relHolds x R z) (fun z => relHolds y R z) :=
          qsyl (QL.t3_27 _ _) (qiffMp (qdescEq2 (q32_131 R x) (q32_131 R y)))
      _ ⊃ fiff (fun z => relHolds x R z) (fun z => relHolds y R z) :=
          qiffMp (qiffTrans (q20_31 _ _) (q10_11_271 fun z => qiffIffCongr (k x z) (k y z)))  -- ✱32·181.✱20·31
      _ ⊃ iff (relHolds x R y) (relHolds y R y) :=
          q10_1 (fun z => iff (relHolds x R z) (relHolds y R z)) y                -- [✱10·1] (2)
  qimpMpH h1 (qsyl h2 (QL.t3_27 _ _))                                             -- (1).(2)

/-- ✱34·841 `⊢ : R = R̆ . R² ⪽ R . x ∈ D'R . R⃖'x = R⃖'y . ⊃ . xRy`, Hp grouped as in ✱34·84. PM's Dem., line by line.
    For ✱34·84 (y, x)/(x, y) the last factor of Hp is turned (✱20·21, for the classes); "[✱31·11.Hp]" is `qsymAt`. -/
theorem q34_841 [Reducibility S] (R : V a → V a → QF V) (x y : V a) :
    QThm S (imp (QF.and (QF.and (QF.and (relEq R R̆) (R² ⪽ R)) (descCls (𝐃 ʻ R) fun α => x ∈ α))
        (descCls (R⃖ ʻ x) fun γ => descCls (R⃖ ʻ y) fun δ => clsEq γ δ)) (relHolds x R y)) :=
  let H : QF V := QF.and (QF.and (QF.and (relEq R R̆) (R² ⪽ R)) (descCls (𝐃 ʻ R) fun α => x ∈ α))
    (descCls (R⃖ ʻ x) fun γ => descCls (R⃖ ʻ y) fun δ => clsEq γ δ)
  have h : QThm S (imp H (relHolds y R x)) :=
    qsyl (qandR (qiffMp (qiffTrans (qdescEq2 (q32_131 R x) (q32_131 R y))
      (qiffTrans (q20_21 _ _) (qiffSymm (qdescEq2 (q32_131 R y) (q32_131 R x))))))) (q34_84 R y x)  -- ✱34·84
  qimpMpH h (qsyl (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (qsymAt R y x))  -- [✱31·11.Hp]

/-- ✱34·85 `⊢ :. R = R̆ . R² ⪽ R . ⊃ : xRy . ≡ . x ∈ D'R . R⃖'x = R⃖'y` [✱34·83·841 . ✱33·14]. ✱34·83 and ✱34·841 are
    exported (✱3·3), ✱34·841 after its Hp is regrouped (✱4·32); x ∈ D'R is the first factor of ✱33·14, put under Hp by
    ✱2·02 and joined with ✱34·83 by ✱4·76. -/
theorem q34_85 [Reducibility S] (R : V a → V a → QF V) (x y : V a) :
    QThm S (imp (QF.and (relEq R R̆) (R² ⪽ R)) (iff (relHolds x R y) (QF.and (descCls (𝐃 ʻ R) fun α => x ∈ α)
      (descCls (R⃖ ʻ x) fun γ => descCls (R⃖ ʻ y) fun δ => clsEq γ δ)))) :=
  have h1 : QThm S (imp (relHolds x R y) (descCls (𝐃 ʻ R) fun α => x ∈ α)) :=
    qsyl (q33_14 R x y) (QL.t3_26 _ _)                                            -- ✱33·14
  qcomp (qsyl (qcomp (QThm.mp h1 (QL.t2_02 _ _)) (QThm.mp (q34_83 R x y) (QL.t3_3 _ _ _)))  -- ✱34·83
      (qiffMp (QL.t4_76 _ _ _)))
    (QThm.mp (qsyl (qiffMpr (QL.t4_32 _ _ _)) (q34_841 R x y)) (QL.t3_3 _ _ _))   -- ✱34·841

end PM

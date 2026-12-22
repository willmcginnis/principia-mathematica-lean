import PM.Star25
import PM.Star30
/-!
  ✱31: converses of relations (1910 print, pp. 251–254; summary pp. 251–252, numbered items pp. 252–254).
  The print has 27 numbered items: the definitions ✱31·01, ✱31·02 (p. 252) and 25 propositions, ✱31·1 to
  ✱31·52. All 25 are proved here.

  "If R is a relation, the relation which y has to x when xRy is called the converse of R" (p. 251):
    ✱31·01  Cnv = Q̂P̂{xQy . ≡_{x,y} . yPx}   Df   (`QF.Cnv`, a relation of relations)
    ✱31·02  P̆ = x̂ŷ(yPx)                      Df   (`QF.relConv P`, `P̆`)

  Two levels. P̆ is a relation between the same terms as P, written as in PM/Star21.lean by a formula with two
  holes; its terms' types are those of P in the other order, `V b → V a → QF V` for `P : V a → V b → QF V`.
  Cnv is one level up: "the relation of R̆ to R is called 'Cnv'" (p. 251), a relation between relations. PM's
  ✱21·08 and ✱21·081 define relations of relations, and PM/Star21.lean builds them as printed: such a
  relation R̂Ŝψ(R, S) is written by its defining expression `Ψ`, and P{R̂Ŝψ(R, S)}Q is `relRelHolds P Ψ Q`,
  eliminated through a predicative function φ!(R̂, Ŝ) of two relations (docs/CLASSES_OF_CLASSES.md). So Cnv
  is the expression `fun Q P => xQy ≡_{x,y} yPx`, and Q Cnv P is `relRelHolds Q Cnv P`. The definitions this
  file adds are ✱31·01, ✱31·02, and ✱30·01 and ✱30·02 for a relation of relations (below), all macros; no rule
  is added.

  Cnv'P is ✱30·01 for the relation Cnv and the argument P: (ιQ)(Q Cnv P), a description of a relation. PM uses
  ✱30's propositions for it by their numbers, as it uses those of ✱14 for relations (✱21·072, p. 213).
  As R'y is written in PM/Star30.lean by the condition of its description, Cnv'P is written by the
  condition Q Cnv P, an expression of the relation Q:
    Cnv'P                     `QF.relDescFun Cnv P`, notation `Cnv ʻ P`
    Cnv'Cnv'P (✱30·02)        `Cnv ʻ Cnv ʻ P`, the condition Q Cnv (Cnv'P) with [Cnv'P] . Q Cnv (Cnv'P)
    [Cnv'P] . f(Cnv'P)        `descRel (Cnv ʻ P) f`       (✱21·072)
    E!Cnv'P                   `exists1Rel (Cnv ʻ P)`      (the analogue of ✱14·02, PM/Star21.lean)

  Scope: "in the absence of any contrary indication, the scope of R'x is to be the smallest proposition,
  enclosed in dots or other brackets, in which the R'x in question occurs" (p. 246), and of several the one
  written first has the larger scope (p. 182). In ✱31·14, `Cnv'(P ∩̇ Q) = Cnv'P ∩̇ Cnv'Q`, that proposition is the
  identity, for all three descriptions: Cnv'P ∩̇ Cnv'Q is a relation, not a proposition. (Where classes and
  descriptions both occur, "the descriptions are to have a larger scope than the classes", p. 204.) In
  `x(Cnv'P)y . x(Cnv'Q)y`, a line of its Dem., each description's scope is the factor it occurs in. For ✱31·14,
  ✱31·15 and ✱31·16 another reading is proved too, in which ✱23·02, ✱23·03 or ✱23·04 is eliminated first: each
  description on the right of the identity then has as its scope the x(Cnv'P)y or x(Cnv'Q)y it occurs in, and
  the description on the left keeps the identity as its scope (`check_star31_14_inner_scope` and the two like
  it).

  This number uses analogues of earlier propositions for relations of relations and for descriptions of
  relations. ✱14·21's is in PM/Star21.lean (`qdescRelE`). Among those proved here are the four below, the first
  three along the lines of their originals, the fourth by another way than ✱14·241's (its docstring gives it),
  and a form of ✱14·272 (`qdescRelCongr`). (P. 206 says of classes that "the analogues of other
  propositions follow by merely repeating previous proofs" and will "be quoted by the numbers of the original
  propositions"; p. 212 calls ✱21's proofs "exactly analogous" to ✱20's.)
    ✱21·3   P{R̂Ŝψ(R, S)}Q . ≡ . ψ(P, Q)                      `qrelRel21_3`, for ψ(R, S) extensional in R and in S
    ✱21·57  X = (ιR)(ΦR) . ⊃ : gX . ≡ . g{(ιR)(ΦR)}          `qrel21_57`, for an extensional expression g
    ✱30·31  X = R'Y . ≡ : X R Y : Z R Y . ⊃_Z . Z = X         `qrel30_31`
    ✱30·4   E!R'Y . ⊃ : X = R'Y . ≡ . X R Y                   `qrel30_4`
  The premise that an expression of a relation is extensional is `RelExt`; `qrelCls20_3`, used for ✱21·4, has it
  too. The last two are proved for a description (ιZ)(ΦZ) of a relation with ΦZ extensional, as the condition
  Z R Y of R'Y is (`RelExpr.relRelHolds_left`). PM says that "every proposition about a relation expresses an
  extensional property of the determining function" (p. 213), and `relExpr_ext` proves the premise for the
  expressions PM's notation forms. ✱31·51 and ✱31·52 have the same premise for f, as ✱23·94 has for fR; PM does
  not print it.

  Statements were read from the page images of a scan of the 1910 print (pp. 251–254) and compared with the
  Gutenberg #78050 transcription; no difference in the numbered statements was found. Two Dem.s cite a
  number that is not the step taken. In ✱31·16 the print has ✱21·35 on the 2nd and 4th lines (there is no
  ✱21·35); Whitehead and Russell's own "Additional Errata to Volume I" (Vol II, 1912, p. [viii]) correct both
  to ✱23·35, which is followed here. The transcription applies the correction on the 2nd line only. In ✱31·14
  the print has ✱21·33 on the 2nd and 4th lines, where the step is ✱23·33 (✱21·33 is another proposition);
  that list has no entry for it.

  Each proof follows PM's Dem. line by line, with the differences its docstring names (✱31·34, for example,
  takes the last two steps in one), or, where PM gives only a bracketed hint, is built from the hint, not
  always in its order; the comment on each Lean line gives PM's line or hint. For "Similar proof" (✱31·15,
  ✱31·22, ✱31·24) the proof followed is that of the proposition before, named in the docstring.
  `data/star31_ledger.json` records, per proposition, which cited propositions are used, which are not and what
  stands in their place, and which further ones the proof uses. Steps done silently are those of
  PM/Star11.lean's header and of PM/Star14.lean's.

  Names: `q31_1` is ✱31·1, and so on. P, Q, R are relations, as in PM; the system of rules is `S`.
-/
namespace PM
open QF

namespace QF
variable {V : Ty → Type}
/-- ✱31·01 `Cnv = Q̂P̂{xQy . ≡_{x,y} . yPx}` Df: the defining expression of a relation of relations (✱21·08), Q the
    first and P the second. The terms of Q have the types of P's in the other order. -/
@[reducible] def Cnv {a b : Ty} : (V b → V a → QF V) → (V a → V b → QF V) → QF V :=
  fun Q P => fiff2 (fun x y => relHolds x Q y) (fun x y => relHolds y P x)
/-- ✱31·02 `P̆ = x̂ŷ(yPx)` Df -/
@[reducible] def relConv {a b : Ty} (P : V a → V b → QF V) : V b → V a → QF V := fun x y => relHolds y P x
/-- ✱30·01 for a relation of relations Ψ and a relation Y: Ψ'Y = (ιX)(X Ψ Y), the condition X Ψ Y as an expression
    of the relation X. `descRel (relDescFun Ψ Y) f` is [Ψ'Y] . f(Ψ'Y) (✱21·072). -/
@[reducible] def relDescFun {a b c d : Ty} (Ψ : (V a → V b → QF V) → (V c → V d → QF V) → QF V)
    (Y : V c → V d → QF V) : (V a → V b → QF V) → QF V :=
  fun X => relRelHolds X Ψ Y
/-- ✱30·02 for relations: Ψ'D for a description D of the argument, given by its condition: ✱30·01 is applied
    first, and then D is eliminated by ✱21·072 where it stands, with the scope X Ψ D (p. 248). -/
@[reducible] def relDescFunDesc {a b c d : Ty} (Ψ : (V a → V b → QF V) → (V c → V d → QF V) → QF V)
    (D : (V c → V d → QF V) → QF V) : (V a → V b → QF V) → QF V :=
  fun X => descRel D fun Y => relRelHolds X Ψ Y
end QF

/-! The notations (scoped to `PM`). Each unfolds to the definition it names. `ʻ` is that of PM/Star30.lean, for
    relations; the four are told apart by the types of their arguments. -/
/-- `P̆`: `relConv P` (✱31·02), PM's sign: the letter with a combining breve (U+0306) after it. (A letter that
    has a precomposed form with a breve, A, E, G, I, O or U, is read by Lean as another letter if so written;
    PM's letters for relations P, Q, R, S, T have none.) -/
scoped postfix:max "̆" => QF.relConv
/-- `Ψ ʻ Y`, Ψ a relation of relations: `relDescFun Ψ Y` (✱30·01). -/
scoped infixr:80 " ʻ " => QF.relDescFun
/-- `Ψ ʻ D`, D a description of a relation: `relDescFunDesc Ψ D` (✱30·02). -/
scoped infixr:80 " ʻ " => QF.relDescFunDesc

variable {V : Ty → Type} {S : Sys V} {a b c d : Ty}

/-! Checks of the notation: each statement is the definition it names. -/
theorem check_notation_relConv (P : V a → V b → QF V) : P̆ = fun x y => relHolds y P x := rfl
theorem check_notation_relDescFun (P : V a → V b → QF V) : (Cnv ʻ P) = fun Q => relRelHolds Q Cnv P := rfl
theorem check_notation_relDescFunDesc (P : V a → V b → QF V) :
    (Cnv ʻ Cnv ʻ P) = fun R => descRel (Cnv ʻ P) fun Q => relRelHolds R Cnv Q := rfl

/-! ## Expressions of a relation used below (`RelExpr`, PM/Star21.lean), each extensional by `relExpr_ext`

  The others are proved where they are used, by the tactic `rel_expr` (PM/Star25.lean) or from the constructors
  and lemmas of `RelExpr` and `RelExt`. `rel_expr` tries ∼ and ∨ before ✱21·01 at the relation itself, so it
  does not prove the first six below. The last, `descRel`, is a rule for any G with the premise `h`, which
  `rel_expr` does not use. -/
namespace RelExpr
/-- R = X as an expression of R (✱21·01 at R). -/
theorem relEq_left (X : V a → V b → QF V) : RelExpr fun R => relEq R X := .rel fun _ => .const _
/-- X = R as an expression of R: ✱21·01 at X, and then at R. -/
theorem relEq_right (X : V a → V b → QF V) : RelExpr fun R => relEq X R :=
  .ex fun _ => .and (.const _) (.rel fun _ => .const _)
/-- φ!(R, Y) as an expression of R (✱21·01 at R). -/
theorem relRelApp_left (φ : V (Ty.pred2 (Ty.pred2 a b) (Ty.pred2 c d))) (Y : V c → V d → QF V) :
    RelExpr fun R => relRelApp φ R Y := .rel fun _ => .const _
/-- φ!(X, R) as an expression of R: ✱21·01 at X, and then at R. -/
theorem relRelApp_right (φ : V (Ty.pred2 (Ty.pred2 a b) (Ty.pred2 c d))) (X : V a → V b → QF V) :
    RelExpr fun R => relRelApp φ X R := .ex fun _ => .and (.const _) (.rel fun _ => .const _)
/-- R Ψ Y, Ψ a relation of relations, as an expression of R (✱21·08, ✱21·081). -/
theorem relRelHolds_left (Ψ : (V a → V b → QF V) → (V c → V d → QF V) → QF V) (Y : V c → V d → QF V) :
    RelExpr fun R => relRelHolds R Ψ Y := .ex fun φ => .and (.const _) (relRelApp_left φ Y)
/-- X Ψ R, Ψ a relation of relations, as an expression of R (✱21·08, ✱21·081). -/
theorem relRelHolds_right (Ψ : (V a → V b → QF V) → (V c → V d → QF V) → QF V) (X : V a → V b → QF V) :
    RelExpr fun R => relRelHolds X Ψ R := .ex fun φ => .and (.const _) (relRelApp_right φ X)
/-- [(ιX)(ΦX)] . G(R, (ιX)(ΦX)) as an expression of R, R in the scope and not in the condition (✱21·072). -/
theorem descRel (Φ : (V c → V d → QF V) → QF V) {G : (V c → V d → QF V) → (V a → V b → QF V) → QF V}
    (h : ∀ θ, RelExpr (G (pf2 θ))) : RelExpr fun R => QF.descRel Φ fun T => G T R :=
  .ex fun θ => .and (.const _) (h θ)
end RelExpr

/-! ## Relations of relations: ✱21·3, and ✱21·57, ✱30·31 and ✱30·4 for descriptions of relations -/

/-- `qrelGen` for an expression Ψ(R, T) of two relations, extensional in each: at predicative relations it is the
    context Ψ{x̂ŷχ!(x, y), x̂ŷω!(x, y)} with ✱21·01 applied to R and then to T (`qrelGen` for R, and for T under
    (∃χ), on the second factor: ✱4·36 with ✱4·3, ✱10·11·281). -/
theorem qrelRelGen (Ψ : (V a → V b → QF V) → (V c → V d → QF V) → QF V)
    (h1 : ∀ T, RelExt S fun R => Ψ R T) (h2 : ∀ R, RelExt S fun T => Ψ R T)
    (θ : V (Ty.pred2 a b)) (η : V (Ty.pred2 c d)) :
    QThm S (iff (Ψ (pf2 θ) (pf2 η))
      (rel (pf2 θ) fun χ => rel (pf2 η) fun ω => Ψ (pf2 χ) (pf2 ω))) :=
  qiffTrans (qrelGen (fun R => Ψ R (pf2 η)) (h1 _) θ)
    (q10_11_281 fun χ => qandCongrR _ (qrelGen (fun T => Ψ (pf2 χ) T) (h2 _) η))

/-- ✱21·703, the analogue of ✱12·11 for two relations, for an extensional expression Ψ(R, T):
    `⊢ : (∃g) : Ψ(R, T) . ≡_{R,T} . g!(R, T)`. ✱21·703 for the context Ψ{x̂ŷχ!(x, y), x̂ŷω!(x, y)}, and `qrelRelGen`
    for the first member, under (R), (T) and (∃g) (✱10·11·27·28), as `qrelRed` has ✱21·7. -/
theorem qrelRelRed [Reducibility S] (Ψ : (V a → V b → QF V) → (V c → V d → QF V) → QF V)
    (h1 : ∀ T, RelExt S fun R => Ψ R T) (h2 : ∀ R, RelExt S fun T => Ψ R T) :
    QThm S (ex (τ := Ty.pred2 (Ty.pred2 a b) (Ty.pred2 c d)) fun g =>
      relAll fun R => relAll fun T => iff (Ψ R T) (relRelApp g R T)) :=
  QThm.mp (q21_703 fun χ ω => Ψ (pf2 χ) (pf2 ω))
    (q10_11_28 fun _ => q10_11_27 fun θ => q10_11_27 fun η =>
      qsyl (QThm.mp (qrelRelGen Ψ h1 h2 θ η) (QL.t3_2 _ _)) (QL.t4_22 _ _ _))        -- ✱21·703

/-- ✱11·1 for two relations, at relations P and Q whose defining functions need not be predicative:
    `⊢ : (R, T) . G(R, T) . ⊃ . G(P, Q)`, G extensional in each: the analogue of ✱10·1 (`qrelAllAtExt`) for R and
    then for T. That (T) . G(R, T) is extensional in R is ✱10·11·21 with ✱10·271. -/
theorem qrelAllAt2 [Reducibility S] (G : (V a → V b → QF V) → (V c → V d → QF V) → QF V)
    (h1 : ∀ T, RelExt S fun R => G R T) (h2 : ∀ R, RelExt S fun T => G R T)
    (P : V a → V b → QF V) (Q : V c → V d → QF V) :
    QThm S (imp (relAll fun R => relAll fun T => G R T) (G P Q)) :=
  qsyl (qrelAllAtExt (fun R => relAll fun T => G R T)
      (fun ψ χ => qsyl (q10_11_21 fun θ => h1 (pf2 θ) ψ χ) (q10_271 _ _)) P)
    (qrelAllAtExt (fun T => G P T) (h2 P) Q)

/-- An equivalence of two extensional expressions of a relation is extensional (✱4·86, `qimpIffIffCongr`). -/
theorem relExt_iff {F G : (V a → V b → QF V) → QF V} (hF : RelExt S F) (hG : RelExt S G) :
    RelExt S fun R => iff (F R) (G R) :=
  fun ψ χ => qimpIffIffCongr (hF ψ χ) (hG ψ χ)

/-- ✱21·3 for relations of relations: `⊢ : P{R̂T̂Ψ(R, T)}Q . ≡ . Ψ(P, Q)`, P and Q real (expressions x̂ŷψ(x, y)) and
    Ψ(R, T) extensional in R and in T. The lines of `qrelCls20_3` (PM/Star21.lean), for two arguments: ✱21·08 and
    ✱21·081 (the definitions, `qrelRel1`); ✱10·43 at P and Q (`qrelAllAt2` for ✱10·1, and ✱5·32) under (∃φ);
    ✱10·35 with p second (✱4·3); and ✱21·703 (`qrelRelRed`) for ✱12·11 (✱3·27, ✱3·2). -/
theorem qrelRel21_3 [Reducibility S] (Ψ : (V a → V b → QF V) → (V c → V d → QF V) → QF V)
    (h1 : ∀ T, RelExt S fun R => Ψ R T) (h2 : ∀ R, RelExt S fun T => Ψ R T)
    (P : V a → V b → QF V) (Q : V c → V d → QF V) : QThm S (iff (relRelHolds P Ψ Q) (Ψ P Q)) :=
  let H : V (Ty.pred2 (Ty.pred2 a b) (Ty.pred2 c d)) → QF V := fun φ =>
    relAll fun R => relAll fun T => iff (Ψ R T) (relRelApp φ R T)
  have e : ∀ φ, QThm S (imp (H φ) (iff (Ψ P Q) (relRelApp φ P Q))) := fun φ =>
    qrelAllAt2 (fun R T => iff (Ψ R T) (relRelApp φ R T))
      (fun T => relExt_iff (h1 T) (relExpr_ext (.relRelApp_left φ T)))
      (fun R => relExt_iff (h2 R) (relExpr_ext (.relRelApp_right φ R))) P Q
  calc relRelHolds P Ψ Q
      ≡ ex (fun φ => QF.and (H φ) (relRelApp φ P Q)) := qrelRel1 Ψ _               -- (✱21·08) . (✱21·081)
    _ ≡ ex (fun φ => QF.and (H φ) (Ψ P Q)) :=
        q10_11_281 fun φ => qiffSymm (QThm.mp (e φ) (qiffMp (QL.t5_32 _ _ _)))     -- [✱10·43]
    _ ≡ QF.and (ex H) (Ψ P Q) := qex_and_perm H (Ψ P Q)                            -- [✱10·35]
    _ ≡ Ψ P Q := qand_true_left (qrelRelRed Ψ h1 h2)                               -- [✱12·11]

/-- ✱21·57 for an extensional expression G: `⊢ :. X = (ιR)(ΦR) . ⊃ : GX . ≡ . G{(ιR)(ΦR)}`, the description having
    the larger scope. ✱21·57's lines (PM/Star21.lean), with the argument of ✱21·54 for G (`qrel54`, with ✱21·18
    for G, `qrel21_18`) in place of ✱21·54. -/
theorem qrel21_57 [Reducibility S] (X : V a → V b → QF V) (Φ G : (V a → V b → QF V) → QF V)
    (hG : RelExt S G) : QThm S (imp (descRel Φ fun T => relEq X T) (iff (G X) (descRel Φ G))) :=
  let A : QF V := relAll fun R => iff (Φ R) (relEq R X)
  have h1 : QThm S (imp (descRel Φ fun T => relEq X T) A) := qiffMp (qdescRelEq Φ X)  -- ✱14·1 . ✱21·54
  have h3 : QThm S (imp A (iff (descRel Φ G)
      (relEx fun T => QF.and (relAll fun R => iff (relEq R X) (relEq R T)) (G T)))) :=
    qsyl (q10_11_21 fun θ =>
        qsyl (q10_11_27 fun θ' => QL.t4_86 (Φ (pf2 θ')) (relEq (pf2 θ') X) (relEq (pf2 θ') (pf2 θ)))
          (qsyl (q10_271 _ _) (QL.t4_36 _ _ (G (pf2 θ)))))
      (q10_281 _ _)                                                               -- ✱14·1
  have h4 : QThm S (iff (relEx fun T => QF.and (relAll fun R => iff (relEq R X) (relEq R T)) (G T)) (G X)) :=
    qiffTrans (q10_11_281 fun θ => qandCongrL (G (pf2 θ))
        (qiffTrans (qrel183 X (pf2 θ)) (q21_21 X (pf2 θ))))                        -- ✱13·183
      (qrel54 G X fun θ => qrel21_18 G hG (pf2 θ) X)                               -- ✱21·54
  qsyl h1 (qimpIffSymm (qimpIffTransR h3 h4))

/-- ✱30·31 for a description of a relation: `⊢ :. X = (ιR)(ΦR) . ≡ : ΦX : ΦR . ⊃_R . R = X`, X real, ΦR extensional.
    With ΦR for R Ψ Y this is X = Ψ'Y . ≡ : X Ψ Y : R Ψ Y . ⊃_R . R = X. ✱30·31's proof, ✱30·3 and ✱14·122: ✱30·3
    is `qdescRelEq`, and ✱14·122's first line is ✱10·22 with ✱13·191, here ✱21·53 for ΦR (`qrel21_53`); the
    factors are commuted (✱4·3). -/
theorem qrel30_31 [Reducibility S] (Φ : (V a → V b → QF V) → QF V) (hΦ : RelExt S Φ) (X : V a → V b → QF V) :
    QThm S (iff (descRel Φ fun T => relEq X T) (QF.and (Φ X) (relAll fun R => imp (Φ R) (relEq R X)))) :=
  calc descRel Φ (fun T => relEq X T)
      ≡ relAll (fun R => iff (Φ R) (relEq R X)) := qdescRelEq Φ X                    -- ✱30·3
    _ ≡ QF.and (relAll fun R => imp (Φ R) (relEq R X)) (relAll fun R => imp (relEq R X) (Φ R)) :=
        q10_22 _ _                                                                -- ✱14·122: ✱10·22
    _ ≡ QF.and (relAll fun R => imp (Φ R) (relEq R X)) (Φ X) := qandCongrR _ (qrel21_53 Φ hΦ X)
    _ ≡ QF.and (Φ X) (relAll fun R => imp (Φ R) (relEq R X)) := QL.t4_3 _ _

/-- ✱30·4 for a description of a relation: `⊢ :. E!(ιR)(ΦR) . ⊃ : X = (ιR)(ΦR) . ≡ . ΦX`, X real, ΦR extensional:
    ✱14·241 for relations. If ΦR ≡_R R = T, then X = (ιR)(ΦR) is R = T ≡_R R = X (`qdescRelEq`, ✱4·86 under (R)),
    which is T = X (`qrel183`, the analogue of ✱13·183), that is X = T (✱21·21), which is ΦX (the analogue of ✱10·1
    at X, `qrelAllAtExt`); (∃T) is removed by ✱10·11·23. -/
theorem qrel30_4 [Reducibility S] (Φ : (V a → V b → QF V) → QF V) (hΦ : RelExt S Φ) (X : V a → V b → QF V) :
    QThm S (imp (exists1Rel Φ) (iff (descRel Φ fun T => relEq X T) (Φ X))) :=
  QThm.mp (q10_11 fun θ =>
    let H : QF V := relAll fun R => iff (Φ R) (relEq R (pf2 θ))
    calc descRel Φ (fun T => relEq X T)
        ≡ relAll (fun R => iff (Φ R) (relEq R X)) := qdescRelEq Φ X
      _ ≡[H] relAll (fun R => iff (relEq R (pf2 θ)) (relEq R X)) :=
          qsyl (q10_11_27 fun θ' => QL.t4_86 (Φ (pf2 θ')) (relEq (pf2 θ') (pf2 θ)) (relEq (pf2 θ') X))
            (q10_271 _ _)
      _ ≡ relEq (pf2 θ) X := qrel183 (pf2 θ) X
      _ ≡ relEq X (pf2 θ) := q21_21 _ _
      _ ≡[H] Φ X :=
          qimpIffSymm (qrelAllAtExt (fun R => iff (Φ R) (relEq R (pf2 θ)))
            (relExt_iff hΦ (relExt_rel _)) X)) (qiffMp (q10_23 _ _))

/-- ✱14·272 for descriptions of relations, with an asserted equivalence of the conditions: from `⊢ . ΦR ≡ Φ'R`,
    `⊢ : f(ιR)(ΦR) . ≡ . f(ιR)(Φ'R)` (✱4·86 under (R), ✱10·11·271; ✱4·36 under (∃T), ✱10·11·281). -/
theorem qdescRelCongr {Φ Φ' : (V a → V b → QF V) → QF V} (G : (V a → V b → QF V) → QF V)
    (h : ∀ θ : V (Ty.pred2 a b), QThm S (iff (Φ (pf2 θ)) (Φ' (pf2 θ)))) :
    QThm S (iff (descRel Φ G) (descRel Φ' G)) :=
  q10_11_281 fun θ => qandCongrL (G (pf2 θ))
    (q10_11_271 fun θ' => QThm.mp (h θ') (QL.t4_86 _ _ (relEq (pf2 θ') (pf2 θ))))

/-! ## ✱31·1–✱31·132 -/

/-- ✱31·1 `⊢ :. Q Cnv P . ≡ : xQy . ≡_{x,y} . yPx` [✱21·3 . (✱31·01)], Q and P real. ✱21·3 is its analogue for relations
    of relations, `qrelRel21_3`, at the defining expression of Cnv, extensional in Q and in P. -/
theorem q31_1 [Reducibility S] (Q : V b → V a → QF V) (P : V a → V b → QF V) :
    QThm S (iff (relRelHolds Q Cnv P) (fiff2 (fun x y => relHolds x Q y) (fun x y => relHolds y P x))) :=
  qrelRel21_3 Cnv (fun _ => relExpr_ext (by rel_expr)) (fun _ => relExpr_ext (by rel_expr)) Q P  -- ✱21·3 . (✱31·01)

/-- ✱31·101 `⊢ : Q Cnv P . R Cnv P . ⊃ . Q = R`. In PM's Dem., ✱31·1 is used on both factors of Hp (✱3·47);
    "[✱11·371]" needs yPx ≡_{x,y} xRy, the second factor turned (`qfiff2Symm`: ✱10·32 under (x)) on the second
    factor (✱3·47 with Id, `qandR`). -/
theorem q31_101 [Reducibility S] (Q R : V b → V a → QF V) (P : V a → V b → QF V) :
    QThm S (imp (QF.and (relRelHolds Q Cnv P) (relRelHolds R Cnv P)) (relEq Q R)) :=
  calc QF.and (relRelHolds Q Cnv P) (relRelHolds R Cnv P)
      ⊃ QF.and (fiff2 (fun x y => relHolds x Q y) fun x y => relHolds y P x)
          (fiff2 (fun x y => relHolds x R y) fun x y => relHolds y P x) :=
        QThm.mp (qandI (qiffMp (q31_1 Q P)) (qiffMp (q31_1 R P))) (QL.t3_47 _ _ _ _)  -- ✱31·1
    _ ⊃ fiff2 (fun x y => relHolds x Q y) (fun x y => relHolds x R y) :=
        qsyl (qandR (qiffMp (qfiff2Symm _ _))) (q11_371 _ _ _)                     -- [✱11·371]
    _ ⊃ relEq Q R := qiffMpr (q21_43 Q R)                                          -- [✱21·43]

/-- ✱31·11 `⊢ : xP̆y . ≡ . yPx` [✱21·3 . (✱31·02)] -/
theorem q31_11 [Reducibility S] (P : V a → V b → QF V) (x : V b) (y : V a) :
    QThm S (iff (relHolds x P̆ y) (relHolds y P x)) :=
  q21_3 P̆ x y                                                                    -- ✱21·3 . (✱31·02)

/-- ✱31·111 `⊢ . P̆ Cnv P` [✱31·1·11]. ✱31·11 is generalized over (x, y) by ✱11·11. -/
theorem q31_111 [Reducibility S] (P : V a → V b → QF V) : QThm S (relRelHolds P̆ Cnv P) :=
  QThm.mp (q11_11 fun x y => q31_11 P x y) (qiffMpr (q31_1 P̆ P))                  -- ✱31·1·11

/-- ✱31·12 `⊢ . P̆ = Cnv'P`, Cnv'P having the scope P̆ = Cnv'P. PM's Dem.: `✱31·101 . ⊃ ⊢ : Q Cnv P . P̆ Cnv P . ⊃ .
    Q = P̆ : [✱31·111] ⊃ ⊢ : Q Cnv P . ⊃ . Q = P̆` (1), the second factor put in by ✱3·21; `(1) . ✱10·11 . ✱31·111 . ⊃ ⊢ :
    P̆ Cnv P : Q Cnv P . ⊃_Q . Q = P̆ :`; `[✱30·31] ⊃ ⊢ . P̆ = Cnv'P`, ✱30·31 being its analogue for relations
    (`qrel30_31`). -/
theorem q31_12 [Reducibility S] (P : V a → V b → QF V) :
    QThm S (descRel (Cnv ʻ P) fun Q => relEq P̆ Q) :=
  have h1 : ∀ Q, QThm S (imp (relRelHolds Q Cnv P) (relEq Q P̆)) := fun Q =>
    qsyl (QThm.mp (q31_111 P) (QL.t3_21 _ _)) (q31_101 Q P̆ P)                      -- ✱31·101 [✱31·111] (1)
  QThm.mp (qandI (q31_111 P) (q10_11 fun θ => h1 (pf2 θ)))                         -- (1).✱10·11.✱31·111
    (qiffMpr (qrel30_31 (Cnv ʻ P) (relExpr_ext (.relRelHolds_left Cnv P)) P̆))                      -- [✱30·31]

/-- ✱31·13 `⊢ . E!Cnv'P` [✱14·21 . ✱31·12]: "any relation P has a converse" (p. 251). ✱14·21 is its analogue for
    descriptions of relations (`qdescRelE`: ✱10·5, ✱3·26), as in ✱21·56. -/
theorem q31_13 [Reducibility S] (P : V a → V b → QF V) : QThm S (exists1Rel (Cnv ʻ P)) :=
  QThm.mp (q31_12 P) (qdescRelE _ _)                                               -- ✱14·21 . ✱31·12

/-- P̆ put for Cnv'P in an extensional expression: `⊢ : [Cnv'P] . G(Cnv'P) . ≡ . G(P̆)`: ✱31·12, and ✱21·57 for G
    (`qrel21_57`). The step by which the propositions below pass between PM's "two notations for the converse
    of" P (p. 251). -/
theorem qcnvAt [Reducibility S] (P : V a → V b → QF V) (G : (V b → V a → QF V) → QF V) (hG : RelExt S G) :
    QThm S (iff (descRel (Cnv ʻ P) G) (G P̆)) :=
  qiffSymm (QThm.mp (q31_12 P) (qrel21_57 P̆ (Cnv ʻ P) G hG))

/-- `qcnvAt` for a generic context f{R} (`rel R f`), as xRy and R = Q are: ✱31·12 with ✱21·57 itself. -/
theorem qcnvAtRel [Reducibility S] (P : V a → V b → QF V) (f : V (Ty.pred2 b a) → QF V) :
    QThm S (iff (descRel (Cnv ʻ P) fun R => rel R f) (rel P̆ f)) :=
  qiffSymm (QThm.mp (q31_12 P) (q21_57 P̆ (Cnv ʻ P) f))

/-- `qcnvAt` for two converses, Cnv'P with the larger scope: `⊢ : [Cnv'P] : [Cnv'Q] . G(Cnv'P, Cnv'Q) : ≡ . G(P̆, Q̆)`.
    `qcnvAt` for Cnv'Q acts under (∃T), on the second factor (✱4·36 with ✱4·3, ✱10·11·281), and then for Cnv'P. -/
theorem qcnvAt2 [Reducibility S] (P : V a → V b → QF V) (Q : V c → V d → QF V)
    (G : (V b → V a → QF V) → (V d → V c → QF V) → QF V)
    (h1 : ∀ U, RelExt S fun T => G T U) (h2 : ∀ T, RelExt S fun U => G T U) :
    QThm S (iff (descRel (Cnv ʻ P) fun T => descRel (Cnv ʻ Q) fun U => G T U) (G P̆ Q̆)) :=
  qiffTrans (q10_11_281 fun θ => qandCongrR _ (qcnvAt Q (fun U => G (pf2 θ) U) (h2 _)))
    (qcnvAt P (fun T => G T Q̆) (h1 _))

/-- ✱31·131 `⊢ : x(Cnv'P)y . ≡ . yPx` [✱31·11·12 . ✱21·43]. From P̆ = Cnv'P (✱31·12), PM passes to
    xP̆y . ≡ . x(Cnv'P)y by ✱21·43; Cnv'P being a description, the step is ✱21·57, for the context xRy. -/
theorem q31_131 [Reducibility S] (P : V a → V b → QF V) (x : V b) (y : V a) :
    QThm S (iff (descRel (Cnv ʻ P) fun R => relHolds x R y) (relHolds y P x)) :=
  qiffTrans (qcnvAtRel P fun φ => relApp x φ y)                                   -- ✱31·12 . ✱21·57
    (q31_11 P x y)                                                                -- ✱31·11

/-- ✱31·132 `⊢ : Q Cnv P . ≡ . Q = Cnv'P . ≡ . Q = P̆` [✱30·4 . ✱31·13·12]. The chain is stated as `A ≡ B . B ≡ C`. ✱30·4 is
    its analogue for relations (`qrel30_4`), detached by ✱31·13 and read from right to left; the second link is
    ✱31·12 put in Q = Cnv'P (`qcnvAt`: ✱21·57). -/
theorem q31_132 [Reducibility S] (Q : V b → V a → QF V) (P : V a → V b → QF V) :
    QThm S (QF.and (iff (relRelHolds Q Cnv P) (descRel (Cnv ʻ P) fun R => relEq Q R))
      (iff (descRel (Cnv ʻ P) fun R => relEq Q R) (relEq Q P̆))) :=
  qandI (qiffSymm (QThm.mp (q31_13 P) (qrel30_4 (Cnv ʻ P) (relExpr_ext (.relRelHolds_left Cnv P)) Q)))  -- ✱30·4 . ✱31·13
    (qcnvAt P (fun R => relEq Q R) (relExpr_ext (.relEq_right Q)))                 -- ✱31·12

/-! ## ✱31·14–✱31·18 -/

/-- The last step of ✱31·14's Dem. and of ✱31·15's, "(1) . ✱11·11 . ✱21·43 . ⊃ ⊢ . Prop", for descriptions with the
    identity as their scope: from `⊢ : x(Cnv'M)y . ≡ . x{F(Cnv'P, Cnv'Q)}y` for all x, y,
    `⊢ . Cnv'M = F(Cnv'P, Cnv'Q)`, F an expression whose value is a relation, x{F(T, U)}y being in T, and in U, an
    expression that PM's notation forms (`RelExpr`), and so extensional. The converses are put for the
    descriptions in both (`qcnvAt`, `qcnvAtRel`, `qcnvAt2`), and ✱11·11 and ✱21·43 (`qrelEqI`) are used between
    them. -/
theorem qcnvEqI2 [Reducibility S] {M P Q : V a → V b → QF V}
    (F : (V b → V a → QF V) → (V b → V a → QF V) → V b → V a → QF V)
    (h1 : ∀ U x y, RelExpr fun T => F T U x y) (h2 : ∀ T x y, RelExpr fun U => F T U x y)
    (h : ∀ x y, QThm S (iff (descRel (Cnv ʻ M) fun R => relHolds x R y)
      (descRel (Cnv ʻ P) fun T => descRel (Cnv ʻ Q) fun U => relHolds x (F T U) y))) :
    QThm S (descRel (Cnv ʻ M) fun R => descRel (Cnv ʻ P) fun T => descRel (Cnv ʻ Q) fun U => relEq R (F T U)) :=
  have e1 : ∀ (f : V (Ty.pred2 b a) → QF V) U, RelExt S fun T => rel (F T U) f := fun _ U =>
    relExpr_ext (.relOf (h1 U) fun _ => .const _)
  have e2 : ∀ (f : V (Ty.pred2 b a) → QF V) T, RelExt S fun U => rel (F T U) f := fun _ T =>
    relExpr_ext (.relOf (h2 T) fun _ => .const _)
  have k : QThm S (relEq M̆ (F P̆ Q̆)) := qrelEqI fun x y =>
    qiffTrans (qiffSymm (qcnvAtRel M _))
      (qiffTrans (h x y) (qcnvAt2 P Q (fun T U => relHolds x (F T U) y) (e1 _) (e2 _)))
  QThm.mp k (qiffMpr (qiffTrans
    (qcnvAt M (fun R => descRel (Cnv ʻ P) fun T => descRel (Cnv ʻ Q) fun U => relEq R (F T U))
      (relExpr_ext (.descRel _ fun _ => .descRel _ fun _ => .relEq_left _)))
    (qcnvAt2 P Q (fun T U => relEq M̆ (F T U))
      (fun U => relExpr_ext (.ex fun _ => .and (.const _) (.relOf (h1 U) fun _ => .const _)))
      (fun T => relExpr_ext (.ex fun _ => .and (.const _) (.relOf (h2 T) fun _ => .const _))))))

/-- ✱31·14 `⊢ . Cnv'(P ∩̇ Q) = Cnv'P ∩̇ Cnv'Q`, each of the three descriptions with the identity as its scope, in the
    order in which they are written. PM's Dem.:
    `✱31·131 . ⊃ ⊢ : x{Cnv'(P ∩̇ Q)}y . ≡ . y(P ∩̇ Q)x .` `[✱21·33] ≡ . yPx . yQx .` `[✱31·131] ≡ . x(Cnv'P)y . x(Cnv'Q)y .`
    `[✱21·33] ≡ . x{Cnv'P ∩̇ Cnv'Q}y` (1); `(1) . ✱11·11 . ✱21·43 . ⊃ ⊢ . Prop`. PM's ✱21·33 is ✱23·33 (the file header).
    ✱31·131 is used on both factors by ✱4·38. In the last line of (1), Cnv'P and Cnv'Q have the scope
    x{Cnv'P ∩̇ Cnv'Q}y, wider than in the line before, and in the statement the scope is the identity: both
    changes of scope, and the use of ✱21·43 for descriptions, are made by putting P̆ for Cnv'P (`qcnvAt`,
    `qcnvAtRel`, `qcnvAt2`, `qcnvEqI2`: ✱31·12 with ✱21·57). -/
theorem q31_14 [Reducibility S] (P Q : V a → V b → QF V) :
    QThm S (descRel (Cnv ʻ (P ∩̇ Q)) fun R => descRel (Cnv ʻ P) fun T => descRel (Cnv ʻ Q) fun U =>
      relEq R (T ∩̇ U)) :=
  qcnvEqI2 (fun T U => T ∩̇ U) (fun _ _ _ => by rel_expr) (fun _ _ _ => by rel_expr) fun x y =>
    calc descRel (Cnv ʻ (P ∩̇ Q)) (fun R => relHolds x R y)
        ≡ relHolds y (P ∩̇ Q) x := q31_131 (P ∩̇ Q) x y                              -- ✱31·131
      _ ≡ QF.and (relHolds y P x) (relHolds y Q x) := q23_33 P Q y x              -- [✱23·33]
      _ ≡ QF.and (descRel (Cnv ʻ P) fun T => relHolds x T y) (descRel (Cnv ʻ Q) fun U => relHolds x U y) :=
          qandIffCongr (qiffSymm (q31_131 P x y)) (qiffSymm (q31_131 Q x y))      -- [✱31·131]
      _ ≡ descRel (Cnv ʻ P) (fun T => descRel (Cnv ʻ Q) fun U => relHolds x (T ∩̇ U) y) :=
          qiffTrans (qandIffCongr (qcnvAtRel P _) (qcnvAtRel Q _))
            (qiffTrans (qiffSymm (q23_33 P̆ Q̆ x y))                                -- [✱23·33] (1)
              (qiffSymm (qcnvAt2 P Q (fun T U => relHolds x (T ∩̇ U) y)
                (fun _ => relExpr_ext (by rel_expr)) (fun _ => relExpr_ext (by rel_expr)))))

/-- ✱31·14 with ∩̇ eliminated by ✱23·02 before the descriptions: Cnv'P has the scope x(Cnv'P)y and Cnv'Q the scope
    x(Cnv'Q)y, in Cnv'(P ∩̇ Q) = x̂ŷ{x(Cnv'P)y . x(Cnv'Q)y}. This expands ✱23·02 before assigning the
    scopes p. 246 describes; the numbered theorem assigns them first (the file header). -/
theorem check_star31_14_inner_scope [Reducibility S] (P Q : V a → V b → QF V) :
    QThm S (descRel (Cnv ʻ (P ∩̇ Q)) fun R => relEq R fun x y =>
      QF.and (descRel (Cnv ʻ P) fun T => relHolds x T y) (descRel (Cnv ʻ Q) fun U => relHolds x U y)) :=
  QThm.mp (QThm.mp (q11_11 fun x y => qiffTrans (q23_33 P Q y x)
      (qandIffCongr (qiffSymm (q31_131 P x y)) (qiffSymm (q31_131 Q x y)))) (qiffMp (q21_15 (P ∩̇ Q)̆ _)))
    (qiffMpr (qcnvAtRel (P ∩̇ Q) _))

/-- ✱31·15 `⊢ . Cnv'(P ⊍ Q) = Cnv'P ⊍ Cnv'Q` [Similar proof]: ✱31·14's, with ✱23·34 for ✱23·33 and ✱4·39 for ✱4·38. The
    scopes are ✱31·14's. -/
theorem q31_15 [Reducibility S] (P Q : V a → V b → QF V) :
    QThm S (descRel (Cnv ʻ (P ⊍ Q)) fun R => descRel (Cnv ʻ P) fun T => descRel (Cnv ʻ Q) fun U =>
      relEq R (T ⊍ U)) :=
  qcnvEqI2 (fun T U => T ⊍ U) (fun _ _ _ => by rel_expr) (fun _ _ _ => by rel_expr) fun x y =>
    calc descRel (Cnv ʻ (P ⊍ Q)) (fun R => relHolds x R y)
        ≡ relHolds y (P ⊍ Q) x := q31_131 (P ⊍ Q) x y                              -- ✱31·131
      _ ≡ .or (relHolds y P x) (relHolds y Q x) := q23_34 P Q y x                 -- [✱23·34]
      _ ≡ .or (descRel (Cnv ʻ P) fun T => relHolds x T y) (descRel (Cnv ʻ Q) fun U => relHolds x U y) :=
          qorIffCongr (qiffSymm (q31_131 P x y)) (qiffSymm (q31_131 Q x y))       -- [✱31·131]
      _ ≡ descRel (Cnv ʻ P) (fun T => descRel (Cnv ʻ Q) fun U => relHolds x (T ⊍ U) y) :=
          qiffTrans (qorIffCongr (qcnvAtRel P _) (qcnvAtRel Q _))
            (qiffTrans (qiffSymm (q23_34 P̆ Q̆ x y))                                -- [✱23·34] (1)
              (qiffSymm (qcnvAt2 P Q (fun T U => relHolds x (T ⊍ U) y)
                (fun _ => relExpr_ext (by rel_expr)) (fun _ => relExpr_ext (by rel_expr)))))

/-- ✱31·15 with the other reading of the scopes, as `check_star31_14_inner_scope`. -/
theorem check_star31_15_inner_scope [Reducibility S] (P Q : V a → V b → QF V) :
    QThm S (descRel (Cnv ʻ (P ⊍ Q)) fun R => relEq R fun x y =>
      .or (descRel (Cnv ʻ P) fun T => relHolds x T y) (descRel (Cnv ʻ Q) fun U => relHolds x U y)) :=
  QThm.mp (QThm.mp (q11_11 fun x y => qiffTrans (q23_34 P Q y x)
      (qorIffCongr (qiffSymm (q31_131 P x y)) (qiffSymm (q31_131 Q x y)))) (qiffMp (q21_15 (P ⊍ Q)̆ _)))
    (qiffMpr (qcnvAtRel (P ⊍ Q) _))

/-- ✱31·16 `⊢ . Cnv'∸P = ∸(Cnv'P)`, both descriptions with the identity as their scope. PM's Dem.:
    `✱31·131 . ⊃ ⊢ : x(Cnv'∸P)y . ≡ . y ∸P x .` `[✱23·35] ≡ . ∼(yPx) .` `[✱31·131] ≡ . ∼{x(Cnv'P)y} .`
    `[✱23·35] ≡ . x{∸(Cnv'P)}y` (1); `(1) . ✱11·11 . ✱21·43 . ⊃ ⊢ . Prop`. ✱23·35 is PM's own correction of the printed
    ✱21·35 (the file header), and
    ✱31·131 is used inside the negation by ✱4·11. The changes of scope are made as in ✱31·14 (`qcnvAt`). -/
theorem q31_16 [Reducibility S] (P : V a → V b → QF V) :
    QThm S (descRel (Cnv ʻ (∸P)) fun R => descRel (Cnv ʻ P) fun T => relEq R (∸T)) :=
  have h1 : ∀ x y, QThm S (iff (descRel (Cnv ʻ (∸P)) fun R => relHolds x R y)
      (descRel (Cnv ʻ P) fun T => relHolds x (∸T) y)) := fun x y =>
    calc descRel (Cnv ʻ (∸P)) (fun R => relHolds x R y)
        ≡ relHolds y (∸P) x := q31_131 (∸P) x y                                    -- ✱31·131
      _ ≡ .neg (relHolds y P x) := q23_35 P y x                                   -- [✱23·35]
      _ ≡ .neg (descRel (Cnv ʻ P) fun T => relHolds x T y) := qiffNeg (qiffSymm (q31_131 P x y))  -- [✱31·131]
      _ ≡ descRel (Cnv ʻ P) (fun T => relHolds x (∸T) y) :=
          qiffTrans (qiffNeg (qcnvAtRel P _)) (qiffTrans (qiffSymm (q23_35 P̆ x y))  -- [✱23·35] (1)
            (qiffSymm (qcnvAt P (fun T => relHolds x (∸T) y) (relExpr_ext (by rel_expr)))))
  have h2 : QThm S (relEq (∸P)̆ (∸P̆)) := qrelEqI fun x y =>                        -- (1).✱11·11.✱21·43
    qiffTrans (qiffSymm (qcnvAtRel (∸P) _)) (qiffTrans (h1 x y)
      (qcnvAt P (fun T => relHolds x (∸T) y) (relExpr_ext (by rel_expr))))
  QThm.mp h2 (qiffMpr (qiffTrans
    (qcnvAt (∸P) (fun R => descRel (Cnv ʻ P) fun T => relEq R (∸T))
      (relExpr_ext (.descRel _ fun _ => .relEq_left _)))
    (qcnvAt P (fun T => relEq (∸P)̆ (∸T))
      (relExpr_ext (.ex fun _ => .and (.const _) (.relOf (fun _ _ => by rel_expr) fun _ => .const _))))))

/-- ✱31·16 with the other reading of the scope of Cnv'P, as `check_star31_14_inner_scope`. -/
theorem check_star31_16_inner_scope [Reducibility S] (P : V a → V b → QF V) :
    QThm S (descRel (Cnv ʻ (∸P)) fun R => relEq R fun x y =>
      .neg (descRel (Cnv ʻ P) fun T => relHolds x T y)) :=
  QThm.mp (QThm.mp (q11_11 fun x y => qiffTrans (q23_35 P y x) (qiffNeg (qiffSymm (q31_131 P x y))))
      (qiffMp (q21_15 (∸P)̆ _)))
    (qiffMpr (qcnvAtRel (∸P) _))

/-- ✱31·17 `⊢ :. y = P̆'x . ≡ : xPz . ≡_z . z = y` [✱30·3 . ✱31·11]. ✱31·11 is put for the first member of ≡_z by ✱4·86,
    under (z) by ✱10·11·271. P̆'x is ✱30·01 for the relation P̆ (`P̆ ʻ x`). -/
theorem q31_17 [Reducibility S] (P : V a → V b → QF V) (x : V a) (y : V b) :
    QThm S (iff (desc (P̆ ʻ x) fun z => ident y z) (fiff (fun z => relHolds x P z) fun z => ident z y)) :=
  qiffTrans (q30_3 P̆ y x)                                                        -- ✱30·3
    (q10_11_271 fun z => QThm.mp (q31_11 P z x) (QL.t4_86 _ _ (ident z y)))       -- ✱31·11

/-- ✱31·18 `⊢ :. E!P̆'x . ≡ : (∃y) : xPz . ≡_z . z = y` [✱30·2 . ✱31·11]. ✱31·11 is used as in ✱31·17, under (∃y) by
    ✱10·11·281. -/
theorem q31_18 [Reducibility S] (P : V a → V b → QF V) (x : V a) :
    QThm S (iff (exists1 (P̆ ʻ x)) (ex fun y => fiff (fun z => relHolds x P z) fun z => ident z y)) :=
  qiffTrans (q30_2 P̆ x)                                                          -- ✱30·2
    (q10_11_281 fun y => q10_11_271 fun z => QThm.mp (q31_11 P z x) (QL.t4_86 _ _ (ident z y)))  -- ✱31·11

/-! ## ✱31·21–✱31·24: Λ̇ and V̇ -/

/-- ✱31·21 `⊢ . Cnv'Λ̇ = Λ̇`. PM's Dem.: `✱31·131 . ⊃ ⊢ : x(Cnv'Λ̇)y . ≡ . yΛ̇x : [✱25·105] ⊃ ⊢ . ∼x(Cnv'Λ̇)y` (1),
    ✱25·105 used at (y, x) by ✱11·1, and the equivalence under ∼ by ✱4·11; `(1) . ✱11·11 . ✱25·15 . ⊃ ⊢ . Prop`, ✱25·15 being used
    for the converse of Λ̇, put for Cnv'Λ̇ by `qcnvAtRel` (✱31·12 with ✱21·57). -/
theorem q31_21 [Reducibility S] :
    QThm S (descRel (Cnv ʻ (Λ̇ : V a → V b → QF V)) fun R => relEq R Λ̇) :=
  have h1 : ∀ (x : V b) (y : V a),
      QThm S (.neg (descRel (Cnv ʻ (Λ̇ : V a → V b → QF V)) fun R => relHolds x R y)) := fun x y =>
    QThm.mp (QThm.mp q25_105 (q11_1 _ y x)) (qiffMpr (qiffNeg (q31_131 Λ̇ x y)))    -- ✱31·131 [✱25·105] (1)
  QThm.mp (QThm.mp (q11_11 fun x y => QThm.mp (h1 x y) (qiffMp (qiffNeg (qcnvAtRel Λ̇ _))))
      (qiffMp (q25_15 _)))                                                        -- (1).✱11·11.✱25·15
    (qiffMpr (qcnvAtRel Λ̇ _))

/-- ✱31·22 `⊢ . Cnv'V̇ = V̇` [Similar proof]: ✱31·21's, with ✱25·104 for ✱25·105 and ✱25·14 for ✱25·15. -/
theorem q31_22 [Reducibility S] :
    QThm S (descRel (Cnv ʻ (𝐕̇ : V a → V b → QF V)) fun R => relEq R 𝐕̇) :=
  have h1 : ∀ (x : V b) (y : V a),
      QThm S (descRel (Cnv ʻ (𝐕̇ : V a → V b → QF V)) fun R => relHolds x R y) := fun x y =>
    QThm.mp (QThm.mp q25_104 (q11_1 _ y x)) (qiffMpr (q31_131 𝐕̇ x y))             -- ✱31·131 [✱25·104] (1)
  QThm.mp (QThm.mp (q11_11 fun x y => QThm.mp (h1 x y) (qiffMp (qcnvAtRel 𝐕̇ _)))
      (qiffMp (q25_14 _)))                                                        -- (1).✱11·11.✱25·14
    (qiffMpr (qcnvAtRel 𝐕̇ _))

/-- ✱31·23 `⊢ : P̆ = V̇ . ≡ . P = V̇`. ✱31·11 is generalized over (x, y) by ✱11·11 for ✱11·33. -/
theorem q31_23 [Reducibility S] (P : V a → V b → QF V) : QThm S (iff (relEq P̆ 𝐕̇) (relEq P 𝐕̇)) :=
  calc relEq P̆ 𝐕̇
      ≡ all2 (fun x y => relHolds x P̆ y) := qiffSymm (q25_14 P̆)                     -- ✱25·14
    _ ≡ all2 (fun x y => relHolds y P x) := QThm.mp (q11_11 fun x y => q31_11 P x y) (q11_33 _ _)  -- [✱31·11.✱11·33]
    _ ≡ all2 (fun y x => relHolds y P x) := q11_2 _                                -- [✱11·2]
    _ ≡ relEq P 𝐕̇ := q25_14 P                                                      -- [✱25·14]

/-- ✱31·24 `⊢ : P̆ = Λ̇ . ≡ . P = Λ̇` [Similar proof]: ✱31·23's, with ✱25·15 for ✱25·14, and ✱31·11 under ∼ by ✱4·11. -/
theorem q31_24 [Reducibility S] (P : V a → V b → QF V) : QThm S (iff (relEq P̆ Λ̇) (relEq P Λ̇)) :=
  calc relEq P̆ Λ̇
      ≡ all2 (fun x y => .neg (relHolds x P̆ y)) := qiffSymm (q25_15 P̆)              -- ✱25·15
    _ ≡ all2 (fun x y => .neg (relHolds y P x)) :=
        QThm.mp (q11_11 fun x y => qiffNeg (q31_11 P x y)) (q11_33 _ _)            -- [✱31·11.✱11·33]
    _ ≡ all2 (fun y x => .neg (relHolds y P x)) := q11_2 _                         -- [✱11·2]
    _ ≡ relEq P Λ̇ := q25_15 P                                                      -- [✱25·15]

/-! ## ✱31·32–✱31·41 -/

/-- ✱31·32 `⊢ : P = Q . ≡ . P̆ = Q̆`. "[✱4·86·21 . ✱31·11]" replaces both members of the equivalence, under (x, y) by
    ✱11·11·33 (`qfiff2Congr`). -/
theorem q31_32 [Reducibility S] (P Q : V a → V b → QF V) : QThm S (iff (relEq P Q) (relEq P̆ Q̆)) :=
  calc relEq P Q
      ≡ fiff2 (fun x y => relHolds x P y) (fun x y => relHolds x Q y) := q21_43 P Q  -- ✱21·43
    _ ≡ fiff2 (fun x y => relHolds y P̆ x) (fun x y => relHolds y Q̆ x) :=
        qfiff2Congr (fun x y => qiffSymm (q31_11 P y x)) fun x y => qiffSymm (q31_11 Q y x)  -- [✱4·86·21.✱31·11]
    _ ≡ fiff2 (fun y x => relHolds y P̆ x) (fun y x => relHolds y Q̆ x) := q11_2 _    -- [✱11·2]
    _ ≡ relEq P̆ Q̆ := qiffSymm (q21_43 P̆ Q̆)                                        -- [✱21·43]

/-- `qcnvAt` for Cnv'Cnv'P: `⊢ : [Cnv'Cnv'P] . G(Cnv'Cnv'P) . ≡ . G(P̆̆)`, P̆̆ the converse of P̆. In its condition
    Q Cnv (Cnv'P), P̆ is put for Cnv'P (`qcnvAt`, under (Q) by `qdescRelCongr`), and then P̆̆ for Cnv'P̆. -/
theorem qcnvCnvAt [Reducibility S] (P : V a → V b → QF V) (G : (V a → V b → QF V) → QF V) (hG : RelExt S G) :
    QThm S (iff (descRel (Cnv ʻ Cnv ʻ P) G) (G P̆̆)) :=
  qiffTrans (qdescRelCongr G fun θ =>
      qcnvAt P (fun Q => relRelHolds (pf2 θ) Cnv Q) (relExpr_ext (.relRelHolds_right Cnv _)))
    (qcnvAt P̆ G hG)

/-- ✱31·33 `⊢ . Cnv'Cnv'P = P`: "any relation is the converse of its converse" (p. 251). PM's Dem.: `✱31·131 . ⊃ ⊢ :
    x(Cnv'Cnv'P)y . ≡ . y(Cnv'P)x .` `[✱31·131] ≡ . xPy` (1); `(1) . ✱11·11 . ✱21·43 . ⊃ ⊢ . Prop`. In the first line
    ✱31·131 is used for the argument Cnv'P, a description: P̆ is put for it (`qcnvCnvAt`, `qcnvAtRel`), and the line
    becomes x P̆̆ y . ≡ . y P̆ x, which is ✱31·11 for the relation P̆. In the last step P̆̆ is put for Cnv'Cnv'P in the
    same way. -/
theorem q31_33 [Reducibility S] (P : V a → V b → QF V) :
    QThm S (descRel (Cnv ʻ Cnv ʻ P) fun R => relEq R P) :=
  have h1 : ∀ x y, QThm S (iff (descRel (Cnv ʻ Cnv ʻ P) fun R => relHolds x R y) (relHolds x P y)) := fun x y =>
    calc descRel (Cnv ʻ Cnv ʻ P) (fun R => relHolds x R y)
        ≡ descRel (Cnv ʻ P) (fun R => relHolds y R x) :=
          qiffTrans (qcnvCnvAt P _ (relExt_rel _)) (qiffTrans (q31_11 P̆ x y)
            (qiffSymm (qcnvAtRel P _)))                               -- ✱31·131
      _ ≡ relHolds x P y := q31_131 P y x                                         -- [✱31·131] (1)
  QThm.mp (qrelEqI fun x y => qiffTrans (qiffSymm (qcnvCnvAt P _ (relExt_rel _))) (h1 x y))  -- (1).✱11·11.✱21·43
    (qiffMpr (qcnvCnvAt P (fun R => relEq R P) (relExt_rel _)))

/-- ✱31·33 in the other notation for the converse, `⊢ . P̆̆ = P` ("✱31·33·12", `qcnvCnvAt`). -/
theorem qconvConv [Reducibility S] (P : V a → V b → QF V) : QThm S (relEq P̆̆ P) :=
  QThm.mp (q31_33 P) (qiffMp (qcnvCnvAt P (fun R => relEq R P) (relExt_rel _)))

/-- ✱31·34 `⊢ : P = Q̆ . ≡ . Q = P̆`. PM's Dem.: `✱31·32 . ⊃ ⊢ : P = Q̆ . ≡ . P̆ = Cnv'Q̆`
    `[✱31·12·32] = Cnv'Cnv'Q` `[✱31·33] = Q`. ✱31·32 gives P̆ = Q̆̆; Q is put for Q̆̆ (`qconvConv`, ✱31·33 with ✱31·12) in the second member (`qrelEqR`: ✱21·22,
    ✱21·24 with Exp and Comp); and P̆ = Q, PM's last line, is turned by ✱21·21 into the statement's Q = P̆. -/
theorem q31_34 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V a → QF V) :
    QThm S (iff (relEq P Q̆) (relEq Q P̆)) :=
  calc relEq P Q̆
      ≡ relEq P̆ Q̆̆ := q31_32 P Q̆                                                   -- ✱31·32
    _ ≡ relEq P̆ Q := QThm.mp (qconvConv Q) (qrelEqR _ _ P̆)                         -- [✱31·12·32] [✱31·33]
    _ ≡ relEq Q P̆ := q21_21 _ _

/-- ✱31·4 `⊢ : P ⪽ Q . ≡ . P̆ ⪽ Q̆` [✱31·11 . ✱11·33]. ✱31·11 replaces both members of ⊃_{x,y} (✱4·84, ✱4·85, ✱11·11·33:
    `qfimp2Congr`), and the order of the variables is changed by ✱11·2, as in ✱31·32. -/
theorem q31_4 [Reducibility S] (P Q : V a → V b → QF V) : QThm S (iff (P ⪽ Q) (P̆ ⪽ Q̆)) :=
  qiffTrans (qfimp2Congr (fun x y => qiffSymm (q31_11 P y x)) fun x y => qiffSymm (q31_11 Q y x))  -- ✱31·11.✱11·33
    (q11_2 fun x y => imp (relHolds y P̆ x) (relHolds y Q̆ x))

/-- ✱31·41 `⊢ : P ⪽ Q̆ . ≡ . P̆ ⪽ Q` [✱31·4·33·12]. ✱31·4 gives P̆ ⪽ Q̆̆, and Q is put for Q̆̆ (`qconvConv`: ✱31·33·12) by
    ✱21·18 for P̆ ⪽ R (`qrel21_18`). -/
theorem q31_41 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V a → QF V) :
    QThm S (iff (P ⪽ Q̆) (P̆ ⪽ Q)) :=
  qiffTrans (q31_4 P Q̆)                                                          -- ✱31·4
    (QThm.mp (qconvConv Q)
      (qrel21_18 (fun R => P̆ ⪽ R) (relExpr_ext (.relSubset_right P̆)) Q̆̆ Q))         -- ✱31·33·12

/-! ## ✱31·5–✱31·52 -/

/-- ✱31·5 `⊢ : ∃̇!P . ≡ . ∃̇!P̆` [✱31·24 . Transp . ✱25·54]; Transp is ✱4·11. -/
theorem q31_5 [Reducibility S] (P : V a → V b → QF V) : QThm S (iff (relNonempty P) (relNonempty P̆)) :=
  qiffTrans (q25_54 P) (qiffTrans (qiffNeg (qiffSymm (q31_24 P))) (qiffSymm (q25_54 P̆)))

/-- f(P̆) is an extensional expression of P when fR is one of R: from ψ(x, y) ≡_{x,y} χ(x, y), the defining functions
    of the two converses are formally equivalent, by ✱21·11 for the context of yPx, under (x, y) by ✱10·11·21. -/
theorem relExt_conv {F : (V b → V a → QF V) → QF V} (hF : RelExt S F) :
    RelExt S fun P : V a → V b → QF V => F P̆ :=
  fun ψ χ => qsyl (q10_11_21 fun x => q10_11_21 fun y => q21_11 ψ χ fun φ => .app2 φ y x) (hF ψ̆ χ̆)

/-- ✱31·51 `⊢ : (P) . fP̆ . ≡ . (P) . fP`, P apparent (✱21·07) and fR an extensional expression of a relation
    (`RelExt`; p. 213), as fR is in ✱23·94. On the left P has the types of its terms in the other order from those on
    the right. PM's Dem.: `✱10·1 . ⊃ ⊢ : (P) . fP . ⊃ . fP̆ : [✱10·11·21] ⊃ ⊢ : (P) . fP . ⊃ . (P) . fP̆` (1); `✱10·1
    . ✱31·12 . ⊃ ⊢ : (P) . fP̆ . ⊃ . f(Cnv'P̆) . [✱31·33·12] ⊃ . fP : [✱10·11·21] ⊃ ⊢ : (P) . fP̆ . ⊃ . (P) . fP` (2).
    ✱10·1 at P̆, whose defining function is not predicative, is its analogue for relations (`qrelAllAtExt`), f(P̆)
    being extensional in P by `relExt_conv`; the premise `hF` is not printed, and without it the statement does not
    hold for every Lean function F (`not_qthm_star31_51_without_ext`); "[✱31·33·12]" passes from f(Cnv'P̆) to f(P̆̆)
    (`qcnvAt`) and to fP by ✱21·18 for f (`qrel21_18`, its ≡ read as ⊃). -/
theorem q31_51 [Reducibility S] (F : (V b → V a → QF V) → QF V) (hF : RelExt S F) :
    QThm S (iff (relAll fun P : V a → V b → QF V => F P̆) (relAll F)) :=
  have h1 : QThm S (imp (relAll F) (relAll fun P : V a → V b → QF V => F P̆)) :=
    q10_11_21 fun θ => qrelAllAtExt F hF (pf2 θ)̆                                    -- ✱10·1 [✱10·11·21] (1)
  have h2 : QThm S (imp (relAll fun P : V a → V b → QF V => F P̆) (relAll F)) :=
    q10_11_21 fun θ =>                                                            -- [✱10·11·21] (2)
      calc relAll (fun P : V a → V b → QF V => F P̆)
          ⊃ descRel (Cnv ʻ (pf2 θ)̆) F :=
            qsyl (qrelAllAtExt (fun P : V a → V b → QF V => F P̆) (relExt_conv hF) (pf2 θ)̆)
              (qiffMpr (qcnvAt (pf2 θ)̆ F hF))                                     -- ✱10·1.✱31·12
        _ ⊃ F (pf2 θ) :=
            qsyl (qiffMp (qcnvAt (pf2 θ)̆ F hF))
              (qiffMp (QThm.mp (qconvConv (pf2 θ)) (qrel21_18 F hF _ _)))         -- [✱31·33·12]
  qiffI h2 h1                                                                     -- (1).(2)

/-- ✱31·52 `⊢ : (∃P) . fP̆ . ≡ . (∃P) . fP` [✱31·51 . Transp], P and f as in ✱31·51. ✱31·51 is used for ∼fR, which is
    extensional too (✱4·11, `relExt_neg`); Transp is ✱4·11, with (∃P) . fP written ∼{(P) . ∼fP} by ✱21·6. -/
theorem q31_52 [Reducibility S] (F : (V b → V a → QF V) → QF V) (hF : RelExt S F) :
    QThm S (iff (relEx fun P : V a → V b → QF V => F P̆) (relEx F)) :=
  qiffTrans (q21_6 _)
    (qiffTrans (qiffNeg (q31_51 (fun R => .neg (F R)) (relExt_neg hF)))           -- ✱31·51 . Transp
      (qiffSymm (q21_6 F)))

/-! ## ✱31·51 and ✱31·52 without the premise that f is extensional -/

/-- A Lean function of a relation that is not extensional, at the variables of `twoModel`: "φ" of `true` when the
    defining expression of the relation is R!(x, y) for a variable R, its denial otherwise. It looks at how the
    relation is written, which f{R} (✱21·01) does not. -/
def isVarExpr (R : twoModel.den .ind → twoModel.den .ind → QF twoModel.den) : QF twoModel.den :=
  match R true true with
  | .app2 .. => .atom "φ" [true]
  | .atom .. | .app1 .. | .neg _ | .or .. | .all _ => .neg (.atom "φ" [true])

/-- ✱31·51 is not a theorem for every Lean function F of a relation, in any system. In (P) . F(P̆) the relation P̆ is
    x̂ŷ(yPx), which is not given by a variable, and in (P) . FP the relation is, so that F must be supposed to say the
    same of the one as of the other when they are formally equivalent. `isVarExpr` does not. For f{R} (`rel R f`), which
    is what ✱21·01 makes of fR, the premise is ✱21·11 (`relExt_rel`). -/
theorem not_qthm_star31_51_without_ext {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (F : (V .ind → V .ind → QF V) → QF V),
      QThm (S V) (iff (relAll fun P : V .ind → V .ind → QF V => F P̆) (relAll F)) :=
  fun h => not_qthm_of_countermodel twoModel
    (p := iff (relAll fun P : twoModel.den .ind → twoModel.den .ind → QF twoModel.den => isVarExpr P̆)
      (relAll isVarExpr)) rfl (h _ isVarExpr)

/-- The same for ✱31·52. -/
theorem not_qthm_star31_52_without_ext {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (F : (V .ind → V .ind → QF V) → QF V),
      QThm (S V) (iff (relEx fun P : V .ind → V .ind → QF V => F P̆) (relEx F)) :=
  fun h => not_qthm_of_countermodel twoModel
    (p := iff (relEx fun P : twoModel.den .ind → twoModel.den .ind → QF twoModel.den => isVarExpr P̆)
      (relEx isVarExpr)) rfl (h _ isVarExpr)

end PM

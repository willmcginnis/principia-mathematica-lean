import PM.MixedRelations
/-!
  ✱32: referents and relata of a given term with respect to a given relation (1910 print, pp. 255–259; summary
  pp. 255–256, numbered items pp. 256–259). The print has 42 numbered items: the definitions ✱32·01 to ✱32·04
  (pp. 256–257) and 38 propositions, ✱32·1 to ✱32·42. All 38 are proved here.

  "We shall denote by R⃗ the relation of the class of referents of y to y, and by R⃖ the relation of the class of
  relata of x to x" (p. 255), and "sg" is "the relation of R⃗ to R", "gs" that of R⃖ to R:
    ✱32·01  R⃗ = α̂ŷ{α = x̂(xRy)}   Df   (`QF.relReferents R`, `R⃗`)
    ✱32·02  R⃖ = β̂x̂{β = ŷ(xRy)}   Df   (`QF.relRelata R`, `R⃖`)
    ✱32·03  sg = ÂR̂(A = R⃗)        Df   (`QF.sg`)
    ✱32·04  gs = ÂR̂(A = R⃖)        Df   (`QF.gs`)

  Levels. R⃗ and R⃖ relate a class to a term: "if R is a homogeneous relation ..., then R⃗ and R⃖ are not
  homogeneous, but relate a class to objects of the type of its members" (p. 256). sg and gs relate such a
  relation to a relation. PM/MixedRelations.lean has ✱21·08 and ✱21·081 for these arguments: αR⃗y is
  `relCIHolds α R⃗ y`, and A sg R is `relARHolds A sg R`. No rule is added.

  Descriptive functions (✱30·01), written as in PM/Star30.lean by the condition of the description:
    R⃗'y            the condition αR⃗y of a class α                       `R⃗ ʻ y`           (`QF.clsDescFun`)
    [R⃗'y] . f(R⃗'y)                                                     `descCls (R⃗ ʻ y) f`     (✱20·072)
    E!R⃗'y                                                              `exists1Cls (R⃗ ʻ y)`
    sg'R           the condition A sg R of a relation A                  `sg ʻ R`          (`QF.relDescFunAR`)
    [sg'R] . f(sg'R)                                                   `descCI (sg ʻ R) f`      (✱21·072)
    {sg'Q}'y       the condition α(sg'Q)y, with sg'Q in α(sg'Q)y           `(sg ʻ Q) ʻ y`     (`QF.clsDescFunDesc`)

  Scopes. An unmarked descriptive function has as its scope the smallest printed proposition in which it
  occurs (p. 246), and of several the one written first has the larger (p. 182); so R⃗'y ⊂ S⃗'y is one scope for
  both, and in {sg'(R ∩̇ S)}'y = R⃗'y ∩ S⃗'y each of the three descriptions of a class has the identity as its
  scope. For the description inside another, {sg'Q}'y, the convention followed is p. 248's on R'(S'y): the
  outer descriptive function is eliminated first, by ✱30·01, and the inner one then has its smallest scope,
  α(sg'Q)y. PM states it for a description of the argument, not of the relation, so this is a reading; the
  other, with sg'Q having the whole proposition as its scope, is equivalent (`check_star32_3_outer_scope`,
  `check_star32_31_outer_scope`).

  In ✱32·2, ✱32·201, ✱32·25 and ✱32·251 A is real, a relation of a class to a term. In Lean A is any function of a
  class's determining function and a term, and the defining formula `A α y` may differ for two formally equivalent
  determining functions of α. (αAy, which is `relCIHolds α A y`, respects that equivalence, by ✱20·01 and ✱20·11.) The
  analogues of ✱21·3 and ✱30·4 that the hints name are proved for an A that has a predicative φ!(α̂, ŷ) formally
  equivalent to it, for which `qrelCIRed` asks that A α y be extensional in α. The four statements have no such premise:
  each member of each of them gives such a φ, A being eliminated in it by ✱21·08, so that they are proved for φ!(α̂, ŷ)
  by PM's hints and pass from it to A (`Sym.iff_of_apparent`).

  Statements were read from the page images of a scan of the 1910 print (pp. 255–259) and compared with the
  Gutenberg #78050 transcription. The transcription has R⃖'x ∩ R⃖'x for the print's R⃖'x ∩ S⃖'x in ✱32·31, and
  R⃖'x ∪ R⃖'x for R⃖'x ∪ S⃖'x in ✱32·33 (p. 259), and the curly brackets of {sg'(R ∩̇ S)}'y in ✱32·3 are lost in
  it; the print is followed. In ✱32·221 the transcription has gs in italics, the print upright. No other
  difference in the numbered statements was found. In the print itself: after ✱32·35 (p. 259) "The proofs of the
  above propositions are similar to that of ✱32·2" is corrected by Whitehead and Russell to ✱32·3 ("Additional
  Errata to Volume I", Vol II, 1912, p. [viii]), which is followed here; and in the Dem. of ✱32·24 (p. 258) the
  lines of ✱32·101 and ✱32·211 have x where the variable is y (the docstring of ✱32·24), for which neither that
  list nor the Errata page bound into Vol I has an entry.

  Each proof is written from PM's Dem., with differences that its docstring describes in part (✱32·3 and ✱32·24,
  for instance, use ✱32·21 where the Dem. cites ✱32·23), or, where PM gives only a bracketed hint, is built from
  the hint, not always in its order; the comment on a Lean line gives PM's line or hint. For "Similar proof"
  (✱32·15, ✱32·241) and for ✱32·31 to ✱32·35 the proof followed is that of the proposition named in the
  docstring. `data/star32_ledger.json` records, per proposition, which cited propositions are used, which are
  not and what stands in their place, and which further ones the proof uses. "The use of ✱20·57 will in general
  be tacit" (p. 257): it puts x̂(xRy) for R⃗'y wherever a line of a proof does so (`qdescClsAt` and the lemmas
  after it). Steps done silently are those of PM/Star11.lean's header and of PM/Star14.lean's.

  Names: `q32_1` is ✱32·1, and so on. PM's relation S is written `S'`, `S` being the system of rules.
-/
namespace PM
open QF

namespace QF
variable {V : Ty → Type}
/-- ✱32·01 `R⃗ = α̂ŷ{α = x̂(xRy)}` Df: the defining expression of a relation of a class to a term. -/
@[reducible] def relReferents {a b : Ty} (R : V a → V b → QF V) : (V a → QF V) → V b → QF V :=
  fun α y => clsEq α fun x => relHolds x R y
/-- ✱32·02 `R⃖ = β̂x̂{β = ŷ(xRy)}` Df -/
@[reducible] def relRelata {a b : Ty} (R : V a → V b → QF V) : (V b → QF V) → V a → QF V :=
  fun β x => clsEq β fun y => relHolds x R y
/-- ✱32·03 `sg = ÂR̂(A = R⃗)` Df: the defining expression of a relation of A, itself a relation of a class to a
    term, to R. -/
@[reducible] def sg {a b : Ty} : ((V a → QF V) → V b → QF V) → (V a → V b → QF V) → QF V :=
  fun A R => relCIEq A (relReferents R)
/-- ✱32·04 `gs = ÂR̂(A = R⃖)` Df -/
@[reducible] def gs {a b : Ty} : ((V b → QF V) → V a → QF V) → (V a → V b → QF V) → QF V :=
  fun A R => relCIEq A (relRelata R)
/-- ✱30·01 for a relation Ψ of a class to a term: Ψ'y = (ια)(αΨy), the condition αΨy as an expression of α. -/
@[reducible] def clsDescFun {a b : Ty} (Ψ : (V a → QF V) → V b → QF V) (y : V b) : (V a → QF V) → QF V :=
  fun α => relCIHolds α Ψ y
/-- ✱30·01 for a relation Ψ, like sg, of a relation of a class to a term, to a relation: Ψ'R = (ιA)(AΨR). -/
@[reducible] def relDescFunAR {a b c d : Ty} (Ψ : ((V c → QF V) → V d → QF V) → (V a → V b → QF V) → QF V)
    (R : V a → V b → QF V) : ((V c → QF V) → V d → QF V) → QF V :=
  fun A => relARHolds A Ψ R
/-- ✱30·01 for a description D of a relation of a class to a term: D'y = (ια)(αDy), with D in αDy as its scope
    (the file header). -/
@[reducible] def clsDescFunDesc {a b : Ty} (D : ((V a → QF V) → V b → QF V) → QF V) (y : V b) :
    (V a → QF V) → QF V :=
  fun α => descCI D fun T => relCIHolds α T y
end QF

/-! The notations (scoped to `PM`). Each unfolds to the definition it names. PM's arrows over the letter are the
    combining arrows after it, and `ʻ` is that of PM/Star30.lean at the further kinds of relation, told apart by the
    types of its arguments. -/
/-- `R⃗`: `relReferents R` (✱32·01), the letter with a combining arrow (U+20D7) after it. -/
scoped postfix:max "⃗" => QF.relReferents
/-- `R⃖`: `relRelata R` (✱32·02), the letter with a combining arrow (U+20D6) after it. -/
scoped postfix:max "⃖" => QF.relRelata
/-- `Ψ ʻ y`, Ψ a relation of a class to a term: `clsDescFun Ψ y` (✱30·01). -/
scoped infixr:80 " ʻ " => QF.clsDescFun
/-- `Ψ ʻ R`, Ψ a relation like sg: `relDescFunAR Ψ R` (✱30·01). -/
scoped infixr:80 " ʻ " => QF.relDescFunAR
/-- `D ʻ y`, D a description of a relation of a class to a term: `clsDescFunDesc D y` (✱30·01). -/
scoped infixr:80 " ʻ " => QF.clsDescFunDesc

variable {V : Ty → Type} {S : Sys V} {a b c : Ty}

/-! Checks of the notation: each statement is the definition it names. -/
theorem check_notation_relReferents (R : V a → V b → QF V) : R⃗ = fun α y => clsEq α fun x => relHolds x R y := rfl
theorem check_notation_relRelata (R : V a → V b → QF V) : R⃖ = fun β x => clsEq β fun y => relHolds x R y := rfl
theorem check_notation_clsDescFun (R : V a → V b → QF V) (y : V b) : (R⃗ ʻ y) = fun α => relCIHolds α R⃗ y := rfl
theorem check_notation_relDescFunAR (R : V a → V b → QF V) : (sg ʻ R) = fun A => relARHolds A sg R := rfl
theorem check_notation_clsDescFunDesc (R : V a → V b → QF V) (y : V b) :
    ((sg ʻ R) ʻ y) = fun α => descCI (sg ʻ R) fun T => relCIHolds α T y := rfl

/-! ## A class put for a description of it, each listed in the ledger where used -/

/-- (ια)(Φα) replaced by the class φ it is shown to be, in an extensional expression: from `⊢ . (ια)(Φα) = φ`,
    `⊢ : [(ια)(Φα)] . G(ια)(Φα) . ≡ . Gφ`: ✱20·59, and ✱20·57 for G (`qcls20_57`). -/
theorem qdescClsAt [Reducibility S] {Φ : (V a → QF V) → QF V} {φ : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (G : (V a → QF V) → QF V) (hG : ClsExt S G) :
    QThm S (iff (descCls Φ G) (G φ)) :=
  qiffSymm (QThm.mp (QThm.mp h (qiffMpr (q20_59 φ Φ))) (qcls20_57 φ Φ G hG))

/-- `qdescClsAt` for a generic context f{γ} (`cls γ f`), as x ∈ γ is: ✱20·59 and ✱20·57 itself. -/
theorem qdescClsAtCls [Reducibility S] {Φ : (V a → QF V) → QF V} {φ : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (f : V (Ty.pred1 a) → QF V) :
    QThm S (iff (descCls Φ fun γ => cls γ f) (cls φ f)) :=
  qiffSymm (QThm.mp (QThm.mp h (qiffMpr (q20_59 φ Φ))) (q20_57 φ Φ f))

/-- `qdescClsAt` for two descriptions, the first with the larger scope; the second acts under (∃γ), on the second
    factor (✱4·36 with ✱4·3, ✱10·11·281). -/
theorem qdescClsAt2 [Reducibility S] {Φ : (V a → QF V) → QF V} {Φ' : (V b → QF V) → QF V} {φ : V a → QF V}
    {φ' : V b → QF V} (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (h' : QThm S (descCls Φ' fun γ => clsEq γ φ'))
    (G : (V a → QF V) → (V b → QF V) → QF V) (h1 : ∀ δ, ClsExt S fun γ => G γ δ) (h2 : ∀ γ, ClsExt S fun δ => G γ δ) :
    QThm S (iff (descCls Φ fun γ => descCls Φ' fun δ => G γ δ) (G φ φ')) :=
  qiffTrans (q10_11_281 fun θ => qandCongrR _ (qdescClsAt h' (fun δ => G (pf θ) δ) (h2 _)))
    (qdescClsAt h (fun γ => G γ φ') (h1 _))

/-- `qdescClsAt` for three descriptions, in the order in which they are written. -/
theorem qdescClsAt3 [Reducibility S] {Φ : (V a → QF V) → QF V} {Φ' : (V b → QF V) → QF V}
    {Φ'' : (V c → QF V) → QF V} {φ : V a → QF V} {φ' : V b → QF V} {φ'' : V c → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (h' : QThm S (descCls Φ' fun γ => clsEq γ φ'))
    (h'' : QThm S (descCls Φ'' fun γ => clsEq γ φ'')) (G : (V a → QF V) → (V b → QF V) → (V c → QF V) → QF V)
    (h1 : ∀ δ ε, ClsExt S fun γ => G γ δ ε) (h2 : ∀ γ ε, ClsExt S fun δ => G γ δ ε)
    (h3 : ∀ γ δ, ClsExt S fun ε => G γ δ ε) :
    QThm S (iff (descCls Φ fun γ => descCls Φ' fun δ => descCls Φ'' fun ε => G γ δ ε) (G φ φ' φ'')) :=
  qiffTrans (q10_11_281 fun θ => qandCongrR _
      (qdescClsAt2 h' h'' (fun δ ε => G (pf θ) δ ε) (h2 _) (h3 _)))
    (qdescClsAt h (fun γ => G γ φ' φ'') (h1 _ _))

/-- ✱14·272 for descriptions of classes, with an asserted equivalence of the conditions: from `⊢ . Φα ≡ Φ'α`, `⊢
    : f(ια)(Φα) . ≡ . f(ια)(Φ'α)`, as `qdescRelCongr` (✱4·86 under (α), ✱10·11·271; ✱4·36 under (∃γ),
    ✱10·11·281). -/
theorem qdescClsCongr {Φ Φ' : (V a → QF V) → QF V} (G : (V a → QF V) → QF V)
    (h : ∀ θ : V (Ty.pred1 a), QThm S (iff (Φ (pf θ)) (Φ' (pf θ)))) :
    QThm S (iff (descCls Φ G) (descCls Φ' G)) :=
  q10_11_281 fun θ => qandCongrL (G (pf θ))
    (q10_11_271 fun θ' => QThm.mp (h θ') (QL.t4_86 _ _ (clsEq (pf θ') (pf θ))))

namespace ClsExpr
/-- X = α as an expression of α: ✱20·01 at X, and then at α. -/
theorem clsEq_right (X : V a → QF V) : ClsExpr fun α => clsEq X α :=
  .ex fun _ => .and (.const _) (.cls fun _ => .const _)
/-- X = F(α), F(α) a class whose defining function contains α, as an expression of α. -/
theorem clsEq_of {F : (V a → QF V) → V b → QF V} (X : V b → QF V) (h : ∀ z, ClsExpr fun α => F α z) :
    ClsExpr fun α => clsEq X (F α) :=
  .ex fun _ => .and (.const _) (.clsOf h fun _ => .const _)
end ClsExpr

/-- R⃗ and R⃖ are extensional in the class (✱20·11): α = x̂(xRy) is a generic expression of α. -/
theorem qreferentsExt (R : V a → V b → QF V) (y : V b) : ClsExt S fun α => R⃗ α y := clsExt_cls _
/-- The same for R⃖. -/
theorem qrelataExt (R : V a → V b → QF V) (x : V a) : ClsExt S fun β => R⃖ β x := clsExt_cls _

/-! ## ✱32·1–✱32·133 -/

/-- ✱32·1 `⊢ : αR⃗y . ≡ . α = x̂(xRy)` [✱21·3 . (✱32·01)], α real. ✱21·3 is its analogue for relations of a class to an
    individual, `qrelCI21_3`, at the defining expression of R⃗. -/
theorem q32_1 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (y : V b) :
    QThm S (iff (relCIHolds α R⃗ y) (clsEq α fun x => relHolds x R y)) :=
  qrelCI21_3 R⃗ (qreferentsExt R) α y                                             -- ✱21·3 . (✱32·01)

/-- ✱32·101 `⊢ : βR⃖x . ≡ . β = ŷ(xRy)` [✱21·3 . (✱32·02)] -/
theorem q32_101 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (x : V a) :
    QThm S (iff (relCIHolds β R⃖ x) (clsEq β fun y => relHolds x R y)) :=
  qrelCI21_3 R⃖ (qrelataExt R) β x                                                -- ✱21·3 . (✱32·02)

/-- ✱32·11 `⊢ . x̂(xRy) = R⃗'y` [✱32·1 . ✱30·3], R⃗'y having the identity as its scope. ✱30·3 is its analogue for
    descriptions of classes (`qcls30_3`), and ✱32·1 is generalized over α (✱10·11). -/
theorem q32_11 [Reducibility S] (R : V a → V b → QF V) (y : V b) :
    QThm S (descCls (R⃗ ʻ y) fun γ => clsEq (fun x => relHolds x R y) γ) :=
  QThm.mp (q10_11 fun θ => q32_1 R (pf θ) y) (qiffMpr (qcls30_3 (R⃗ ʻ y) _))         -- ✱32·1 . ✱30·3

/-- ✱32·111 `⊢ . ŷ(xRy) = R⃖'x` [✱32·101 . ✱30·3] -/
theorem q32_111 [Reducibility S] (R : V a → V b → QF V) (x : V a) :
    QThm S (descCls (R⃖ ʻ x) fun γ => clsEq (fun y => relHolds x R y) γ) :=
  QThm.mp (q10_11 fun θ => q32_101 R (pf θ) x) (qiffMpr (qcls30_3 (R⃖ ʻ x) _))       -- ✱32·101 . ✱30·3

/-- ✱32·12 `⊢ . E!R⃗'y` [✱32·11 . ✱14·21]: "that there is such a class as R⃗'y, which, as we have just seen, is always
    true" (p. 257). ✱14·21 is its analogue for descriptions of classes (`qdescClsE`), as in ✱20·56. -/
theorem q32_12 [Reducibility S] (R : V a → V b → QF V) (y : V b) : QThm S (exists1Cls (R⃗ ʻ y)) :=
  QThm.mp (q32_11 R y) (qdescClsE _ _)                                            -- ✱32·11 . ✱14·21

/-- ✱32·121 `⊢ . E!R⃖'x` [✱32·111 . ✱14·21] -/
theorem q32_121 [Reducibility S] (R : V a → V b → QF V) (x : V a) : QThm S (exists1Cls (R⃖ ʻ x)) :=
  QThm.mp (q32_111 R x) (qdescClsE _ _)                                           -- ✱32·111 . ✱14·21

/-- ✱32·13 `⊢ . R⃗'y = x̂(xRy)` [✱32·11 . ✱20·59] -/
theorem q32_13 [Reducibility S] (R : V a → V b → QF V) (y : V b) :
    QThm S (descCls (R⃗ ʻ y) fun γ => clsEq γ fun x => relHolds x R y) :=
  QThm.mp (q32_11 R y) (qiffMp (q20_59 _ _))                                      -- ✱32·11 . ✱20·59

/-- ✱32·131 `⊢ . R⃖'x = ŷ(xRy)` [✱32·111 . ✱20·59] -/
theorem q32_131 [Reducibility S] (R : V a → V b → QF V) (x : V a) :
    QThm S (descCls (R⃖ ʻ x) fun γ => clsEq γ fun y => relHolds x R y) :=
  QThm.mp (q32_111 R x) (qiffMp (q20_59 _ _))                                     -- ✱32·111 . ✱20·59

/-- ✱32·132 `⊢ : αR⃗y . ≡ . α = R⃗'y . ≡ . α = x̂(xRy)` [✱32·1·13 . ✱20·57]. The chain is stated as `A ≡ B . B ≡
    C`. ✱20·57 puts x̂(xRy) for R⃗'y (✱32·13) in α = R⃗'y (`qdescClsAt`), which is the second link; with ✱32·1 it
    gives the first. -/
theorem q32_132 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (y : V b) :
    QThm S (QF.and (iff (relCIHolds α R⃗ y) (descCls (R⃗ ʻ y) fun γ => clsEq α γ))
      (iff (descCls (R⃗ ʻ y) fun γ => clsEq α γ) (clsEq α fun x => relHolds x R y))) :=
  have h := qdescClsAt (q32_13 R y) (fun γ => clsEq α γ) (clsExpr_ext (.clsEq_right α))  -- ✱32·13 . ✱20·57
  qandI (qiffTrans (q32_1 R α y) (qiffSymm h)) h                                  -- ✱32·1

/-- ✱32·133 `⊢ : βR⃖x . ≡ . β = R⃖'x . ≡ . β = ŷ(xRy)` [✱32·101·131 . ✱20·57], as ✱32·132. -/
theorem q32_133 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (x : V a) :
    QThm S (QF.and (iff (relCIHolds β R⃖ x) (descCls (R⃖ ʻ x) fun γ => clsEq β γ))
      (iff (descCls (R⃖ ʻ x) fun γ => clsEq β γ) (clsEq β fun y => relHolds x R y))) :=
  have h := qdescClsAt (q32_131 R x) (fun γ => clsEq β γ) (clsExpr_ext (.clsEq_right β))  -- ✱32·131 . ✱20·57
  qandI (qiffTrans (q32_101 R β x) (qiffSymm h)) h                                -- ✱32·101

/-! ## ✱32·14–✱32·19 -/

/-- ✱32·14 `⊢ : R⃗ = S⃗ . ≡ . R = S`. PM's Dem., one line per line. ✱21·43 in the first line is its analogue for
    relations of a class to an individual (`qrelCI21_43`); each replacement acts under the quantifiers of its
    line. -/
theorem q32_14 [Reducibility S] (R S' : V a → V b → QF V) : QThm S (iff (relCIEq R⃗ S'⃗) (relEq R S')) :=
  calc relCIEq R⃗ S'⃗
      ≡ clsAll (fun α => .all fun y => iff (relCIHolds α R⃗ y) (relCIHolds α S'⃗ y)) :=
        qrelCI21_43 (qreferentsExt R) (qreferentsExt S')                          -- ✱21·43
    _ ≡ clsAll (fun α => .all fun y => iff (clsEq α fun x => relHolds x R y) (clsEq α fun x => relHolds x S' y)) :=
        q10_11_271 fun θ => q10_11_271 fun y => qiffIffCongr (q32_1 R (pf θ) y) (q32_1 S' (pf θ) y)  -- [✱32·1]
    _ ≡ .all (fun y => clsAll fun α => iff (clsEq α fun x => relHolds x R y) (clsEq α fun x => relHolds x S' y)) :=
        q11_2 _                                                                   -- [✱11·2]
    _ ≡ .all (fun y => clsEq (fun x => relHolds x R y) fun x => relHolds x S' y) :=
        q10_11_271 fun _ => q20_25 _ _                                            -- [✱20·25]
    _ ≡ all2 (fun y x => iff (relHolds x R y) (relHolds x S' y)) :=
        q10_11_271 fun _ => qiffSymm (q20_15 _ _)                                 -- [✱20·15]
    _ ≡ fiff2 (fun x y => relHolds x R y) (fun x y => relHolds x S' y) := q11_2 _   -- [✱11·2]
    _ ≡ relEq R S' := qiffSymm (q21_43 R S')                                       -- [✱21·43]

/-- ✱32·15 `⊢ : R⃖ = S⃖ . ≡ . R = S` [Similar proof]: ✱32·14's, with ✱32·101 for ✱32·1. After ✱20·15 the variables
    are already in the order (x, y), so ✱11·2 is used once. -/
theorem q32_15 [Reducibility S] (R S' : V a → V b → QF V) : QThm S (iff (relCIEq R⃖ S'⃖) (relEq R S')) :=
  calc relCIEq R⃖ S'⃖
      ≡ clsAll (fun β => .all fun x => iff (relCIHolds β R⃖ x) (relCIHolds β S'⃖ x)) :=
        qrelCI21_43 (qrelataExt R) (qrelataExt S')                                -- ✱21·43
    _ ≡ clsAll (fun β => .all fun x => iff (clsEq β fun y => relHolds x R y) (clsEq β fun y => relHolds x S' y)) :=
        q10_11_271 fun θ => q10_11_271 fun x => qiffIffCongr (q32_101 R (pf θ) x) (q32_101 S' (pf θ) x)  -- [✱32·101]
    _ ≡ .all (fun x => clsAll fun β => iff (clsEq β fun y => relHolds x R y) (clsEq β fun y => relHolds x S' y)) :=
        q11_2 _                                                                   -- [✱11·2]
    _ ≡ .all (fun x => clsEq (fun y => relHolds x R y) fun y => relHolds x S' y) :=
        q10_11_271 fun _ => q20_25 _ _                                            -- [✱20·25]
    _ ≡ fiff2 (fun x y => relHolds x R y) (fun x y => relHolds x S' y) :=
        q10_11_271 fun _ => qiffSymm (q20_15 _ _)                                 -- [✱20·15]
    _ ≡ relEq R S' := qiffSymm (q21_43 R S')                                       -- [✱21·43]

/-- ✱32·16 `⊢ : R⃗ = S⃗ . ≡ . R⃖ = S⃖ . ≡ . R = S` [✱32·14·15]. The chain is stated as `A ≡ B . B ≡ C`. -/
theorem q32_16 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (QF.and (iff (relCIEq R⃗ S'⃗) (relCIEq R⃖ S'⃖)) (iff (relCIEq R⃖ S'⃖) (relEq R S'))) :=
  qandI (qiffTrans (q32_14 R S') (qiffSymm (q32_15 R S'))) (q32_15 R S')            -- ✱32·14·15

/-- ✱32·18 `⊢ : x ∈ R⃗'y . ≡ . xRy` [✱32·13 . ✱20·33]. ✱20·33 is not used: R⃗'y is a description, and the proof
    goes from R⃗'y = x̂(xRy) (✱32·13) to x ∈ R⃗'y . ≡ . xRy by ✱20·57 for the context x ∈ α (with ✱20·59,
    `qdescClsAtCls`) and ✱20·3. -/
theorem q32_18 [Reducibility S] (R : V a → V b → QF V) (x : V a) (y : V b) :
    QThm S (iff (descCls (R⃗ ʻ y) fun γ => x ∈ γ) (relHolds x R y)) :=
  qiffTrans (qdescClsAtCls (q32_13 R y) fun φ => mem x φ) (q20_3 _ x)              -- ✱32·13 . ✱20·57·3

/-- ✱32·181 `⊢ : y ∈ R⃖'x . ≡ . xRy` [✱32·131 . ✱20·33], as ✱32·18. -/
theorem q32_181 [Reducibility S] (R : V a → V b → QF V) (x : V a) (y : V b) :
    QThm S (iff (descCls (R⃖ ʻ x) fun γ => y ∈ γ) (relHolds x R y)) :=
  qiffTrans (qdescClsAtCls (q32_131 R x) fun φ => mem y φ) (q20_3 _ y)             -- ✱32·131 . ✱20·57·3

/-- ✱32·182 `⊢ : x ∈ R⃗'y . ≡ . y ∈ R⃖'x` [✱32·18·181] -/
theorem q32_182 [Reducibility S] (R : V a → V b → QF V) (x : V a) (y : V b) :
    QThm S (iff (descCls (R⃗ ʻ y) fun γ => x ∈ γ) (descCls (R⃖ ʻ x) fun γ => y ∈ γ)) :=
  qiffTrans (q32_18 R x y) (qiffSymm (q32_181 R x y))                             -- ✱32·18·181

/-- ✱22·1 for two descriptions of classes, each shown to be a class (`h`, `h'`): `⊢ :. (ια)(Φα) ⊂ (ιβ)(Φ'β) . ≡ :
    x ∈ (ια)(Φα) . ⊃ₓ . x ∈ (ιβ)(Φ'β)`. On the left the two have the inclusion as their scope, on the right each the
    x ∈ α it occurs in. The change of scope is made by putting for each the class it is identical with, on both
    sides (`qdescClsAt2`, and `qdescClsAtCls` in both members of ⊃ₓ, ✱4·84, ✱4·85). -/
theorem qdescSubset [Reducibility S] {Φ Φ' : (V a → QF V) → QF V} {φ φ' : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (h' : QThm S (descCls Φ' fun γ => clsEq γ φ')) :
    QThm S (iff (descCls Φ fun γ => descCls Φ' fun δ => γ ⊂ δ)
      (fimp (fun x => descCls Φ fun γ => x ∈ γ) fun x => descCls Φ' fun δ => x ∈ δ)) :=
  qiffTrans (qdescClsAt2 h h' (fun γ δ => γ ⊂ δ) (fun δ => clsExpr_ext (.clsSubset_left δ))
      (fun γ => clsExpr_ext (.clsSubset_right γ)))
    (qiffTrans (q22_1 φ φ') (q10_11_271 fun x => qimpIffCongr
      (qiffSymm (qdescClsAtCls h fun ψ => mem x ψ)) (qiffSymm (qdescClsAtCls h' fun ψ => mem x ψ))))

/-- ✱32·19 `⊢ : R ⪽ S . ⊃ . R⃗'y ⊂ S⃗'y . R⃖'x ⊂ S⃖'x`. PM's Dem.: `⊢ . ✱32·18 . ⊃ ⊢ :. Hp . ⊃ : x ∈ R⃗'y . ⊃ₓ . x ∈
    S⃗'y : [✱22·1] ⊃ : R⃗'y ⊂ S⃗'y` (1), and the same with ✱32·181 (2). Hp, xRy . ⊃_{x,y} . xSy, is used at y under
    (x) (✱10·1 with ✱10·11·27), and in (2) at x (✱10·1); ✱32·18 replaces both members (✱4·84, ✱4·85). ✱22·1 is
    used for descriptions (`qdescSubset`). -/
theorem q32_19 [Reducibility S] (R S' : V a → V b → QF V) (x : V a) (y : V b) :
    QThm S (imp (R ⪽ S') (QF.and (descCls (R⃗ ʻ y) fun γ => descCls (S'⃗ ʻ y) fun δ => γ ⊂ δ)
      (descCls (R⃖ ʻ x) fun γ => descCls (S'⃖ ʻ x) fun δ => γ ⊂ δ))) :=
  have h1 : QThm S (imp (R ⪽ S') (descCls (R⃗ ʻ y) fun γ => descCls (S'⃗ ʻ y) fun δ => γ ⊂ δ)) :=
    calc (R ⪽ S')
        ⊃ fimp (fun x => descCls (R⃗ ʻ y) fun γ => x ∈ γ) (fun x => descCls (S'⃗ ʻ y) fun γ => x ∈ γ) :=
          q10_11_27 fun x => qsyl (q10_1 (fun y => imp (relHolds x R y) (relHolds x S' y)) y)
            (qiffMpr (qimpIffCongr (q32_18 R x y) (q32_18 S' x y)))                -- ✱32·18
      _ ⊃ descCls (R⃗ ʻ y) (fun γ => descCls (S'⃗ ʻ y) fun δ => γ ⊂ δ) :=
          qiffMpr (qdescSubset (q32_13 R y) (q32_13 S' y))                        -- [✱22·1] (1)
  have h2 : QThm S (imp (R ⪽ S') (descCls (R⃖ ʻ x) fun γ => descCls (S'⃖ ʻ x) fun δ => γ ⊂ δ)) :=
    calc (R ⪽ S')
        ⊃ fimp (fun y => descCls (R⃖ ʻ x) fun γ => y ∈ γ) (fun y => descCls (S'⃖ ʻ x) fun γ => y ∈ γ) :=
          qsyl (q10_1 (fun x => .all fun y => imp (relHolds x R y) (relHolds x S' y)) x)
            (q10_11_27 fun y => qiffMpr (qimpIffCongr (q32_181 R x y) (q32_181 S' x y)))  -- ✱32·181
      _ ⊃ descCls (R⃖ ʻ x) (fun γ => descCls (S'⃖ ʻ x) fun δ => γ ⊂ δ) :=
          qiffMpr (qdescSubset (q32_131 R x) (q32_131 S' x))                      -- [✱22·1] (2)
  qcomp h1 h2                                                                     -- (1).(2)

/-! ## ✱32·2–✱32·251: sg and gs -/

/-- A = R⃗ is extensional in R: R⃗ is α = x̂(xRy), an expression of R by ✱21·01 (`RelExpr`). -/
theorem relExt_sg (A : (V a → QF V) → V b → QF V) : RelExt S fun R => sg A R :=
  relExpr_ext (.ex fun _ => .and (.const _) (.ex fun _ => .and
    (.all fun _ => .all fun _ => .iff (.ex fun _ => .and (.const _) (.ex fun _ => .and
      (.all fun _ => .iff (.const _) (.relHolds _ _)) (.const _))) (.const _)) (.const _)))
/-- A = R⃖ is extensional in R. -/
theorem relExt_gs (A : (V b → QF V) → V a → QF V) : RelExt S fun R : V a → V b → QF V => gs A R :=
  relExpr_ext (.ex fun _ => .and (.const _) (.ex fun _ => .and
    (.all fun _ => .all fun _ => .iff (.ex fun _ => .and (.const _) (.ex fun _ => .and
      (.all fun _ => .iff (.const _) (.relHolds _ _)) (.const _))) (.const _)) (.const _)))

/-- AΨR is an extensional expression of A, A a relation of a class to a term, Ψ like sg. -/
theorem relCIExt_holdsAR {d : Ty} (Ψ : ((V c → QF V) → V d → QF V) → (V a → V b → QF V) → QF V)
    (R : V a → V b → QF V) : RelCIExt S fun A => relARHolds A Ψ R :=
  Sym.ext_ex fun _ => Sym.ext_andR _ (Sym.ext_el relCIEquiv_equiv _)

/-- `⊢ : AΨR . ⊃ : (∃φ) : αAy . ≡_{α,y} . φ!(α, y)`, αAy standing for the defining expression of A: A is eliminated
    in AΨR by ✱21·08 (`Sym.red_el`, `Sym.red_ex`). -/
theorem qredHoldsAR {d : Ty} (A : (V c → QF V) → V d → QF V)
    (Ψ : ((V c → QF V) → V d → QF V) → (V a → V b → QF V) → QF V) (R : V a → V b → QF V) :
    QThm S (imp (relARHolds A Ψ R) (ex (τ := Ty.pred2 (Ty.pred1 c) d) fun φ => relCIEquiv A (relCIApp φ))) :=
  Sym.red_ex (p := relCIApp) (q := relCIEquiv) A _ _ fun _ =>
    Sym.red_el (p := relCIApp) (q := relCIEquiv) A _

/-- ✱32·2 `⊢ : A sg R . ≡ . A = R⃗` [✱21·3 . (✱32·03)], A real. ✱21·3 is its analogue for a relation of a class to an
    individual beside a relation (`qrelAR21_3`), which has the premise that A is extensional in the class. It is used
    here for a predicative A, φ!(α̂, ŷ), of which that is ✱20·11 (`clsExt_cls`); from there to a real A the proof goes
    by `Sym.iff_of_apparent`, since A sg R and A = R⃗ are extensional in A and each gives such a φ for A. So nothing is
    supposed of A. -/
theorem q32_2 [Reducibility S] (A : (V a → QF V) → V b → QF V) (R : V a → V b → QF V) :
    QThm S (iff (relARHolds A sg R) (relCIEq A R⃗)) :=
  Sym.iff_of_apparent (relCIExt_holdsAR sg R) (Sym.ext_eqL relCIEquiv_equiv _)
    (fun φ => qrelAR21_3 sg (fun _ => Sym.ext_eqL relCIEquiv_equiv _) relExt_sg (A := relCIApp φ)
      (fun _ => clsExt_cls _) R)                                                  -- ✱21·3 . (✱32·03)
    (qredHoldsAR A sg R) (Sym.red_el A _)

/-- ✱32·201 `⊢ : A gs R . ≡ . A = R⃖` [✱21·3 . (✱32·04)], as ✱32·2. -/
theorem q32_201 [Reducibility S] (A : (V b → QF V) → V a → QF V) (R : V a → V b → QF V) :
    QThm S (iff (relARHolds A gs R) (relCIEq A R⃖)) :=
  Sym.iff_of_apparent (relCIExt_holdsAR gs R) (Sym.ext_eqL relCIEquiv_equiv _)
    (fun φ => qrelAR21_3 gs (fun _ => Sym.ext_eqL relCIEquiv_equiv _) relExt_gs (A := relCIApp φ)
      (fun _ => clsExt_cls _) R)                                                  -- ✱21·3 . (✱32·04)
    (qredHoldsAR A gs R) (Sym.red_el A _)

/-- ✱32·21 `⊢ . R⃗ = sg'R` [✱32·2 . ✱30·3], sg'R having the identity as its scope. ✱30·3 is its analogue for
    descriptions of relations of a class to an individual (`Sym.descEq`), and ✱32·2 is generalized over A
    (✱10·11). -/
theorem q32_21 [Reducibility S] (R : V a → V b → QF V) : QThm S (descCI (sg ʻ R) fun T => relCIEq R⃗ T) :=
  QThm.mp (q10_11 fun θ => q32_2 (relCIApp θ) R)                                   -- ✱32·2
    (qiffMpr (Sym.descEq relCIEquiv_equiv (sg ʻ R) (qrelCIRed (qreferentsExt R))))  -- ✱30·3

/-- ✱32·211 `⊢ . R⃖ = gs'R` [✱32·201 . ✱30·3] -/
theorem q32_211 [Reducibility S] (R : V a → V b → QF V) : QThm S (descCI (gs ʻ R) fun T => relCIEq R⃖ T) :=
  QThm.mp (q10_11 fun θ => q32_201 (relCIApp θ) R)                                 -- ✱32·201
    (qiffMpr (Sym.descEq relCIEquiv_equiv (gs ʻ R) (qrelCIRed (qrelataExt R))))    -- ✱30·3

/-- ✱32·22 `⊢ . E!sg'R` [✱32·21 . ✱14·21]. ✱14·21 is its analogue for these descriptions (`Sym.descE`). -/
theorem q32_22 [Reducibility S] (R : V a → V b → QF V) : QThm S (exists1CI (sg ʻ R)) :=
  QThm.mp (q32_21 R) (Sym.descE (p := relCIApp) (q := relCIEquiv) _ _)  -- ✱32·21 . ✱14·21

/-- ✱32·221 `⊢ . E!gs'R` [✱32·211 . ✱14·21] -/
theorem q32_221 [Reducibility S] (R : V a → V b → QF V) : QThm S (exists1CI (gs ʻ R)) :=
  QThm.mp (q32_211 R) (Sym.descE (p := relCIApp) (q := relCIEquiv) _ _)  -- ✱32·211 . ✱14·21

/-- R⃗ put for sg'R in an extensional expression: `⊢ : [sg'R] . G(sg'R) . ≡ . G(R⃗)`: ✱32·21, and ✱21·57 for G
    (`Sym.s21_57`). -/
theorem qsgAt [Reducibility S] (R : V a → V b → QF V) {G : ((V a → QF V) → V b → QF V) → QF V} (hG : RelCIExt S G) :
    QThm S (iff (descCI (sg ʻ R) G) (G R⃗)) :=
  qiffSymm (QThm.mp (q32_21 R) (Sym.s21_57 relCIEquiv_equiv (sg ʻ R) hG (qrelCIRed (qreferentsExt R))))

/-- R⃖ put for gs'R, as `qsgAt` (✱32·211). -/
theorem qgsAt [Reducibility S] (R : V a → V b → QF V) {G : ((V b → QF V) → V a → QF V) → QF V} (hG : RelCIExt S G) :
    QThm S (iff (descCI (gs ʻ R) G) (G R⃖)) :=
  qiffSymm (QThm.mp (q32_211 R) (Sym.s21_57 relCIEquiv_equiv (gs ʻ R) hG (qrelCIRed (qrelataExt R))))

/-- ✱32·23 `⊢ . sg'R = R⃗` [✱32·21 . ✱21·2·57]: R⃗ = R⃗ (✱21·2) with sg'R put for the first R⃗ (✱21·57); both are
    the analogues for a relation of a class to an individual (`Sym.s21_2`, `qsgAt`). -/
theorem q32_23 [Reducibility S] (R : V a → V b → QF V) : QThm S (descCI (sg ʻ R) fun T => relCIEq T R⃗) :=
  QThm.mp (Sym.s21_2 relCIEquiv_equiv (qrelCIRed (qreferentsExt R)))              -- ✱21·2
    (qiffMpr (qsgAt R (G := fun T => relCIEq T R⃗) (Sym.ext_eqL relCIEquiv_equiv _)))  -- ✱32·21 . ✱21·57

/-- ✱32·231 `⊢ . gs'R = R⃖` [✱32·211 . ✱21·2·57] -/
theorem q32_231 [Reducibility S] (R : V a → V b → QF V) : QThm S (descCI (gs ʻ R) fun T => relCIEq T R⃖) :=
  QThm.mp (Sym.s21_2 relCIEquiv_equiv (qrelCIRed (qrelataExt R)))                 -- ✱21·2
    (qiffMpr (qgsAt R (G := fun T => relCIEq T R⃖) (Sym.ext_eqL relCIEquiv_equiv _)))  -- ✱32·211 . ✱21·57

/-- αTy is an extensional expression of T, a relation of a class to a term (✱21·11's analogue, `Sym.ext_el`). -/
theorem relCIExt_holds (α : V a → QF V) (y : V b) : RelCIExt S fun T => relCIHolds α T y :=
  Sym.ext_el relCIEquiv_equiv _

/-- Both descriptions of T = U replaced, for T = sg'Q and U = gs'R and the like: from `⊢ . (ιT)(ΦT) = A` and `⊢
    . (ιU)(Φ'U) = B` in the form of `qsgAt`, `⊢ : (ιT)(ΦT) = (ιU)(Φ'U) . ≡ . A = B`, the first with the larger
    scope. -/
theorem qdescCIEq {Φ Φ' : ((V a → QF V) → V b → QF V) → QF V} {A B : (V a → QF V) → V b → QF V}
    (h : ∀ G, RelCIExt S G → QThm S (iff (descCI Φ G) (G A)))
    (h' : ∀ G, RelCIExt S G → QThm S (iff (descCI Φ' G) (G B))) :
    QThm S (iff (descCI Φ fun T => descCI Φ' fun U => relCIEq T U) (relCIEq A B)) :=
  qiffTrans (q10_11_281 fun _ => qandCongrR _ (h' (fun U => relCIEq _ U) (Sym.ext_eqR relCIEquiv_equiv _)))
    (h (fun T => relCIEq T B) (Sym.ext_eqL relCIEquiv_equiv _))

/-- ✱32·24 `⊢ . sg'R̆ = gs'R`, each description with the identity as its scope. PM's Dem.: `✱32·23 . (✱32·01) .
    ⊃ ⊢ . sg'R̆ = α̂ŷ{α = x̂(xR̆y)} .` `[✱21·33] ⊃ ⊢ : α(sg'R̆)y . ≡ . α = x̂(xR̆y) .` `[✱31·11 . ✱20·15] ≡ . α
    = x̂(yRx) .` `[✱32·101] ≡ . αR⃖y .` `[✱32·211] ≡ . α(gs'R)y` (1); `(1) . ✱11·11 . ✱21·43 . ⊃ ⊢ . Prop`. In
    the lines of ✱32·101 and ✱32·211 the print has αR⃖x and α(gs'R)x, with x for the y of the lines before (x is
    apparent in x̂(yRx)). The proof differs from the Dem. in three citations: sg'R̆ is a description, and R̆⃗ is
    put for it by ✱32·21 with ✱21·57's lines (`qsgAt`), not by ✱32·23; the second line is then ✱32·1 for R̆, not
    ✱21·33; and ✱21·43 is its analogue (`qrelCI21_43`), used for R̆⃗ and R⃖, which are put for sg'R̆ and gs'R
    (`qdescCIEq`). -/
theorem q32_24 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descCI (sg ʻ R̆) fun T => descCI (gs ʻ R) fun U => relCIEq T U) :=
  have h1 : ∀ (α : V b → QF V) (y : V a), QThm S (iff (descCI (sg ʻ R̆) fun T => relCIHolds α T y)
      (descCI (gs ʻ R) fun U => relCIHolds α U y)) := fun α y =>
    calc descCI (sg ʻ R̆) (fun T => relCIHolds α T y)
        ≡ clsEq α (fun x => relHolds x R̆ y) :=
          qiffTrans (qsgAt R̆ (relCIExt_holds α y)) (q32_1 R̆ α y)                   -- ✱32·23 . (✱32·01) [✱21·33]
      _ ≡ clsEq α (fun x => relHolds y R x) :=
          QThm.mp (QThm.mp (q10_11 fun x => q31_11 R x y) (qiffMp (q20_15 _ _))) (qclsEqR _ _ α)  -- [✱31·11.✱20·15]
      _ ≡ relCIHolds α R⃖ y := qiffSymm (q32_101 R α y)                            -- [✱32·101]
      _ ≡ descCI (gs ʻ R) (fun U => relCIHolds α U y) := qiffSymm (qgsAt R (relCIExt_holds α y))  -- [✱32·211] (1)
  QThm.mp (QThm.mp (q11_11 fun θ y => qiffTrans (qiffSymm (qsgAt R̆ (relCIExt_holds (pf θ) y)))
        (qiffTrans (h1 (pf θ) y) (qgsAt R (relCIExt_holds (pf θ) y))))
      (qiffMpr (qrelCI21_43 (qreferentsExt R̆) (qrelataExt R))))                   -- (1).✱11·11.✱21·43
    (qiffMpr (qdescCIEq (fun _ => qsgAt R̆) fun _ => qgsAt R))

/-- ✱32·241 `⊢ . gs'R̆ = sg'R` [Similar proof]: ✱32·24's as proved here, with ✱32·211 and ✱32·101 for R̆ where
    it has ✱32·21 and ✱32·1, and ✱32·1 and ✱32·21 for R where it has ✱32·101 and ✱32·211. -/
theorem q32_241 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descCI (gs ʻ R̆) fun T => descCI (sg ʻ R) fun U => relCIEq T U) :=
  have h1 : ∀ (α : V a → QF V) (y : V b), QThm S (iff (descCI (gs ʻ R̆) fun T => relCIHolds α T y)
      (descCI (sg ʻ R) fun U => relCIHolds α U y)) := fun α y =>
    calc descCI (gs ʻ R̆) (fun T => relCIHolds α T y)
        ≡ clsEq α (fun x => relHolds y R̆ x) :=
          qiffTrans (qgsAt R̆ (relCIExt_holds α y)) (q32_101 R̆ α y)                 -- ✱32·211 . ✱32·101
      _ ≡ clsEq α (fun x => relHolds x R y) :=
          QThm.mp (QThm.mp (q10_11 fun x => q31_11 R y x) (qiffMp (q20_15 _ _))) (qclsEqR _ _ α)  -- [✱31·11.✱20·15]
      _ ≡ relCIHolds α R⃗ y := qiffSymm (q32_1 R α y)                              -- [✱32·1]
      _ ≡ descCI (sg ʻ R) (fun U => relCIHolds α U y) := qiffSymm (qsgAt R (relCIExt_holds α y))  -- [✱32·21] (1)
  QThm.mp (QThm.mp (q11_11 fun θ y => qiffTrans (qiffSymm (qgsAt R̆ (relCIExt_holds (pf θ) y)))
        (qiffTrans (h1 (pf θ) y) (qsgAt R (relCIExt_holds (pf θ) y))))
      (qiffMpr (qrelCI21_43 (qrelataExt R̆) (qreferentsExt R))))                   -- (1).✱11·11.✱21·43
    (qiffMpr (qdescCIEq (fun _ => qgsAt R̆) fun _ => qsgAt R))

/-- A = (ιT)(ΦT) is an extensional expression of A. -/
theorem relCIExt_eqDesc (Φ : ((V a → QF V) → V b → QF V) → QF V) :
    RelCIExt S fun A => descCI Φ fun T => relCIEq A T :=
  Sym.ext_ex fun _ => Sym.ext_andR _ (Sym.ext_eqL relCIEquiv_equiv _)

/-- `⊢ : A = (ιT)(ΦT) . ⊃ : (∃φ) : αAy . ≡_{α,y} . φ!(α, y)`, as `qredHoldsAR`. -/
theorem qredEqDesc (A : (V a → QF V) → V b → QF V) (Φ : ((V a → QF V) → V b → QF V) → QF V) :
    QThm S (imp (descCI Φ fun T => relCIEq A T)
      (ex (τ := Ty.pred2 (Ty.pred1 a) b) fun φ => relCIEquiv A (relCIApp φ))) :=
  Sym.red_ex (p := relCIApp) (q := relCIEquiv) A _ _ fun _ =>
    Sym.red_el (p := relCIApp) (q := relCIEquiv) A _

/-- ✱32·25 `⊢ : A sg R . ≡ . A = sg'R` [✱30·4 . ✱32·22], A real. ✱30·4 is its analogue (`Sym.s30_4`), read from right to
    left; it is used for a predicative A, and the proof goes from there to a real A as in ✱32·2. -/
theorem q32_25 [Reducibility S] (A : (V a → QF V) → V b → QF V) (R : V a → V b → QF V) :
    QThm S (iff (relARHolds A sg R) (descCI (sg ʻ R) fun T => relCIEq A T)) :=
  Sym.iff_of_apparent (relCIExt_holdsAR sg R) (relCIExt_eqDesc _)
    (fun φ => qiffSymm (QThm.mp (q32_22 R)
      (Sym.s30_4 relCIEquiv_equiv (relCIExt_holdsAR sg R) (Sym.red_p relCIEquiv_equiv φ))))  -- ✱30·4 . ✱32·22
    (qredHoldsAR A sg R) (qredEqDesc A _)

/-- ✱32·251 `⊢ : A gs R . ≡ . A = gs'R` [✱30·4 . ✱32·221], as ✱32·25. -/
theorem q32_251 [Reducibility S] (A : (V b → QF V) → V a → QF V) (R : V a → V b → QF V) :
    QThm S (iff (relARHolds A gs R) (descCI (gs ʻ R) fun T => relCIEq A T)) :=
  Sym.iff_of_apparent (relCIExt_holdsAR gs R) (relCIExt_eqDesc _)
    (fun φ => qiffSymm (QThm.mp (q32_221 R)
      (Sym.s30_4 relCIEquiv_equiv (relCIExt_holdsAR gs R) (Sym.red_p relCIEquiv_equiv φ))))  -- ✱30·4 . ✱32·221
    (qredHoldsAR A gs R) (qredEqDesc A _)

/-! ## ✱32·3–✱32·35 -/

/-- `⊢ . {sg'Q}'y = x̂(xQy)`, the first line of ✱32·3's Dem., for any Q. The Dem. cites ✱32·23·13; here Q⃗ is put
    for sg'Q in the condition α(sg'Q)y by ✱32·21 (`qsgAt`, under (α) by `qdescClsCongr`), not by ✱32·23, and
    ✱32·13 is used for Q. -/
theorem qsgReferents [Reducibility S] (Q : V a → V b → QF V) (y : V b) :
    QThm S (descCls ((sg ʻ Q) ʻ y) fun γ => clsEq γ fun x => relHolds x Q y) :=
  QThm.mp (q32_13 Q y) (qiffMpr (qdescClsCongr _ fun θ => qsgAt Q (relCIExt_holds (pf θ) y)))

/-- `⊢ . {gs'Q}'x = ŷ(xQy)`, as `qsgReferents`, by ✱32·211 and ✱32·131. -/
theorem qgsRelata [Reducibility S] (Q : V a → V b → QF V) (x : V a) :
    QThm S (descCls ((gs ʻ Q) ʻ x) fun γ => clsEq γ fun y => relHolds x Q y) :=
  QThm.mp (q32_131 Q x) (qiffMpr (qdescClsCongr _ fun θ => qgsAt Q (relCIExt_holds (pf θ) x)))

/-- ẑ(ψz) = ẑ(χz) from ψz ≡ χz (✱10·11, ✱20·15). -/
theorem qclsEqOf [Reducibility S] {ψ χ : V a → QF V} (h : ∀ z, QThm S (iff (ψ z) (χ z))) : QThm S (clsEq ψ χ) :=
  QThm.mp (q10_11 h) (qiffMp (q20_15 ψ χ))

/-- The last step of ✱32·3's Dem. and of those like it: classes put for the three descriptions of
    (ιγ)(Φγ) = (ια)(Φ'α) * (ιβ)(Φ''β), each shown to be a class (`h`, `h'`, `h''`), the identity being the scope of
    each, * an operation F on classes whose defining function, as an expression of either argument, is one that
    `ClsExpr` builds (`h1`, `h2`). -/
theorem qdescClsEqOp [Reducibility S] {Φ Φ' Φ'' : (V a → QF V) → QF V} {φ φ' φ'' : V a → QF V}
    (F : (V a → QF V) → (V a → QF V) → V a → QF V) (h1 : ∀ β z, ClsExpr fun α => F α β z)
    (h2 : ∀ α z, ClsExpr fun β => F α β z) (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (h' : QThm S (descCls Φ' fun γ => clsEq γ φ')) (h'' : QThm S (descCls Φ'' fun γ => clsEq γ φ'')) :
    QThm S (iff (descCls Φ fun γ => descCls Φ' fun α => descCls Φ'' fun β => clsEq γ (F α β))
      (clsEq φ (F φ' φ''))) :=
  qdescClsAt3 h h' h'' (fun γ α β => clsEq γ (F α β)) (fun _ _ => clsExt_cls _)
    (fun _ β => clsExpr_ext (.clsEq_of _ (h1 β))) (fun _ α => clsExpr_ext (.clsEq_of _ (h2 α)))

/-- ✱32·3 `⊢ . {sg'(R ∩̇ S)}'y = R⃗'y ∩ S⃗'y`; "note that we do not have sg'(R ∩̇ S) = sg'R ∩̇ sg'S" (p. 259).
    PM's Dem.: `✱32·23·13 . ⊃ ⊢ . {sg'(R ∩̇ S)}'y = x̂{x(R ∩̇ S)y}` `[✱23·33] = x̂(xRy . xSy)` `[✱22·39] =
    x̂(xRy) ∩ x̂(xSy)` `[✱32·13] = R⃗'y ∩ S⃗'y`. The first line and the last put a class for a description
    (`qsgReferents`, which uses ✱32·21 and not ✱32·23; ✱32·13 for both, `qdescClsEqOp`); ✱23·33 acts inside x̂
    by ✱20·15. For the scopes, the file header. -/
theorem q32_3 [Reducibility S] (R S' : V a → V b → QF V) (y : V b) :
    QThm S (descCls ((sg ʻ (R ∩̇ S')) ʻ y) fun γ => descCls (R⃗ ʻ y) fun α => descCls (S'⃗ ʻ y) fun β =>
      clsEq γ (α ∩ β)) :=
  have h : (fun x => relHolds x (R ∩̇ S') y) ≐ (fun x => relHolds x R y) ∩ (fun x => relHolds x S' y) :=
    calc (fun x => relHolds x (R ∩̇ S') y)
        ≐ (fun x => QF.and (relHolds x R y) (relHolds x S' y)) := qclsEqOf fun x => q23_33 R S' x y  -- [✱23·33]
      _ ≐ (fun x => relHolds x R y) ∩ (fun x => relHolds x S' y) := qclsEqSymm (q22_39 _ _)  -- [✱22·39]
  QThm.mp h (qiffMpr (qdescClsEqOp (· ∩ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr)
    (qsgReferents (R ∩̇ S') y) (q32_13 R y) (q32_13 S' y)))                         -- ✱32·23·13 [✱32·13]

/-- ✱32·31 `⊢ . {gs'(R ∩̇ S)}'x = R⃖'x ∩ S⃖'x`. "The proofs of the above propositions are similar to that of
    ✱32·3" (p. 259, as corrected; the file header): ✱32·3's lines with ✱32·211 and ✱32·131 (`qgsRelata`). The
    transcription has R⃖'x for S⃖'x. -/
theorem q32_31 [Reducibility S] (R S' : V a → V b → QF V) (x : V a) :
    QThm S (descCls ((gs ʻ (R ∩̇ S')) ʻ x) fun γ => descCls (R⃖ ʻ x) fun α => descCls (S'⃖ ʻ x) fun β =>
      clsEq γ (α ∩ β)) :=
  have h : (fun y => relHolds x (R ∩̇ S') y) ≐ (fun y => relHolds x R y) ∩ (fun y => relHolds x S' y) :=
    calc (fun y => relHolds x (R ∩̇ S') y)
        ≐ (fun y => QF.and (relHolds x R y) (relHolds x S' y)) := qclsEqOf fun y => q23_33 R S' x y  -- [✱23·33]
      _ ≐ (fun y => relHolds x R y) ∩ (fun y => relHolds x S' y) := qclsEqSymm (q22_39 _ _)  -- [✱22·39]
  QThm.mp h (qiffMpr (qdescClsEqOp (· ∩ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr)
    (qgsRelata (R ∩̇ S') x) (q32_131 R x) (q32_131 S' x)))                          -- ✱32·211·131 [✱32·131]

/-- ✱32·32 `⊢ . {sg'(R ⊍ S)}'y = R⃗'y ∪ S⃗'y`: ✱32·3's lines with ✱23·34 for ✱23·33 and ✱22·391 for ✱22·39. -/
theorem q32_32 [Reducibility S] (R S' : V a → V b → QF V) (y : V b) :
    QThm S (descCls ((sg ʻ (R ⊍ S')) ʻ y) fun γ => descCls (R⃗ ʻ y) fun α => descCls (S'⃗ ʻ y) fun β =>
      clsEq γ (α ∪ β)) :=
  have h : (fun x => relHolds x (R ⊍ S') y) ≐ (fun x => relHolds x R y) ∪ (fun x => relHolds x S' y) :=
    calc (fun x => relHolds x (R ⊍ S') y)
        ≐ (fun x => .or (relHolds x R y) (relHolds x S' y)) := qclsEqOf fun x => q23_34 R S' x y  -- [✱23·34]
      _ ≐ (fun x => relHolds x R y) ∪ (fun x => relHolds x S' y) := qclsEqSymm (q22_391 _ _)  -- [✱22·391]
  QThm.mp h (qiffMpr (qdescClsEqOp (· ∪ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr)
    (qsgReferents (R ⊍ S') y) (q32_13 R y) (q32_13 S' y)))                         -- ✱32·21·13 [✱32·13]

/-- ✱32·33 `⊢ . {gs'(R ⊍ S)}'x = R⃖'x ∪ S⃖'x`: ✱32·32's lines with ✱32·211 and ✱32·131. The transcription has
    R⃖'x for S⃖'x. -/
theorem q32_33 [Reducibility S] (R S' : V a → V b → QF V) (x : V a) :
    QThm S (descCls ((gs ʻ (R ⊍ S')) ʻ x) fun γ => descCls (R⃖ ʻ x) fun α => descCls (S'⃖ ʻ x) fun β =>
      clsEq γ (α ∪ β)) :=
  have h : (fun y => relHolds x (R ⊍ S') y) ≐ (fun y => relHolds x R y) ∪ (fun y => relHolds x S' y) :=
    calc (fun y => relHolds x (R ⊍ S') y)
        ≐ (fun y => .or (relHolds x R y) (relHolds x S' y)) := qclsEqOf fun y => q23_34 R S' x y  -- [✱23·34]
      _ ≐ (fun y => relHolds x R y) ∪ (fun y => relHolds x S' y) := qclsEqSymm (q22_391 _ _)  -- [✱22·391]
  QThm.mp h (qiffMpr (qdescClsEqOp (· ∪ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr)
    (qgsRelata (R ⊍ S') x) (q32_131 R x) (q32_131 S' x)))                          -- ✱32·211·131 [✱32·131]

/-- ✱32·34 `⊢ . {sg'(∸R)}'y = −R⃗'y`, both descriptions of classes with the identity as their scope: ✱32·3's lines with
    ✱23·35 for ✱23·33 and ✱22·392 for ✱22·39. −R⃗'y is −(R⃗'y). -/
theorem q32_34 [Reducibility S] (R : V a → V b → QF V) (y : V b) :
    QThm S (descCls ((sg ʻ (∸R)) ʻ y) fun γ => descCls (R⃗ ʻ y) fun α => clsEq γ (−α)) :=
  have h : (fun x => relHolds x (∸R) y) ≐ −(fun x => relHolds x R y) :=
    calc (fun x => relHolds x (∸R) y)
        ≐ (fun x => .neg (relHolds x R y)) := qclsEqOf fun x => q23_35 R x y       -- [✱23·35]
      _ ≐ −(fun x => relHolds x R y) := qclsEqSymm (q22_392 _)                     -- [✱22·392]
  QThm.mp h (qiffMpr (qdescClsAt2 (qsgReferents (∸R) y) (q32_13 R y) (fun γ α => clsEq γ (−α))
    (fun _ => clsExt_cls _) (fun _ => clsExpr_ext (.clsEq_of _ fun _ => by cls_expr))))  -- ✱32·21·13 [✱32·13]

/-- ✱32·35 `⊢ . {gs'(∸R)}'x = −R⃖'x`: ✱32·34's lines with ✱32·211 and ✱32·131. -/
theorem q32_35 [Reducibility S] (R : V a → V b → QF V) (x : V a) :
    QThm S (descCls ((gs ʻ (∸R)) ʻ x) fun γ => descCls (R⃖ ʻ x) fun α => clsEq γ (−α)) :=
  have h : (fun y => relHolds x (∸R) y) ≐ −(fun y => relHolds x R y) :=
    calc (fun y => relHolds x (∸R) y)
        ≐ (fun y => .neg (relHolds x R y)) := qclsEqOf fun y => q23_35 R x y       -- [✱23·35]
      _ ≐ −(fun y => relHolds x R y) := qclsEqSymm (q22_392 _)                     -- [✱22·392]
  QThm.mp h (qiffMpr (qdescClsAt2 (qgsRelata (∸R) x) (q32_131 R x) (fun γ α => clsEq γ (−α))
    (fun _ => clsExt_cls _) (fun _ => clsExpr_ext (.clsEq_of _ fun _ => by cls_expr))))  -- ✱32·211·131 [✱32·131]

/-- [T'y] . G(T'y) is an extensional expression of T, a relation of a class to a term. -/
theorem relCIExt_descFun (y : V b) (G : (V a → QF V) → QF V) : RelCIExt S fun T => descCls (T ʻ y) G :=
  Sym.ext_ex fun θ X Y => qsyl (qsyl (q10_11_21 fun χ => qsyl (relCIExt_holds (pf χ) y X Y) (QL.t4_86 _ _ _))
    (q10_271 _ _)) (QL.t4_36 _ _ (G (pf θ)))

/-- The other reading of {sg'Q}'y (the file header), with sg'Q having the whole proposition G as its scope, is
    equivalent to the one of ✱32·3, ✱32·32 and ✱32·34, whatever G is. -/
theorem check_star32_3_outer_scope [Reducibility S] (Q : V a → V b → QF V) (y : V b) (G : (V a → QF V) → QF V) :
    QThm S (iff (descCI (sg ʻ Q) fun T => descCls (T ʻ y) G) (descCls ((sg ʻ Q) ʻ y) G)) :=
  qiffTrans (qsgAt Q (relCIExt_descFun y G))
    (qdescClsCongr G fun θ => qiffSymm (qsgAt Q (relCIExt_holds (pf θ) y)))

/-- The same for {gs'Q}'x, as in ✱32·31, ✱32·33 and ✱32·35. -/
theorem check_star32_31_outer_scope [Reducibility S] (Q : V a → V b → QF V) (x : V a) (G : (V b → QF V) → QF V) :
    QThm S (iff (descCI (gs ʻ Q) fun T => descCls (T ʻ x) G) (descCls ((gs ʻ Q) ʻ x) G)) :=
  qiffTrans (qgsAt Q (relCIExt_descFun x G))
    (qdescClsCongr G fun θ => qiffSymm (qgsAt Q (relCIExt_holds (pf θ) x)))

/-! ## ✱32·4–✱32·42 -/

/-- ✱24·03 for a description of a class, shown to be a class φ (`h`): `⊢ : ∃!(ια)(Φα) . ≡ . (∃x) . x ∈ (ια)(Φα)`. On
    the left the description has ∃!α as its scope, on the right x ∈ α; the class is put for it on both sides
    (`qdescClsAt`, `qdescClsAtCls`). -/
theorem qdescNonempty [Reducibility S] {Φ : (V a → QF V) → QF V} {φ : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) :
    QThm S (iff (descCls Φ fun γ => clsNonempty γ) (ex fun x => descCls Φ fun γ => x ∈ γ)) :=
  qiffTrans (qdescClsAt h (fun γ => clsNonempty γ) (clsExpr_ext (.ex fun x => .clsMem x)))
    (q10_11_281 fun x => qiffSymm (qdescClsAtCls h fun ψ => mem x ψ))

/-- ✱20·04 for a description of a class, shown to be a class φ (`h`): `⊢ : x, y ∈ (ια)(Φα) . ≡ . x ∈ (ια)(Φα) .
    y ∈ (ια)(Φα)`, the scopes as in `qdescNonempty`. -/
theorem qdescMem2 [Reducibility S] {Φ : (V a → QF V) → QF V} {φ : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (x y : V a) :
    QThm S (iff (descCls Φ fun γ => mem2 x y γ)
      (QF.and (descCls Φ fun γ => x ∈ γ) (descCls Φ fun γ => y ∈ γ))) :=
  qiffTrans (qdescClsAt h (fun γ => mem2 x y γ) (clsExpr_ext (.and (.clsMem x) (.clsMem y))))
    (qandIffCongr (qiffSymm (qdescClsAtCls h fun ψ => mem x ψ)) (qiffSymm (qdescClsAtCls h fun ψ => mem y ψ)))

/-- ✱32·4 `⊢ :. E!R'z . ≡ : ∃!R⃗'z : x, y ∈ R⃗'z . ⊃_{x,y} . x = y` [✱30·21 . ✱32·18]. ✱32·18 replaces xRz in both
    factors, under (∃x), and under (x, y) (✱11·11·33) in both factors of the product (✱4·38) and in ⊃ (✱4·84).
    In the statement R⃗'z has the scopes ∃!R⃗'z and x, y ∈ R⃗'z, wider than x ∈ R⃗'z: `qdescNonempty`, `qdescMem2`.
    -/
theorem q32_4 [Reducibility S] (R : V a → V b → QF V) (z : V b) :
    QThm S (iff (exists1 (R ʻ z)) (QF.and (descCls (R⃗ ʻ z) fun γ => clsNonempty γ)
      (fimp2 (fun x y => descCls (R⃗ ʻ z) fun γ => mem2 x y γ) fun x y => ident x y))) :=
  qiffTrans (q30_21 R z)                                                          -- ✱30·21
    (qandIffCongr
      (qiffTrans (q10_11_281 fun x => qiffSymm (q32_18 R x z)) (qiffSymm (qdescNonempty (q32_13 R z))))  -- ✱32·18
      (QThm.mp (q11_11 fun x y => QThm.mp
          (qiffTrans (qandIffCongr (qiffSymm (q32_18 R x z)) (qiffSymm (q32_18 R y z)))
            (qiffSymm (qdescMem2 (q32_13 R z) x y)))
          (QL.t4_84 _ _ (ident x y))) (q11_33 _ _)))                              -- ✱32·18

/-- `R⃗'y = S⃗'y . ≡ : xRy . ≡ₓ . xSy`, the step that "✱32·18" is in ✱32·41's Dem. and in ✱32·42's hint: classes
    are put for the descriptions (`qdescClsAt2`), ✱20·43 gives x ∈ x̂(xRy) . ≡ₓ . x ∈ x̂(xSy), the descriptions
    are put back in the two members, and ✱32·18 replaces them. -/
theorem qreferentsEq [Reducibility S] (R S' : V a → V b → QF V) (y : V b) :
    QThm S (iff (descCls (R⃗ ʻ y) fun γ => descCls (S'⃗ ʻ y) fun δ => clsEq γ δ)
      (fiff (fun x => relHolds x R y) fun x => relHolds x S' y)) :=
  qiffTrans (qdescClsAt2 (q32_13 R y) (q32_13 S' y) (fun γ δ => clsEq γ δ) (fun _ => clsExt_cls _)
      (fun γ => clsExpr_ext (.clsEq_right γ)))
    (qiffTrans (q20_43 _ _) (q10_11_271 fun x => qiffIffCongr
      (qiffTrans (qiffSymm (qdescClsAtCls (q32_13 R y) fun φ => mem x φ)) (q32_18 R x y))
      (qiffTrans (qiffSymm (qdescClsAtCls (q32_13 S' y) fun φ => mem x φ)) (q32_18 S' x y))))

/-- ✱32·41 `⊢ :. E!S'y . ⊃ : R⃗'y = S⃗'y . ≡ . R'y = S'y`, in R⃗'y = S⃗'y and in R'y = S'y the description
    written first with the larger scope. PM's Dem., with steps added in its last line: (1) by ✱4·86 for the
    second member, under (x); (2) by ✱5·32; (3) by ✱10·11·281 with ✱32·18 (`qreferentsEq`; ✱32·181, which the
    Dem. also cites and which is about R⃖, is not used), "[✱30·3 . ✱14·13]" and "[✱14·101]", which gives S'y the
    larger scope. In the last line ✱30·2 is used with ✱10·35 (q second), and ✱14·113 gives R'y the larger scope.
    From `E!S'y . R⃗'y = S⃗'y . ≡ . R'y = S'y` the proposition follows by Exp (✱3·3), and ✱3·27 with Simp
    (✱2·02). -/
theorem q32_41 [Reducibility S] (R S' : V a → V b → QF V) (y : V b) :
    QThm S (imp (exists1 (S' ʻ y)) (iff (descCls (R⃗ ʻ y) fun γ => descCls (S'⃗ ʻ y) fun δ => clsEq γ δ)
      (desc2 (R ʻ y) (S' ʻ y) fun b c => ident b c))) :=
  let A : V a → QF V := fun x => relHolds x R y
  let B : V a → QF V := fun x => relHolds x S' y
  let E : QF V := descCls (R⃗ ʻ y) fun γ => descCls (S'⃗ ʻ y) fun δ => clsEq γ δ      -- R⃗'y = S⃗'y
  have h1 : ∀ u, QThm S (imp (fiff B fun x => ident x u) (iff (fiff A B) (fiff A fun x => ident x u))) := fun u =>
    qsyl (q10_11_27 fun x => qiffCongrRImp (A x) (B x) (ident x u)) (q10_271 _ _)  -- ✱4·86 (1)
  have h2 : ∀ u, QThm S (iff (QF.and (fiff B fun x => ident x u) (fiff A B))
      (QF.and (fiff B fun x => ident x u) (fiff A fun x => ident x u))) := fun u =>
    QThm.mp (h1 u) (qiffMp (QL.t5_32 _ _ _))                                      -- (1).✱5·32 (2)
  have h3 : QThm S (iff (ex fun u => QF.and (fiff B fun x => ident x u) E)
      (desc2r (R ʻ y) (S' ʻ y) fun b c => ident b c)) :=
    calc ex (fun u => QF.and (fiff B fun x => ident x u) E)
        ≡ ex (fun u => QF.and (fiff B fun x => ident x u) (fiff A fun x => ident x u)) :=
          q10_11_281 fun u => qiffTrans (qandCongrR _ (qreferentsEq R S' y)) (h2 u)  -- (2).✱10·11·281.✱32·18
      _ ≡ ex (fun u => QF.and (fiff B fun x => ident x u) (desc (R ʻ y) fun z => ident z u)) :=
          q10_11_281 fun u => qandCongrR _
            (qiffTrans (qiffSymm (q30_3 R u y)) (q14_13 (R ʻ y) u))                -- [✱30·3.✱14·13]
      _ ≡ desc2r (R ʻ y) (S' ʻ y) (fun b c => ident b c) :=
          qiffSymm (q14_101 (S' ʻ y) fun u => desc (R ʻ y) fun z => ident z u)     -- [✱14·101] (3)
  have h4 : QThm S (iff (QF.and (exists1 (S' ʻ y)) E) (desc2 (R ʻ y) (S' ʻ y) fun b c => ident b c)) :=
    qiffTrans (qiffTrans (qandCongrL E (q30_2 S' y)) (qiffSymm (qex_and_perm _ E)))
      (qiffTrans h3 (q14_113 (R ʻ y) (S' ʻ y) fun b c => ident b c))               -- (3).✱30·2
  qcomp (QThm.mp (qiffMp h4) (QL.t3_3 _ _ _)) (QThm.mp (qsyl (qiffMpr h4) (QL.t3_27 _ _)) (QL.t2_02 _ _))

/-- ✱32·42 `⊢ :. R⃗'y = S⃗'y . ⊃ : E!R'y . ≡ . E!S'y` [✱30·34 . ✱32·18] (`qreferentsEq`). -/
theorem q32_42 [Reducibility S] (R S' : V a → V b → QF V) (y : V b) :
    QThm S (imp (descCls (R⃗ ʻ y) fun γ => descCls (S'⃗ ʻ y) fun δ => clsEq γ δ)
      (iff (exists1 (R ʻ y)) (exists1 (S' ʻ y)))) :=
  qsyl (qiffMp (qreferentsEq R S' y)) (q30_34 R S' y)                              -- ✱30·34 . ✱32·18

end PM

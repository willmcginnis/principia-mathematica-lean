import PM.KindProducts
/-!
  ✱41: the product and sum of a class of relations (1910 print, pp. 331–335; summary p. 331, numbered items pp.
  331–335). The print has 45 numbered items: the definitions ✱41·01 and ✱41·02 (p. 331) and 43 propositions, ✱41·1 to
  ✱41·6. All 43 are proved here.

    ✱41·01   ṗ'λ = x̂ŷ(R ∈ λ . ⊃_R . xRy)         Df   (`QF.symRProduct λ`, `ṗʻλ`)
    ✱41·02   ṡ'λ = x̂ŷ{(∃R) . R ∈ λ . xRy}        Df   (`QF.symRSum λ`, `ṡʻλ`)
  Each is a macro, as in the earlier files. "It would be formally more correct to define p, s, ṗ and ṡ, which are the
  relations giving rise to the above descriptive functions", and "the relation is always tacitly assumed to be also
  defined" (p. 318). ṗ and ṡ are needed for ṗ''κ and ṡ''κ (✱41·32, ✱41·33) and are defined in the way p. 318 gives for
  p (`QF.symRProductOf`, `QF.symRSumOf`; `check_star41_02_relation`).

  Kinds of argument. λ is a class of relations of things of any two kinds (`Arg`, PM/Star38.lean). ✱41·42, ✱41·45 and
  ✱41·342 have C'ṗ'λ, C'ṡ'λ or ⥏α, and so are for relations of things of one kind. The propositions of ✱20 to ✱38 that
  PM cites are used as their analogues for any kinds, from PM/KindCalculus.lean, PM/KindRelations.lean and
  PM/KindProducts.lean; for terms the definitions are written out in the notation of the earlier files in
  `check_star41_01`.

  Conditions that PM does not print. One of the 43 has one: in ✱41·1 some φ! gives x, and some φ! gives y
  (`symGiven`). It is a theorem for terms, for classes of terms and for relations between terms, so that ✱41·1 holds
  as printed for a class of relations between terms (`check_star41_1_terms`). For the implication from left to right
  nothing is asked (`check_star41_1_half`). When λ = Λ, ✱41·1 implies that x and y are so given
  (`check_star41_1_given_needed`), and without the premise on x, or that on y, it is not a theorem for every Lean
  function (the counter-models at the end). In the other 42, and for λ in ✱41·1, the letters may be any Lean functions
  that stand for symbols of their kinds.

  Scope, as in PM/Star40.lean: the smallest printed proposition a description occurs in, and of several the one
  written first has the larger scope. So Cnv'ṗ'λ, D'ṗ'λ, D'ṡ'λ and the like have the identity or the inclusion as
  their scope, and P'y, Q'y and R'y in ✱41·6 the identity P'y = Q'y ⊍ R'y. ṗ'λ, ṡ'λ and s'κ are not descriptions here
  but the relations and classes of their definitions. In ✱41·5 and ✱41·51 s'λ❘,,''μ is s'(λ❘,,''μ), as in ✱40·7.

  Proofs. For ✱41·1 to ✱41·27 PM gives none, "when they are exactly analogous to those of propositions with the same
  decimal part in ✱40" (p. 331). Each is compared here with the Dem. or hint of that proposition, with (x, y) for x,
  and its docstring describes some differences from it. For ✱41·3 to ✱41·6 PM gives a Dem. (12), a hint (2), or
  "Proof as in" an earlier number (5). `data/star41_ledger.json` records, per proposition, which cited propositions
  are used, which are not and what stands in their place, and which further ones the proof uses. In the Dem.s x, y
  and R are real letters that are then made apparent; here they are first letters that some φ! gives, and a real
  letter of the statement is had from these by `qofMem`. Steps done silently are those of PM/Star11.lean's header
  and of PM/Star14.lean's.

  The print. Statements and Dem. lines were read from the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription, and the print is followed. In statements the transcription drops the ' after the
  first ṡ of ✱41·34. In the print's Dem.s ✱41·5 has "(∃y" without the closing bracket (p. 334, third line) and ✱41·35
  = for ≡ (p. 333, last line); the transcription has both right, and so has the second edition. The authors' published
  lists have no entry for these pages.

  Names: `q41_1` is ✱41·1, and so on. PM's λ is `lam`, and PM's relation S is `T`, `S` being the system of rules.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k l : Arg}
/-- ✱41·01 `ṗ'λ = x̂ŷ(R ∈ λ . ⊃_R . xRy)` Df: the product of the class of relations λ (p. 331). -/
@[reducible] def symRProduct (lam : Sym V (.cls (.rel k l))) : Sym V (.rel k l) := fun x y =>
  symAll fun R => imp (symMem R lam) (symHolds x R y)
/-- ✱41·02 `ṡ'λ = x̂ŷ{(∃R) . R ∈ λ . xRy}` Df: the sum of λ (p. 331). -/
@[reducible] def symRSum (lam : Sym V (.cls (.rel k l))) : Sym V (.rel k l) := fun x y =>
  symEx fun R => QF.and (symMem R lam) (symHolds x R y)
end QF

/-- `ṗʻλ` (✱41·01) -/
scoped prefix:80 "ṗʻ" => QF.symRProduct
/-- `ṡʻλ` (✱41·02) -/
scoped prefix:80 "ṡʻ" => QF.symRSum

namespace QF
variable {V : Ty → Type} {k l : Arg}
/-- ṗ, the relation of ṗ'λ to λ (p. 318). -/
@[reducible] def symRProductOf : Sym V (.rel (.rel k l) (.cls (.rel k l))) := fun R lam => symEq R (ṗʻlam)
/-- ṡ, the relation of ṡ'λ to λ (p. 318). -/
@[reducible] def symRSumOf : Sym V (.rel (.rel k l) (.cls (.rel k l))) := fun R lam => symEq R (ṡʻlam)
end QF

/-- ṗ as a relation -/
scoped notation "𝐩̇ₖ" => QF.symRProductOf
/-- ṡ as a relation -/
scoped notation "𝐬̇ₖ" => QF.symRSumOf

variable {V : Ty → Type} {S : Sys V} {k l m : Arg}

/-! ## Steps used throughout, each listed in the ledger where used -/

/-- ṗ'λ is extensional in both its terms, -/
theorem qextRProduct [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    (∀ y, Kind.Ext S (Arg.el k) fun x => (ṗʻlam) x y) ∧ ∀ x, Kind.Ext S (Arg.el l) ((ṗʻlam) x) :=
  ⟨fun y => Kind.ext_all fun θ => Kind.ext_imp (Kind.ext_const _) (qextHoldsL (Arg.app (.rel k l) θ) y),
    fun x => Kind.ext_all fun θ => Kind.ext_imp (Kind.ext_const _) (qextHoldsR (Arg.app (.rel k l) θ) x)⟩
/-- and ṡ'λ. -/
theorem qextRSum [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    (∀ y, Kind.Ext S (Arg.el k) fun x => (ṡʻlam) x y) ∧ ∀ x, Kind.Ext S (Arg.el l) ((ṡʻlam) x) :=
  ⟨fun y => Kind.ext_ex fun θ => Kind.ext_and (Kind.ext_const _) (qextHoldsL (Arg.app (.rel k l) θ) y),
    fun x => Kind.ext_ex fun θ => Kind.ext_and (Kind.ext_const _) (qextHoldsR (Arg.app (.rel k l) θ) x)⟩
/-- So predicative functions give them, whatever λ is. -/
theorem qgivenRProduct [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (symGiven (ṗʻlam)) :=
  qgivenRel (qextRProduct lam).1 (qextRProduct lam).2
/-- ṡ'λ -/
theorem qgivenRSum [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (symGiven (ṡʻlam)) :=
  qgivenRel (qextRSum lam).1 (qextRSum lam).2

/-! ## ✱41·1 to ✱41·27, the analogues of ✱40·1 to ✱40·27 -/

/-- ✱41·1 `⊢ :. x(ṗ'λ)y . ≡ : R ∈ λ . ⊃_R . xRy`. PM prints no proof. ✱40·1's hint gives [✱21·3 . (✱41·01)], with
    ✱21·3 for things of any kinds. x and y have the premise that some φ! gives them, which PM does not print
    (`not_qthm_star41_1_without_given`, `not_qthm_star41_1_without_given_y`). The premise is for the implication from
    right to left; the other holds for any x and y (`check_star41_1_half`). -/
theorem q41_1 [Reducibility S] (lam : Sym V (.cls (.rel k l))) {x : Sym V k} {y : Sym V l}
    (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (iff (symHolds x (ṗʻlam) y) (symAll fun R => imp (R ∈ₖ lam) (symHolds x R y))) :=
  qsym21_3 (qextRProduct lam).1 (qextRProduct lam).2 hx hy

/-- ✱41·1 at x and y that φ! and θ! give. -/
theorem qRProductAt [Reducibility S] (lam : Sym V (.cls (.rel k l))) (φ : V k.ty) (θ : V l.ty) :
    QThm S (iff (symHolds (Arg.app k φ) (ṗʻlam) (Arg.app l θ))
      (symAll fun R => imp (R ∈ₖ lam) (symHolds (Arg.app k φ) R (Arg.app l θ)))) :=
  q41_1 lam ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)

/-- ✱41·11 `⊢ : x(ṡ'λ)y . ≡ . (∃R) . R ∈ λ . xRy`. As ✱41·1, by ✱40·11's hint. x and y may be any Lean functions,
    since xRy asserts that some φ! gives each. -/
theorem q41_11 [Reducibility S] (lam : Sym V (.cls (.rel k l))) (x : Sym V k) (y : Sym V l) :
    QThm S (iff (symHolds x (ṡʻlam) y) (symEx fun R => QF.and (R ∈ₖ lam) (symHolds x R y))) :=
  qsymHoldsAny (qextRSum lam).1 (qextRSum lam).2
    (QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) (qholdsGiven x _ y)) (qiffMp (q10_23 _ _)))

/-- R ⪽ T is extensional in R, -/
theorem qextRSubL [Reducibility S] (T : Sym V (.rel k l)) : Kind.Ext S (Arg.el (.rel k l)) fun R => R ⪽ₖ T :=
  Kind.ext_all fun φ => Kind.ext_all fun θ => Kind.ext_imp (qextHoldsAny (Arg.app k φ) (Arg.app l θ)) (Kind.ext_const _)
/-- and in T. -/
theorem qextRSubR [Reducibility S] (R : Sym V (.rel k l)) : Kind.Ext S (Arg.el (.rel k l)) fun T => R ⪽ₖ T :=
  Kind.ext_all fun φ => Kind.ext_all fun θ => Kind.ext_imp (Kind.ext_const _) (qextHoldsAny (Arg.app k φ) (Arg.app l θ))

/-- ✱41·12 `⊢ : R ∈ λ . ⊃ . ṗ'λ ⪽ R`. The lines of ✱40·12's Dem., with ✱41·1 for ✱40·1 and (x, y) for x, for an R that
    some φ! gives. For any other R the proposition follows, since R ∈ λ asserts that one gives it (`qofMem`). -/
theorem q41_12 [Reducibility S] (lam : Sym V (.cls (.rel k l))) (R : Sym V (.rel k l)) :
    QThm S (imp (R ∈ₖ lam) (ṗʻlam ⪽ₖ R)) :=
  qofMem (qextRSubR (ṗʻlam)) lam (fun ρ => q10_11_21 fun φ => q10_11_21 fun θ =>    -- (1).✱10·11·21.✱23·1
    have h : QThm S (imp (symHolds (Arg.app k φ) (ṗʻlam) (Arg.app l θ))
        (imp (Arg.app (.rel k l) ρ ∈ₖ lam) (symHolds (Arg.app k φ) (Arg.app (.rel k l) ρ) (Arg.app l θ)))) :=
      qsyl (qiffMp (qRProductAt lam φ θ)) (q10_1 _ ρ)                              -- ✱41·1.✱10·1
    QThm.mp h (QL.t2_04 _ _ _)) R                                                 -- [Comm] (1)

/-- ✱41·13 `⊢ : R ∈ λ . ⊃ . R ⪽ ṡ'λ`. The lines of ✱40·13's Dem., with ✱41·11 for ✱40·11, and for any R as in ✱41·12.
    -/
theorem q41_13 [Reducibility S] (lam : Sym V (.cls (.rel k l))) (R : Sym V (.rel k l)) :
    QThm S (imp (R ∈ₖ lam) (R ⪽ₖ ṡʻlam)) :=
  qofMem (qextRSubL (ṡʻlam)) lam (fun ρ => q10_11_21 fun φ => q10_11_21 fun θ =>    -- (1).✱10·11·21.✱23·1
    have h : QThm S (imp (QF.and (Arg.app (.rel k l) ρ ∈ₖ lam)
        (symHolds (Arg.app k φ) (Arg.app (.rel k l) ρ) (Arg.app l θ)))
            (symHolds (Arg.app k φ) (ṡʻlam) (Arg.app l θ))) :=
      qsyl (q10_24 (fun ρ => QF.and (Arg.app (.rel k l) ρ ∈ₖ lam)
          (symHolds (Arg.app k φ) (Arg.app (.rel k l) ρ) (Arg.app l θ))) ρ)
        (qiffMpr (q41_11 lam _ _))                                                -- ✱41·11.✱10·24
    QThm.mp h (QL.t3_3 _ _ _)) R                                                  -- [Exp] (1)

/-- ✱41·14 `⊢ : R ∈ λ . x(ṗ'λ)y . ⊃ . xRy`. By ✱40·14's hint, ✱41·12 . Imp. ṗ'λ ⪽ R is about apparent x and y, and
    ✱23·46 takes it to the real ones. -/
theorem q41_14 [Reducibility S] (lam : Sym V (.cls (.rel k l))) (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (QF.and (R ∈ₖ lam) (symHolds x (ṗʻlam) y)) (symHolds x R y)) :=
  qsyl (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (q41_12 lam R))) (qsym23_46 (ṗʻlam) R x y)

/-- ✱41·141 `⊢ : R ∈ λ . xRy . ⊃ . x(ṡ'λ)y`. By ✱40·141's hint, ✱41·11 . ✱10·24, for an R that some φ! gives, and for
    any other as in ✱41·12. -/
theorem q41_141 [Reducibility S] (lam : Sym V (.cls (.rel k l))) (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (QF.and (R ∈ₖ lam) (symHolds x R y)) (symHolds x (ṡʻlam) y)) :=
  QThm.mp (qofMem (G := fun R => imp (symHolds x R y) (symHolds x (ṡʻlam) y))
    (Kind.ext_imp (qextHoldsAny x y) (Kind.ext_const _)) lam
    (fun ρ => QThm.mp (qsyl (q10_24 (fun ρ => QF.and (Arg.app (.rel k l) ρ ∈ₖ lam)
        (symHolds x (Arg.app (.rel k l) ρ) y)) ρ)
      (qiffMpr (q41_11 lam x y))) (QL.t3_3 _ _ _)) R) (QL.t3_31 _ _ _)

section Exchange
variable {a b c : Ty}
/-- `(x, y) : p(x, y) . ⊃ : (R) : qR . ⊃ . r(x, y, R) :. ≡ :. (R) :. qR . ⊃ : (x, y) : p(x, y) . ⊃ . r(x, y, R)`: the
    lines of ✱40·15 for two variables (✱11·62, ✱4·3·84 . ✱11·33, ✱11·2·62), and ✱11·2 and ✱10·21 for the second. -/
theorem qallSwap2 (p : V a → V b → QF V) (q : V c → QF V) (r : V a → V b → V c → QF V) :
    QThm S (iff (.all fun x => .all fun y => imp (p x y) (.all fun z => imp (q z) (r x y z)))
      (.all fun z => imp (q z) (.all fun x => .all fun y => imp (p x y) (r x y z)))) :=
  have h1 : ∀ x, QThm S (iff (.all fun y => imp (p x y) (.all fun z => imp (q z) (r x y z)))
      (.all fun z => imp (q z) (.all fun y => imp (p x y) (r x y z)))) := fun _ =>
    qiffTrans (qiffSymm (q11_62 _ _ _)) (qiffTrans
      (QThm.mp (q11_11 fun _ _ => QThm.mp (QL.t4_3 _ _) (QL.t4_84 _ _ _)) (q11_33 _ _))
          (qiffTrans (q11_2 _) (q11_62 _ _ _)))
  qiffTrans (q10_11_271 h1) (qiffTrans (q11_2 _) (q10_11_271 fun _ => q10_21 _ _))
/-- `(x, y) : (∃R) . qR . s(x, y, R) . ⊃ . t(x, y) :. ≡ :. (R) :. qR . ⊃ : (x, y) : s(x, y, R) . ⊃ . t(x, y)`: the
    lines of ✱40·151 for two variables (✱10·23, ✱11·2·62), and ✱11·2 and ✱10·21 for the second. -/
theorem qexSwap2 (q : V c → QF V) (s : V a → V b → V c → QF V) (t : V a → V b → QF V) :
    QThm S (iff (.all fun x => .all fun y => imp (ex fun z => QF.and (q z) (s x y z)) (t x y))
      (.all fun z => imp (q z) (.all fun x => .all fun y => imp (s x y z) (t x y)))) :=
  have h1 : ∀ x, QThm S (iff (.all fun y => imp (ex fun z => QF.and (q z) (s x y z)) (t x y))
      (.all fun z => imp (q z) (.all fun y => imp (s x y z) (t x y)))) := fun x =>
    qiffTrans (qiffTrans (q10_11_271 fun _ => qiffSymm (q10_23 _ _)) (q11_2 _))
        (q11_62 q (fun z y => s x y z) fun _ => t x)
  qiffTrans (q10_11_271 h1) (qiffTrans (q11_2 _) (q10_11_271 fun _ => q10_21 _ _))
end Exchange

/-- ✱41·15 `⊢ :. S ⪽ ṗ'λ . ≡ : R ∈ λ . ⊃_R . S ⪽ R`. The lines of ✱40·15's Dem. for the two variables x and y
    (`qallSwap2`): its ✱11·62, ✱4·3·84 . ✱11·33 and ✱11·2·62 for y, and ✱11·2 and ✱10·21, which it does not have, for
    x. PM's S is `T`. -/
theorem q41_15 [Reducibility S] (lam : Sym V (.cls (.rel k l))) (T : Sym V (.rel k l)) :
    QThm S (iff (T ⪽ₖ ṗʻlam) (symAll fun R => imp (R ∈ₖ lam) (T ⪽ₖ R))) :=
  calc (T ⪽ₖ ṗʻlam)
      ≡ symAll (fun x => symAll fun y => imp (symHolds x T y) (symAll fun R => imp (R ∈ₖ lam) (symHolds x R y))) :=
        q10_11_271 fun φ => q10_11_271 fun θ => QThm.mp (qRProductAt lam φ θ) (QL.t4_85 _ _ _)  -- ✱41·1
    _ ≡ symAll (fun R => imp (R ∈ₖ lam) (symAll fun x => symAll fun y => imp (symHolds x T y) (symHolds x R y))) :=
        qallSwap2 _ _ _
                                                                                -- [✱11·62] [✱4·3·84.✱11·33] [✱11·2·62]

/-- ✱41·151 `⊢ :. ṡ'λ ⪽ S . ≡ : R ∈ λ . ⊃_R . R ⪽ S`. The lines of ✱40·151's Dem. for two variables (`qexSwap2`): its
    ✱10·23 and ✱11·62 for y, with ✱11·2, and ✱11·2 and ✱10·21 for x. PM's S is `T`. -/
theorem q41_151 [Reducibility S] (lam : Sym V (.cls (.rel k l))) (T : Sym V (.rel k l)) :
    QThm S (iff (ṡʻlam ⪽ₖ T) (symAll fun R => imp (R ∈ₖ lam) (R ⪽ₖ T))) :=
  calc (ṡʻlam ⪽ₖ T)
      ≡ symAll (fun x => symAll fun y => imp (symEx fun R => QF.and (R ∈ₖ lam) (symHolds x R y)) (symHolds x T y)) :=
        q10_11_271 fun φ => q10_11_271 fun θ => QThm.mp (q41_11 lam (Arg.app k φ) (Arg.app l θ)) (QL.t4_84 _ _ _)
                                                                                  -- ✱41·11
    _ ≡ symAll (fun R => imp (R ∈ₖ lam) (symAll fun x => symAll fun y => imp (symHolds x R y) (symHolds x T y))) :=
        qexSwap2 _ _ _                                                            -- [✱10·23] [✱11·2·62]

/-- ✱41·16 `⊢ : λ ⊂ μ . ⊃ . ṗ'μ ⪽ ṗ'λ`. The lines of ✱40·16's Dem., with ✱41·1 for ✱40·1. -/
theorem q41_16 [Reducibility S] (lam μ : Sym V (.cls (.rel k l))) : QThm S (imp (lam ⊂ₖ μ) (ṗʻμ ⪽ₖ ṗʻlam)) :=
  q10_11_21 fun φ => q10_11_21 fun θ =>                                           -- (2).✱10·11·21
    let F : V (Arg.rel k l).ty → QF V := fun ρ => symHolds (Arg.app k φ) (Arg.app (.rel k l) ρ) (Arg.app l θ)
    have h1 : ∀ ρ, QThm S (imp (lam ⊂ₖ μ) (imp (imp (Arg.app (.rel k l) ρ ∈ₖ μ) (F ρ))
        (imp (Arg.app (.rel k l) ρ ∈ₖ lam) (F ρ)))) := fun ρ =>
      qsyl (q10_1 (fun ρ => imp (Arg.app (.rel k l) ρ ∈ₖ lam) (Arg.app (.rel k l) ρ ∈ₖ μ)) ρ)  -- ✱10·1
        (QL.t2_06 _ _ _)                                                          -- [Syll] (1)
    qsyl (qsyl (q10_11_21 h1) (q10_27 _ _))                                       -- (1).✱10·11·21 [✱10·27]
      (qiffMpr (qimpIffCongr (qRProductAt μ φ θ) (qRProductAt lam φ θ)))          -- [✱41·1] (2)

/-- ✱41·161 `⊢ : λ ⊂ μ . ⊃ . ṡ'λ ⪽ ṡ'μ`. The lines of ✱40·161's Dem., with ✱41·11 for ✱40·11. -/
theorem q41_161 [Reducibility S] (lam μ : Sym V (.cls (.rel k l))) : QThm S (imp (lam ⊂ₖ μ) (ṡʻlam ⪽ₖ ṡʻμ)) :=
  q10_11_21 fun φ => q10_11_21 fun θ =>                                           -- (1).✱10·11·21
    let F : V (Arg.rel k l).ty → QF V := fun ρ => symHolds (Arg.app k φ) (Arg.app (.rel k l) ρ) (Arg.app l θ)
    have h1 : ∀ ρ, QThm S (imp (lam ⊂ₖ μ) (imp (QF.and (Arg.app (.rel k l) ρ ∈ₖ lam) (F ρ))
        (QF.and (Arg.app (.rel k l) ρ ∈ₖ μ) (F ρ)))) := fun ρ =>
      qsyl (q10_1 (fun ρ => imp (Arg.app (.rel k l) ρ ∈ₖ lam) (Arg.app (.rel k l) ρ ∈ₖ μ)) ρ)  -- ✱10·1
        (QL.t3_45 _ _ _)                                                          -- [Fact]
    qsyl (qsyl (q10_11_21 h1) (q10_28 _ _))                                       -- [✱10·11·28]
      (qiffMpr (qimpIffCongr (q41_11 lam _ _) (q41_11 μ _ _)))                    -- [✱41·11] (1)

/-- ✱41·17 `⊢ . ṗ'λ ⊍ ṗ'μ ⪽ ṗ'(λ ∩ μ)`. The lines of ✱40·17's Dem., with ✱23·34 for ✱22·34 and ✱41·1 for ✱40·1; ✱22·33
    stays, since λ and μ are classes. -/
theorem q41_17 [Reducibility S] (lam μ : Sym V (.cls (.rel k l))) : QThm S (ṗʻlam ⊍ₖ ṗʻμ ⪽ₖ ṗʻ(lam ∩ₖ μ)) :=
  q10_11 fun φ => q10_11 fun θ =>                                                 -- (1).✱10·11
    let x := Arg.app k φ
    let y := Arg.app l θ
    calc symHolds x (ṗʻlam ⊍ₖ ṗʻμ) y
        ≡ .or (symHolds x (ṗʻlam) y) (symHolds x (ṗʻμ) y) := qsym23_34 _ _ x y      -- ✱23·34
      _ ≡ .or (symAll fun R => imp (R ∈ₖ lam) (symHolds x R y)) (symAll fun R => imp (R ∈ₖ μ) (symHolds x R y)) :=
          qorIffCongr (qRProductAt lam φ θ) (qRProductAt μ φ θ)                   -- [✱41·1]
      _ ⊃ symAll (fun R => .or (imp (R ∈ₖ lam) (symHolds x R y)) (imp (R ∈ₖ μ) (symHolds x R y))) := q10_41 _ _
                                                                                  -- [✱10·41]
      _ ≡ symAll (fun R => imp (QF.and (R ∈ₖ lam) (R ∈ₖ μ)) (symHolds x R y)) :=
          q10_11_271 fun _ => QL.t4_79 _ _ _                                      -- [✱4·79]
      _ ≡ symAll (fun R => imp (R ∈ₖ lam ∩ₖ μ) (symHolds x R y)) :=
          q10_11_271 fun ρ => QThm.mp (qiffSymm (qsym22_33 lam μ (Arg.app (.rel k l) ρ))) (QL.t4_84 _ _ _)  -- [✱22·33]
      _ ≡ symHolds x (ṗʻ(lam ∩ₖ μ)) y := qiffSymm (qRProductAt _ φ θ)             -- [✱41·1] (1)

/-- ✱41·171 `⊢ . ṡ'λ ⊍ ṡ'μ = ṡ'(λ ∪ μ)`. The lines of ✱40·171's Dem., with ✱23·34 for its first ✱22·34; ✱4·4 is used
    with the common factor second. -/
theorem q41_171 [Reducibility S] (lam μ : Sym V (.cls (.rel k l))) : QThm S (ṡʻlam ⊍ₖ ṡʻμ =ₖ ṡʻ(lam ∪ₖ μ)) :=
  qsymEqRI (qgivenRUnion _ _) (qgivenRSum _) fun φ θ =>
    let x := Arg.app k φ
    let y := Arg.app l θ
    calc symHolds x (ṡʻlam ⊍ₖ ṡʻμ) y
        ≡ .or (symHolds x (ṡʻlam) y) (symHolds x (ṡʻμ) y) := qsym23_34 _ _ x y      -- ✱23·34
      _ ≡ .or (symEx fun R => QF.and (R ∈ₖ lam) (symHolds x R y)) (symEx fun R => QF.and (R ∈ₖ μ) (symHolds x R y)) :=
          qorIffCongr (q41_11 lam x y) (q41_11 μ x y)                             -- [✱41·11]
      _ ≡ symEx (fun R => .or (QF.and (R ∈ₖ lam) (symHolds x R y)) (QF.and (R ∈ₖ μ) (symHolds x R y))) := q10_42 _ _
                                                                                  -- [✱10·42]
      _ ≡ symEx (fun R => QF.and (.or (R ∈ₖ lam) (R ∈ₖ μ)) (symHolds x R y)) :=
          q10_11_281 fun _ => qiffSymm (qandOrL _ _ _)                            -- [✱4·4]
      _ ≡ symEx (fun R => QF.and (R ∈ₖ lam ∪ₖ μ) (symHolds x R y)) :=
          q10_11_281 fun ρ => qandCongrL _ (qiffSymm (qsym22_34 lam μ (Arg.app (.rel k l) ρ)))  -- [✱22·34]
      _ ≡ symHolds x (ṡʻ(lam ∪ₖ μ)) y := qiffSymm (q41_11 _ x y)                  -- [✱41·11]

/-- ✱41·18 `⊢ . ṗ'(λ ∪ μ) = ṗ'λ ∩̇ ṗ'μ`. The lines of ✱40·18's Dem., with ✱23·33 for its ✱22·33; of ✱10·22·221 ✱10·22
    is used. -/
theorem q41_18 [Reducibility S] (lam μ : Sym V (.cls (.rel k l))) : QThm S (ṗʻ(lam ∪ₖ μ) =ₖ ṗʻlam ∩̇ₖ ṗʻμ) :=
  qsymEqRI (qgivenRProduct _) (qgivenRInter _ _) fun φ θ =>
    let x := Arg.app k φ
    let y := Arg.app l θ
    calc symHolds x (ṗʻ(lam ∪ₖ μ)) y
        ≡ symAll (fun R => imp (R ∈ₖ lam ∪ₖ μ) (symHolds x R y)) := qRProductAt _ φ θ  -- ✱41·1
      _ ≡ symAll (fun R => imp (.or (R ∈ₖ lam) (R ∈ₖ μ)) (symHolds x R y)) :=
          q10_11_271 fun ρ => QThm.mp (qsym22_34 lam μ (Arg.app (.rel k l) ρ)) (QL.t4_84 _ _ _)  -- [✱22·34]
      _ ≡ symAll (fun R => QF.and (imp (R ∈ₖ lam) (symHolds x R y)) (imp (R ∈ₖ μ) (symHolds x R y))) :=
          q10_11_271 fun _ => qiffSymm (QL.t4_77 _ _ _)                           -- [✱4·77]
      _ ≡ QF.and (symAll fun R => imp (R ∈ₖ lam) (symHolds x R y)) (symAll fun R => imp (R ∈ₖ μ) (symHolds x R y)) :=
          q10_22 _ _                                                              -- [✱10·22·221]
      _ ≡ QF.and (symHolds x (ṗʻlam) y) (symHolds x (ṗʻμ) y) :=
          qiffSymm (qandIffCongr (qRProductAt lam φ θ) (qRProductAt μ φ θ))       -- [✱41·1]
      _ ≡ symHolds x (ṗʻlam ∩̇ₖ ṗʻμ) y := qiffSymm (qsym23_33 _ _ x y)             -- [✱23·33]

/-- ✱41·181 `⊢ . ṡ'(λ ∩ μ) ⪽ ṡ'λ ∩̇ ṡ'μ`. The lines of ✱40·181's Dem., with ✱23·33 for its second ✱22·33; as there,
    for ✱10·5 the factor xRy is first given to both R ∈ λ and R ∈ μ. -/
theorem q41_181 [Reducibility S] (lam μ : Sym V (.cls (.rel k l))) : QThm S (ṡʻ(lam ∩ₖ μ) ⪽ₖ ṡʻlam ∩̇ₖ ṡʻμ) :=
  q10_11 fun φ => q10_11 fun θ =>
    let x := Arg.app k φ
    let y := Arg.app l θ
    calc symHolds x (ṡʻ(lam ∩ₖ μ)) y
        ≡ symEx (fun R => QF.and (R ∈ₖ lam ∩ₖ μ) (symHolds x R y)) := q41_11 _ x y  -- ✱41·11
      _ ≡ symEx (fun R => QF.and (QF.and (R ∈ₖ lam) (R ∈ₖ μ)) (symHolds x R y)) :=
          q10_11_281 fun ρ => qandCongrL _ (qsym22_33 lam μ (Arg.app (.rel k l) ρ))  -- [✱22·33]
      _ ⊃ QF.and (symEx fun R => QF.and (R ∈ₖ lam) (symHolds x R y))
          (symEx fun R => QF.and (R ∈ₖ μ) (symHolds x R y)) :=
          qsyl (q10_11_28 fun _ => qcomp (QThm.mp (QL.t3_26 _ _) (QL.t3_45 _ _ _))
            (QThm.mp (QL.t3_27 _ _) (QL.t3_45 _ _ _))) (q10_5 _ _)                -- [✱10·5]
      _ ≡ symHolds x (ṡʻlam ∩̇ₖ ṡʻμ) y :=
          qiffSymm (qiffTrans (qsym23_33 _ _ x y) (qandIffCongr (q41_11 lam x y) (q41_11 μ x y)))  -- [✱41·11.✱23·33]

/-- ✱41·19 `⊢ :: x(ṡ'λ)y . ≡ :. R ∈ λ . ⊃_R . R ⪽ S : ⊃_S . xSy`. The lines of ✱40·19's Dem., with ✱41·151, ✱23·42 and
    ✱23·46. ✱10·1 is used at the relation ṡ'λ, which some φ! gives. x and y may be any Lean functions. PM's S is `T`.
    -/
theorem q41_19 [Reducibility S] (lam : Sym V (.cls (.rel k l))) (x : Sym V k) (y : Sym V l) :
    QThm S (iff (symHolds x (ṡʻlam) y)
      (symAll fun T => imp (symAll fun R => imp (R ∈ₖ lam) (R ⪽ₖ T)) (symHolds x T y))) :=
  have h1 : QThm S (iff (symAll fun T => imp (symAll fun R => imp (R ∈ₖ lam) (R ⪽ₖ T)) (symHolds x T y))
      (symAll fun T => imp (ṡʻlam ⪽ₖ T) (symHolds x T y))) :=
    q10_11_271 fun ρ => QThm.mp (qiffSymm (q41_151 lam (Arg.app (.rel k l) ρ))) (QL.t4_84 _ _ _)  -- ✱41·151 (1)
  have h2 : QThm S (imp (symAll fun T => imp (ṡʻlam ⪽ₖ T) (symHolds x T y)) (symHolds x (ṡʻlam) y)) :=
    qsyl (Kind.all_at (G := fun T => imp (ṡʻlam ⪽ₖ T) (symHolds x T y))
        (Kind.ext_imp (qextRSubR (ṡʻlam)) (qextHoldsAny x y)) (qgivenRSum lam))   -- ✱10·1
      (QThm.mp (qsym23_42 (ṡʻlam)) (QL.t2_27 _ _))                                -- [✱23·42] (2)
  have h3 : QThm S (imp (symHolds x (ṡʻlam) y) (symAll fun T => imp (ṡʻlam ⪽ₖ T) (symHolds x T y))) :=
    q10_11_21 fun ρ => QThm.mp (qsym23_46 (ṡʻlam) (Arg.app (.rel k l) ρ) x y) (QL.t3_3 _ _ _)
                                                                                  -- ✱23·46 [Exp] [✱10·11·21] (3)
  qiffTrans (qiffI h3 h2) (qiffSymm h1)                                           -- (2).(3) (4); (1).(4)

/-- ✱41·2 `⊢ : λ = Λ . ⊃ . ṗ'λ = V̇`. The lines of ✱40·2's Dem., with ✱25·14 for ✱24·14. -/
theorem q41_2 [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (imp (lam =ₖ Λₖ) (ṗʻlam =ₖ 𝐕̇ₖ)) :=
  have h1 : ∀ φ θ, QThm S (imp (lam =ₖ Λₖ) (symHolds (Arg.app k φ) (ṗʻlam) (Arg.app l θ))) := fun φ θ =>
    calc (lam =ₖ Λₖ)
        ⊃ .neg (symEx fun R => R ∈ₖ lam) := qsym24_51 lam                          -- ✱24·5·51
      _ ⊃ symAll (fun R => imp (R ∈ₖ lam) (symHolds (Arg.app k φ) R (Arg.app l θ))) := q10_53 _ _  -- [✱10·53]
      _ ≡ symHolds (Arg.app k φ) (ṗʻlam) (Arg.app l θ) := qiffSymm (qRProductAt lam φ θ)  -- [✱41·1] (1)
  qsyl (q10_11_21 fun φ => q10_11_21 (h1 φ)) (qiffMp (qsym25_14 (qgivenRProduct lam)))  -- (1).✱10·11·21 [✱25·14]

/-- ✱41·21 `⊢ : λ = Λ . ⊃ . ṡ'λ = Λ̇`. The lines of ✱40·21's Dem., with ✱25·15 for ✱24·15. -/
theorem q41_21 [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (imp (lam =ₖ Λₖ) (ṡʻlam =ₖ Λ̇ₖ)) :=
  have h1 : ∀ φ θ, QThm S (imp (lam =ₖ Λₖ) (.neg (symHolds (Arg.app k φ) (ṡʻlam) (Arg.app l θ)))) := fun φ θ =>
    calc (lam =ₖ Λₖ)
        ⊃ .neg (symEx fun R => R ∈ₖ lam) := qsym24_51 lam                          -- ✱24·51
      _ ⊃ .neg (symEx fun R => QF.and (R ∈ₖ lam) (symHolds (Arg.app k φ) R (Arg.app l θ))) :=
          QThm.mp (qsyl (q10_5 _ _) (QL.t3_26 _ _)) (QL.t2_16 _ _)                 -- [✱10·5.Transp]
      _ ≡ .neg (symHolds (Arg.app k φ) (ṡʻlam) (Arg.app l θ)) := qiffNeg (qiffSymm (q41_11 lam _ _))
                                                                                  -- [✱41·11.Transp] (1)
  qsyl (q10_11_21 fun φ => q10_11_21 (h1 φ)) (qiffMp (qsym25_15 (qgivenRSum lam)))  -- (1).✱10·11·21 [✱25·15]

/-- ✱41·22 `⊢ : Λ̇ ∈ λ . ⊃ . ṗ'λ = Λ̇`. The lines of ✱40·22's Dem., with ✱25·13 for ✱24·13. -/
theorem q41_22 [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (imp (Λ̇ₖ ∈ₖ lam) (ṗʻlam =ₖ Λ̇ₖ)) :=
  calc (Λ̇ₖ ∈ₖ lam)
      ⊃ (ṗʻlam ⪽ₖ Λ̇ₖ) := q41_12 lam Λ̇ₖ                                            -- ✱41·12
    _ ≡ (ṗʻlam =ₖ Λ̇ₖ) := qiffSymm (qsym25_13 (qgivenRProduct lam))                 -- [✱25·13]

/-- ✱41·221 `⊢ : V̇ ∈ λ . ⊃ . ṡ'λ = V̇`. The lines of ✱40·221's Dem., with ✱25·141 for ✱24·141, which gives V̇ = ṡ'λ;
    the identity is turned. -/
theorem q41_221 [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (imp (𝐕̇ₖ ∈ₖ lam) (ṡʻlam =ₖ 𝐕̇ₖ)) :=
  calc (𝐕̇ₖ ∈ₖ lam)
      ⊃ (𝐕̇ₖ ⪽ₖ ṡʻlam) := q41_13 lam 𝐕̇ₖ                                            -- ✱41·13
    _ ≡ (𝐕̇ₖ =ₖ ṡʻlam) := qsym25_141 (qgivenRSum lam)                               -- [✱25·141]
    _ ⊃ (ṡʻlam =ₖ 𝐕̇ₖ) := (Arg.isKind (.rel k l)).symm _ _

/-- ✱41·23 `⊢ : ∃!λ . ⊃ . ṗ'λ ⪽ ṡ'λ`. The lines of ✱40·23's Dem., with ✱23·44 for ✱22·44. -/
theorem q41_23 [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (imp (∃!ₖ lam) (ṗʻlam ⪽ₖ ṡʻlam)) :=
  QThm.mp (q10_11 fun ρ => qsyl (qcomp (q41_12 lam (Arg.app (.rel k l) ρ)) (q41_13 lam (Arg.app (.rel k l) ρ)))
                                                                                  -- ✱41·12·13
    (qsym23_44 _ (Arg.app (.rel k l) ρ) _)) (qiffMp (q10_23 _ _))                   -- [✱23·44] [✱10·11·23]

/-- ✱41·24 `⊢ :. ∃!λ : R ∈ λ . ⊃_R . S ⪽ R : ⊃ . S ⪽ ṡ'λ`. The lines of ✱40·24's Dem., with ✱23·44 for ✱22·44. PM's S
    is `T`. -/
theorem q41_24 [Reducibility S] (lam : Sym V (.cls (.rel k l))) (T : Sym V (.rel k l)) :
    QThm S (imp (QF.and (∃!ₖ lam) (symAll fun R => imp (R ∈ₖ lam) (T ⪽ₖ R))) (T ⪽ₖ ṡʻlam)) :=
  qsyl (qcomp (qsyl (QL.t3_27 _ _) (qiffMpr (q41_15 lam T)))                       -- ✱41·15 (1)
      (qsyl (QL.t3_26 _ _) (q41_23 lam)))                                         -- ✱41·23 (2)
    (qsym23_44 T (ṗʻlam) (ṡʻlam))                                                 -- (1).(2) [✱23·44]

/-- ✱41·25 `⊢ : x(ṡ'λ)y . ≡ . ∃!λ ∩ R̂(xRy)`. The lines of ✱40·25's Dem., from the second member to the first; ✱20·3
    is for the class R̂(xRy). -/
theorem q41_25 [Reducibility S] (lam : Sym V (.cls (.rel k l))) (x : Sym V k) (y : Sym V l) :
    QThm S (iff (symHolds x (ṡʻlam) y) (∃!ₖ lam ∩ₖ fun R => symHolds x R y)) :=
  qiffSymm <|
    calc (∃!ₖ lam ∩ₖ fun R => symHolds x R y)
        ≡ symEx (fun R => QF.and (R ∈ₖ lam) (R ∈ₖ fun R => symHolds x R y)) :=
          q10_11_281 fun ρ => qsym22_33 lam (fun R => symHolds x R y) (Arg.app (.rel k l) ρ)  -- ✱22·33
      _ ≡ symEx (fun R => QF.and (R ∈ₖ lam) (symHolds x R y)) :=
          q10_11_281 fun ρ => qandCongrR _ (qsym20_3 (qextHoldsAny x y) ((Arg.isKind (.rel k l)).red_p ρ))  -- [✱20·3]
      _ ≡ symHolds x (ṡʻlam) y := qiffSymm (q41_11 lam x y)                       -- [✱41·11]

/-- ✱41·26 `⊢ : ∃̇!ṡ'λ . ≡ . (∃R) . R ∈ λ . ∃̇!R`. The lines of ✱40·26's Dem., with ✱11·23·55 used twice, for y and
    for x. ✱25·5 is the definition of ∃̇!. -/
theorem q41_26 [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    QThm S (iff (∃̇!ₖ ṡʻlam) (symEx fun R => QF.and (R ∈ₖ lam) (∃̇!ₖ R))) :=
  calc (∃̇!ₖ ṡʻlam)
      ≡ symEx (fun x => symEx fun y => symEx fun R => QF.and (R ∈ₖ lam) (symHolds x R y)) :=
        q10_11_281 fun φ => q10_11_281 fun θ => q41_11 lam (Arg.app k φ) (Arg.app l θ)  -- ✱41·11
    _ ≡ symEx (fun R => QF.and (R ∈ₖ lam) (symEx fun x => symEx fun y => symHolds x R y)) :=
        qiffTrans (q10_11_281 fun _ => qiffTrans (q11_23 _) (q11_55 _ _)) (qiffTrans (q11_23 _) (q11_55 _ _))
                                                                                  -- [✱11·23·55]

/-- R ∩̇ T = Λ̇ . ≡ . T ∩̇ R = Λ̇ (✱23·51) -/
theorem qnullRComm [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (iff (R ∩̇ₖ T =ₖ Λ̇ₖ) (T ∩̇ₖ R =ₖ Λ̇ₖ)) :=
  QThm.mp (qsymEqRI (qgivenRInter R T) (qgivenRInter T R) fun _ _ => qiffTrans (qsym23_33 R T _ _)
    (qiffTrans (QL.t4_3 _ _) (qiffSymm (qsym23_33 T R _ _)))) ((Arg.isKind (.rel k l)).congrL _ _ _)

/-- ✱41·27 `⊢ :. P ∩̇ ṡ'λ = Λ̇ . ≡ : R ∈ λ . ⊃_R . P ∩̇ R = Λ̇`. The lines of ✱40·27's Dem., with ✱25·311, ✱23·35 and
    ✱25·39 for the propositions on classes, and for two variables as in ✱41·151. As there, the two factors of a
    product are exchanged in two places (`qnullRComm`, the lines of ✱23·51), which the Dem. of ✱40·27 leaves out. -/
theorem q41_27 [Reducibility S] (lam : Sym V (.cls (.rel k l))) (P : Sym V (.rel k l)) :
    QThm S (iff (P ∩̇ₖ ṡʻlam =ₖ Λ̇ₖ) (symAll fun R => imp (R ∈ₖ lam) (P ∩̇ₖ R =ₖ Λ̇ₖ))) :=
  calc (P ∩̇ₖ ṡʻlam =ₖ Λ̇ₖ)
      ≡ (ṡʻlam ⪽ₖ ∸ₖP) := qiffTrans (qnullRComm P (ṡʻlam)) (qiffSymm (qsym25_311 (ṡʻlam) P))  -- ✱25·311
    _ ≡ symAll (fun x => symAll fun y => imp (symHolds x (ṡʻlam) y) (.neg (symHolds x P y))) :=
        q10_11_271 fun φ => q10_11_271 fun θ => QThm.mp (qsym23_35 P ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ))
          (QL.t4_85 _ _ _)                                                        -- [✱23·1·35]
    _ ≡ symAll (fun x => symAll fun y => imp (symEx fun R => QF.and (R ∈ₖ lam) (symHolds x R y))
        (.neg (symHolds x P y))) :=
        q10_11_271 fun φ => q10_11_271 fun θ => QThm.mp (q41_11 lam (Arg.app k φ) (Arg.app l θ)) (QL.t4_84 _ _ _)
                                                                                  -- [✱41·11]
    _ ≡ symAll (fun R => imp (R ∈ₖ lam) (symAll fun x => symAll fun y => imp (symHolds x R y)
        (.neg (symHolds x P y)))) :=
        qexSwap2 _ _ _                                                            -- [✱10·23] [✱11·2·62]
    _ ≡ symAll (fun R => imp (R ∈ₖ lam) (P ∩̇ₖ R =ₖ Λ̇ₖ)) :=
        q10_11_271 fun ρ => QThm.mp (qiffSymm (qiffTrans (qnullRComm P (Arg.app (.rel k l) ρ))
          (qsym25_39 (Arg.app (.rel k l) ρ) P))) (QL.t4_85 _ _ _)                   -- [✱25·39]

/-! ## ✱41·3 to ✱41·351 -/

/-- identical λ have identical ṗ'λ, -/
theorem qkfunRProduct [Reducibility S] :
    KFun S (symRProduct : Sym V (.cls (.rel k l)) → Sym V (.rel k l)) :=
  ⟨qgivenRProduct, fun lam μ => qsyl (q10_11_21 fun φ => q10_11_21 fun θ => Kind.qimpAll fun ρ =>
      qsyl (qextMemCls (Arg.app (.rel k l) ρ) lam μ) (QL.t4_84 _ _
          (symHolds (Arg.app k φ) (Arg.app (.rel k l) ρ) (Arg.app l θ))))
    ((Arg.isRel k l).eqOf (qgivenRProduct lam) (ṗʻμ))⟩
/-- and identical ṡ'λ. -/
theorem qkfunRSum [Reducibility S] :
    KFun S (symRSum : Sym V (.cls (.rel k l)) → Sym V (.rel k l)) :=
  ⟨qgivenRSum, fun lam μ => qsyl (q10_11_21 fun φ => q10_11_21 fun θ => Kind.qimpEx fun ρ =>
      qsyl (qextMemCls (Arg.app (.rel k l) ρ) lam μ) (QL.t4_36 _ _
          (symHolds (Arg.app k φ) (Arg.app (.rel k l) ρ) (Arg.app l θ))))
    ((Arg.isRel k l).eqOf (qgivenRSum lam) (ṡʻμ))⟩
/-- ṗ and ṡ belong to them. -/
theorem qrelRProduct [Reducibility S] : KRel S (𝐩̇ₖ : Sym V (.rel (.rel k l) (.cls (.rel k l)))) symRProduct :=
  qkfunRProduct.toRel
/-- ṡ -/
theorem qrelRSum [Reducibility S] : KRel S (𝐬̇ₖ : Sym V (.rel (.rel k l) (.cls (.rel k l)))) symRSum := qkfunRSum.toRel

/-- ✱41·3 `⊢ . Cnv'ṗ'λ = ṗ'Cnv''λ`. Cnv'ṗ'λ has the identity as its scope, and the converse of ṗ'λ is put for it. The
    lines are PM's, in its order; Cnv'R has the scope y(Cnv'R)x. -/
theorem q41_3 [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ ṗʻlam) fun T => T =ₖ ṗʻ𝐂𝐧𝐯ₖ ʻʻₖ lam) :=
  have g := qgivenRProduct (S := S) lam
  (qrelCnv.is g).eqL .id (qsymEqRI (qkfunConv.1 _) (qgivenRProduct _) fun θ φ =>
    let x := Arg.app k φ
    let y := Arg.app l θ
    calc symHolds y (ṗʻlam)̆ₖ x
        ≡ symDesc (𝐂𝐧𝐯ₖ ʻₖ ṗʻlam) (fun T => symHolds y T x) := qiffSymm ((qrelCnv.is g).at (qextHoldsAny y x))
      _ ≡ symHolds x (ṗʻlam) y := qsym31_131 g x y                                -- ✱31·131
      _ ≡ symAll (fun R => imp (R ∈ₖ lam) (symHolds x R y)) := qRProductAt lam φ θ  -- [✱41·1]
      _ ≡ symAll (fun R => imp (R ∈ₖ lam) (symDesc (𝐂𝐧𝐯ₖ ʻₖ R) fun P => symHolds y P x)) :=
          q10_11_271 fun ρ => QThm.mp (qiffSymm (qsym31_131 ((Arg.isKind (.rel k l)).red_p ρ) x y)) (QL.t4_85 _ _ _)
                                                                                  -- [✱31·131]
      _ ≡ symAll (fun P => imp (P ∈ₖ 𝐂𝐧𝐯ₖ ʻʻₖ lam) (symHolds y P x)) :=
          qiffSymm (QThm.mp (qrelCnv.imgE lam) (qsym37_63 𝐂𝐧𝐯ₖ lam (qextHoldsAny y x)))  -- [✱37·63.✱31·13]
      _ ≡ symHolds y (ṗʻ𝐂𝐧𝐯ₖ ʻʻₖ lam) x := qiffSymm (qRProductAt _ θ φ))          -- [✱41·1]

/-- ✱41·31 `⊢ . Cnv'ṡ'λ = ṡ'Cnv''λ` [Proof as in ✱41·3] The lines of ✱41·3, with ✱41·11 for ✱41·1 and ✱37·64 for
    ✱37·63. -/
theorem q41_31 [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ ṡʻlam) fun T => T =ₖ ṡʻ𝐂𝐧𝐯ₖ ʻʻₖ lam) :=
  have g := qgivenRSum (S := S) lam
  (qrelCnv.is g).eqL .id (qsymEqRI (qkfunConv.1 _) (qgivenRSum _) fun θ φ =>
    let x := Arg.app k φ
    let y := Arg.app l θ
    calc symHolds y (ṡʻlam)̆ₖ x
        ≡ symDesc (𝐂𝐧𝐯ₖ ʻₖ ṡʻlam) (fun T => symHolds y T x) := qiffSymm ((qrelCnv.is g).at (qextHoldsAny y x))
      _ ≡ symHolds x (ṡʻlam) y := qsym31_131 g x y                                -- ✱31·131
      _ ≡ symEx (fun R => QF.and (R ∈ₖ lam) (symHolds x R y)) := q41_11 lam x y    -- ✱41·11
      _ ≡ symEx (fun R => QF.and (R ∈ₖ lam) (symDesc (𝐂𝐧𝐯ₖ ʻₖ R) fun P => symHolds y P x)) :=
          q10_11_281 fun ρ => qandCongrR _ (qiffSymm (qsym31_131 ((Arg.isKind (.rel k l)).red_p ρ) x y))  -- ✱31·131
      _ ≡ symEx (fun P => QF.and (P ∈ₖ 𝐂𝐧𝐯ₖ ʻʻₖ lam) (symHolds y P x)) :=
          QThm.mp (qrelCnv.imgE lam) (Kind.s37_64 (Arg.isKind (.rel l k)) (Arg.isCls (.rel l k))
            (Arg.isRel (.rel l k) (.rel k l)) 𝐂𝐧𝐯ₖ lam fun P => symHolds y P x)     -- ✱37·64.✱31·13
      _ ≡ symHolds y (ṡʻ𝐂𝐧𝐯ₖ ʻʻₖ lam) x := qiffSymm (q41_11 _ y x))               -- ✱41·11

/-- ✱41·32 `⊢ . Cnv''ṗ''κ = ṗ''Cnv'''κ` [✱41·3 . ✱37·354] ṗ is the relation of ṗ'λ to λ (p. 318). ✱37·354 is used as
    the case Cnv_∈ for Q of ✱37·353 (`KRel.img2`). -/
theorem q41_32 [Reducibility S] (κ : Sym V (.cls (.cls (.rel k l)))) :
    QThm S (𝐂𝐧𝐯ₖ ʻʻₖ 𝐩̇ₖ ʻʻₖ κ =ₖ 𝐩̇ₖ ʻʻₖ 𝐂𝐧𝐯ₖ ʻʻʻₖ κ) :=
  qrelCnv.img2 qrelRProduct qrelRProduct (qrelEps 𝐂𝐧𝐯ₖ) (fun θ =>
    (qrelCnv.is (qgivenRProduct _)).outL .id (q41_3 (Arg.app (.cls (.rel k l)) θ))) κ  -- ✱41·3 . ✱37·354

/-- ✱41·33 `⊢ . Cnv''ṡ''κ = ṡ''Cnv'''κ` [✱41·31 . ✱37·354] As ✱41·32. -/
theorem q41_33 [Reducibility S] (κ : Sym V (.cls (.cls (.rel k l)))) :
    QThm S (𝐂𝐧𝐯ₖ ʻʻₖ 𝐬̇ₖ ʻʻₖ κ =ₖ 𝐬̇ₖ ʻʻₖ 𝐂𝐧𝐯ₖ ʻʻʻₖ κ) :=
  qrelCnv.img2 qrelRSum qrelRSum (qrelEps 𝐂𝐧𝐯ₖ) (fun θ =>
    (qrelCnv.is (qgivenRSum _)).outL .id (q41_31 (Arg.app (.cls (.rel k l)) θ))) κ  -- ✱41·31 . ✱37·354

/-- `x(ṡ'R''β)y . ≡ . (∃Y) . Y ∈ β . x(FY)y`, for a relation R that belongs to F (✱41·11, ✱38·13, ✱13·195). -/
theorem KRel.rsumAt [Reducibility S] {R : Sym V (.rel (.rel k l) m)} {F : Sym V m → Sym V (.rel k l)} (h : KRel S R F)
    (β : Sym V (.cls m)) (x : Sym V k) (y : Sym V l) :
    QThm S (iff (symHolds x (ṡʻR ʻʻₖ β) y) (symEx fun Y => QF.and (Y ∈ₖ β) (symHolds x (F Y) y))) :=
  qiffTrans (q41_11 _ x y) (h.exImg β (qextHoldsAny x y))
/-- `x(ṗ'R''β)y . ≡ : Y ∈ β . ⊃_Y . x(FY)y`, likewise (✱41·1, ✱37·63). -/
theorem KRel.rproductAt [Reducibility S] {R : Sym V (.rel (.rel k l) m)} {F : Sym V m → Sym V (.rel k l)}
    (h : KRel S R F) (β : Sym V (.cls m)) (φ : V k.ty) (θ : V l.ty) :
    QThm S (iff (symHolds (Arg.app k φ) (ṗʻR ʻʻₖ β) (Arg.app l θ))
      (symAll fun Y => imp (Y ∈ₖ β) (symHolds (Arg.app k φ) (F Y) (Arg.app l θ)))) :=
  qiffTrans (qRProductAt _ φ θ) (h.allImg β (qextHoldsAny _ _))

/-- ✱41·34 `⊢ . ṡ'α↿''λ = α ↿ ṡ'λ`. The lines are PM's; the first, with its three citations, is `KRel.rsumAt`. For
    "[✱10·35]" the factor x ∈ α is first put before P ∈ λ. -/
theorem q41_34 [Reducibility S] (α : Sym V (.cls k)) (lam : Sym V (.cls (.rel k l))) :
    QThm S (ṡʻsymLimDomL α ʻʻₖ lam =ₖ α ↿ₖ ṡʻlam) :=
  qsymEqRI (qgivenRSum _) (qgivenLimDom _ _) fun φ θ =>
    let x := Arg.app k φ
    let y := Arg.app l θ
    calc symHolds x (ṡʻsymLimDomL α ʻʻₖ lam) y
        ≡ symEx (fun P => QF.and (P ∈ₖ lam) (symHolds x (α ↿ₖ P) y)) :=
          (Double.symLimDom.left α).rsumAt lam x y                                -- ✱41·11.✱38·13.✱13·195
      _ ≡ symEx (fun P => QF.and (P ∈ₖ lam) (QF.and (x ∈ₖ α) (symHolds x P y))) :=
          q10_11_281 fun ρ => qandCongrR _ (qsym35_1 α (Arg.app (.rel k l) ρ) x y)  -- [✱35·1]
      _ ≡ QF.and (x ∈ₖ α) (symEx fun P => QF.and (P ∈ₖ lam) (symHolds x P y)) :=
          qiffTrans (q10_11_281 fun _ => qandPerm _ _ _) (q10_35 _ _)              -- [✱10·35]
      _ ≡ symHolds x (α ↿ₖ ṡʻlam) y :=
          qiffSymm (qiffTrans (qsym35_1 α (ṡʻlam) x y) (qandCongrR _ (q41_11 lam x y)))  -- [✱41·11.✱35·1]

/-- ✱41·341 `⊢ . ṡ'↾α''λ = (ṡ'λ) ↾ α` [Proof as in ✱41·34] The lines of ✱41·34, with ✱38·131 for ✱38·13 and ✱35·101
    for ✱35·1; the constant factor stands second. -/
theorem q41_341 [Reducibility S] (α : Sym V (.cls l)) (lam : Sym V (.cls (.rel k l))) :
    QThm S (ṡʻsymLimCdomR α ʻʻₖ lam =ₖ (ṡʻlam) ↾ₖ α) :=
  qsymEqRI (qgivenRSum _) (qgivenLimCdom _ _) fun φ θ =>
    let x := Arg.app k φ
    let y := Arg.app l θ
    calc symHolds x (ṡʻsymLimCdomR α ʻʻₖ lam) y
        ≡ symEx (fun P => QF.and (P ∈ₖ lam) (symHolds x (P ↾ₖ α) y)) :=
          (Double.symLimCdom.right α).rsumAt lam x y                              -- ✱41·11.✱38·131.✱13·195
      _ ≡ symEx (fun P => QF.and (P ∈ₖ lam) (QF.and (symHolds x P y) (y ∈ₖ α))) :=
          q10_11_281 fun ρ => qandCongrR _ (qsym35_101 (Arg.app (.rel k l) ρ) α x y)  -- ✱35·101
      _ ≡ QF.and (symEx fun P => QF.and (P ∈ₖ lam) (symHolds x P y)) (y ∈ₖ α) :=
          qiffTrans (q10_11_281 fun _ => qiffSymm (QL.t4_32 _ _ _)) (qex_and_perm _ _)  -- ✱10·35
      _ ≡ symHolds x ((ṡʻlam) ↾ₖ α) y :=
          qiffSymm (qiffTrans (qsym35_101 (ṡʻlam) α x y) (qandCongrL _ (q41_11 lam x y)))  -- ✱41·11.✱35·101

/-- ✱41·342 `⊢ . ṡ'⥏α''λ = (ṡ'λ) ⥏ α`. The lines are PM's. In the first, P ⥏ α = α ↿ (P ↾ α) is ✱36·11 . ✱35·21, and
    the step from it to ⥏α''λ = α↿''↾α''λ is ✱37·35, which the Dem. does not name (`KRel.img1`). -/
theorem q41_342 [Reducibility S] (α : Sym V (.cls k)) (lam : Sym V (.cls (.rel k k))) :
    QThm S (ṡʻsymLimFldR α ʻʻₖ lam =ₖ (ṡʻlam) ⥏ₖ α) :=
  have h1 : QThm S (ṡʻsymLimFldR α ʻʻₖ lam =ₖ ṡʻsymLimDomL α ʻʻₖ symLimCdomR α ʻʻₖ lam) :=
    QThm.mp ((Double.symLimFld.right α).img1 (Double.symLimDom.left α) (Double.symLimCdom.right α)
      (fun θ => qsym36_11 (Arg.app (.rel k k) θ) α) lam) (qkfunRSum.2 _ _)        -- ✱36·11.✱35·21
  have h2 : QThm S (ṡʻsymLimDomL α ʻʻₖ symLimCdomR α ʻʻₖ lam =ₖ α ↿ₖ ṡʻsymLimCdomR α ʻʻₖ lam) := q41_34 α _  -- [✱41·34]
  have h3 : QThm S (α ↿ₖ ṡʻsymLimCdomR α ʻʻₖ lam =ₖ α ↿ₖ ((ṡʻlam) ↾ₖ α)) :=
    QThm.mp (q41_341 α lam) (Double.symLimDom.2.2 α _ _)                           -- [✱41·341]
  qsymEqTrans h1 (qsymEqTrans h2 (qsymEqTrans h3 (qsymEqSymm (qsym36_11 (ṡʻlam) α))))  -- [✱36·11]

/-- ✱41·35 `⊢ . ṡ'M↾''κ = M ↾ s'κ`. The lines are PM's; the first uses ✱13·195 too, as in ✱41·34. The factors are put
    in the order that ✱40·11 needs. -/
theorem q41_35 [Reducibility S] (M : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))) :
    QThm S (ṡʻsymLimCdomL M ʻʻₖ κ =ₖ M ↾ₖ sʻκ) :=
  qsymEqRI (qgivenRSum _) (qgivenLimCdom _ _) fun φ θ =>
    let x := Arg.app k φ
    let y := Arg.app l θ
    calc symHolds x (ṡʻsymLimCdomL M ʻʻₖ κ) y
        ≡ symEx (fun α => QF.and (α ∈ₖ κ) (symHolds x (M ↾ₖ α) y)) :=
          (Double.symLimCdom.left M).rsumAt κ x y                                 -- ✱41·11.✱38·13
      _ ≡ symEx (fun α => QF.and (α ∈ₖ κ) (QF.and (y ∈ₖ α) (symHolds x M y))) :=
          q10_11_281 fun ρ => qandCongrR _ (qiffTrans (qsym35_101 M (Arg.app (.cls l) ρ) x y) (QL.t4_3 _ _))
                                                                                  -- [✱35·101]
      _ ≡ QF.and (symHolds x M y) (y ∈ₖ sʻκ) :=
          qiffTrans (q10_11_281 fun _ => qiffSymm (QL.t4_32 _ _ _)) (qiffTrans (qex_and_perm _ _)
            (qiffTrans (QL.t4_3 _ _) (qandCongrR _ (qiffSymm (q40_11 κ y)))))      -- [✱40·11
      _ ≡ symHolds x (M ↾ₖ sʻκ) y := qiffSymm (qsym35_101 M (sʻκ) x y)             -- .✱35·101]

/-- ✱41·351 `⊢ . ṡ'↿M''κ = (s'κ) ↿ M` [Proof as in ✱41·35] The lines of ✱41·35, with ✱38·131 for ✱38·13 and ✱35·1 for
    ✱35·101. -/
theorem q41_351 [Reducibility S] (M : Sym V (.rel k l)) (κ : Sym V (.cls (.cls k))) :
    QThm S (ṡʻsymLimDomR M ʻʻₖ κ =ₖ (sʻκ) ↿ₖ M) :=
  qsymEqRI (qgivenRSum _) (qgivenLimDom _ _) fun φ θ =>
    let x := Arg.app k φ
    let y := Arg.app l θ
    calc symHolds x (ṡʻsymLimDomR M ʻʻₖ κ) y
        ≡ symEx (fun α => QF.and (α ∈ₖ κ) (symHolds x (α ↿ₖ M) y)) :=
          (Double.symLimDom.right M).rsumAt κ x y                                 -- ✱41·11.✱38·131
      _ ≡ symEx (fun α => QF.and (α ∈ₖ κ) (QF.and (x ∈ₖ α) (symHolds x M y))) :=
          q10_11_281 fun ρ => qandCongrR _ (qsym35_1 (Arg.app (.cls k) ρ) M x y)    -- ✱35·1
      _ ≡ QF.and (x ∈ₖ sʻκ) (symHolds x M y) :=
          qiffTrans (q10_11_281 fun _ => qiffSymm (QL.t4_32 _ _ _)) (qiffTrans (qex_and_perm _ _)
            (qandCongrL _ (qiffSymm (q40_11 κ x))))                                -- ✱40·11
      _ ≡ symHolds x ((sʻκ) ↿ₖ M) y := qiffSymm (qsym35_1 (sʻκ) M x y)             -- ✱35·1

/-! ## ✱41·4 to ✱41·45: D, ᗡ and C -/

/-- ✱41·4 `⊢ . D'ṗ'λ ⊂ p'D''λ`. D'ṗ'λ has the inclusion as its scope, and the class x̂{(∃y) . x(ṗ'λ)y} is put for it.
    The lines are PM's but for "[✱11·61]", which is made by ✱10·1 under (∃y) and one half of ✱10·37 (`qexImpOut`), as
    in ✱40·682: ✱11·61 in Lean asks for a relation to be given. -/
theorem q41_4 [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    QThm S (symDesc (𝐃ₖ ʻₖ ṗʻlam) fun γ => γ ⊂ₖ pʻ𝐃ₖ ʻʻₖ lam) :=
  QThm.mp (q10_11 fun φ =>
    let x := Arg.app k φ
    show QThm S (imp (x ∈ₖ symDomCls (ṗʻlam)) (x ∈ₖ pʻ𝐃ₖ ʻʻₖ lam)) from
    calc (x ∈ₖ symDomCls (ṗʻlam))
        ≡ symEx (fun y => symHolds x (ṗʻlam) y) := qsym33_13 (ṗʻlam) x             -- ✱33·13
      _ ≡ symEx (fun y => symAll fun R => imp (R ∈ₖ lam) (symHolds x R y)) :=
          q10_11_281 fun θ => qRProductAt lam φ θ                                 -- [✱41·1]
      _ ⊃ symAll (fun R => imp (R ∈ₖ lam) (symEx fun y => symHolds x R y)) :=
          q10_11_21 fun ρ => qsyl (q10_11_28 fun θ => q10_1 (fun ρ => imp (Arg.app (.rel k l) ρ ∈ₖ lam)
            (symHolds x (Arg.app (.rel k l) ρ) (Arg.app l θ))) ρ) (qexImpOut _ _)   -- [✱11·61]
      _ ≡ symAll (fun R => imp (R ∈ₖ lam) (x ∈ₖ symDomCls R)) :=
          q10_11_271 fun ρ => QThm.mp (qiffSymm (qsym33_13 (Arg.app (.rel k l) ρ) x)) (QL.t4_85 _ _ _)  -- [✱33·13]
      _ ≡ (x ∈ₖ pʻ𝐃ₖ ʻʻₖ lam) := qiffSymm (qrelDom.productAt lam φ))              -- [✱40·41.✱33·12]
    (qiffMpr ((qrelDom.is (qgivenRProduct lam)).at (qextSubL _)))

/-- ✱41·41 `⊢ . ᗡ'ṗ'λ ⊂ p'ᗡ''λ` [Proof as in ✱41·4] The lines of ✱41·4, with ✱33·131 for ✱33·13 and ✱33·121 for
    ✱33·12. -/
theorem q41_41 [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    QThm S (symDesc (ᗡₖ ʻₖ ṗʻlam) fun γ => γ ⊂ₖ pʻᗡₖ ʻʻₖ lam) :=
  QThm.mp (q10_11 fun θ =>
    let y := Arg.app l θ
    show QThm S (imp (y ∈ₖ symCdomCls (ṗʻlam)) (y ∈ₖ pʻᗡₖ ʻʻₖ lam)) from
    calc (y ∈ₖ symCdomCls (ṗʻlam))
        ≡ symEx (fun x => symHolds x (ṗʻlam) y) := qsym33_131 (ṗʻlam) y            -- ✱33·131
      _ ≡ symEx (fun x => symAll fun R => imp (R ∈ₖ lam) (symHolds x R y)) :=
          q10_11_281 fun φ => qRProductAt lam φ θ                                 -- ✱41·1
      _ ⊃ symAll (fun R => imp (R ∈ₖ lam) (symEx fun x => symHolds x R y)) :=
          q10_11_21 fun ρ => qsyl (q10_11_28 fun φ => q10_1 (fun ρ => imp (Arg.app (.rel k l) ρ ∈ₖ lam)
            (symHolds (Arg.app k φ) (Arg.app (.rel k l) ρ) y)) ρ) (qexImpOut _ _)   -- ✱11·61
      _ ≡ symAll (fun R => imp (R ∈ₖ lam) (y ∈ₖ symCdomCls R)) :=
          q10_11_271 fun ρ => QThm.mp (qiffSymm (qsym33_131 (Arg.app (.rel k l) ρ) y)) (QL.t4_85 _ _ _)  -- ✱33·131
      _ ≡ (y ∈ₖ pʻᗡₖ ʻʻₖ lam) := qiffSymm (qrelCdom.productAt lam θ))             -- ✱40·41.✱33·121
    (qiffMpr ((qrelCdom.is (qgivenRProduct lam)).at (qextSubL _)))

/-- ✱41·42 `⊢ . C'ṗ'λ ⊂ p'C''λ`. As ✱41·4: the class is put for C'ṗ'λ, and "[✱11·61]" is made as there. Of
    "[✱10·41·221]" ✱10·41 is used. The other lines are PM's. -/
theorem q41_42 [Reducibility S] (lam : Sym V (.cls (.rel k k))) :
    QThm S (symDesc (𝐂ₖ ʻₖ ṗʻlam) fun γ => γ ⊂ₖ pʻ𝐂ₖ ʻʻₖ lam) :=
  QThm.mp (q10_11 fun φ =>
    let x := Arg.app k φ
    show QThm S (imp (x ∈ₖ symFldCls (ṗʻlam)) (x ∈ₖ pʻ𝐂ₖ ʻʻₖ lam)) from
    calc (x ∈ₖ symFldCls (ṗʻlam))
        ≡ symEx (fun y => .or (symHolds x (ṗʻlam) y) (symHolds y (ṗʻlam) x)) := qsym33_132 (ṗʻlam) x  -- ✱33·132
      _ ≡ symEx (fun y => .or (symAll fun R => imp (R ∈ₖ lam) (symHolds x R y))
            (symAll fun R => imp (R ∈ₖ lam) (symHolds y R x))) :=
          q10_11_281 fun θ => qorIffCongr (qRProductAt lam φ θ) (qRProductAt lam θ φ)  -- [✱41·1]
      _ ⊃ symEx (fun y => symAll fun R => .or (imp (R ∈ₖ lam) (symHolds x R y)) (imp (R ∈ₖ lam) (symHolds y R x))) :=
          q10_11_28 fun _ => q10_41 _ _                                           -- [✱10·41·221]
      _ ≡ symEx (fun y => symAll fun R => imp (R ∈ₖ lam) (.or (symHolds x R y) (symHolds y R x))) :=
          q10_11_281 fun _ => q10_11_271 fun _ => QL.t4_78 _ _ _                   -- [✱4·78]
      _ ⊃ symAll (fun R => imp (R ∈ₖ lam) (symEx fun y => .or (symHolds x R y) (symHolds y R x))) :=
          q10_11_21 fun ρ => qsyl (q10_11_28 fun θ => q10_1 (fun ρ => imp (Arg.app (.rel k k) ρ ∈ₖ lam)
            (.or (symHolds x (Arg.app (.rel k k) ρ) (Arg.app k θ)) (symHolds (Arg.app k θ) (Arg.app (.rel k k) ρ) x)))
                ρ)
            (qexImpOut _ _)                                                       -- [✱11·61]
      _ ≡ symAll (fun R => imp (R ∈ₖ lam) (x ∈ₖ symFldCls R)) :=
          q10_11_271 fun ρ => QThm.mp (qiffSymm (qsym33_132 (Arg.app (.rel k k) ρ) x)) (QL.t4_85 _ _ _)  -- [✱33·132]
      _ ≡ (x ∈ₖ pʻ𝐂ₖ ʻʻₖ lam) := qiffSymm (qrelField.productAt lam φ))            -- [✱40·41.✱33·122]
    (qiffMpr ((qrelField.is (qgivenRProduct lam)).at (qextSubL _)))

/-- ✱41·43 with the class x̂{(∃y) . x(ṡ'λ)y} for D'ṡ'λ. -/
theorem qdomRSum [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (symDomCls (ṡʻlam) =ₖ sʻ𝐃ₖ ʻʻₖ lam) :=
  qsymEqI (qkfunDom.1 _) (qgivenSum _) fun φ =>
    let x := Arg.app k φ
    calc (x ∈ₖ symDomCls (ṡʻlam))
        ≡ symEx (fun y => symHolds x (ṡʻlam) y) := qsym33_13 (ṡʻlam) x             -- ✱33·13
      _ ≡ symEx (fun y => symEx fun R => QF.and (R ∈ₖ lam) (symHolds x R y)) :=
          q10_11_281 fun θ => q41_11 lam x (Arg.app l θ)                          -- [✱41·11]
      _ ≡ symEx (fun R => QF.and (R ∈ₖ lam) (symEx fun y => symHolds x R y)) := qiffTrans (q11_23 _) (q11_55 _ _)
                                                                                  -- [✱11·23·55]
      _ ≡ symEx (fun R => QF.and (R ∈ₖ lam) (x ∈ₖ symDomCls R)) :=
          q10_11_281 fun ρ => qandCongrR _ (qiffSymm (qsym33_13 (Arg.app (.rel k l) ρ) x))  -- [✱33·13]
      _ ≡ (x ∈ₖ sʻ𝐃ₖ ʻʻₖ lam) := qiffSymm (qrelDom.sumAt lam φ)                   -- [✱40·4.✱33·12]

/-- ✱41·43 `⊢ . D'ṡ'λ = s'D''λ`. The lines are PM's, for the class x̂{(∃y) . x(ṡ'λ)y} (`qdomRSum`), which is then put
    for D'ṡ'λ. -/
theorem q41_43 [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    QThm S (symDesc (𝐃ₖ ʻₖ ṡʻlam) fun γ => γ =ₖ sʻ𝐃ₖ ʻʻₖ lam) :=
  (qrelDom.is (qgivenRSum lam)).eqL .id (qdomRSum lam)

/-- ✱41·44 with the class ŷ{(∃x) . x(ṡ'λ)y} for ᗡ'ṡ'λ. -/
theorem qcdomRSum [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (symCdomCls (ṡʻlam) =ₖ sʻᗡₖ ʻʻₖ lam) :=
  qsymEqI (qkfunCdom.1 _) (qgivenSum _) fun θ =>
    let y := Arg.app l θ
    calc (y ∈ₖ symCdomCls (ṡʻlam))
        ≡ symEx (fun x => symHolds x (ṡʻlam) y) := qsym33_131 (ṡʻlam) y            -- ✱33·131
      _ ≡ symEx (fun x => symEx fun R => QF.and (R ∈ₖ lam) (symHolds x R y)) :=
          q10_11_281 fun φ => q41_11 lam (Arg.app k φ) y                          -- ✱41·11
      _ ≡ symEx (fun R => QF.and (R ∈ₖ lam) (symEx fun x => symHolds x R y)) := qiffTrans (q11_23 _) (q11_55 _ _)
                                                                                  -- ✱11·23·55
      _ ≡ symEx (fun R => QF.and (R ∈ₖ lam) (y ∈ₖ symCdomCls R)) :=
          q10_11_281 fun ρ => qandCongrR _ (qiffSymm (qsym33_131 (Arg.app (.rel k l) ρ) y))  -- ✱33·131
      _ ≡ (y ∈ₖ sʻᗡₖ ʻʻₖ lam) := qiffSymm (qrelCdom.sumAt lam θ)                  -- ✱40·4.✱33·121

/-- ✱41·44 `⊢ . ᗡ'ṡ'λ = s'ᗡ''λ` [Proof as in ✱41·43] The lines of ✱41·43, with ✱33·131 for ✱33·13 and ✱33·121 for
    ✱33·12 (`qcdomRSum`). -/
theorem q41_44 [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    QThm S (symDesc (ᗡₖ ʻₖ ṡʻlam) fun γ => γ =ₖ sʻᗡₖ ʻʻₖ lam) :=
  (qrelCdom.is (qgivenRSum lam)).eqL .id (qcdomRSum lam)

/-- α ∪ β, α and β being identical with α' and β' -/
theorem qunionPut [Reducibility S] {α α' β β' : Sym V (.cls k)} (h1 : QThm S (α =ₖ α')) (h2 : QThm S (β =ₖ β')) :
    QThm S (α ∪ₖ β =ₖ α' ∪ₖ β') :=
  qsymEqI (qgivenUnion _ _) (qgivenUnion _ _) fun φ => qiffTrans (qsym22_34 α β (Arg.app k φ))
    (qiffTrans (qorIffCongr (QThm.mp h1 (qextMemCls _ _ _)) (QThm.mp h2 (qextMemCls _ _ _)))
      (qiffSymm (qsym22_34 α' β' (Arg.app k φ))))

/-- ✱41·45 `⊢ . C'ṡ'λ = s'C''λ`. PM's three identities, for the classes that are put for C'ṡ'λ, D'ṡ'λ and ᗡ'ṡ'λ. -/
theorem q41_45 [Reducibility S] (lam : Sym V (.cls (.rel k k))) :
    QThm S (symDesc (𝐂ₖ ʻₖ ṡʻlam) fun γ => γ =ₖ sʻ𝐂ₖ ʻʻₖ lam) :=
  have g := qgivenRSum (S := S) lam
  have dD := (qrelDom.is g).outL .id (q41_43 lam)
  have dC := (qrelCdom.is g).outL .id (q41_44 lam)
  have h : QThm S (symFldCls (ṡʻlam) =ₖ sʻ𝐂ₖ ʻʻₖ lam) :=
    qsymEqTrans (qsym33_16 (ṡʻlam))                                               -- ✱33·16
      (qsymEqTrans (qunionPut dD dC)                                              -- [✱41·43·44]
        (qsymEqSymm (qsymEqTrans (QThm.mp (q40_57 lam) (QL.t3_26 _ _)) (QThm.mp (q40_57 lam) (QL.t3_27 _ _)))))
                                                                                  -- [✱40·57]
  (qrelField.is g).eqL .id h

/-! ## ✱41·5 to ✱41·6 -/

/-- `R ∈ s'λ|,,''μ . ≡ . (∃P, Q) . P ∈ λ . Q ∈ μ . R = P | Q`, at an R that ρ gives: ✱40·7 at |, with ✱20·3. -/
theorem qprodMembers [Reducibility S] (lam : Sym V (.cls (.rel k l))) (μ : Sym V (.cls (.rel l m)))
    (ρ : V (Arg.rel k m).ty) :
    QThm S (iff (Arg.app (.rel k m) ρ ∈ₖ sʻopLeft (opImg (m := .rel k m) symRProd) lam ʻʻₖ μ)
      (symEx fun P => symEx fun Q => QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ μ)) (Arg.app (.rel k m) ρ =ₖ P ❘ₖ Q))) :=
  qiffTrans (QThm.mp (q40_7 .symRProd lam μ) (qextMemCls (Arg.app (.rel k m) ρ) _ _)) (qsym20_3
    (Kind.ext_ex fun _ => Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (Kind.ext_eqL (Arg.isKind (.rel k m)) _))
    ((Arg.isKind (.rel k m)).red_p ρ))

/-- ✱41·5 `⊢ . ṗ'λ ❘ ṗ'μ ⪽ ṗ'(s'λ❘,,''μ)`. "[✱11·56]" and "[✱11·37·39]" are made as one step, by ✱10·1 for P and for Q
    and ✱3·47: ✱11·56 in Lean asks for relations to be given. "[✱11·61]" is made as in ✱41·4. The other lines are
    PM's; from "[✱34·1]" on they are equivalences here. -/
theorem q41_5 [Reducibility S] (lam : Sym V (.cls (.rel k l))) (μ : Sym V (.cls (.rel l m))) :
    QThm S (ṗʻlam ❘ₖ ṗʻμ ⪽ₖ ṗʻsʻopLeft (opImg (m := .rel k m) symRProd) lam ʻʻₖ μ) :=
  q10_11 fun φ => q10_11 fun θ =>
    let x := Arg.app k φ
    let z := Arg.app m θ
    let P := fun ρ => Arg.app (V := V) (.rel k l) ρ
    let Q := fun σ => Arg.app (V := V) (.rel l m) σ
    have h1 : ∀ η, QThm S (imp (QF.and (symHolds x (ṗʻlam) (Arg.app l η)) (symHolds (Arg.app l η) (ṗʻμ) z))
        (symAll fun P => symAll fun Q => imp (QF.and (P ∈ₖ lam) (Q ∈ₖ μ))
          (QF.and (symHolds x P (Arg.app l η)) (symHolds (Arg.app l η) Q z)))) := fun η =>
      qsyl (qandMono (qiffMp (qRProductAt lam φ η)) (qiffMp (qRProductAt μ η θ)))  -- [✱41·1]
        (q10_11_21 fun ρ => q10_11_21 fun σ =>
          qsyl (qandMono (q10_1 (fun ρ => imp (P ρ ∈ₖ lam) (symHolds x (P ρ) (Arg.app l η))) ρ)
            (q10_1 (fun σ => imp (Q σ ∈ₖ μ) (symHolds (Arg.app l η) (Q σ) z)) σ)) (QL.t3_47 _ _ _ _))
                                                                                  -- [✱11·56] [✱11·37·39]
    calc symHolds x (ṗʻlam ❘ₖ ṗʻμ) z
        ≡ symEx (fun y => QF.and (symHolds x (ṗʻlam) y) (symHolds y (ṗʻμ) z)) := qsym34_1 _ _ x z  -- ✱34·1
      _ ⊃ symEx (fun y => symAll fun P => symAll fun Q => imp (QF.and (P ∈ₖ lam) (Q ∈ₖ μ))
            (QF.and (symHolds x P y) (symHolds y Q z))) := q10_11_28 h1           -- [✱41·1] to [✱11·37·39]
      _ ⊃ symAll (fun P => symAll fun Q => imp (QF.and (P ∈ₖ lam) (Q ∈ₖ μ))
            (symEx fun y => QF.and (symHolds x P y) (symHolds y Q z))) :=
          q10_11_21 fun ρ => q10_11_21 fun σ => qsyl (q10_11_28 fun η => q11_1 (fun ρ σ =>
            imp (QF.and (P ρ ∈ₖ lam) (Q σ ∈ₖ μ)) (QF.and (symHolds x (P ρ) (Arg.app l η))
                (symHolds (Arg.app l η) (Q σ) z)))
              ρ σ) (qexImpOut _ _)                                                -- [✱11·61]
      _ ≡ symAll (fun P => symAll fun Q => imp (QF.and (P ∈ₖ lam) (Q ∈ₖ μ)) (symHolds x (P ❘ₖ Q) z)) :=
          q10_11_271 fun ρ => q10_11_271 fun σ => QThm.mp (qiffSymm (qsym34_1 (P ρ) (Q σ) x z)) (QL.t4_85 _ _ _)
                                                                                  -- [✱34·1]
      _ ≡ symAll (fun P => symAll fun Q => symAll fun R =>
            imp (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ μ)) (R =ₖ P ❘ₖ Q)) (symHolds x R z)) :=
          q10_11_271 fun ρ => q10_11_271 fun σ => qiffSymm (qiffTrans
            (q10_11_271 fun _ => qiffI (QL.t3_3 _ _ _) (QL.t3_31 _ _ _)) (qiffTrans (q10_21 _ _)
              (QThm.mp ((Arg.isKind (.rel k m)).s191 (qextHoldsAny x z) (qgivenRProd (P ρ) (Q σ))) (QL.t4_85 _ _ _))))
                                                                                  -- [✱13·191]
      _ ≡ symAll (fun R => imp (symEx fun P => symEx fun Q => QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ μ)) (R =ₖ P ❘ₖ Q))
            (symHolds x R z)) :=
          qiffTrans (qiffSymm (q11_21 _)) (q10_11_271 fun _ => q11_35 _ _)        -- [✱11·21·35]
      _ ≡ symAll (fun R => imp (R ∈ₖ sʻopLeft (opImg (m := .rel k m) symRProd) lam ʻʻₖ μ) (symHolds x R z)) :=
          q10_11_271 fun ρ => QThm.mp (qiffSymm (qprodMembers lam μ ρ)) (QL.t4_84 _ _ _)  -- [✱40·7]
      _ ≡ symHolds x (ṗʻsʻopLeft (opImg (m := .rel k m) symRProd) lam ʻʻₖ μ) z := qiffSymm (qRProductAt _ φ θ)
                                                                                  -- [✱41·1]

/-- p . q : r . s : ≡ : p . r : q . s (✱4·3, ✱4·32) -/
theorem qandCross (p q r s : QF V) :
    QThm S (iff (QF.and (QF.and p q) (QF.and r s)) (QF.and (QF.and p r) (QF.and q s))) :=
  qiffTrans (QL.t4_32 _ _ _) (qiffTrans (qandCongrR _ (qandPerm _ _ _)) (qiffSymm (QL.t4_32 _ _ _)))

/-- ✱41·51 `⊢ . ṡ'λ ❘ ṡ'μ = ṡ's'λ❘,,''μ`. The lines are PM's. Of "[✱11·24·27]" ✱11·24 is used, and for "[✱10·35]" the
    factors are first put in the order needed. -/
theorem q41_51 [Reducibility S] (lam : Sym V (.cls (.rel k l))) (μ : Sym V (.cls (.rel l m))) :
    QThm S (ṡʻlam ❘ₖ ṡʻμ =ₖ ṡʻsʻopLeft (opImg (m := .rel k m) symRProd) lam ʻʻₖ μ) :=
  qsymEqRI (qgivenRProd _ _) (qgivenRSum _) fun φ θ =>
    let x := Arg.app k φ
    let z := Arg.app m θ
    calc symHolds x (ṡʻlam ❘ₖ ṡʻμ) z
        ≡ symEx (fun y => QF.and (symHolds x (ṡʻlam) y) (symHolds y (ṡʻμ) z)) := qsym34_1 _ _ x z  -- ✱34·1
      _ ≡ symEx (fun y => QF.and (symEx fun P => QF.and (P ∈ₖ lam) (symHolds x P y))
            (symEx fun Q => QF.and (Q ∈ₖ μ) (symHolds y Q z))) :=
          q10_11_281 fun η => qandIffCongr (q41_11 lam x (Arg.app l η)) (q41_11 μ (Arg.app l η) z)  -- [✱41·11]
      _ ≡ symEx (fun y => symEx fun P => symEx fun Q =>
            QF.and (QF.and (P ∈ₖ lam) (symHolds x P y)) (QF.and (Q ∈ₖ μ) (symHolds y Q z))) :=
          q10_11_281 fun _ => qiffSymm (q11_54 _ _)                               -- [✱11·54]
      _ ≡ symEx (fun P => symEx fun Q => symEx fun y =>
            QF.and (QF.and (P ∈ₖ lam) (symHolds x P y)) (QF.and (Q ∈ₖ μ) (symHolds y Q z))) := q11_24 _  -- [✱11·24·27]
      _ ≡ symEx (fun P => symEx fun Q => QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ μ))
            (symEx fun y => QF.and (symHolds x P y) (symHolds y Q z))) :=
          q10_11_281 fun _ => q10_11_281 fun _ => qiffTrans (q10_11_281 fun _ => qandCross _ _ _ _) (q10_35 _ _)
                                                                                  -- [✱10·35]
      _ ≡ symEx (fun P => symEx fun Q => QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ μ)) (symHolds x (P ❘ₖ Q) z)) :=
          q10_11_281 fun ρ => q10_11_281 fun σ => qandCongrR _ (qiffSymm (qsym34_1 (Arg.app (.rel k l) ρ)
            (Arg.app (.rel l m) σ) x z))                                          -- [✱34·1]
      _ ≡ symEx (fun P => symEx fun Q => symEx fun R =>
            QF.and (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ μ)) (R =ₖ P ❘ₖ Q)) (symHolds x R z)) :=
          q10_11_281 fun ρ => q10_11_281 fun σ => qiffSymm (qiffTrans (q10_11_281 fun _ => QL.t4_32 _ _ _)
            (qiffTrans (q10_35 _ _) (qandCongrR _ (qexAt (qextHoldsAny x z)
              (qgivenRProd (Arg.app (.rel k l) ρ) (Arg.app (.rel l m) σ))))))      -- [✱13·195]
      _ ≡ symEx (fun R => QF.and (R ∈ₖ sʻopLeft (opImg (m := .rel k m) symRProd) lam ʻʻₖ μ) (symHolds x R z)) :=
          qiffTrans (qiffSymm (q11_24 _)) (q10_11_281 fun ρ => qiffTrans (q10_11_281 fun _ => qex_and_perm _ _)
            (qiffTrans (qex_and_perm _ _) (qandCongrL _ (qiffSymm (qprodMembers lam μ ρ)))))  -- [✱11·24.✱40·7]
      _ ≡ symHolds x (ṡʻsʻopLeft (opImg (m := .rel k m) symRProd) lam ʻʻₖ μ) z := qiffSymm (q41_11 _ x z)  -- [✱41·11]

/-- ✱41·52 `⊢ :. α ↿ ṡ'λ ⪽ Q . ≡ : P ∈ λ . ⊃_P . α ↿ P ⪽ Q`. PM brings (∃P) to the front as (P) by ✱10·35·23 and then
    uses ✱35·1 and ✱11·62. Here ✱10·35 and ✱35·1 are used first, with (∃P) in its place, and then ✱10·23 and ✱11·62,
    for two variables as in ✱41·151. -/
theorem q41_52 [Reducibility S] (α : Sym V (.cls k)) (lam : Sym V (.cls (.rel k l))) (Q : Sym V (.rel k l)) :
    QThm S (iff (α ↿ₖ ṡʻlam ⪽ₖ Q) (symAll fun P => imp (P ∈ₖ lam) (α ↿ₖ P ⪽ₖ Q))) :=
  calc (α ↿ₖ ṡʻlam ⪽ₖ Q)
      ≡ symAll (fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (symEx fun P => QF.and (P ∈ₖ lam) (symHolds x P y)))
          (symHolds x Q y)) :=
        q10_11_271 fun φ => q10_11_271 fun θ => QThm.mp (qiffTrans (qsym35_1 α (ṡʻlam) (Arg.app k φ) (Arg.app l θ))
          (qandCongrR _ (q41_11 lam _ _))) (QL.t4_84 _ _ _)                        -- ✱35·1.✱41·11
    _ ≡ symAll (fun x => symAll fun y => imp (symEx fun P => QF.and (P ∈ₖ lam) (QF.and (x ∈ₖ α) (symHolds x P y)))
          (symHolds x Q y)) :=
        q10_11_271 fun _ => q10_11_271 fun _ => QThm.mp (qiffSymm (qiffTrans (q10_11_281 fun _ => qandPerm _ _ _)
          (q10_35 _ _))) (QL.t4_84 _ _ _)                                         -- [✱10·35
    _ ≡ symAll (fun x => symAll fun y => imp (symEx fun P => QF.and (P ∈ₖ lam) (symHolds x (α ↿ₖ P) y))
        (symHolds x Q y)) :=
        q10_11_271 fun φ => q10_11_271 fun θ => QThm.mp (q10_11_281 fun ρ => qandCongrR _ (qiffSymm
          (qsym35_1 α (Arg.app (.rel k l) ρ) (Arg.app k φ) (Arg.app l θ)))) (QL.t4_84 _ _ _)  -- [✱35·1]
    _ ≡ symAll (fun P => imp (P ∈ₖ lam) (α ↿ₖ P ⪽ₖ Q)) := qexSwap2 _ _ _           -- ·23] [✱11·62]

section DescriptionsOfRelations
variable {Φ Ψ Χ : Sym V (.rel k l) → QF V}
/-- `(ιP)(ΦP) = (ιQ)(ΨQ) ⊍ (ιR)(ΧR)` asserts that each of the three exists (✱14·21). -/
theorem qdescRUnionE (Φ Ψ Χ : Sym V (.rel k l) → QF V) :
    QThm S (imp (symDesc Φ fun P => symDesc Ψ fun Q => symDesc Χ fun R => P =ₖ Q ⊍ₖ R)
      (QF.and (symE Φ) (QF.and (symE Ψ) (symE Χ)))) :=
  qcomp (Kind.descE _) (qcomp (qdescE2 Φ Ψ _) (qdescOut Φ fun _ => qdescE2 Ψ Χ _))
/-- From it, `x(ιP)(ΦP)y . ≡ : x(ιQ)(ΨQ)y . ∨ . x(ιR)(ΧR)y` (✱23·34). -/
theorem qdescRUnionHolds [Reducibility S] (Φ Ψ Χ : Sym V (.rel k l) → QF V) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (symDesc Φ fun P => symDesc Ψ fun Q => symDesc Χ fun R => P =ₖ Q ⊍ₖ R)
      (iff (symDesc Φ fun P => symHolds x P y)
        (.or (symDesc Ψ fun Q => symHolds x Q y) (symDesc Χ fun R => symHolds x R y)))) :=
  have hK := Arg.isKind (S := S) (.rel k l)
  have hX := qextHoldsAny (S := S) x y
  QThm.mp (q10_11 fun θ => qexR fun η => qsyl (qiffMpr (QL.t4_32 _ _ _)) (qexR fun ζ =>
      have dP := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (hK.descUnder (Φ := Φ) hX θ))
      have dQ := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (hK.descUnder (Φ := Ψ) hX η))
      have dR := qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (hK.descUnder (Φ := Χ) hX ζ))
      qimpIffTrans dP (qimpIffTrans (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (hX _ _))
        (qimpIffTransL (qsym23_34 (Arg.app (.rel k l) η) (Arg.app (.rel k l) ζ) x y)
          (qimpIffSymm (qsyl (qcomp dQ dR) (QL.t4_39 _ _ _ _)))))))
    (qiffMp (q10_23 _ _))
end DescriptionsOfRelations

/-- `E!!R''β . ⊃ : u(ṡ'R''β)v . ≡ . (∃y) . y ∈ β . u(R'y)v`: the lines of ✱40·4 for ṡ (✱41·11, ✱37·6, ✱11·6,
    ✱14·205), which PM has as "✱37·6.✱14·21.✱41·11.✱13·195". -/
theorem qrsumDescAt [Reducibility S] (R : Sym V (.rel (.rel k l) m)) (β : Sym V (.cls m)) (u : Sym V k) (v : Sym V l) :
    QThm S (imp (E‼ₖ R ʻʻ β) (iff (symHolds u (ṡʻR ʻʻₖ β) v)
      (symEx fun y => QF.and (y ∈ₖ β) (symDesc (R ʻₖ y) fun T => symHolds u T v)))) :=
  qimpIffTransL (q41_11 _ u v) (qimpIffTransR (Kind.qimpEx fun ρ => qsyl (qimgAt R β ρ) (QL.t4_36 _ _ _))
    (qiffTrans (qexThrough _ _ _) (q10_11_281 fun _ => qandCongrR _ (qiffSymm (qsym14_205 _ (qextHoldsAny u v))))))

/-- ✱41·6 `⊢ :. y ∈ β . ⊃_y . P'y = Q'y ⊍ R'y : ⊃ . ṡ'P''β = ṡ'Q''β ⊍ ṡ'R''β`. P'y, Q'y and R'y have P'y = Q'y ⊍ R'y
    as their scope in the hypothesis, and u(P'y)v in the proof. The first line has the steps of ✱40·4 (`qrsumDescAt`):
    ✱37·6, ✱11·6 and, for PM's ✱13·195, ✱14·205. "[Hp]" and "[✱23·34]" are made as one. -/
theorem q41_6 [Reducibility S] (P Q R : Sym V (.rel (.rel k l) m)) (β : Sym V (.cls m)) :
    QThm S (imp (symAll fun y => imp (y ∈ₖ β)
        (symDesc (P ʻₖ y) fun T => symDesc (Q ʻₖ y) fun U => symDesc (R ʻₖ y) fun W => T =ₖ U ⊍ₖ W))
      (ṡʻP ʻʻₖ β =ₖ ṡʻQ ʻʻₖ β ⊍ₖ ṡʻR ʻʻₖ β)) :=
  let U : Sym V m → QF V := fun y =>
    symDesc (P ʻₖ y) fun T => symDesc (Q ʻₖ y) fun U => symDesc (R ʻₖ y) fun W => T =ₖ U ⊍ₖ W
  let H : QF V := symAll fun y => imp (y ∈ₖ β) (U y)
  let A : Sym V (.rel (.rel k l) m) → Sym V k → Sym V l → Sym V m → QF V := fun T u v y =>
    symDesc (T ʻₖ y) fun W => symHolds u W v
  have at1 : ∀ η, QThm S (imp H (imp (Arg.app m η ∈ₖ β) (U (Arg.app m η)))) := fun η =>
    q10_1 (fun η => imp (Arg.app m η ∈ₖ β) (U (Arg.app m η))) η
  have r := fun η => qimpImpTransR (at1 η) (qdescRUnionE (P ʻₖ Arg.app m η) (Q ʻₖ Arg.app m η) (R ʻₖ Arg.app m η))
  have eP : QThm S (imp H (E‼ₖ P ʻʻ β)) := q10_11_21 fun η => qimpImpTransR (r η) (QL.t3_26 _ _)  -- ✱14·21
  have eQ : QThm S (imp H (E‼ₖ Q ʻʻ β)) := q10_11_21 fun η => qimpImpTransR (r η) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
  have eR : QThm S (imp H (E‼ₖ R ʻʻ β)) := q10_11_21 fun η => qimpImpTransR (r η) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
  qsymEqRH (qgivenRSum _) (qgivenRUnion _ _) fun φ θ =>
    let u := Arg.app k φ
    let v := Arg.app l θ
    show QThm S (imp H (iff (symHolds u (ṡʻP ʻʻₖ β) v) (symHolds u (ṡʻQ ʻʻₖ β ⊍ₖ ṡʻR ʻʻₖ β) v))) from
    calc symHolds u (ṡʻP ʻʻₖ β) v
        ≡[H] symEx (fun y => QF.and (y ∈ₖ β) (A P u v y)) := qsyl eP (qrsumDescAt P β u v)
                                                                                  -- ✱37·6.✱14·21.✱41·11.✱13·195
      _ ≡[H] symEx (fun y => QF.and (y ∈ₖ β) (.or (A Q u v y) (A R u v y))) :=
          Kind.qimpEx fun η => qsyl (qimpImpTransR (at1 η) (qdescRUnionHolds _ _ _ u v)) (qiffMp (QL.t5_32 _ _ _))
                                                                                  -- [Hp] [✱23·34
      _ ≡ .or (symEx fun y => QF.and (y ∈ₖ β) (A Q u v y)) (symEx fun y => QF.and (y ∈ₖ β) (A R u v y)) :=
          qiffTrans (q10_11_281 fun _ => QL.t4_4 _ _ _) (qiffSymm (q10_42 _ _))   -- .✱10·42]
      _ ≡[H] .or (symHolds u (ṡʻQ ʻʻₖ β) v) (symHolds u (ṡʻR ʻʻₖ β) v) :=
          qimpIffSymm (qsyl (qcomp (qsyl eQ (qrsumDescAt Q β u v)) (qsyl eR (qrsumDescAt R β u v))) (QL.t4_39 _ _ _ _))
                                                                                  -- [✱37·6.✱41·11]
      _ ≡ symHolds u (ṡʻQ ʻʻₖ β ⊍ₖ ṡʻR ʻʻₖ β) v := qiffSymm (qsym23_34 _ _ u v)

/-! ## The definitions and some instances checked -/

/-- ✱41·01 and ✱41·02 for a class of relations between terms, in the notation of the earlier files. -/
theorem check_star41_01 (a b : Ty) :
    @symRProduct V (.ind a) (.ind b) = (fun lam x y => relAll fun R => imp (relClsMem R lam) (relHolds x R y)) ∧
    @symRSum V (.ind a) (.ind b) = fun lam x y => relEx fun R => QF.and (relClsMem R lam) (relHolds x R y) := ⟨rfl, rfl⟩

/-- ✱41·1 for terms, as printed: no premise on x or y, and λ any Lean function of a relation. -/
theorem check_star41_1_terms [Reducibility S] {a b : Ty} (lam : (V a → V b → QF V) → QF V) (x : V a) (y : V b) :
    QThm S (iff (relHolds x (fun x y => relAll fun R => imp (relClsMem R lam) (relHolds x R y)) y)
      (relAll fun R => imp (relClsMem R lam) (relHolds x R y))) :=
  q41_1 (k := .ind a) (l := .ind b) lam (Arg.given_ind x) (Arg.given_ind y)

/-- ✱41·43 for a class of relations between terms, in the notation of the earlier files but for s'κ. -/
theorem check_star41_43_terms [Reducibility S] {a b : Ty} (lam : (V a → V b → QF V) → QF V) :
    QThm S (descCls (𝐃 ʻ fun x y => relEx fun R => QF.and (relClsMem R lam) (relHolds x R y)) fun γ =>
      clsEq γ (symSum (k := .ind a) (symImg (k := .cls (.ind a)) (l := .rel (.ind a) (.ind b)) 𝐃 lam))) :=
  q41_43 (k := .ind a) (l := .ind b) lam

/-- "It would be formally more correct to define p, s, ṗ and ṡ" (p. 318): Rṡλ . ≡ . R = ṡ'λ, and `E!ṡ'λ` with ṡ'λ read
    as the description that ṡ gives, for a λ that a predicative function gives. -/
theorem check_star41_02_relation [Reducibility S] (R : Sym V (.rel k l)) {lam : Sym V (.cls (.rel k l))}
    (h : QThm S (symGiven lam)) : QThm S (QF.and (iff (symHolds R 𝐬̇ₖ lam) (R =ₖ ṡʻlam)) (symE (𝐬̇ₖ ʻₖ lam))) :=
  qandI (qrelRSum.val R h) (qrelRSum.is h).exists1

/-! ## What the premise of ✱41·1 is for -/

/-- The implication of ✱41·1 from left to right, for any x and y. -/
theorem check_star41_1_half [Reducibility S] (lam : Sym V (.cls (.rel k l))) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (symHolds x (ṗʻlam) y) (symAll fun R => imp (R ∈ₖ lam) (symHolds x R y))) :=
  qofHolds (qextRProduct lam).1 (qextRProduct lam).2 (ṗʻlam) (fun φ θ => qiffMp (qRProductAt lam φ θ)) x y

/-- If ✱41·1 holds at λ = Λ, then x and y are given by predicative functions. -/
theorem check_star41_1_given_needed [Reducibility S] (x : Sym V k) (y : Sym V l)
    (h : QThm S (iff (symHolds x (ṗʻΛₖ) y) (symAll fun R => imp (R ∈ₖ (Λₖ : Sym V (.cls (.rel k l))))
        (symHolds x R y)))) :
    QThm S (QF.and (symGiven x) (symGiven y)) :=
  QThm.mp (QThm.mp (q10_11 fun ρ => QThm.mp (qsym24_105 (Arg.app (.rel k l) ρ)) (QL.t2_21 _ _)) (qiffMpr h))
    (qholdsGiven x _ y)

section CounterModels
/-- ✱41·1 is not a theorem for all Lean functions λ and x, x being a class of classes and y a term, in any system. -/
theorem not_qthm_star41_1_without_given (S : Sys tagModel.den) :
    ¬ ∀ (lam : Sym tagModel.den (.cls (.rel (.cls (.cls (.ind .ind))) (.ind .ind))))
        (x : Sym tagModel.den (.cls (.cls (.ind .ind)))) (y : tagModel.den .ind),
      QThm S (iff (symHolds (l := .ind .ind) x (ṗʻlam) y) (symAll fun R => imp (R ∈ₖ lam) (symHolds x R y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (check_star41_1_given_needed (k := .cls (.cls (.ind .ind))) (l := .ind .ind)
      tagExpr ()
    (qthm_withRed (h _ tagExpr ()))) (QL.t3_26 _ _))

/-- Nor for all λ and y, y being a class of classes and x a term. -/
theorem not_qthm_star41_1_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.cls (.cls (.ind .ind))))))
        (x : tagModel.den .ind) (y : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (symHolds (k := .ind .ind) x (ṗʻlam) y) (symAll fun R => imp (R ∈ₖ lam) (symHolds x R y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (check_star41_1_given_needed (k := .ind .ind) (l := .cls (.cls (.ind .ind))) ()
      tagExpr
    (qthm_withRed (h _ () tagExpr))) (QL.t3_27 _ _))
end CounterModels

end PM

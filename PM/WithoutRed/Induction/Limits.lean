import PM.WithoutRed.Induction.Ancestral
import PM.Star24
/-!
  Two remarks beside PM/WithoutRed/Induction/Refuted.lean.

  Line (3) of the proof of ✱89·16 (1925, p. 654), `∃! α − β . α ⊂ β ∪ ι‘y . ⊃ . α = β ∪ ι‘y`, is not a theorem, and the
  axiom of reducibility does not help: it fails in a finite structure in which ✱12·1 and ✱12·11 hold, with α = ι‘y and β
  another unit class (`not_89_16_3`). Gödel (1944) calls it "evidently false", as Linsky (2011, p. 152) quotes him. That
  the proof fails, and that ✱89·29 is not a theorem without the axiom (`not_89_29`), are two different facts, and
  neither is used for the other.

  `collapse` concerns F!(φ!ẑ, x), which PM counts as a predicative function of x when φ is assigned (p. 55), F! being a
  matrix. The comprehension of PM/WithoutRed/Induction/Formulas.lean does not, where F! is of the second order. Suppose it
  were granted for every such F!, together with comprehension by orders, by which F! may have the values of any
  second-order formula. Then every second-order function of x has a predicative equivalent, and induction by classes of the
  first order is induction by those of the second (`collapse_reach`).
-/
namespace PM
namespace WithoutRed
open QF

section
variable {V : Ty → Type}
/-- `ι‘y`, the class whose only member is y: ẑ(z = y) (✱51·11). -/
abbrev unitCls (y : V .ind) : V .ind → QF V := fun z => ident z y
/-- Line (3) of ✱89·16, `∃! α − β . α ⊂ β ∪ ι‘y . ⊃ . α = β ∪ ι‘y`, for classes of any orders, given by functions of these
    orders. -/
abbrev line3 {i j : Nat} (α : V (.fn1 .ind i)) (β : V (.fn1 .ind j)) (y : V .ind) : QF V :=
  imp (QF.and (clsNonempty (clsDiff (fun z => .app1 α z) fun z => .app1 β z))
    (clsSubset (fun z => .app1 α z) (clsUnion (fun z => .app1 β z) (unitCls y))))
    (clsEq (fun z => .app1 α z) (clsUnion (fun z => .app1 β z) (unitCls y)))
end
/-- Line (3) of ✱89·16 is not a theorem of any system here, with ✱12·1 and ✱12·11 or without them, for α and β of any orders. -/
theorem not_89_16_3 (i j : Nat) (Sf : (V : Ty → Type) → Sys V) :
    ¬ ∀ (V : Ty → Type) (α : V (.fn1 .ind i)) (β : V (.fn1 .ind j)) (y : V .ind), QThm (Sf V) (line3 α β y) := fun h =>
  not_qthm_of_countermodel twoModel (p := line3 (V := twoModel.den) (i := i) (j := j) (true, false) (false, true) false) rfl
    (h twoModel.den (true, false) (false, true) false)

variable {V : Ty → Type} {S : Sys V} {a : Ty}
/-- With comprehension by orders, and F!(φ!ẑ, x) granted as a predicative function of x for every F! and φ!, each second-order
    function of x has a predicative equivalent. -/
theorem collapse (hS : Orders S) (hF : ∀ (F : V (Ty.pred2 (Ty.pred1 a) a)) (φ : V (Ty.pred1 a)), Rep1 S fun x => .app2 F φ x)
    (g : V (.fn1 a 1)) : Rep1 S fun x => .app1 g x :=
  have h1 : Rep2 S fun (_ : V (Ty.pred1 a)) x => .app1 g x :=
    .compr2 hS.compr _ (hS.two _ (.app1 (.con g) (.plc (.s .z)) (Nat.succ_le_succ (le_max_left' (a.ord + 1) a.ord))))
  have h2 : QThm S (ex (τ := Ty.pred1 a) fun φ => fiff (fun _ => .atom "p" []) fun x => .app1 φ x) :=
    .compr1 hS.compr _ (hS.one _ (.atom "p" []))
  QThm.mp h1 (QThm.mp (q10_11 fun F => QThm.mp h2 (QThm.mp (q10_11 fun φ => underE _
      (mpE (exE (fun f => fiff (fun x => .app2 F φ x) fun x => .app1 f x) fun f =>
          curryE (qsyl (qcomp (fstE (q10_1 _ φ)) (sndE (idE _)))
            (qsyl (q10_301 (fun x => .app1 g x) (fun x => .app2 F φ x) fun x => .app1 f x)
            (q10_24 (fun f => fiff (fun x => .app1 g x) fun x => .app1 f x) f))))
        (underE _ (hF F φ)))) (qiffMp (q10_23 _ _)))) (qiffMp (q10_23 _ _)))
/-- So induction by classes of the first order is there induction by those of the second. -/
theorem collapse_reach (hS : Orders S) (hF : ∀ (F : V (Ty.pred2 (Ty.pred1 a) a)) (φ : V (Ty.pred1 a)), Rep1 S fun x => .app2 F φ x)
    (R : V (Ty.pred2 a a)) (x y : V a) : QThm S (imp (anc 0 R x y) (anc 1 R x y)) :=
  qcomp (QL.t3_26 _ _) (q10_11_21 fun μ => anc_rep 0 R x y _ (collapse hS hF μ))
end WithoutRed
end PM

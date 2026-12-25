import PM.WithoutRed.Induction.Formulas
import PM.Complete
/-!
  R∗ with classes of one order (✱89·01), and what holds of it: with comprehension for formulas written out alone, and with ✱12·1.

  PM defines `xR∗y` as: x belongs to the field of R, and y to every class that contains x and is closed under R (✱90·01,
  ✱90·111). Without the axiom of reducibility "every class" has to mean every class of some one order. "Let us denote by “μₘ”
  a variable class of the mth order" (1925, p. 650), and R∗ₘ is R∗ with μₘ for μ (✱89·01).

  Here `anc j R x y` is xR∗ₘy with m = j + 1 for individuals x, y: its variable is of the type `fn1 a j`, whose order is
  j above the lowest. It is written out as in ✱90·111, with functions for classes and the field written out too, so that
  ✱20·01 and ✱21·01, which speak of predicative functions, do not enter. R is a predicative function of two arguments,
  as in ✱21. For relations of individuals x and y are individuals; the theorems named `anc_` hold at every type, and ✱89·29, ✱89·33 and ✱89·34
  are taken for individuals.

  Proved here in every system with comprehension for formulas written out (`Orders1`):
  - a class of higher order reaches no more: xR∗ₘy . ⊃ . xR∗ₖy for k ≤ m (`anc_mono`; the remark under ✱89·01);
  - induction for the properties of the same order (`anc_same`), the members of the field (`anc_self`), one step more (`anc_step`)
    and transitivity (`anc_trans`), these four with no rule beyond ✱1 to ✱11.
  With ✱12·1 besides, every order reaches the same (`anc_order_red`), induction holds for every property (`anc_any_red`,
  ✱90·112), and ✱89·34 holds for all orders (`p89_34_red`). With ✱12·11 as well, so do ✱89·29 and ✱89·33 as printed (`p89_29_red`,
  `p89_33_red`): their equations are those of ✱21·01, and ✱21·13, by which relations with the same terms are equal, rests on ✱12·11. The
  class `Reducibility S` gives both axioms. For ✱12·1 alone, Grant.lean has ✱89·29 and ✱89·33 as equivalences. Whether they are then
  theorems as equations too depends on the comprehension for relations (Relations.lean). In `sysOwn` and `sys55` they are. Where a
  relation may have only apparent variables of lower order, they need not be.

  Comprehension is ours and is not a proposition of PM (PM/WithoutRed/Induction/Formulas.lean). It is needed here only for functions of
  one argument (`Orders1`), so all this holds also in the system of PM/WithoutRed/Induction/Page55.lean.
-/
namespace PM
namespace WithoutRed
open QF

section defs
variable {V : Ty → Type} {a : Ty}
/-- The class of the z with ψz is closed under R: `ψz . zRw . ⊃_{z,w} . ψw`. -/
abbrev Closed (R : V (Ty.pred2 a a)) (ψ : V a → QF V) : QF V := .all fun z => .all fun w => imp (QF.and (ψ z) (.app2 R z w)) (ψ w)
/-- Induction from x to y for the property ψ: if ψ is closed under R and holds of x, it holds of y. -/
abbrev Here (R : V (Ty.pred2 a a)) (ψ : V a → QF V) (x y : V a) : QF V := imp (QF.and (Closed R ψ) (ψ x)) (ψ y)
/-- `x ∈ C‘R`, written out: `(∃u) : xRu . ∨ . uRx` (✱33·132). -/
abbrev fld (R : V (Ty.pred2 a a)) (x : V a) : QF V := ex fun u => .or (.app2 R x u) (.app2 R u x)
/-- xR∗ₘy with classes of order m = j + 1 (✱89·01 as ✱90·111 writes it out):
    `x ∈ C‘R : . z ∈ μ . zRw . ⊃_{z,w} . w ∈ μ : x ∈ μ : ⊃_μ . y ∈ μ`, μ of the type `fn1 a j`. -/
abbrev anc (j : Nat) (R : V (Ty.pred2 a a)) (x y : V a) : QF V :=
  QF.and (fld R x) (.all (τ := .fn1 a j) fun μ => Here R (fun z => .app1 μ z) x y)
/-- R ∈ 1 → Cls: `xRz . yRz . ⊃_{x,y,z} . x = y` (✱71·17). -/
abbrev oneMany (R : V (Ty.pred2 a a)) : QF V :=
  .all fun x => .all fun y => .all fun z => imp (QF.and (.app2 R x z) (.app2 R y z)) (ident x y)
/-- R ∈ Cls → 1: `xRy . xRz . ⊃_{x,y,z} . y = z` (✱71·171). -/
abbrev manyOne (R : V (Ty.pred2 a a)) : QF V :=
  .all fun x => .all fun y => .all fun z => imp (QF.and (.app2 R x y) (.app2 R x z)) (ident y z)
/-- ✱89·29 `⊢ : R ∈ (1 → Cls) ∪ (Cls → 1) . ⊃ . R∗₍ₖ₊ₘ₎ = R∗ₖ`, with k = j + 1 for PM's 3; R is bound, and the equation is
    that of ✱21·01 and ✱13·01. PM's proposition is `p89_29 2 m`. -/
abbrev p89_29 (j m : Nat) : QF V :=
  .all (τ := Ty.pred2 .ind .ind) fun R => imp (.or (oneMany R) (manyOne R)) (relEq (anc (j + m) R) (anc j R))
/-- ✱89·33 `⊢ . R∗₍ₖ₊ₘ₎ = R∗ₖ`, with k = j + 1 for PM's 5. PM's proposition is `p89_33 4 m`. -/
abbrev p89_33 (j m : Nat) : QF V := .all (τ := Ty.pred2 .ind .ind) fun R => relEq (anc (j + m) R) (anc j R)
/-- The same two with "is reached by the one if and only if by the other" for the equation. -/
abbrev p89_29' (j m : Nat) : QF V :=
  .all (τ := Ty.pred2 .ind .ind) fun R => imp (.or (oneMany R) (manyOne R)) (fiff2 (anc (j + m) R) (anc j R))
abbrev p89_33' (j m : Nat) : QF V := .all (τ := Ty.pred2 .ind .ind) fun R => fiff2 (anc (j + m) R) (anc j R)
/-- The converse induction, from x down to y: `yR∗ₖx . ψx : ψw . zRw . ⊃_{z,w} . ψz : ⊃ . ψy`. -/
abbrev Down (j : Nat) (R : V (Ty.pred2 a a)) (ψ : V a → QF V) (y x : V a) : QF V :=
  imp (QF.and (anc j R y x) (QF.and (ψ x) (.all fun z => .all fun w => imp (QF.and (ψ w) (.app2 R z w)) (ψ z)))) (ψ y)
/-- ✱89·34 `⊢ : yR∗ₖx . x ∈ λ . R“λ ⊂ λ . ⊃ . y ∈ λ`, with λ of order i + 1, k = j + 1 for PM's 5, and all the variables
    bound. "Here λ is supposed to be of any order, however high" (p. 658). Linsky (2011, p. 146, n. 7) takes the printed yR∗₅x for a
    slip for xR∗₅y. As it stands beside R“λ ⊂ λ, and not R̆“λ ⊂ λ, it is right: a class closed under the converse of R is carried from x
    down to y. The proofs of ✱89·3 to ✱89·33, from which it is cited, run the same way (pp. 657, 658), and so does the definition of the
    inductive cardinals as the α with α(+c 1)∗0 (✱120·01): by ✱38·101, u(+c 1)v is u = v +c 1. -/
abbrev p89_34 (j i : Nat) : QF V :=
  .all (τ := Ty.pred2 .ind .ind) fun R => .all (τ := .fn1 .ind i) fun μ => .all fun y => .all fun x => Down j R (fun z => .app1 μ z) y x
end defs

variable {V : Ty → Type} {S : Sys V} {a b : Ty}

/-! ## Steps under a hypothesis e -/
theorem underE (e : QF V) {p : QF V} (h : QThm S p) : QThm S (imp e p) := QThm.mp h (QL.t2_02 _ _)
theorem mpE {e p q : QF V} (h : QThm S (imp e (imp p q))) (k : QThm S (imp e p)) : QThm S (imp e q) := qsyl (qcomp k h) (QL.t3_35 _ _)
theorem curryE {e p q : QF V} (h : QThm S (imp (QF.and e p) q)) : QThm S (imp e (imp p q)) := QThm.mp h (QL.t3_3 _ _ _)
theorem fstE {p q r : QF V} (h : QThm S (imp p r)) : QThm S (imp (QF.and p q) r) := qsyl (QL.t3_26 _ _) h
theorem sndE {p q r : QF V} (h : QThm S (imp q r)) : QThm S (imp (QF.and p q) r) := qsyl (QL.t3_27 _ _) h
theorem exE {τ : Ty} {e q : QF V} (P : V τ → QF V) (h : ∀ z, QThm S (imp e (imp (P z) q))) : QThm S (imp e (imp (ex P) q)) :=
  qsyl (q10_11_21 h) (qiffMp (q10_23 P q))
theorem idE (e : QF V) : QThm S (imp e e) := QL.t2_08 e

/-! ## What holds by ✱1 to ✱11 alone -/
/-- `xR∗ₖy . ⊃ : μ closed . x ∈ μ . ⊃ . y ∈ μ`, μ of order k (✱89·01 with ✱10·1). -/
theorem anc_same (j : Nat) (R : V (Ty.pred2 a a)) (x y : V a) (μ : V (.fn1 a j)) :
    QThm S (imp (anc j R x y) (Here R (fun z => .app1 μ z) x y)) := sndE (q10_1 _ μ)
/-- If a property is had by y whenever R hands it on from x, it is had by z whenever R does, z next after y. -/
theorem here_step (R : V (Ty.pred2 a a)) (ψ : V a → QF V) (x y z : V a) :
    QThm S (imp (QF.and (Here R ψ x y) (.app2 R y z)) (Here R ψ x z)) :=
  curryE (mpE (sndE (fstE (qsyl (q10_1 _ y) (q10_1 _ z))))
    (qcomp (mpE (fstE (fstE (idE _))) (QL.t3_27 _ _)) (fstE (QL.t3_27 _ _))))
/-- `xR∗ₖy . yRz . ⊃ . xR∗ₖz`: the class of what is reached from x is closed under R. By the induction that p. 650 calls valid:
    each μ that contains x and is closed contains y, and so z. -/
theorem anc_step (j : Nat) (R : V (Ty.pred2 a a)) (x y z : V a) :
    QThm S (imp (QF.and (anc j R x y) (.app2 R y z)) (anc j R x z)) :=
  qcomp (fstE (QL.t3_26 _ _)) (q10_11_21 fun μ => qsyl (qcomp (fstE (anc_same j R x y μ)) (QL.t3_27 _ _)) (here_step R _ x y z))
/-- `xR∗ₖy . yR∗ₖz . ⊃ . xR∗ₖz` (half of ✱90·17). -/
theorem anc_trans (j : Nat) (R : V (Ty.pred2 a a)) (x y z : V a) : QThm S (imp (QF.and (anc j R x y) (anc j R y z)) (anc j R x z)) :=
  qcomp (fstE (QL.t3_26 _ _)) (q10_11_21 fun μ => curryE
    (mpE (fstE (sndE (anc_same j R y z μ))) (qcomp (sndE (QL.t3_26 _ _)) (mpE (fstE (fstE (anc_same j R x y μ))) (QL.t3_27 _ _)))))
/-- `x ∈ C‘R . ⊃ . xR∗ₖx`, for any order: a member of the field is reached from itself (half of ✱90·12). -/
theorem anc_self (j : Nat) (R : V (Ty.pred2 a a)) (x : V a) : QThm S (imp (fld R x) (anc j R x x)) :=
  qcomp (idE _) (q10_11_21 fun _ => underE _ (QL.t3_27 _ _))
/-- `xR∗ₖy . ⊃ . xR∗ₘx`, for any two orders. -/
theorem anc_refl (j i : Nat) (R : V (Ty.pred2 a a)) (x y : V a) : QThm S (imp (anc j R x y) (anc i R x x)) :=
  qsyl (QL.t3_26 _ _) (anc_self i R x)

/-! ## Properties with the values of a function of the order of μ -/
/-- Some function of order j above the lowest has the values of ψ. -/
abbrev RepAt (S : Sys V) (j : Nat) (ψ : V a → QF V) : Prop := QThm S (ex (τ := .fn1 a j) fun f => fiff ψ fun x => .app1 f x)
theorem imIff {e p q r s : QF V} (h : QThm S (imp e (iff p q))) (k : QThm S (imp e (iff r s))) :
    QThm S (imp e (iff (imp p r) (imp q s))) := impIff_or (impIff_neg h) k
theorem anIff {e p q r s : QF V} (h : QThm S (imp e (iff p q))) (k : QThm S (imp e (iff r s))) :
    QThm S (imp e (iff (QF.and p r) (QF.and q s))) := impIff_neg (impIff_or (impIff_neg h) (impIff_neg k))
theorem here_congr {e : QF V} (R : V (Ty.pred2 a a)) {ψ χ : V a → QF V} (h : ∀ z, QThm S (imp e (iff (ψ z) (χ z)))) (x y : V a) :
    QThm S (imp e (iff (Here R ψ x y) (Here R χ x y))) :=
  imIff (anIff (impIff_all fun z => impIff_all fun w => imIff (anIff (h z) (imp_refl' e _)) (h w)) (h x)) (h y)
theorem down_congr {e : QF V} (j : Nat) (R : V (Ty.pred2 a a)) {ψ χ : V a → QF V} (h : ∀ z, QThm S (imp e (iff (ψ z) (χ z)))) (y x : V a) :
    QThm S (imp e (iff (Down j R ψ y x) (Down j R χ y x))) :=
  imIff (anIff (imp_refl' e _) (anIff (h x) (impIff_all fun z => impIff_all fun w => imIff (anIff (h w) (imp_refl' e _)) (h z)))) (h y)
/-- Induction by R∗ₖ holds for a property that has the values of some function of order k. -/
theorem anc_rep_imp (j : Nat) (R : V (Ty.pred2 a a)) (x y : V a) (ψ : V a → QF V) :
    QThm S (imp (ex (τ := .fn1 a j) fun f => fiff ψ fun x => .app1 f x) (imp (anc j R x y) (Here R ψ x y))) :=
  QThm.mp (q10_11 fun f => curryE (mpE
    (fstE (qsyl (here_congr R (fun z => q10_1 (fun z => iff (ψ z) (.app1 f z)) z) x y) (QL.t3_27 _ _)))
    (sndE (anc_same j R x y f)))) (qiffMp (q10_23 _ _))
theorem anc_rep (j : Nat) (R : V (Ty.pred2 a a)) (x y : V a) (ψ : V a → QF V) (h : RepAt S j ψ) :
    QThm S (imp (anc j R x y) (Here R ψ x y)) := QThm.mp h (anc_rep_imp j R x y ψ)
/-- The same for the converse induction: from ✱89·34 for λ of the order i + 1. -/
theorem down_rep {j i : Nat} (R : V (Ty.pred2 .ind .ind)) (y x : V .ind) (ψ : V .ind → QF V) (h : RepAt S i ψ) :
    QThm S (imp (p89_34 j i) (Down j R ψ y x)) :=
  QThm.mp h (QThm.mp (q10_11 fun f => curryE (mpE
    (fstE (qsyl (down_congr j R (fun z => q10_1 (fun z => iff (ψ z) (.app1 f z)) z) y x) (QL.t3_27 _ _)))
    (sndE (qsyl (q10_1 _ R) (qsyl (q10_1 _ f) (qsyl (q10_1 _ y) (q10_1 _ x))))))) (qiffMp (q10_23 _ _)))
/-- "Every class of a lower order is equal to some class of any given higher order" (p. 650). -/
theorem repAt_raise (hS : Orders1 S) {i j : Nat} (h : i ≤ j) (f : V (.fn1 a i)) : RepAt S j fun x => .app1 f x :=
  .compr1 hS.compr _ (hS.one _ (.app1 (.con f) (.plc .z) (Nat.add_le_add_left h _)))
theorem repAt_mono_imp (hS : Orders1 S) {i j : Nat} (h : i ≤ j) (ψ : V a → QF V) :
    QThm S (imp (ex (τ := .fn1 a i) fun f => fiff ψ fun x => .app1 f x) (ex (τ := .fn1 a j) fun f => fiff ψ fun x => .app1 f x)) :=
  QThm.mp (q10_11 fun f => mpE (exE (fun g => fiff (fun x => .app1 f x) fun x => .app1 g x) fun g =>
      curryE (qsyl (q10_301 ψ (fun x => .app1 f x) fun x => .app1 g x) (q10_24 (fun g => fiff ψ fun x => .app1 g x) g)))
    (underE _ (repAt_raise hS h f))) (qiffMp (q10_23 _ _))
theorem repAt_mono (hS : Orders1 S) {i j : Nat} (h : i ≤ j) {ψ : V a → QF V} (hr : RepAt S i ψ) : RepAt S j ψ :=
  QThm.mp hr (repAt_mono_imp hS h ψ)
/-- `xR∗ₘy . ⊃ . xR∗ₖy` for k ≤ m: classes of a higher order reach no more (the remark under ✱89·01, "R∗ₘ ⪽ R∗ₙ if m > n"). -/
theorem anc_mono (hS : Orders1 S) {i j : Nat} (h : i ≤ j) (R : V (Ty.pred2 a a)) (x y : V a) : QThm S (imp (anc j R x y) (anc i R x y)) :=
  qcomp (QL.t3_26 _ _) (q10_11_21 fun μ => anc_rep j R x y _ (repAt_raise hS h μ))

/-- A class is closed under R if and only if its complement is closed under the converse; one half, and what follows for
    the converse induction at the complement. -/
theorem down_here (j : Nat) (R : V (Ty.pred2 a a)) (μ : V a → QF V) (y x : V a) :
    QThm S (imp (Down j R (fun z => .neg (μ z)) y x) (imp (anc j R y x) (Here R μ y x))) :=
  have h1 : QThm S (imp (Closed R μ) (.all fun z => .all fun w => imp (QF.and (.neg (μ w)) (.app2 R z w)) (.neg (μ z)))) :=
    q10_11_27 fun z => q10_11_27 fun w =>
      liftThm (complete (F.imp (F.imp (F.and (.var "p") (.var "q")) (.var "r")) (F.imp (F.and (.neg (.var "r")) (.var "q"))
          (.neg (.var "p")))) rfl)
        (subst4 (μ z) (.app2 R z w) (μ w) (μ w))
  have h2 := QThm.mp h1 (QL.t3_45 (Closed R μ) (.all fun z => .all fun w => imp (QF.and (.neg (μ w)) (.app2 R z w)) (.neg (μ z))) (μ y))
  qsyl (liftThm (complete (F.imp (F.imp (F.and (.var "p") (F.and (.neg (.var "q")) (.var "r"))) (.neg (.var "s")))
      (F.imp (.var "p") (F.imp (F.and (.var "r") (.var "s")) (.var "q")))) rfl)
    (subst4 (anc j R y x) (μ x) (.all fun z => .all fun w => imp (QF.and (.neg (μ w)) (.app2 R z w)) (.neg (μ z))) (μ y)))
    (QThm.mp (QThm.mp h2 (QL.t2_06 _ _ _)) (QL.t2_05 _ _ _))

/-- The converse: from induction at the complement of μ, the converse induction at μ. -/
theorem here_down (j : Nat) (R : V (Ty.pred2 a a)) (μ : V a → QF V) (y x : V a) :
    QThm S (imp (imp (anc j R y x) (Here R (fun z => .neg (μ z)) y x)) (Down j R μ y x)) :=
  have h1 : QThm S (imp (.all fun z => .all fun w => imp (QF.and (μ w) (.app2 R z w)) (μ z)) (Closed R fun z => .neg (μ z))) :=
    q10_11_27 fun z => q10_11_27 fun w =>
      liftThm (complete (F.imp (F.imp (F.and (.var "p") (.var "q")) (.var "r")) (F.imp (F.and (.neg (.var "r")) (.var "q"))
          (.neg (.var "p")))) rfl)
        (subst4 (μ w) (.app2 R z w) (μ z) (μ z))
  have h2 : QThm S (imp (Here R (fun z => .neg (μ z)) y x) (imp (Closed R fun z => .neg (μ z)) (imp (μ x) (μ y)))) :=
    liftThm (complete (F.imp (F.imp (F.and (.var "p") (.neg (.var "q"))) (.neg (.var "r"))) (F.imp (.var "p") (F.imp (.var "r")
        (.var "q")))) rfl)
      (subst4 (Closed R fun z => .neg (μ z)) (μ y) (μ x) (μ x))
  curryE (mpE (mpE (qsyl (mpE (fstE (idE _)) (sndE (QL.t3_26 _ _))) h2) (sndE (sndE (sndE h1)))) (sndE (sndE (QL.t3_26 _ _))))
theorem p89_34_of (j i : Nat) (hr : ∀ μ : V (.fn1 .ind i), RepAt S j fun z => .neg (.app1 μ z)) : QThm S (p89_34 j i) :=
  q10_11 fun R => q10_11 fun μ => q10_11 fun y => q10_11 fun x =>
    QThm.mp (anc_rep j R y x _ (hr μ)) (here_down j R (fun z => .app1 μ z) y x)
/-- ✱89·34 holds without the axiom for λ of order k at most. -/
theorem p89_34_low (hS : Orders1 S) {i j : Nat} (h : i ≤ j) : QThm S (p89_34 j i) :=
  p89_34_of j i fun μ => .compr1 hS.compr _ (hS.one _ (.neg (.app1 (.con μ) (.plc .z) (Nat.add_le_add_left h _))))

/-! ## With the axiom of reducibility: ✱12·1 is used in the first four, ✱12·11 as well in the last two -/
section red
variable [Reducibility S]
/-- With ✱12·1 every property has the values of some function of each order. -/
theorem repAt_red (hS : Orders1 S) (j : Nat) (ψ : V a → QF V) : RepAt S j ψ := repAt_mono hS (Nat.zero_le j) (q12_1 ψ)
/-- With ✱12·1, induction by R∗ₖ holds for every property, whatever k is: `xR∗ₖy : φz . zRw . ⊃_{z,w} . φw : φx : ⊃ . φy`
    (✱90·112). -/
theorem anc_any_red (hS : Orders1 S) (j : Nat) (R : V (Ty.pred2 a a)) (x y : V a) (φ : V a → QF V) :
    QThm S (imp (anc j R x y) (Here R φ x y)) := anc_rep j R x y φ (repAt_red hS j φ)
/-- With ✱12·1, ✱89·34 holds for λ of any order. -/
theorem p89_34_red (hS : Orders1 S) (j i : Nat) : QThm S (p89_34 j i) := p89_34_of j i fun _ => repAt_red hS j _
/-- With ✱12·1, all orders reach the same: `xR∗ₖy . ≡ . xR∗ₘy`. -/
theorem anc_order_red (hS : Orders1 S) (i j : Nat) (R : V (Ty.pred2 a a)) (x y : V a) : QThm S (iff (anc i R x y) (anc j R x y)) :=
  have h (i j : Nat) : QThm S (imp (anc i R x y) (anc j R x y)) :=
    qcomp (QL.t3_26 _ _) (q10_11_21 fun μ => anc_any_red hS i R x y fun z => .app1 μ z)
  qiffI (h i j) (h j i)
/-- With both axioms, ✱89·33 and ✱89·29 are theorems, for 5, 3 and any other order. The step from "the same terms" to the equation of
    ✱21·01 is ✱21·15, which uses ✱12·11. -/
theorem p89_33_red (hS : Orders1 S) (j m : Nat) : QThm S (p89_33 j m) :=
  q10_11 fun R => QThm.mp (q11_11 fun x y => anc_order_red hS (j + m) j R x y) (qiffMp (q21_15 (anc (j + m) R) (anc j R)))
theorem p89_29_red (hS : Orders1 S) (j m : Nat) : QThm S (p89_29 j m) :=
  q10_11 fun R => underE _ (QThm.mp (p89_33_red hS j m) (q10_1 (fun R => relEq (anc (j + m) R) (anc j R)) R))
end red

/-! ## Equal relations have the same terms -/
/-- `x̂ŷψ(x, y) = x̂ŷχ(x, y) . ⊃ : ψ(x, y) . ≡_{x,y} . χ(x, y)`, one half of ✱21·15, with comprehension and without ✱12·11: two
    predicative functions that are identical have the same terms. -/
theorem relEq_same (hS : Orders1 S) (ψ χ : V a → V b → QF V) : QThm S (imp (relEq ψ χ) (fiff2 ψ χ)) :=
  QThm.mp (q10_11 fun φ => QThm.mp (exE (fun θ : V (Ty.pred2 a b) => QF.and (fiff2 (fun x y => .app2 θ x y) χ) (ident φ θ)) fun θ => curryE
    (q10_11_21 fun x => q10_11_21 fun y =>
      have r (p : QF V → QF V) (hp : Rep1 S fun f : V (Ty.pred2 a b) => p (.app2 f x y)) :
          QThm S (imp (ident φ θ) (imp (p (.app2 φ x y)) (p (.app2 θ x y)))) := mono_rep _ hp φ θ
      have hW : Wr (Ty.fn1 (Ty.pred2 a b) 0).ord (Ty.fn1 (Ty.pred2 a b) 0).ord (Γ := [Ty.pred2 a b]) fun v => .app2 (V := V) v.1 x y :=
        .app2 (.plc .z) (.con x) (.con y) (Nat.le_succ _)
      have h1 : QThm S (imp (ident φ θ) (iff (.app2 φ x y) (.app2 θ x y))) :=
        qcomp (r id (.compr1 hS.compr _ (hS.one _ hW))) (qsyl (r .neg (.compr1 hS.compr _ (hS.one _ hW.neg))) (QL.t2_17 _ _))
      have h2 : QThm S (imp (fiff2 (fun x y => .app2 φ x y) ψ) (iff (ψ x y) (.app2 φ x y))) :=
        qsyl (q11_1 (fun x y => iff (.app2 φ x y) (ψ x y)) x y) (qiffMp (QL.t4_21 _ _))
      have h3 : QThm S (imp (fiff2 (fun x y => .app2 θ x y) χ) (iff (.app2 θ x y) (χ x y))) :=
        q11_1 (fun x y => iff (.app2 θ x y) (χ x y)) x y
      qsyl (qcomp (qsyl (qcomp (fstE h2) (sndE (sndE h1))) (QL.t4_22 _ _ _)) (sndE (fstE h3))) (QL.t4_22 _ _ _))) (QL.t3_31 _ _ _))
    (qiffMp (q10_23 _ _))
end WithoutRed
end PM

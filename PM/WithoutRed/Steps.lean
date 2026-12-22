import PM.WithoutRed.Periodic
/-!
  Steps of derivations without ✱12·1, ✱12·11, put together by the meta code of PM/WithoutRed/Spare.lean and Tableau.lean
  (docs/REDUCIBILITY_MAP.md): a proposition or its negation from the hypothesis that no predicative function has the
  values of ψ, and the identity of two classes from their formal equivalence where one of them has such a function.
  No lemma here uses ✱12·1 or ✱12·11.
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type} {S : Sys V} {a b : Ty}
theorem or_same (p : QF V) : QThm S (iff (.or p p) p) := qiffSymm (QL.t4_25 p)
theorem not_not_iff (p : QF V) : QThm S (iff (.neg (.neg p)) p) := qiffSymm (QL.t4_13 p)
theorem no_or {e p q : QF V} (h1 : QThm S (imp e (.neg p))) (h2 : QThm S (imp e (.neg q))) : QThm S (imp e (.neg (.or p q))) :=
  qsyl (qcomp h1 h2) (qiffMp (QL.t4_56 p q))
theorem no_neg {e p : QF V} (h : QThm S (imp e p)) : QThm S (imp e (.neg (.neg p))) := qsyl h (QL.t2_12 p)
theorem no_neg' : QThm S (.neg (Fm (V := V))) := Fm_thm
theorem yes_left {e p q : QF V} (h : QThm S (imp e p)) : QThm S (imp e (.or p q)) := qsyl h (QL.t2_2 p q)
theorem yes_right {e p q : QF V} (h : QThm S (imp e q)) : QThm S (imp e (.or p q)) := qsyl h (.add p q)
theorem no_all {e : QF V} {τ : Ty} (φ : V τ → QF V) (z : V τ) (h : QThm S (imp e (.neg (φ z)))) : QThm S (imp e (.neg (.all φ))) :=
  qsyl h (QThm.mp (.inst φ z) (QL.t2_16 _ _))
theorem yes_all {e : QF V} {τ : Ty} (φ : V τ → QF V) (h : ∀ z, QThm S (imp e (φ z))) : QThm S (imp e (.all φ)) := q10_11_21 h
theorem yes_T {e p : QF V} (h : QThm S p) : QThm S (imp e p) := QThm.mp h (QL.t2_02 _ _)
/-! Under a hypothesis e by which no predicative function has the values of ψ -/
/-- "no predicative function has the values of ψ" -/
abbrev None1 (ψ : V a → QF V) : QF V := .neg (ex (τ := Ty.pred1 a) fun φ => fiff (fun x => .app1 φ x) ψ)
abbrev None2 (ψ : V a → V b → QF V) : QF V := .neg (ex (τ := Ty.pred2 a b) fun φ => fiff2 (fun x y => .app2 φ x y) ψ)
theorem none1_rep (ψ : V a → QF V) {e : QF V} (h : QThm S (imp e (None1 ψ))) :
    QThm S (imp e (.neg (ex (τ := Ty.pred1 a) fun φ => fiff ψ fun x => .app1 φ x))) :=
  qsyl h (QThm.mp (ex_flip1' ψ) (QL.t2_16 _ _))
theorem none2_rep (ψ : V a → V b → QF V) {e : QF V} (h : QThm S (imp e (None2 ψ))) :
    QThm S (imp e (.neg (ex (τ := Ty.pred2 a b) fun φ => fiff2 ψ fun x y => .app2 φ x y))) :=
  qsyl h (QThm.mp (ex_flip2' ψ) (QL.t2_16 _ _))
theorem none1_at (ψ : V a → QF V) {e : QF V} (h : QThm S (imp e (None1 ψ))) (φ : V (Ty.pred1 a)) :
    QThm S (imp e (.neg (fiff (fun x => .app1 φ x) ψ))) :=
  qsyl h (QThm.mp (q10_24 (fun φ : V (Ty.pred1 a) => fiff (fun x => .app1 φ x) ψ) φ) (QL.t2_16 _ _))
theorem none2_at (ψ : V a → V b → QF V) {e : QF V} (h : QThm S (imp e (None2 ψ))) (φ : V (Ty.pred2 a b)) :
    QThm S (imp e (.neg (fiff2 (fun x y => .app2 φ x y) ψ))) :=
  qsyl h (QThm.mp (q10_24 (fun φ : V (Ty.pred2 a b) => fiff2 (fun x y => .app2 φ x y) ψ) φ) (QL.t2_16 _ _))
/-- A function formally equivalent to one that has a predicative function has it too. -/
theorem rep_of_fiff (χ ψ : V a → QF V) (hr : Rep1 S χ) :
    QThm S (imp (fiff χ ψ) (ex (τ := Ty.pred1 a) fun φ => fiff (fun x => .app1 φ x) ψ)) :=
  QThm.mp hr (QThm.mp (qsyl (q10_11_21 fun φ : V (Ty.pred1 a) => QThm.mp (qsyl (QL.t3_22 _ _) (q10_321 χ (fun x => .app1 φ x) ψ)) (QL.t3_3 _ _ _))
    (q10_28 _ _)) (QL.t2_04 _ _ _))
theorem rep2_of_fiff (χ ψ : V a → V b → QF V) (hr : Rep2 S χ) :
    QThm S (imp (fiff2 χ ψ) (ex (τ := Ty.pred2 a b) fun φ => fiff2 (fun x y => .app2 φ x y) ψ)) :=
  QThm.mp hr (QThm.mp (qsyl (q10_11_21 fun φ : V (Ty.pred2 a b) => QThm.mp (qsyl (QL.t3_22 _ _) (qfiff2_321 χ (fun x y => .app2 φ x y) ψ)) (QL.t3_3 _ _ _))
    (q10_28 _ _)) (QL.t2_04 _ _ _))
theorem T_built {q : Bool} : Built q (a := a) fun _ : V a => T :=
  .or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom))
theorem T_built2 {q : Bool} : Built2 q (a := a) (b := b) fun (_ : V a) (_ : V b) => T :=
  .or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom))
/-- So ψ does not hold of everything, … -/
theorem none1_all {q : Bool} (hS : Low q S) (ψ : V a → QF V) {e : QF V} (h : QThm S (imp e (None1 ψ))) :
    QThm S (imp e (.neg (.all ψ))) :=
  qsyl h (QThm.mp (qsyl (q10_11_27 fun _ => QThm.mp T_thm (qsyl (QL.t3_2 _ _) (QThm.mp (QL.t5_1 _ _) (QL.t2_05 _ _ _))))
    (rep_of_fiff (fun _ => T) ψ (rep1_built hS _ T_built))) (QL.t2_16 _ _))
theorem none2_all {q : Bool} (hS : Low q S) (ψ : V a → V b → QF V) {e : QF V} (h : QThm S (imp e (None2 ψ))) :
    QThm S (imp e (.neg (.all fun x => .all (ψ x)))) :=
  qsyl h (QThm.mp (qsyl (q10_11_27 fun _ => q10_11_27 fun _ =>
      QThm.mp T_thm (qsyl (QL.t3_2 _ _) (QThm.mp (QL.t5_1 _ _) (QL.t2_05 _ _ _))))
    (rep2_of_fiff (fun _ _ => T) ψ (rep2_built hS _ T_built2))) (QL.t2_16 _ _))
/-- … nor of nothing, … -/
theorem none1_none {q : Bool} (hS : Low q S) (ψ : V a → QF V) {e : QF V} (h : QThm S (imp e (None1 ψ))) :
    QThm S (imp e (.neg (.all fun x => .neg (ψ x)))) :=
  qsyl h (QThm.mp (qsyl (q10_11_27 fun _ => QThm.mp Fm_thm (qsyl (QL.t3_2 _ _) (QThm.mp (QL.t5_21 _ _) (QL.t2_05 _ _ _))))
    (rep_of_fiff (fun _ => Fm) ψ (rep1_built hS _ T_built.neg))) (QL.t2_16 _ _))
theorem none2_none {q : Bool} (hS : Low q S) (ψ : V a → V b → QF V) {e : QF V} (h : QThm S (imp e (None2 ψ))) :
    QThm S (imp e (.neg (.all fun x => .all fun y => .neg (ψ x y)))) :=
  qsyl h (QThm.mp (qsyl (q10_11_27 fun _ => q10_11_27 fun _ =>
      QThm.mp Fm_thm (qsyl (QL.t3_2 _ _) (QThm.mp (QL.t5_21 _ _) (QL.t2_05 _ _ _))))
    (rep2_of_fiff (fun _ _ => Fm) ψ (rep2_built hS _ T_built2.neg))) (QL.t2_16 _ _))
/-- … and there is something of its argument's type. -/
theorem none1_some {q : Bool} (hS : Low q S) (ψ : V a → QF V) {e : QF V} (h : QThm S (imp e (None1 ψ))) :
    QThm S (imp e (.neg (.all fun _ : V a => Fm))) :=
  qsyl (none1_all hS ψ h) (QThm.mp (q10_11_27 fun _ => QThm.mp Fm_thm (QL.t2_21 _ _)) (QL.t2_16 _ _))
theorem none2_some {q : Bool} (hS : Low q S) (ψ : V a → V b → QF V) {e : QF V} (h : QThm S (imp e (None2 ψ))) :
    QThm S (imp e (.neg (.all fun _ : V a => .all fun _ : V b => Fm))) :=
  qsyl (none2_all hS ψ h) (QThm.mp (q10_11_27 fun _ => q10_11_27 fun _ => QThm.mp Fm_thm (QL.t2_21 _ _)) (QL.t2_16 _ _))

theorem bad1_n (ψ : V .ind → QF V) (a b : V .ind) : QThm S (imp (Bad1 ψ a b) (None1 ψ)) := QL.t3_26 _ _
theorem bad1_a (ψ : V .ind → QF V) (a b : V .ind) : QThm S (imp (Bad1 ψ a b) (ψ a)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
theorem bad1_b (ψ : V .ind → QF V) (a b : V .ind) : QThm S (imp (Bad1 ψ a b) (.neg (ψ b))) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
theorem bad2_n (ψ : V .ind → V .ind → QF V) (a b : V .ind) : QThm S (imp (Bad2 ψ a b) (None2 ψ)) := QL.t3_26 _ _
theorem bad2_a (ψ : V .ind → V .ind → QF V) (a b : V .ind) : QThm S (imp (Bad2 ψ a b) (ψ a a)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
theorem bad2_b (ψ : V .ind → V .ind → QF V) (a b : V .ind) : QThm S (imp (Bad2 ψ a b) (.neg (ψ b b))) :=
  qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
/-! Together -/
theorem no_iff {e p q : QF V} (h : QThm S (iff p q)) (h' : QThm S (imp e (.neg q))) : QThm S (imp e (.neg p)) :=
  qsyl h' (QThm.mp (qiffMp h) (QL.t2_16 _ _))
/-- p is q, and q is r, under the first part of e; and e refutes r. -/
theorem no_of {n e p q r : QF V} (h : QThm S (imp e n)) (h1 : QThm S (imp n (iff p q))) (h2 : QThm S (iff q r))
    (h3 : QThm S (imp e (.neg r))) : QThm S (imp e (.neg p)) :=
  have k : QThm S (imp e (iff p r)) := qimpIffTransR (qsyl h h1) h2
  QThm.mp h3 (QThm.mp (qsyl k (qsyl (QL.t3_26 _ _) (QL.t2_16 _ _))) (QL.t2_77 _ _ _))
/-- p is q, and q is r, under n; and n gives r. -/
theorem yes_of {n p q r : QF V} (h1 : QThm S (imp n (iff p q))) (h2 : QThm S (iff q r)) (h3 : QThm S (imp n r)) :
    QThm S (imp n p) :=
  QThm.mp h3 (QThm.mp (qsyl (qimpIffTransR h1 h2) (QL.t3_27 _ _)) (QL.t2_77 _ _ _))
theorem yes_iff {e p q : QF V} (h : QThm S (iff p q)) (h' : QThm S (imp e q)) : QThm S (imp e p) := qsyl h' (qiffMpr h)

/-! ✱20·13 and ✱21·13, `ψx ≡ₓ χx . ⊃ . ẑ(ψz) = ẑ(χz)`, where a predicative function has the values of ψ, or of χ: no
    comprehension is used. -/
theorem clsEq_of_left (ψ χ : V a → QF V) (hr : Rep1 S ψ) : QThm S (imp (fiff ψ χ) (clsEq ψ χ)) :=
  let R : V (Ty.pred1 a) → QF V := fun φ => QF.and (fiff (fun x => .app1 φ x) ψ) (cls χ fun θ => ident φ θ)
  have step : ∀ φ : V (Ty.pred1 a), QThm S (imp (fiff ψ χ) (imp (fiff ψ fun x => .app1 φ x) (R φ))) := fun φ =>
    have k1 : QThm S (imp (QF.and (fiff ψ χ) (fiff ψ fun x => .app1 φ x)) (fiff (fun x => .app1 φ x) ψ)) :=
      qsyl (QL.t3_27 _ _) (qiffMp (q10_32 _ _))
    have k2 : QThm S (imp (QF.and (fiff ψ χ) (fiff ψ fun x => .app1 φ x)) (fiff (fun x => .app1 φ x) χ)) :=
      qsyl (q10_321 ψ χ fun x => .app1 φ x) (qiffMp (q10_32 _ _))
    have k3 : QThm S (imp (fiff (fun x => .app1 φ x) χ) (cls χ fun θ => ident φ θ)) :=
      qsyl (QThm.mp (q13_15 φ) (QThm.mp (QL.t3_2 _ _) (QL.t2_04 _ _ _)))
        (q10_24 (fun θ => QF.and (fiff (fun x => .app1 θ x) χ) (ident φ θ)) φ)
    QThm.mp (qcomp k1 (qsyl k2 k3)) (QL.t3_3 _ _ _)
  QThm.mp hr (QThm.mp (qsyl (q10_11_21 step) (q10_28 _ R)) (QL.t2_04 _ _ _))
theorem relEq_of_left (ψ χ : V a → V b → QF V) (hr : Rep2 S ψ) : QThm S (imp (fiff2 ψ χ) (relEq ψ χ)) :=
  let R : V (Ty.pred2 a b) → QF V := fun φ => QF.and (fiff2 (pf2 φ) ψ) (rel χ fun θ => ident φ θ)
  have step : ∀ φ : V (Ty.pred2 a b), QThm S (imp (fiff2 ψ χ) (imp (fiff2 ψ (pf2 φ)) (R φ))) := fun φ =>
    have k1 : QThm S (imp (QF.and (fiff2 ψ χ) (fiff2 ψ (pf2 φ))) (fiff2 (pf2 φ) ψ)) :=
      qsyl (QL.t3_27 _ _) (qiffMp (qfiff2Symm _ _))
    have k2 : QThm S (imp (QF.and (fiff2 ψ χ) (fiff2 ψ (pf2 φ))) (fiff2 (pf2 φ) χ)) :=
      qsyl (qfiff2_321 ψ χ (pf2 φ)) (qiffMp (qfiff2Symm _ _))
    have k3 : QThm S (imp (fiff2 (pf2 φ) χ) (rel χ fun θ => ident φ θ)) :=
      qsyl (QThm.mp (q13_15 φ) (QThm.mp (QL.t3_2 _ _) (QL.t2_04 _ _ _)))
        (q10_24 (fun θ => QF.and (fiff2 (pf2 θ) χ) (ident φ θ)) φ)
    QThm.mp (qcomp k1 (qsyl k2 k3)) (QL.t3_3 _ _ _)
  QThm.mp hr (QThm.mp (qsyl (q10_11_21 step) (q10_28 _ R)) (QL.t2_04 _ _ _))
theorem clsEq_of_right (ψ χ : V a → QF V) (hr : Rep1 S χ) : QThm S (imp (fiff ψ χ) (clsEq ψ χ)) :=
  let G : V (Ty.pred1 a) → QF V := fun φ => QF.and (fiff ψ χ) (fiff χ fun x => .app1 φ x)
  have step : ∀ φ : V (Ty.pred1 a), QThm S (imp (G φ) (clsEq ψ χ)) := fun φ =>
    have k1 : QThm S (imp (G φ) (fiff (fun x => .app1 φ x) ψ)) := qsyl (q10_301 _ _ _) (qiffMp (q10_32 _ _))
    have k2 : QThm S (imp (G φ) (fiff (fun x => .app1 φ x) χ)) := qsyl (QL.t3_27 _ _) (qiffMp (q10_32 _ _))
    have k3 : QThm S (imp (fiff (fun x => .app1 φ x) χ) (cls χ fun θ => ident φ θ)) :=
      qsyl (QThm.mp (q13_15 φ) (QThm.mp (QL.t3_2 _ _) (QL.t2_04 _ _ _)))
        (q10_24 (fun θ => QF.and (fiff (fun x => .app1 θ x) χ) (ident φ θ)) φ)
    qsyl (qcomp k1 (qsyl k2 k3)) (q10_24 (fun φ => QF.and (fiff (fun x => .app1 φ x) ψ) (cls χ fun θ => ident φ θ)) φ)
  QThm.mp hr (qiffMp (q10_23 _ _) |> fun f => QThm.mp (q10_11 fun φ =>
    QThm.mp (QThm.mp (step φ) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)) f)
theorem relEq_of_right (ψ χ : V a → V b → QF V) (hr : Rep2 S χ) : QThm S (imp (fiff2 ψ χ) (relEq ψ χ)) :=
  let G : V (Ty.pred2 a b) → QF V := fun φ => QF.and (fiff2 ψ χ) (fiff2 χ (pf2 φ))
  have step : ∀ φ : V (Ty.pred2 a b), QThm S (imp (G φ) (relEq ψ χ)) := fun φ =>
    have k1 : QThm S (imp (G φ) (fiff2 (pf2 φ) ψ)) :=
      qsyl (qsyl (QThm.mp (qiffMp (qfiff2Symm ψ χ)) (QL.t3_45 _ _ _)) (qfiff2_321 χ ψ (pf2 φ))) (qiffMp (qfiff2Symm _ _))
    have k2 : QThm S (imp (G φ) (fiff2 (pf2 φ) χ)) := qsyl (QL.t3_27 _ _) (qiffMp (qfiff2Symm _ _))
    have k3 : QThm S (imp (fiff2 (pf2 φ) χ) (rel χ fun θ => ident φ θ)) :=
      qsyl (QThm.mp (q13_15 φ) (QThm.mp (QL.t3_2 _ _) (QL.t2_04 _ _ _)))
        (q10_24 (fun θ => QF.and (fiff2 (pf2 θ) χ) (ident φ θ)) φ)
    qsyl (qcomp k1 (qsyl k2 k3)) (q10_24 (fun φ => QF.and (fiff2 (pf2 φ) ψ) (rel χ fun θ => ident φ θ)) φ)
  QThm.mp hr (qiffMp (q10_23 _ _) |> fun f => QThm.mp (q10_11 fun φ =>
    QThm.mp (QThm.mp (step φ) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)) f)

/-! ## Steps of a tableau

  g is the disjunction of the formulas on a branch, `or f g` the same with f added. Each step proves g from the branches that
  one of the formulas on it gives rise to: `p ∨ q` adds p and q, `∼∼p` adds p, `∼(p ∨ q)` divides the branch, `(x) . φx`
  adds φy for a new y, and `∼(x) . φx` adds ∼φy for any y. -/
namespace Tableau
theorem here (p g : QF V) : QThm S (imp p (.or p g)) := QL.t2_2 p g
theorem there (q : QF V) {p g : QF V} (h : QThm S (imp p g)) : QThm S (imp p (.or q g)) := qsyl h (QThm.add q g)
theorem cut {p g : QF V} (h : QThm S (imp p g)) (k : QThm S (.or p g)) : QThm S g := QThm.mp k (QThm.mp h (QL.t2_621 _ _))
theorem close {p g : QF V} (h : QThm S (imp p g)) (k : QThm S (imp (.neg p) g)) : QThm S g :=
  QThm.mp h (QThm.mp k (QL.t2_6 _ _))
theorem or_ {p q g : QF V} (h : QThm S (imp (.or p q) g)) (k : QThm S (.or q (.or p g))) : QThm S g :=
  cut (qsyl (QL.t2_2 p q) h) (cut (qsyl (qsyl (QThm.add p q) h) (QThm.add p g)) k)
theorem negNeg {p g : QF V} (h : QThm S (imp (.neg (.neg p)) g)) (k : QThm S (.or p g)) : QThm S g :=
  cut (qsyl (QL.t2_12 p) h) k
/-- `∼p ∨ g` is `p ⊃ g`. -/
theorem negOr {p q g : QF V} (h : QThm S (imp (.neg (.or p q)) g)) (k1 : QThm S (.or (.neg p) g)) (k2 : QThm S (.or (.neg q) g)) :
    QThm S g := close (QThm.mp (qandI k1 k2) (QL.t3_44 g p q)) h
theorem all_ {τ : Ty} {φ : V τ → QF V} {g : QF V} (h : QThm S (imp (.all φ) g)) (k : ∀ y, QThm S (.or (φ y) g)) : QThm S g :=
  cut h (QThm.mp (QThm.mp (QThm.gen fun y => QThm.mp (k y) (.perm _ _)) (.distrib g φ)) (.perm _ _))
theorem negAll {τ : Ty} {φ : V τ → QF V} {g : QF V} (h : QThm S (imp (.neg (.all φ)) g)) (y : V τ) (k : QThm S (.or (.neg (φ y)) g)) :
    QThm S g := close (qsyl (.inst φ y) k) h
end Tableau
end
end WithoutRed
end PM

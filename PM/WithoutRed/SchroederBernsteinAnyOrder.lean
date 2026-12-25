import PM.WithoutRed.SchroederBernsteinAssigned
/-!
  ✱73·88 for given correlations of any order, without the axioms of reducibility (docs/SCHROEDER_BERNSTEIN.md).

  R and T are here any two functions of two variables, of whatever order, and their arguments may be of any types. Let R correlate α with a part of β, and T correlate β with a part of α. "Correlate" is here written out (`oneOne`): if x has R to y, there is something c such that whatever has R to y is identical with c, and conversely; and the same for
  what x has R to. This is the pointwise condition of ✱70·11 with the extensions written out. We do not say "the class of what has R to y is the class ι‘c", since by ✱20·01 this says also that these classes are predicative, and without ✱12·1 a class ι‘c need not be. PM/WithoutRed/UnitClasses.lean has the pointwise reading that retains ✱20·01 for these classes, and shows that the two differ in this and in nothing
  else (`pointwise_gives`, `gives_pointwise`); and that ✱73·88 for correlations of the second order depends on it. The definition ✱70·01 itself is taken in PM/WithoutRed/SchroederBernsteinSigns.lean. Identity is that of ✱13·01, by predicative functions. Then the relation
  `joinedOf R T` correlates α with β, in every system in which matrices are granted at predicative types (`any_order_73_88`). Nothing is asked of functions of the order of R and T.

  The relation is that of PM/WithoutRed/SchroederBernsteinOrder.lean with another chain. That chain is made from all predicative classes μ, and from a μ it takes what y has T to, ẑ(z ∈ μ . ∼(yTz)). If T is of higher order than μ, what is left is not predicative.
  Here μ is replaced by s‘κ, κ being a predicative class of predicative classes that has with each member every class contained in it (`hereditary`). To take from s‘κ the one thing x that y has T to, take from κ every μ of which x is a member: μ ∈ κ . ∼(x ∈ μ) is a
  matrix, a function of μ, and T does not occur in it (`without`). Nothing but x is lost, since a thing not identical with x is distinguished from it by some predicative class, and the common part of that class and of a member of κ is a member of κ (`ks_keep`).

  The apparent variables of `joinedOf R T`, besides those of R and T, are therefore the terms, predicative classes μ of terms, and predicative classes κ of such classes. For terms that are individuals these are of the orders 0, 1 and 2. What follows
  for the order of the relation is in PM/WithoutRed/SchroederBernsteinOrders.lean.

  The steps in ✱1 to ✱11 are found by the program of PM/WithoutRed/Tableau.lean and checked by Lean's kernel.
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type} {S : Sys V} {a b : Ty}
/-! ## Correlations of any order -/
/-- x̂ŷU(x, y) is one-one, α is its domain and β its converse domain, written out: if x has U to y, then for some c whatever has U to y is identical with c, and conversely; and so for what x has U to. Nothing is said of whether the class ι‘c is predicative. U, α and β are any functions, of any order. -/
@[reducible] def oneOne (U : V a → V b → QF V) (α : V a → QF V) (β : V b → QF V) : QF V :=
  QF.and (QF.and (QF.and (.all fun x => .all fun y => imp (U x y) (ex fun c => .all fun x' => iff (U x' y) (ident x' c)))
    (.all fun x => .all fun y => imp (U x y) (ex fun c => .all fun y' => iff (U x y') (ident y' c))))
    (.all fun x => iff (α x) (ex fun y => U x y))) (.all fun y => iff (β y) (ex fun x => U x y))
/-- z is a member of some member of κ: z ∈ s‘κ -/
@[reducible] def inSum (κ : V (Ty.pred1 (Ty.pred1 a))) (z : V a) : QF V := ex fun μ : V (Ty.pred1 a) => QF.and (.app1 κ μ) (.app1 μ z)
/-- With each member κ has all the classes contained in it. -/
@[reducible] def hereditary (κ : V (Ty.pred1 (Ty.pred1 a))) : QF V :=
  .all fun μ : V (Ty.pred1 a) => .all fun ν : V (Ty.pred1 a) => imp (.app1 κ μ) (imp (.all fun z => imp (.app1 ν z) (.app1 μ z)) (.app1 κ ν))
/-- What R relates to something, and nothing has T to, is in m; and if u is in m, and uRv and vTw, then w is in m. -/
@[reducible] def closedFor (R : V a → V b → QF V) (T : V b → V a → QF V) (m : V a → QF V) : QF V :=
  QF.and (.all fun u => imp (ex fun y => R u y) (imp (.neg (ex fun y => T y u)) (m u)))
    (.all fun u => .all fun v => .all fun w => imp (m u) (imp (R u v) (imp (T v w) (m w))))
/-- x is in s‘κ for every hereditary class κ of predicative classes for which s‘κ is closed. -/
@[reducible] def chainOf (R : V a → V b → QF V) (T : V b → V a → QF V) (x : V a) : QF V :=
  .all fun κ : V (Ty.pred1 (Ty.pred1 a)) => imp (QF.and (hereditary κ) (closedFor R T (inSum κ))) (inSum κ x)
/-- `x is in the chain . xRy . ∨ . x ∈ D‘R . x is not in the chain . yTx` -/
@[reducible] def spliced (R : V a → V b → QF V) (T : V b → V a → QF V) (C : V a → QF V) (x : V a) (y : V b) : QF V :=
  .or (QF.and (C x) (R x y)) (QF.and (QF.and (ex fun y => R x y) (.neg (C x))) (T y x))
@[reducible] def joinedOf (R : V a → V b → QF V) (T : V b → V a → QF V) : V a → V b → QF V := spliced R T (chainOf R T)

/-! ## Steps in ✱1 to ✱11 -/
/-- detachment under a hypothesis -/
theorem detach {X p q : QF V} (h : QThm S (imp X p)) (k : QThm S (imp X (imp p q))) : QThm S (imp X q) := qimpMpH h k
local infixr:60 " ▹ " => detach
section
variable (R : V a → V b → QF V) (T : V b → V a → QF V) (E : V a → V a → QF V) (F : V b → V b → QF V) (C m n : V a → QF V)
theorem st_first (x u : V a) (y : V b) : QThm S (imp (.all fun z => imp (m z) (imp (.neg (E z x)) (n z))) (imp (T y x) (imp (imp (E u x) (imp (T y x) (T y u)))
    (imp (imp (ex fun y => R u y) (imp (.neg (ex fun y => T y u)) (m u))) (imp (ex fun y => R u y) (imp (.neg (ex fun y => T y u)) (n u))))))) := byLogic% 20000
theorem st_next (x u w : V a) (y v : V b) : QThm S (imp (.all fun z => imp (m z) (imp (.neg (E z x)) (n z))) (imp (T y x) (imp (.neg (ex fun w => QF.and (m w) (R w y)))
    (imp (imp (E w x) (imp (T v w) (T v x))) (imp (imp (T v x) (imp (T y x) (F v y))) (imp (imp (F v y) (imp (R u v) (R u y))) (imp (imp (n u) (m u))
      (imp (imp (m u) (imp (R u v) (imp (T v w) (m w)))) (imp (n u) (imp (R u v) (imp (T v w) (n w)))))))))))) := byLogic% 20000
theorem st_left (x x' : V a) (y : V b) : QThm S (imp (imp (R x y) (imp (R x' y) (E x x'))) (imp (imp (T y x) (imp (T y x') (E x x')))
    (imp (imp (C x) (imp (R x y) (imp (T y x') (C x')))) (imp (imp (C x') (imp (R x' y) (imp (T y x) (C x))))
      (imp (spliced R T C x y) (imp (spliced R T C x' y) (E x x'))))))) := byLogic% 20000
theorem st_right (x : V a) (y y' : V b) : QThm S (imp (imp (R x y) (imp (R x y') (F y y'))) (imp (imp (T y x) (imp (T y' x) (F y y')))
    (imp (spliced R T C x y) (imp (spliced R T C x y') (F y y'))))) := byLogic% 20000
theorem st_dom (α : V a → QF V) (x : V a) : QThm S (imp (iff (α x) (ex fun y => R x y)) (imp (imp (ex fun y => R x y) (imp (.neg (ex fun y => T y x)) (C x)))
    (iff (α x) (ex fun y => spliced R T C x y)))) := byLogic% 20000
theorem st_cdom (β : V b → QF V) (y : V b) : QThm S (imp (iff (β y) (ex fun x => T y x)) (imp (.all fun x => imp (T y x) (ex fun y => R x y))
    (imp (.all fun x => imp (R x y) (β y)) (imp (.all fun x => imp (C x) (imp (T y x) (ex fun w => QF.and (C w) (R w y))))
      (iff (β y) (ex fun x => spliced R T C x y)))))) := byLogic% 20000
/-- a thing identical with x in the place of x, -/
theorem st_same (x x' : V a) (y : V b) : QThm S (imp (.all fun y => imp (R x y) (R x' y)) (imp (.all fun y => imp (R x' y) (R x y)) (imp (imp (T y x) (T y x'))
    (imp (imp (C x) (C x')) (imp (imp (C x') (C x)) (imp (spliced R T C x y) (spliced R T C x' y))))))) := byLogic% 20000
/-- and one identical with y in the place of y -/
theorem st_same' (x : V a) (y y' : V b) : QThm S (imp (imp (R x y) (R x y')) (imp (imp (T y x) (T y' x)) (imp (spliced R T C x y) (spliced R T C x y')))) := byLogic% 20000
end
/-! Classes of classes -/
section
variable (κ κ' : V (Ty.pred1 (Ty.pred1 a)))
/-- κ' is what is left of κ when the classes are taken away that have x for a member. -/
@[reducible] def without (κ κ' : V (Ty.pred1 (Ty.pred1 a))) (x : V a) : QF V := .all fun μ : V (Ty.pred1 a) => iff (QF.and (.app1 κ μ) (.neg (.app1 μ x))) (.app1 κ' μ)
theorem ks_her (x : V a) : QThm S (imp (without κ κ' x) (imp (hereditary κ) (hereditary κ'))) := byLogic% 20000
theorem ks_sub (x z : V a) : QThm S (imp (without κ κ' x) (imp (inSum κ' z) (inSum κ z))) := byLogic% 20000
theorem ks_out (x : V a) : QThm S (imp (without κ κ' x) (.neg (inSum κ' x))) := byLogic% 20000
theorem ks_keep (x z : V a) : QThm S (imp (.all fun μ : V (Ty.pred1 a) => .all fun ν : V (Ty.pred1 a) => ex fun ρ : V (Ty.pred1 a) => .all fun z => iff (QF.and (.app1 μ z) (.app1 ν z)) (.app1 ρ z))
    (imp (without κ κ' x) (imp (hereditary κ) (imp (inSum κ z) (imp (.neg (ident z x)) (inSum κ' z)))))) := byLogic% 40000
theorem ks_same (z w : V a) : QThm S (imp (ident z w) (imp (inSum κ z) (inSum κ w))) := byLogic% 20000
end
/-! Units -/
section
variable (E : V a → V a → QF V) (U : V a → QF V)
theorem un_one (x x' : V a) : QThm S (imp (.all fun u => .all fun v => imp (E u v) (E v u)) (imp (.all fun u => .all fun v => .all fun w => imp (E u v) (imp (E v w) (E u w)))
    (imp (imp (U x) (ex fun c => .all fun x' => iff (U x') (E x' c))) (imp (U x) (imp (U x') (E x x')))))) := byLogic% 20000
theorem un_inv (x x' : V a) : QThm S (imp (.all fun u => .all fun v => imp (E u v) (E v u)) (imp (.all fun u => .all fun v => .all fun w => imp (E u v) (imp (E v w) (E u w)))
    (imp (imp (U x) (ex fun c => .all fun x' => iff (U x') (E x' c))) (imp (E x x') (imp (U x) (U x')))))) := byLogic% 20000
theorem un_back (x : V a) : QThm S (imp (.all fun x' => imp (U x') (imp (U x) (E x' x))) (imp (.all fun x' => imp (E x x') (imp (U x) (U x')))
    (imp (.all fun u => .all fun v => imp (E u v) (E v u)) (imp (U x) (ex fun c => .all fun x' => iff (U x') (E x' c)))))) := byLogic% 20000
end
theorem ident_sym (hS : Low false S) (x y : V a) : QThm S (imp (ident x y) (ident y x)) :=
  q10_11_21 fun φ => mono_rep_neg (fun x => .app1 φ x) (rep1_built hS _ (.neg (.app1 φ))) x y
theorem ident_tr (x y z : V a) : QThm S (imp (ident x y) (imp (ident y z) (ident x z))) := byLogic% 20000
theorem all_sym (hS : Low false S) : QThm S (.all fun u : V a => .all fun v => imp (ident u v) (ident v u)) := q10_11 fun u => q10_11 fun v => ident_sym hS u v
theorem all_tr : QThm S (.all fun u : V a => .all fun v => .all fun w => imp (ident u v) (imp (ident v w) (ident u w))) :=
  q10_11 fun u => q10_11 fun v => q10_11 fun w => ident_tr u v w

theorem qsyl' {X p q : QF V} (h : QThm S (imp X p)) (k : QThm S (imp p q)) : QThm S (imp X q) := qsyl h k
theorem sym_in (hS : Low false S) (x y : V a) (p q : QF V) : QThm S (imp (imp (ident y x) (imp p q)) (imp (ident x y) (imp p q))) :=
  QThm.mp (ident_sym hS x y) (QL.t2_06 _ _ _)

/-! ## What the hypothesis gives -/
section
variable (hS : Low false S) (U : V a → V b → QF V) {α : V a → QF V} {β : V b → QF V}
theorem o_left (x : V a) (y : V b) : QThm S (imp (oneOne U α β) (imp (U x y) (ex fun c => .all fun x' => iff (U x' y) (ident x' c)))) :=
  qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (q10_1 _ x) (q10_1 _ y))))
theorem o_right (x : V a) (y : V b) : QThm S (imp (oneOne U α β) (imp (U x y) (ex fun c => .all fun y' => iff (U x y') (ident y' c)))) :=
  qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsyl (q10_1 _ x) (q10_1 _ y))))
theorem o_dom (x : V a) : QThm S (imp (oneOne U α β) (iff (α x) (ex fun y => U x y))) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (q10_1 _ x))
theorem o_cdom (y : V b) : QThm S (imp (oneOne U α β) (iff (β y) (ex fun x => U x y))) := qsyl (QL.t3_27 _ _) (q10_1 _ y)
include hS
theorem o_one (x x' : V a) (y : V b) : QThm S (imp (oneOne U α β) (imp (U x y) (imp (U x' y) (ident x x')))) :=
  qsyl (o_left U x y) (QThm.mp all_tr (QThm.mp (all_sym hS) (un_one ident (fun x => U x y) x x')))
theorem o_inv (x x' : V a) (y : V b) : QThm S (imp (oneOne U α β) (imp (ident x x') (imp (U x y) (U x' y)))) :=
  qsyl (o_left U x y) (QThm.mp all_tr (QThm.mp (all_sym hS) (un_inv ident (fun x => U x y) x x')))
theorem o_one' (x : V a) (y y' : V b) : QThm S (imp (oneOne U α β) (imp (U x y) (imp (U x y') (ident y y')))) :=
  qsyl (o_right U x y) (QThm.mp all_tr (QThm.mp (all_sym hS) (un_one ident (fun y => U x y) y y')))
theorem o_inv' (x : V a) (y y' : V b) : QThm S (imp (oneOne U α β) (imp (ident y y') (imp (U x y) (U x y')))) :=
  qsyl (o_right U x y) (QThm.mp all_tr (QThm.mp (all_sym hS) (un_inv ident (fun y => U x y) y y')))
/-- and what gives it -/
theorem o_intro {X : QF V} (l : ∀ x x' y, QThm S (imp X (imp (U x y) (imp (U x' y) (ident x x'))))) (li : ∀ x x' y, QThm S (imp X (imp (ident x x') (imp (U x y) (U x' y)))))
    (r : ∀ x y y', QThm S (imp X (imp (U x y) (imp (U x y') (ident y y'))))) (ri : ∀ x y y', QThm S (imp X (imp (ident y y') (imp (U x y) (U x y')))))
    (d : ∀ x, QThm S (imp X (iff (α x) (ex fun y => U x y)))) (e : ∀ y, QThm S (imp X (iff (β y) (ex fun x => U x y)))) : QThm S (imp X (oneOne U α β)) :=
  qcomp (qcomp (qcomp
    (q10_11_21 fun x => q10_11_21 fun y => qput (all_sym hS) ▹ q10_11_21 (li x · y) ▹ q10_11_21 (l · x y) ▹ qput (un_back ident (fun x => U x y) x))
    (q10_11_21 fun x => q10_11_21 fun y => qput (all_sym hS) ▹ q10_11_21 (ri x y) ▹ q10_11_21 (r x · y) ▹ qput (un_back ident (fun y => U x y) y)))
    (q10_11_21 d)) (q10_11_21 e)
end

/-! ## The theorem -/
/-- The hypothesis: R correlates α with γ, T correlates β with δ, γ ⊂ β, and δ ⊂ α. -/
@[reducible] def crossedOf (R : V a → V b → QF V) (T : V b → V a → QF V) (α δ : V a → QF V) (β γ : V b → QF V) : QF V :=
  QF.and (QF.and (QF.and (oneOne R α γ) (oneOne T β δ)) (.all fun y => imp (γ y) (β y))) (.all fun x => imp (δ x) (α x))
theorem ks_full (κ : V (Ty.pred1 (Ty.pred1 a))) (R : V a → V b → QF V) (T : V b → V a → QF V) :
    QThm S (imp (.all fun z => ex fun μ : V (Ty.pred1 a) => .app1 μ z) (imp (.all fun μ => .app1 κ μ) (QF.and (hereditary κ) (closedFor R T (inSum κ))))) := byLogic% 20000
theorem ks_chain (R : V a → V b → QF V) (T : V b → V a → QF V) (x x' : V a) :
    QThm S (imp (.all fun κ : V (Ty.pred1 (Ty.pred1 a)) => imp (inSum κ x) (inSum κ x')) (imp (chainOf R T x) (chainOf R T x'))) := byLogic% 20000
theorem ch_first (R : V a → V b → QF V) (T : V b → V a → QF V) (x : V a) :
    QThm S (imp (ex fun y => R x y) (imp (.neg (ex fun y => T y x)) (chainOf R T x))) := byLogic% 20000
theorem ch_next (R : V a → V b → QF V) (T : V b → V a → QF V) (u w : V a) (v : V b) :
    QThm S (imp (chainOf R T u) (imp (R u v) (imp (T v w) (chainOf R T w)))) := byLogic% 20000
theorem ch_at (R : V a → V b → QF V) (T : V b → V a → QF V) (κ' : V (Ty.pred1 (Ty.pred1 a))) (x : V a) (g : QF V) : QThm S (imp (chainOf R T x) (imp (hereditary κ')
    (imp (.neg (inSum κ' x)) (imp (imp (.neg g) (closedFor R T (inSum κ'))) g)))) := byLogic% 20000
theorem ch_all (R : V a → V b → QF V) (T : V b → V a → QF V) (E : V a → V a → QF V) (y : V b) (u : V a) : QThm S (imp
    (.all fun κ : V (Ty.pred1 (Ty.pred1 a)) => imp (QF.and (hereditary κ) (closedFor R T (inSum κ))) (ex fun w => QF.and (inSum κ w) (R w y)))
    (imp (.all fun w => imp (R w y) (imp (R u y) (E w u))) (imp (.all fun κ : V (Ty.pred1 (Ty.pred1 a)) => .all fun w => imp (E w u) (imp (inSum κ w) (inSum κ u)))
      (imp (R u y) (chainOf R T u))))) := byLogic% 20000
section
variable (hS : Low false S) (R : V a → V b → QF V) (T : V b → V a → QF V) {α : V a → QF V} (δ : V a → QF V) {β : V b → QF V} (γ : V b → QF V)
theorem x_R : QThm S (imp (crossedOf R T α δ β γ) (oneOne R α γ)) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
theorem x_T : QThm S (imp (crossedOf R T α δ β γ) (oneOne T β δ)) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
theorem x_into (x : V a) (y : V b) : QThm S (imp (crossedOf R T α δ β γ) (imp (R x y) (β y))) :=
  have l (p q : QF V) (f : V a → QF V) : QThm S (imp (iff p (ex f)) (imp (imp p q) (imp (f x) q))) := byLogic% 2000
  qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (q10_1 _ y) ▹ qsyl (x_R R T δ γ) (o_cdom R y) ▹ qput (l _ _ _)
theorem x_onto (x : V a) (y : V b) : QThm S (imp (crossedOf R T α δ β γ) (imp (T y x) (ex fun y => R x y))) :=
  have l (p q c : QF V) (f : V b → QF V) : QThm S (imp (iff p (ex f)) (imp (imp p q) (imp (iff q c) (imp (f y) c)))) := byLogic% 2000
  qsyl (x_R R T δ γ) (o_dom R x) ▹ qsyl (QL.t3_27 _ _) (q10_1 _ x) ▹ qsyl (x_T R T δ γ) (o_cdom T x) ▹ qput (l _ _ _ _)
include hS
/-- What is in the chain and has T to it from y: for every κ of the kind, some member of s‘κ has R to y. If not, take away from κ every class of which x is a member. -/
theorem x_taken (κ : V (Ty.pred1 (Ty.pred1 a))) (x : V a) (y : V b) : QThm S (imp (QF.and (crossedOf R T α δ β γ) (QF.and (chainOf R T x) (T y x)))
    (imp (QF.and (hereditary κ) (closedFor R T (inSum κ))) (ex fun w => QF.and (inSum κ w) (R w y)))) :=
  let g := ex fun w => QF.and (inSum κ w) (R w y)
  have rep : QThm S (ex fun κ' => without κ κ' x) := rep1_built hS (fun μ : V (Ty.pred1 a) => QF.and (.app1 κ μ) (.neg (.app1 μ x))) (.neg (.or (.neg (.app1 κ)) (.neg (.neg (.arg1 x)))))
  have meet : QThm S (.all fun μ : V (Ty.pred1 a) => .all fun ν : V (Ty.pred1 a) => ex fun ρ : V (Ty.pred1 a) => .all fun z => iff (QF.and (.app1 μ z) (.app1 ν z)) (.app1 ρ z)) :=
    q10_11 fun μ => q10_11 fun ν => rep1_built hS (fun z => QF.and (.app1 μ z) (.app1 ν z)) (.neg (.or (.neg (.app1 μ)) (.neg (.app1 ν))))
  have main (κ') : QThm S (imp (without κ κ' x) (imp (QF.and (crossedOf R T α δ β γ) (QF.and (chainOf R T x) (T y x))) (imp (QF.and (hereditary κ) (closedFor R T (inSum κ))) g))) :=
    let W := without κ κ' x
    let Q := QF.and (QF.and W (QF.and (crossedOf R T α δ β γ) (QF.and (chainOf R T x) (T y x)))) (QF.and (hereditary κ) (closedFor R T (inSum κ)))
    let Y := QF.and Q (.neg g)
    have w : QThm S (imp Q W) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
    have q : QThm S (imp Q (QF.and (crossedOf R T α δ β γ) (QF.and (chainOf R T x) (T y x)))) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
    have c := qsyl q (QL.t3_26 _ _)
    have t := qsyl q (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
    have k := qsyl (QL.t3_27 (QF.and W (QF.and (crossedOf R T α δ β γ) (QF.and (chainOf R T x) (T y x)))) (QF.and (hereditary κ) (closedFor R T (inSum κ)))) (QL.t3_27 _ _)
    have h := qsyl (QL.t3_27 (QF.and W (QF.and (crossedOf R T α δ β γ) (QF.and (chainOf R T x) (T y x)))) (QF.and (hereditary κ) (closedFor R T (inSum κ)))) (QL.t3_26 _ _)
    have keep : QThm S (imp Q (.all fun z => imp (inSum κ z) (imp (.neg (ident z x)) (inSum κ' z)))) := q10_11_21 fun z => h ▹ w ▹ qput (QThm.mp meet (ks_keep κ κ' x z))
    have T' := qsyl c (x_T R T δ γ)
    have R' := qsyl c (x_R R T δ γ)
    have up {p : QF V} (h : QThm S (imp Q p)) : QThm S (imp Y p) := qsyl (QL.t3_26 _ _) h
    have first : QThm S (imp Y (.all fun u => imp (ex fun y => R u y) (imp (.neg (ex fun y => T y u)) (inSum κ' u)))) := q10_11_21 fun u =>
      up (qsyl k (qsyl (QL.t3_26 _ _) (q10_1 _ u)) ▹ qsyl T' (qsyl' (o_inv' hS T y x u) (sym_in hS u x _ _)) ▹ t ▹ keep ▹ qput (st_first R T ident (inSum κ) (inSum κ') x u y))
    have next : QThm S (imp Y (.all fun u => .all fun v => .all fun w => imp (inSum κ' u) (imp (R u v) (imp (T v w) (inSum κ' w))))) :=
      q10_11_21 fun u => q10_11_21 fun v => q10_11_21 fun z =>
        up (qsyl k (qsyl (QL.t3_27 _ _) (qsyl (q10_1 _ u) (qsyl (q10_1 _ v) (q10_1 _ z))))) ▹ up (w ▹ qput (ks_sub κ κ' x u)) ▹ up (qsyl R' (o_inv' hS R u v y)) ▹
          up (qsyl T' (o_one hS T v y x)) ▹ up (qsyl T' (o_inv' hS T v z x)) ▹ QL.t3_27 _ _ ▹ up t ▹ up keep ▹ qput (st_next R T ident ident (inSum κ) (inSum κ') x u z y v)
    have cl : QThm S (imp Q (imp (.neg g) (closedFor R T (inSum κ')))) := QThm.mp (qcomp first next) (QL.t3_3 _ _ _)
    have r : QThm S (imp Q g) := cl ▹ (w ▹ qput (ks_out κ κ' x)) ▹ (h ▹ w ▹ qput (ks_her κ κ' x)) ▹ qsyl q (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) ▹ qput (ch_at R T κ' x g)
    QThm.mp (QThm.mp r (QL.t3_3 _ _ _)) (QL.t3_3 _ _ _)
  from_ex rep main
/-- So one and the same thing in the chain has R to y. -/
theorem x_back (x : V a) (y : V b) : QThm S (imp (QF.and (crossedOf R T α δ β γ) (QF.and (chainOf R T x) (T y x))) (ex fun w => QF.and (chainOf R T w) (R w y))) :=
  let Q := QF.and (crossedOf R T α δ β γ) (QF.and (chainOf R T x) (T y x))
  have tt {c : Ty} : QThm S (ex fun μ : V (Ty.pred1 c) => .all fun z => .app1 μ z) :=
    have l (μ : V (Ty.pred1 c)) : QThm S (imp (fiff (fun _ => WithoutRed.T) fun z => .app1 μ z) (.all fun z => .app1 μ z)) := byLogic% 2000
    QThm.mp (rep1_built hS (fun _ => WithoutRed.T) (.const (.or (.atom (Nat.succ_pos _)) (.neg (.atom (Nat.succ_pos _)))) fun _ => .or .atom (.neg .atom))) (q10_11_28 l)
  have cover : QThm S (.all fun z : V a => ex fun μ : V (Ty.pred1 a) => .app1 μ z) := q10_11 fun z => QThm.mp tt (q10_11_28 fun _ => q10_1 _ z)
  have every : QThm S (imp Q (.all fun κ : V (Ty.pred1 (Ty.pred1 a)) => imp (QF.and (hereditary κ) (closedFor R T (inSum κ))) (ex fun w => QF.and (inSum κ w) (R w y)))) :=
    q10_11_21 fun κ => x_taken hS R T δ γ κ x y
  have some_ : QThm S (imp Q (ex fun w => R w y)) := from_ex_imp tt fun κ =>
    have l (f g : V a → QF V) : QThm S (imp (ex fun w => QF.and (f w) (g w)) (ex g)) := byLogic% 2000
    have m (q p c r : QF V) : QThm S (imp (imp q (imp c r)) (imp (imp p c) (imp q (imp p r)))) := byLogic% 2000
    QThm.mp (QThm.mp cover (ks_full κ R T)) (QThm.mp (qsyl every (qsyl (q10_1 _ κ) (QThm.mp (l (inSum κ) fun w => R w y) (QL.t2_05 _ _ _)))) (m _ _ _ _))
  have each : QThm S (imp Q (.all fun u => imp (R u y) (chainOf R T u))) := q10_11_21 fun u =>
    qput (q10_11 fun κ => q10_11 fun w => ks_same κ w u) ▹ q10_11_21 (fun w => qsyl (qsyl (QL.t3_26 _ _) (x_R R T δ γ)) (o_one hS R w u y)) ▹ every ▹ qput (ch_all R T ident y u)
  have l (f g : V a → QF V) : QThm S (imp (ex g) (imp (.all fun u => imp (g u) (f u)) (ex fun w => QF.and (f w) (g w)))) := byLogic% 2000
  each ▹ some_ ▹ qput (l (chainOf R T) fun w => R w y)
/-- ✱73·88 for correlations of any order: R and T being any functions, `joinedOf R T` correlates α with β. -/
theorem any_order_73_88 : QThm S (imp (crossedOf R T α δ β γ) (oneOne (joinedOf R T) α β)) :=
  have r := x_R (S := S) R T (α := α) (β := β) δ γ
  have t := x_T (S := S) R T (α := α) (β := β) δ γ
  have same (x x' : V a) : QThm S (imp (ident x x') (imp (chainOf R T x) (chainOf R T x'))) := qsyl (q10_11_21 fun κ => ks_same κ x x') (ks_chain R T x x')
  o_intro hS (joinedOf R T)
    (fun x x' y => qput (ch_next R T x' x y) ▹ qput (ch_next R T x x' y) ▹ qsyl t (o_one' hS T y x x') ▹ qsyl r (o_one hS R x x' y) ▹ qput (st_left R T ident (chainOf R T) x x' y))
    (fun x x' y => QThm.mp (
      let H := QF.and (crossedOf R T α δ β γ) (ident x x')
      have e : QThm S (imp H (ident x x')) := QL.t3_27 _ _
      have e' : QThm S (imp H (ident x' x)) := qsyl e (ident_sym hS x x')
      have h : QThm S (imp H (crossedOf R T α δ β γ)) := QL.t3_26 _ _
      (e' ▹ qput (same x' x)) ▹ (e ▹ qput (same x x')) ▹ (e ▹ qsyl h (qsyl t (o_inv' hS T y x x'))) ▹ q10_11_21 (fun y => e' ▹ qsyl h (qsyl r (o_inv hS R x' x y))) ▹
        q10_11_21 (fun y => e ▹ qsyl h (qsyl r (o_inv hS R x x' y))) ▹ qput (st_same R T (chainOf R T) x x' y)) (QL.t3_3 _ _ _))
    (fun x y y' => qsyl t (o_one hS T y y' x) ▹ qsyl r (o_one' hS R x y y') ▹ qput (st_right R T ident (chainOf R T) x y y'))
    (fun x y y' => QThm.mp (
      let H := QF.and (crossedOf R T α δ β γ) (ident y y')
      have e : QThm S (imp H (ident y y')) := QL.t3_27 _ _
      have h : QThm S (imp H (crossedOf R T α δ β γ)) := QL.t3_26 _ _
      (e ▹ qsyl h (qsyl t (o_inv hS T y y' x))) ▹ (e ▹ qsyl h (qsyl r (o_inv' hS R x y y'))) ▹ qput (st_same' R T (chainOf R T) x y y')) (QL.t3_3 _ _ _))
    (fun x => qput (ch_first R T x) ▹ qsyl r (o_dom R x) ▹ qput (st_dom R T (chainOf R T) α x))
    (fun y => q10_11_21 (fun x => QThm.mp (QThm.mp (x_back hS R T δ γ x y) (QL.t3_3 _ _ _)) (unpack _ _ _ _)) ▹ q10_11_21 (fun x => x_into R T δ γ x y) ▹
      q10_11_21 (fun x => x_onto R T δ γ x y) ▹ qsyl t (o_dom T y) ▹ qput (st_cdom R T (chainOf R T) β y))
end
end
end WithoutRed
end PM

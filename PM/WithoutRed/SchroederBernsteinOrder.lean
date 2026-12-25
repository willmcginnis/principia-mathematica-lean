import PM.WithoutRed.SchroederBernstein
import PM.WithoutRed.Tableau
/-!
  The Schröder-Bernstein theorem, ✱73·88, with a correlation of the next higher order, without the axioms of reducibility (docs/SCHROEDER_BERNSTEIN.md).

  Let R correlate α with a part of β, and T correlate β with a part of α, all of them predicative, and α and β classes of individuals. Then the following relation between individuals
  correlates α with β, and this is a theorem of every system that grants matrices (`Low false`), and no axiom of reducibility is used (`second_order_73_88`): x has it to y if x is in the chain and xRy, or if x is a member of α,
  is not in the chain, and yTx (`joined`). The chain is made as Zermelo makes p‘κ, but from the two relations separately: x is in it if x is a member of every predicative class μ to which all members of α belong that are not in ᗡ‘T, and which,
  if u is a member of it, and uRv and vTw, has w for a member (`chain`). This definition has an apparent variable μ for predicative functions of individuals. So the correlation is a second-order function of
  individuals, and it need not agree with a predicative one (`not_12_11_joined`): in the two rows of PM/WithoutRed/Rows.lean it correlates two classes that no predicative relation correlates (`second_not_first`).

  PM shows that p‘κ − ι‘x is a member of κ, if x is neither in β − ᗡ‘R nor in R̆‘‘p‘κ (✱73·82), and in this it takes p‘κ to have the extension of a predicative class. The Introduction to the second edition takes ι‘x away from the members of κ instead, and not from p‘κ
  (pp. xli and xlii), and concludes that "the Schröder-Bernstein theorem survives". The proof here does the same. What is taken away from a predicative class μ is what y has T to, so that what is left, ẑ(z ∈ μ . ∼(yTz)), is defined by a matrix
  (`taken_away`).

  The steps in ✱1 to ✱11 are found by the program of PM/WithoutRed/Tableau.lean and checked by Lean's kernel.
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type} {S : Sys V}
/-! ## The chain and the correlation -/
/-- Those members of α to which nothing has T belong to μ, and if u does, and uRv and vTw, then w does. -/
@[reducible] def closedUnder (R T : V (Ty.pred2 .ind .ind)) (α μ : V (Ty.pred1 .ind)) : QF V :=
  QF.and (.all fun u => imp (.app1 α u) (imp (.neg (ex fun y => .app2 T y u)) (.app1 μ u)))
    (.all fun u => .all fun v => .all fun w => imp (.app1 μ u) (imp (.app2 R u v) (imp (.app2 T v w) (.app1 μ w))))
/-- x is a member of every predicative class μ of this kind. -/
@[reducible] def chain (R T : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) (x : V .ind) : QF V := .all fun μ => imp (closedUnder R T α μ) (.app1 μ x)
/-- `x is in the chain . xRy . ∨ . x ∈ α . x is not in the chain . yTx` -/
@[reducible] def joined (R T : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) (x y : V .ind) : QF V :=
  .or (QF.and (chain R T α x) (.app2 R x y)) (QF.and (QF.and (.app1 α x) (.neg (chain R T α x))) (.app2 T y x))
/-- The relation x̂ŷU(x, y) is one-one, α is its domain and β its converse domain: `correlates`, for any function U. -/
@[reducible] def correlatesBy (U : V .ind → V .ind → QF V) (α β : V (Ty.pred1 .ind)) : QF V :=
  QF.and (QF.and (QF.and (.all fun x => .all fun x' => .all fun y => imp (U x y) (imp (U x' y) (ident x x')))
    (.all fun x => .all fun y => .all fun y' => imp (U x y) (imp (U x y') (ident y y'))))
    (.all fun x => iff (.app1 α x) (ex fun y => U x y))) (.all fun y => iff (.app1 β y) (ex fun x => U x y))
theorem correlatesBy_letter (R : V (Ty.pred2 .ind .ind)) (α β : V (Ty.pred1 .ind)) : correlatesBy (fun x y => .app2 R x y) α β = correlates R α β := rfl

/-! ## Steps in ✱1 to ✱11 -/
section
variable (R T : V (Ty.pred2 .ind .ind)) (α β : V (Ty.pred1 .ind))
/-- ν is what is left of μ when every z with yTz is taken away. -/
@[reducible] def leftOf (T : V (Ty.pred2 .ind .ind)) (μ ν : V (Ty.pred1 .ind)) (y : V .ind) : QF V := .all fun z => iff (QF.and (.app1 μ z) (.neg (.app2 T y z))) (.app1 ν z)
/-- some member of μ has R to y -/
@[reducible] def reaches (R : V (Ty.pred2 .ind .ind)) (μ : V (Ty.pred1 .ind)) (y : V .ind) : QF V := ex fun w => QF.and (.app1 μ w) (.app2 R w y)
theorem left_first (μ ν : V (Ty.pred1 .ind)) (y u : V .ind) : QThm S (imp (leftOf T μ ν y) (imp (imp (.app1 α u) (imp (.neg (ex fun y => .app2 T y u)) (.app1 μ u)))
    (imp (.app1 α u) (imp (.neg (ex fun y => .app2 T y u)) (.app1 ν u))))) := byLogic% 20000
/-- If u, in ν, had R to v, and v T to a w with yTw, then v would be y, and u something in μ with R to y. -/
theorem left_next (E : V .ind → V .ind → QF V) (μ ν : V (Ty.pred1 .ind)) (y u v w : V .ind) : QThm S (imp (leftOf T μ ν y) (imp (.neg (reaches R μ y))
    (imp (imp (E v y) (imp (.app2 R u v) (.app2 R u y))) (imp (imp (.app2 T v w) (imp (.app2 T y w) (E v y)))
      (imp (imp (.app1 μ u) (imp (.app2 R u v) (imp (.app2 T v w) (.app1 μ w)))) (imp (.app1 ν u) (imp (.app2 R u v) (imp (.app2 T v w) (.app1 ν w))))))))) := byLogic% 20000
theorem left_out (μ ν : V (Ty.pred1 .ind)) (y x : V .ind) : QThm S (imp (leftOf T μ ν y) (imp (.app1 ν x) (.neg (.app2 T y x)))) := byLogic% 2000
theorem absurdly (q w a t : QF V) : QThm S (imp (imp (QF.and (QF.and q (.neg w)) a) t) (imp (imp (QF.and (QF.and q (.neg w)) a) (.neg t)) (imp a (imp q w)))) := byLogic% 2000
/-- What has R to y is one thing. -/
theorem the_one (E : V .ind → V .ind → QF V) (μ : V (Ty.pred1 .ind)) (y u : V .ind) : QThm S (imp (reaches R μ y) (imp (.all fun w => imp (.app2 R w y) (imp (.app2 R u y) (E w u)))
    (imp (.all fun w => imp (E w u) (imp (.app1 μ w) (.app1 μ u))) (imp (.app2 R u y) (.app1 μ u))))) := byLogic% 20000
/-- What is in α and has nothing with T to it is in the chain; -/
theorem chain_first (u : V .ind) : QThm S (imp (.app1 α u) (imp (.neg (ex fun y => .app2 T y u)) (chain R T α u))) := byLogic% 20000
/-- and what comes next to a member of the chain. -/
theorem chain_next (u v w : V .ind) : QThm S (imp (chain R T α u) (imp (.app2 R u v) (imp (.app2 T v w) (chain R T α w)))) := byLogic% 20000
/-- the relation, for any class C in the place of the chain -/
@[reducible] def joinedAt (R T : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) (C : V .ind → QF V) (x y : V .ind) : QF V :=
  .or (QF.and (C x) (.app2 R x y)) (QF.and (QF.and (.app1 α x) (.neg (C x))) (.app2 T y x))
theorem joined_left (C : V .ind → QF V) (E : V .ind → V .ind → QF V) (x x' y : V .ind) : QThm S (imp (imp (.app2 R x y) (imp (.app2 R x' y) (E x x')))
    (imp (imp (.app2 T y x) (imp (.app2 T y x') (E x x'))) (imp (imp (C x) (imp (.app2 R x y) (imp (.app2 T y x') (C x')))) (imp (imp (C x') (imp (.app2 R x' y) (imp (.app2 T y x) (C x))))
      (imp (joinedAt R T α C x y) (imp (joinedAt R T α C x' y) (E x x'))))))) := byLogic% 20000
theorem joined_right (C : V .ind → QF V) (E : V .ind → V .ind → QF V) (x y y' : V .ind) : QThm S (imp (imp (.app2 R x y) (imp (.app2 R x y') (E y y')))
    (imp (imp (.app2 T y x) (imp (.app2 T y' x) (E y y'))) (imp (joinedAt R T α C x y) (imp (joinedAt R T α C x y') (E y y'))))) := byLogic% 20000
theorem joined_dom (C : V .ind → QF V) (x : V .ind) : QThm S (imp (iff (.app1 α x) (ex fun y => .app2 R x y)) (imp (imp (.app1 α x) (imp (.neg (ex fun y => .app2 T y x)) (C x)))
    (iff (.app1 α x) (ex fun y => joinedAt R T α C x y)))) := byLogic% 20000
theorem joined_cdom (C : V .ind → QF V) (y : V .ind) : QThm S (imp (iff (.app1 β y) (ex fun x => .app2 T y x)) (imp (.all fun x => imp (.app2 T y x) (.app1 α x))
    (imp (.all fun x => imp (.app2 R x y) (.app1 β y)) (imp (.all fun x => imp (C x) (imp (.app2 T y x) (ex fun w => QF.and (C w) (.app2 R w y))))
      (iff (.app1 β y) (ex fun x => joinedAt R T α C x y)))))) := byLogic% 20000
end

/-! ## The theorem -/
/-- The hypothesis: R correlates α with γ, T correlates β with δ, γ ⊂ β, and δ ⊂ α. -/
@[reducible] def crossed (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)) : QF V :=
  QF.and (QF.and (QF.and (correlates R α γ) (correlates T β δ)) (.all fun x => imp (.app1 γ x) (.app1 β x))) (.all fun x => imp (.app1 δ x) (.app1 α x))
section
variable (hS : Low false S) (R T : V (Ty.pred2 .ind .ind)) {α β : V (Ty.pred1 .ind)} (γ δ : V (Ty.pred1 .ind))
theorem of_both {H p q r : QF V} (h : QThm S (imp H p)) (h' : QThm S (imp H q)) (k : QThm S (imp p (imp q r))) : QThm S (imp H r) := qimpMpH h' (qsyl h k)
theorem unpack (p a b c : QF V) : QThm S (imp (imp p (imp (QF.and a b) c)) (imp p (imp a (imp b c)))) := byLogic% 2000
/-! What the hypothesis says of the letters -/
theorem crossed_R : QThm S (imp (crossed R T α β γ δ) (correlates R α γ)) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
theorem crossed_T : QThm S (imp (crossed R T α β γ δ) (correlates T β δ)) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
theorem left_one (x x' y : V .ind) : QThm S (imp (correlates R α γ) (imp (.app2 R x y) (imp (.app2 R x' y) (ident x x')))) :=
  qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (q10_1 _ x) (qsyl (q10_1 _ x') (q10_1 _ y)))))
theorem right_one (x y y' : V .ind) : QThm S (imp (correlates R α γ) (imp (.app2 R x y) (imp (.app2 R x y') (ident y y')))) :=
  qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsyl (q10_1 _ x) (qsyl (q10_1 _ y) (q10_1 _ y')))))
theorem domain_is (x : V .ind) : QThm S (imp (correlates R α γ) (iff (.app1 α x) (ex fun y => .app2 R x y))) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (q10_1 _ x))
theorem converse_is (y : V .ind) : QThm S (imp (correlates R α γ) (iff (.app1 γ y) (ex fun x => .app2 R x y))) := qsyl (QL.t3_27 _ _) (q10_1 _ y)
theorem into (x y : V .ind) : QThm S (imp (crossed R T α β γ δ) (imp (.app2 R x y) (.app1 β y))) :=
  have l (p b : QF V) (f : V .ind → QF V) : QThm S (imp (iff p (ex f)) (imp (imp p b) (imp (f x) b))) := byLogic% 2000
  of_both (qsyl (crossed_R R T γ δ) (converse_is R γ y)) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (q10_1 _ y))) (l _ _ fun x => .app2 R x y)
theorem onto (x y : V .ind) : QThm S (imp (crossed R T α β γ δ) (imp (.app2 T y x) (.app1 α x))) :=
  have l (p b : QF V) (f : V .ind → QF V) : QThm S (imp (iff p (ex f)) (imp (imp p b) (imp (f y) b))) := byLogic% 2000
  of_both (qsyl (crossed_T R T γ δ) (converse_is T δ x)) (qsyl (QL.t3_27 _ _) (q10_1 _ x)) (l _ _ fun y => .app2 T y x)
/-- α is itself of the kind over which the chain is taken. -/
theorem closed_all : QThm S (imp (crossed R T α β γ δ) (closedUnder R T α α)) :=
  have l (p q : QF V) : QThm S (imp p (imp q p)) := byLogic% 2000
  have m (H p q r a : QF V) : QThm S (imp (imp H (imp r a)) (imp H (imp p (imp q (imp r a))))) := byLogic% 2000
  qcomp (qput (q10_11 fun _ => l _ _)) (q10_11_21 fun _ => q10_11_21 fun v => q10_11_21 fun w => QThm.mp (onto R T γ δ w v) (m _ _ _ _ _))
include hS
/-- What is in the chain and has T to it from y: for every μ of the kind, some member of μ has R to y. If not, take away from μ what y has T to; what is left is of the kind, and x is not in it. -/
theorem taken_away (μ : V (Ty.pred1 .ind)) (x y : V .ind) :
    QThm S (imp (QF.and (QF.and (crossed R T α β γ δ) (QF.and (chain R T α x) (.app2 T y x))) (closedUnder R T α μ)) (reaches R μ y)) :=
  let Q := QF.and (QF.and (crossed R T α β γ δ) (QF.and (chain R T α x) (.app2 T y x))) (closedUnder R T α μ)
  have rep : QThm S (ex fun ν : V (Ty.pred1 .ind) => leftOf T μ ν y) := rep1_built hS (fun z => QF.and (.app1 μ z) (.neg (.app2 T y z)))
    (.neg (.or (.neg (.app1 μ)) (.neg (.neg (.right T y (Nat.le_refl _))))))
  QThm.mp rep (QThm.mp (q10_11 fun ν =>
    let X := QF.and (QF.and Q (.neg (reaches R μ y))) (leftOf T μ ν y)
    have a : QThm S (imp X (leftOf T μ ν y)) := QL.t3_27 _ _
    have n : QThm S (imp X (.neg (reaches R μ y))) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
    have q : QThm S (imp X Q) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
    have h : QThm S (imp X (crossed R T α β γ δ)) := qsyl q (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
    have k : QThm S (imp X (closedUnder R T α μ)) := qsyl q (QL.t3_27 _ _)
    have first : QThm S (imp X (.all fun u => imp (.app1 α u) (imp (.neg (ex fun y => .app2 T y u)) (.app1 ν u)))) :=
      q10_11_21 fun u => of_both a (qsyl k (qsyl (QL.t3_26 _ _) (q10_1 _ u))) (left_first T α μ ν y u)
    have next : QThm S (imp X (.all fun u => .all fun v => .all fun w => imp (.app1 ν u) (imp (.app2 R u v) (imp (.app2 T v w) (.app1 ν w))))) :=
      q10_11_21 fun u => q10_11_21 fun v => q10_11_21 fun w =>
        qimpMpH (qsyl k (qsyl (QL.t3_27 _ _) (qsyl (q10_1 _ u) (qsyl (q10_1 _ v) (q10_1 _ w))))) (qimpMpH (qsyl h (qsyl (crossed_T R T γ δ) (left_one T δ v y w)))
          (qimpMpH (qput (mono_rep (fun v => .app2 R u v) (rep1_built hS _ (.right R u (Nat.le_refl _))) v y)) (of_both a n (left_next R T ident μ ν y u v w))))
    have t : QThm S (imp X (QF.and (chain R T α x) (.app2 T y x))) := qsyl q (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    QThm.mp (of_both a (qimpMpH (qcomp first next) (qsyl (qsyl t (QL.t3_26 _ _)) (q10_1 _ ν))) (left_out T μ ν y x)) (QThm.mp (qsyl t (QL.t3_27 _ _)) (absurdly _ _ _ _)))
    (qiffMp (q10_23 _ _)))
/-- So one and the same thing in the chain has R to y, since R is one-one. -/
theorem comes_back (x y : V .ind) :
    QThm S (imp (QF.and (crossed R T α β γ δ) (QF.and (chain R T α x) (.app2 T y x))) (ex fun w => QF.and (chain R T α w) (.app2 R w y))) :=
  let Q := QF.and (crossed R T α β γ δ) (QF.and (chain R T α x) (.app2 T y x))
  have exp (p q r : QF V) : QThm S (imp (imp (QF.and p q) r) (imp p (imp q r))) := QL.t3_3 p q r
  have some_ : QThm S (imp Q (reaches R α y)) := qimpMpH (qsyl (QL.t3_26 _ _) (closed_all R T γ δ)) (QThm.mp (taken_away hS R T γ δ α x y) (exp _ _ _))
  have each (u : V .ind) : QThm S (imp Q (imp (QF.and (.app1 α u) (.app2 R u y)) (QF.and (chain R T α u) (.app2 R u y)))) :=
    have m (p a r c : QF V) : QThm S (imp (imp p (imp r c)) (imp p (imp (QF.and a r) (QF.and c r)))) := byLogic% 2000
    have s (p a b c : QF V) : QThm S (imp (imp p (imp a (imp b c))) (imp p (imp b (imp a c)))) := byLogic% 2000
    have g (φ : V (Ty.pred1 .ind) → QF V) (p : QF V) : QThm S (imp (.all fun μ => imp p (φ μ)) (imp p (.all φ))) := qiffMp (q10_21 p φ)
    QThm.mp (qsyl (q10_11_21 fun μ => QThm.mp (QThm.mp (qimpMpH (qput (q10_11 fun w => q10_1 (fun φ => imp (.app1 φ w) (.app1 φ u)) μ))
        (of_both (taken_away hS R T γ δ μ x y) (q10_11_21 fun w => qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsyl (crossed_R R T γ δ) (left_one R γ w u y))) (the_one R ident μ y u))) (exp _ _ _))
          (s _ _ _ _)) (g _ _)) (m _ _ _ _)
  qimpMpH some_ (qsyl (q10_11_21 each) (q10_28 _ _))
/-- ✱73·88 with a correlation of the next higher order: `joined` correlates α with β. -/
theorem second_order_73_88 : QThm S (imp (crossed R T α β γ δ) (correlatesBy (joined R T α) α β)) :=
  let H := crossed R T α β γ δ
  have r : QThm S (imp H (correlates R α γ)) := crossed_R R T γ δ
  have t : QThm S (imp H (correlates T β δ)) := crossed_T R T γ δ
  have next (x y w : V .ind) : QThm S (imp H (imp (chain R T α x) (imp (.app2 R x y) (imp (.app2 T y w) (chain R T α w))))) := qput (chain_next R T α x y w)
  qcomp (qcomp (qcomp
    (q10_11_21 fun x => q10_11_21 fun x' => q10_11_21 fun y => qimpMpH (next x' y x) (qimpMpH (next x y x')
      (of_both (qsyl r (left_one R γ x x' y)) (qsyl t (right_one T δ y x x')) (joined_left R T α (chain R T α) ident x x' y))))
    (q10_11_21 fun x => q10_11_21 fun y => q10_11_21 fun y' =>
      of_both (qsyl r (right_one R γ x y y')) (qsyl t (left_one T δ y y' x)) (joined_right R T α (chain R T α) ident x y y')))
    (q10_11_21 fun x => of_both (qsyl r (domain_is R γ x)) (qput (chain_first R T α x)) (joined_dom R T α (chain R T α) x)))
    (q10_11_21 fun y => qimpMpH (q10_11_21 fun x => QThm.mp (QThm.mp (comes_back hS R T γ δ x y) (QL.t3_3 _ _ _)) (unpack _ _ _ _))
      (qimpMpH (q10_11_21 fun x => into R T γ δ x y) (of_both (qsyl t (domain_is T δ y)) (q10_11_21 fun x => onto R T γ δ x y) (joined_cdom R T α β (chain R T α) y))))
end
/-- Its order: with predicative R, T and α it may be a value of a second-order function (`Lvl`, PM/Pred/RealOwnOrder.lean), its apparent variables being individuals and first-order functions. -/
theorem joined_order (R T : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) (x y : V .ind) : Lvl (joined R T α x y) 2 :=
  have a {p q : QF V} (h : Lvl p 2) (k : Lvl q 2) : Lvl (QF.and p q) 2 := .neg (.or (.neg h) (.neg k))
  have m {p q : QF V} (h : Lvl p 2) (k : Lvl q 2) : Lvl (imp p q) 2 := .or (.neg h) k
  have f1 (φ : V (Ty.pred1 .ind)) (x) : Lvl (.app1 φ x) 2 := .app1 (by decide)
  have f2 (φ : V (Ty.pred2 .ind .ind)) (x y) : Lvl (.app2 φ x y) 2 := .app2 (by decide)
  have i {φ : V .ind → QF V} (h : ∀ x, Lvl (φ x) 2) : Lvl (.all φ) 2 := .all (by decide) h
  have c : Lvl (chain R T α x) 2 := .all (by decide) fun μ => m (a (i fun u => m (f1 α u) (m (.neg (.neg (i fun y => .neg (f2 T y u)))) (f1 μ u)))
    (i fun u => i fun v => i fun w => m (f1 μ u) (m (f2 R u v) (m (f2 T v w) (f1 μ w))))) (f1 μ x)
  .or (a c (f2 R x y)) (a (a (f1 α x) (.neg c)) (f2 T y x))
end
/-! ## In the two rows -/
/-- In the structure of PM/WithoutRed/Rows.lean this relation correlates all the individuals with all but b₀. -/
theorem joined_correlates (r : Reading) : Rows.holds (correlatesBy (joined (V := Rows.den r) Rows.nextRel Rows.sameRel Rows.all) Rows.all Rows.most) :=
  have c := Rows.counterexample (r := r)
  have k := PStruct.holds_correlates (M := Rows.struct r) c.signs.ident
  have h : Rows.holds (imp (crossed (V := Rows.den r) Rows.nextRel Rows.sameRel Rows.all Rows.most Rows.later Rows.most) (correlatesBy (joined Rows.nextRel Rows.sameRel Rows.all) Rows.all Rows.most)) :=
    match r with
    | .first => Rows.sound (S := sysMatrices) individualsOnly_matrices (second_order_73_88 low_matrices _ _ _ _)
    | .second => Rows.sound (S := sysWithin .individuals) (individualsOnly_within _) (second_order_73_88 (presupposes_within _).low _ _ _ _)
  (Rows.struct r).holds_imp.mp h ((Rows.struct r).holds_and.mpr ⟨(Rows.struct r).holds_and.mpr ⟨(Rows.struct r).holds_and.mpr ⟨(k _ _ _).mpr c.first, (k _ _ _).mpr c.second⟩,
    fun x => (Rows.struct r).holds_imp.mpr (c.part x)⟩, fun x => (Rows.struct r).holds_imp.mpr (c.part' x)⟩)
/-- So these two classes have there a correlation of the second order, and no predicative one. -/
theorem second_not_first (r : Reading) : Rows.holds (correlatesBy (joined (V := Rows.den r) Rows.nextRel Rows.sameRel Rows.all) Rows.all Rows.most) ∧
    ¬ Rows.holds (ex fun U : Rows.den r (Ty.pred2 .ind .ind) => correlates U Rows.all Rows.most) :=
  ⟨joined_correlates r, fun h => (Rows.struct r).holds_ex.mp h fun ⟨ρ, h⟩ =>
    Rows.no_correlation ρ ((PStruct.holds_correlates (M := Rows.struct r) (Rows.counterexample (r := r)).signs.ident _ _ _).mp h)⟩
/-- And so ✱12·11 fails at this function in every system within the bound `IndividualsOnly r`: no predicative function need agree with it. -/
theorem not_12_11_joined (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualsOnly r (Sf V)) :
    ¬ ∀ (V : Ty → Type) (R T : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)), Rep2 (Sf V) (joined R T α) := fun h =>
  let M := Rows.struct r
  have c := Rows.counterexample (r := r)
  M.holds_ex.mp (Rows.sound (hS _) (h (Rows.den r) Rows.nextRel Rows.sameRel Rows.all)) fun ⟨ρ, h⟩ => by
    have e (x y : Rows.den r .ind) : Rows.holds (joined (V := Rows.den r) Rows.nextRel Rows.sameRel Rows.all x y) ↔ Rows.holds (.app2 ρ x y) := M.holds_iff.mp (h x y)
    have ⟨t, c4⟩ := M.holds_and.mp (joined_correlates r)
    have ⟨t, c3⟩ := M.holds_and.mp t
    have ⟨c1, c2⟩ := M.holds_and.mp t
    have ex_ {f g : Rows.den r .ind → QF (Rows.den r)} (i : ∀ x, Rows.holds (f x) ↔ Rows.holds (g x)) : Rows.holds (ex f) ↔ ¬¬ ∃ x, Rows.holds (g x) :=
      M.holds_ex.trans (not_congr (not_congr (exists_congr i)))
    exact c.none ρ ⟨fun x x' y r r' => c.signs.ident.mp (M.holds_imp.mp (M.holds_imp.mp (c1 x x' y) ((e x y).mpr r)) ((e x' y).mpr r')),
      fun x y y' r r' => c.signs.ident.mp (M.holds_imp.mp (M.holds_imp.mp (c2 x y y') ((e x y).mpr r)) ((e x y').mpr r')),
      fun x => (M.holds_iff.mp (c3 x)).trans (ex_ fun y => e x y), fun y => (M.holds_iff.mp (c4 y)).trans (ex_ fun x => e x y)⟩
/-- On each of the three readings the theorem with this correlation holds. -/
theorem second_order_first_reading {V : Ty → Type} (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)) :
    QThm sysMatrices (imp (crossed R T α β γ δ) (correlatesBy (joined R T α) α β)) := second_order_73_88 low_matrices R T γ δ
theorem second_order_second_reading {V : Ty → Type} (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)) :
    QThm sysOnIndividuals (imp (crossed R T α β γ δ) (correlatesBy (joined R T α) α β)) := second_order_73_88 low_onIndividuals R T γ δ
theorem second_order_third_reading {V : Ty → Type} (w : Apparent) (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)) :
    QThm (sysWithin w) (imp (crossed R T α β γ δ) (correlatesBy (joined R T α) α β)) := second_order_73_88 (presupposes_within w).low R T γ δ
end WithoutRed
end PM

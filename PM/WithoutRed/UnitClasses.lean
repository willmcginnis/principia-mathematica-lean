import PM.WithoutRed.SchroederBernsteinSecondOrder
import PM.WithoutRed.SchroederBernsteinAssigned
/-!
  ✱73·88 where the unit classes of the members of α are predicative, without the axioms of reducibility (docs/SCHROEDER_BERNSTEIN.md).

  By ✱51·01 ι‘x is the class of what is identical with x, and by ✱13·01 "z is identical with x" has an apparent variable for predicative functions. So nothing secures, without ✱12·1, that some predicative function has the extension of ι‘x. In the structure of
  PM/WithoutRed/SchroederBernsteinSecondOrder.lean none has, for any x (`no_unit`). That is why ✱73·88 can fail there for correlations of the second order:

  - If the unit class of every member of α is predicative, then for given correlations of order n there is one of order n, for every n ≥ 2 (`order_kept_with_units`, `second_order_with_units`). The proof is that of PM/WithoutRed/SchroederBernsteinOrder.lean with one change: from a predicative class μ is taken away x itself, and not what y has T to.
  - So it is if identity is a predicative relation, as it would be if it were a primitive idea (p. 177) of which this is granted (`units_from_identity`).
  - So it is also with the pointwise reading of ✱70·11, retaining ✱20·01 for each fibre and unit class (`oneOneP`; `pointwise_order_kept`, `pointwise_second_order`). By ✱70·11 R is one-one if, for each y to which something has R, the class of what has R to y is a member of 1, and so on the other side; by ✱52·01 the members of 1 are the classes ι‘c.
    By ✱20·01 a proposition about a class says that some predicative function has the extension of that class. Therefore a relation that correlates α with β in this sense correlates them also in the sense of PM/WithoutRed/SchroederBernsteinAnyOrder.lean (`oneOne`, the pointwise condition with the extensions written out), and besides the unit class of every member of α and of β is
    predicative (`pointwise_gives`); and conversely (`gives_pointwise`). The two conditions differ in this and in nothing else.
    We write out the domains, and do not require predicative representatives for the relation or for the signs 1 and 1 → 1. So this is not the definition ✱70·01, which speaks of the images R⃗‘‘ᗡ‘R and R⃖‘‘D‘R, and by which R ∈ 1 → 1 requires a predicative relation with the extension of R; for that see PM/WithoutRed/SchroederBernsteinSigns.lean, where ✱73·88 fails at every order.
    In the structure of PM/WithoutRed/SchroederBernsteinSecondOrder.lean no relation that something has to something is one-one in this pointwise sense (`none_pointwise`), and the refutation there is one for the extensions written out only.

  The theorems on the unit classes and on the pointwise reading were found in a review of this library.
-/
namespace PM
namespace WithoutRed
open QF
local infixr:60 " ▹ " => detach
section
variable {V : Ty → Type} {S : Sys V} {a b : Ty}
/-- Some predicative function is true of what is identical with x and of nothing else: ι‘x (✱51·01) is predicative. -/
@[reducible] def unitGiven (x : V a) : QF V := ex fun φ : V (Ty.pred1 a) => .all fun z => iff (.app1 φ z) (ident z x)
/-- x is in every predicative class of the kind described -/
@[reducible] def chain1 (R : V a → V b → QF V) (T : V b → V a → QF V) (x : V a) : QF V :=
  .all fun μ : V (Ty.pred1 a) => imp (closedFor R T fun z => .app1 μ z) (.app1 μ x)
@[reducible] def joined1 (R : V a → V b → QF V) (T : V b → V a → QF V) : V a → V b → QF V := spliced R T (chain1 R T)

/-! ## Steps in ✱1 to ✱11 -/
section
variable (R : V a → V b → QF V) (T : V b → V a → QF V)
/-- μ' is what is left of μ when what is in i is taken away. -/
@[reducible] def less (μ i μ' : V (Ty.pred1 a)) : QF V := .all fun z => iff (QF.and (.app1 μ z) (.neg (.app1 i z))) (.app1 μ' z)
theorem l_keep (μ i μ' : V (Ty.pred1 a)) (E : V a → QF V) : QThm S (imp (less μ i μ') (imp (.all fun z => iff (.app1 i z) (E z)) (.all fun z => imp (.app1 μ z) (imp (.neg (E z)) (.app1 μ' z))))) := byLogic% 20000
theorem l_sub (μ i μ' : V (Ty.pred1 a)) (u : V a) : QThm S (imp (less μ i μ') (imp (.app1 μ' u) (.app1 μ u))) := byLogic% 20000
theorem l_out (μ i μ' : V (Ty.pred1 a)) (E : V a → QF V) (x : V a) : QThm S (imp (E x) (imp (less μ i μ') (imp (.all fun z => iff (.app1 i z) (E z)) (.neg (.app1 μ' x))))) := byLogic% 20000
theorem c_at (μ' : V (Ty.pred1 a)) (x : V a) (g : QF V) : QThm S (imp (chain1 R T x)
    (imp (.neg (.app1 μ' x)) (imp (imp (.neg g) (closedFor R T fun z => .app1 μ' z)) g))) := byLogic% 20000
theorem c_first (x : V a) : QThm S (imp (ex fun y => R x y) (imp (.neg (ex fun y => T y x)) (chain1 R T x))) := byLogic% 20000
theorem c_next (u w : V a) (v : V b) : QThm S (imp (chain1 R T u) (imp (R u v) (imp (T v w) (chain1 R T w)))) := byLogic% 20000
theorem c_same (x x' : V a) : QThm S (imp (.all fun μ : V (Ty.pred1 a) => imp (.app1 μ x) (.app1 μ x')) (imp (chain1 R T x) (chain1 R T x'))) := byLogic% 20000
theorem c_all (E : V a → V a → QF V) (y : V b) (u : V a) : QThm S (imp
    (.all fun μ : V (Ty.pred1 a) => imp (closedFor R T fun z => .app1 μ z) (ex fun w => QF.and (.app1 μ w) (R w y)))
    (imp (.all fun w => imp (R w y) (imp (R u y) (E w u))) (imp (.all fun μ : V (Ty.pred1 a) => .all fun w => imp (E w u) (imp (.app1 μ w) (.app1 μ u)))
      (imp (R u y) (chain1 R T u))))) := byLogic% 20000
theorem c_full (μ : V (Ty.pred1 a)) : QThm S (imp (.all fun z => .app1 μ z) (closedFor R T fun z => .app1 μ z)) := byLogic% 20000
end
/-! ## The theorem -/
section
variable (hS : Low false S) (R : V a → V b → QF V) (T : V b → V a → QF V) {α : V a → QF V} (δ : V a → QF V) {β : V b → QF V} (γ : V b → QF V)
include hS
/-- What is in the chain and has T to it from y: for every μ of the kind, some member of μ has R to y. If not, take x away from μ: what is left is predicative, because ι‘x is. -/
theorem x_taken1 (μ : V (Ty.pred1 a)) (x : V a) (y : V b) : QThm S (imp (QF.and (QF.and (crossedOf R T α δ β γ) (unitGiven x)) (QF.and (chain1 R T x) (T y x)))
    (imp (closedFor R T fun z => .app1 μ z) (ex fun w => QF.and (.app1 μ w) (R w y)))) :=
  let g := ex fun w => QF.and (.app1 μ w) (R w y)
  let P := QF.and (crossedOf R T α δ β γ) (QF.and (chain1 R T x) (T y x))
  let U (i : V (Ty.pred1 a)) : QF V := .all fun z => iff (.app1 i z) (ident z x)
  have main (i μ' : V (Ty.pred1 a)) : QThm S (imp (less μ i μ') (imp (U i) (imp P (imp (closedFor R T fun z => .app1 μ z) g)))) :=
    let Q := QF.and (QF.and (QF.and (less μ i μ') (U i)) P) (closedFor R T fun z => .app1 μ z)
    let Y := QF.and Q (.neg g)
    have k : QThm S (imp Q (closedFor R T fun z => .app1 μ z)) := QL.t3_27 _ _
    have wu : QThm S (imp Q (QF.and (less μ i μ') (U i))) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
    have w : QThm S (imp Q (less μ i μ')) := qsyl wu (QL.t3_26 _ _)
    have ui : QThm S (imp Q (U i)) := qsyl wu (QL.t3_27 _ _)
    have q : QThm S (imp Q P) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
    have c : QThm S (imp Q (crossedOf R T α δ β γ)) := qsyl q (QL.t3_26 _ _)
    have t : QThm S (imp Q (T y x)) := qsyl q (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
    have keep : QThm S (imp Q (.all fun z => imp (.app1 μ z) (imp (.neg (ident z x)) (.app1 μ' z)))) := ui ▹ w ▹ qput (l_keep μ i μ' fun z => ident z x)
    have T' := qsyl c (x_T R T δ γ)
    have R' := qsyl c (x_R R T δ γ)
    have up {p : QF V} (h : QThm S (imp Q p)) : QThm S (imp Y p) := qsyl (QL.t3_26 _ _) h
    have first : QThm S (imp Y (.all fun u => imp (ex fun y => R u y) (imp (.neg (ex fun y => T y u)) (.app1 μ' u)))) := q10_11_21 fun u =>
      up (qsyl k (qsyl (QL.t3_26 _ _) (q10_1 _ u)) ▹ qsyl T' (qsyl' (o_inv' hS T y x u) (sym_in hS u x _ _)) ▹ t ▹ keep ▹ qput (st_first R T ident (fun z => .app1 μ z) (fun z => .app1 μ' z) x u y))
    have next : QThm S (imp Y (.all fun u => .all fun v => .all fun w => imp (.app1 μ' u) (imp (R u v) (imp (T v w) (.app1 μ' w))))) :=
      q10_11_21 fun u => q10_11_21 fun v => q10_11_21 fun z =>
        up (qsyl k (qsyl (QL.t3_27 _ _) (qsyl (q10_1 _ u) (qsyl (q10_1 _ v) (q10_1 _ z))))) ▹ up (w ▹ qput (l_sub μ i μ' u)) ▹ up (qsyl R' (o_inv' hS R u v y)) ▹
          up (qsyl T' (o_one hS T v y x)) ▹ up (qsyl T' (o_inv' hS T v z x)) ▹ QL.t3_27 _ _ ▹ up t ▹ up keep ▹ qput (st_next R T ident ident (fun z => .app1 μ z) (fun z => .app1 μ' z) x u z y v)
    have cl : QThm S (imp Q (imp (.neg g) (closedFor R T fun z => .app1 μ' z))) := QThm.mp (qcomp first next) (QL.t3_3 _ _ _)
    have refl : QThm S (ident x x) := q10_11 fun _ => QL.t2_08 _
    have out : QThm S (imp Q (.neg (.app1 μ' x))) := ui ▹ w ▹ qput (QThm.mp refl (l_out μ i μ' (fun z => ident z x) x))
    have r : QThm S (imp Q g) := cl ▹ out ▹ qsyl q (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) ▹ qput (c_at R T μ' x g)
    QThm.mp (QThm.mp (QThm.mp r (QL.t3_3 _ _ _)) (QL.t3_3 _ _ _)) (QL.t3_3 _ _ _)
  have each (i : V (Ty.pred1 a)) : QThm S (imp (U i) (imp P (imp (closedFor R T fun z => .app1 μ z) g))) :=
    from_ex (rep1_built hS (fun z => QF.and (.app1 μ z) (.neg (.app1 i z))) (.neg (.or (.neg (.app1 μ)) (.neg (.neg (.app1 i)))))) (main i)
  have all : QThm S (imp (unitGiven x) (imp P (imp (closedFor R T fun z => .app1 μ z) g))) := QThm.mp (q10_11 each) (qiffMp (q10_23 _ _))
  have shuffle (p u r q : QF V) : QThm S (imp (imp u (imp (QF.and p r) q)) (imp (QF.and (QF.and p u) r) q)) := byLogic% 2000
  QThm.mp all (shuffle _ _ _ _)
theorem x_back1 (x : V a) (y : V b) : QThm S (imp (QF.and (QF.and (crossedOf R T α δ β γ) (unitGiven x)) (QF.and (chain1 R T x) (T y x))) (ex fun w => QF.and (chain1 R T w) (R w y))) :=
  let Q := QF.and (QF.and (crossedOf R T α δ β γ) (unitGiven x)) (QF.and (chain1 R T x) (T y x))
  have tt : QThm S (ex fun μ : V (Ty.pred1 a) => .all fun z => .app1 μ z) :=
    have l (μ : V (Ty.pred1 a)) : QThm S (imp (fiff (fun _ => WithoutRed.T) fun z => .app1 μ z) (.all fun z => .app1 μ z)) := byLogic% 2000
    QThm.mp (rep1_built hS (fun _ => WithoutRed.T) (.const (.or (.atom (Nat.succ_pos _)) (.neg (.atom (Nat.succ_pos _)))) fun _ => .or .atom (.neg .atom))) (q10_11_28 l)
  have every : QThm S (imp Q (.all fun μ : V (Ty.pred1 a) => imp (closedFor R T fun z => .app1 μ z) (ex fun w => QF.and (.app1 μ w) (R w y)))) :=
    q10_11_21 fun μ => x_taken1 hS R T δ γ μ x y
  have some_ : QThm S (imp Q (ex fun w => R w y)) := from_ex_imp tt fun μ =>
    have l (f g : V a → QF V) : QThm S (imp (ex fun w => QF.and (f w) (g w)) (ex g)) := byLogic% 2000
    have m (q p c r : QF V) : QThm S (imp (imp q (imp c r)) (imp (imp p c) (imp q (imp p r)))) := byLogic% 2000
    QThm.mp (c_full R T μ) (QThm.mp (qsyl every (qsyl (q10_1 _ μ) (QThm.mp (l (fun w => .app1 μ w) fun w => R w y) (QL.t2_05 _ _ _)))) (m _ _ _ _))
  have same (μ : V (Ty.pred1 a)) (z w : V a) : QThm S (imp (ident z w) (imp (.app1 μ z) (.app1 μ w))) := byLogic% 2000
  have each : QThm S (imp Q (.all fun u => imp (R u y) (chain1 R T u))) := q10_11_21 fun u =>
    qput (q10_11 fun μ => q10_11 fun w => same μ w u) ▹ q10_11_21 (fun w => qsyl (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (x_R R T δ γ)) (o_one hS R w u y)) ▹ every ▹ qput (c_all R T ident y u)
  have l (f g : V a → QF V) : QThm S (imp (ex g) (imp (.all fun u => imp (g u) (f u)) (ex fun w => QF.and (f w) (g w)))) := byLogic% 2000
  each ▹ some_ ▹ qput (l (chain1 R T) fun w => R w y)
/-- If the unit class of every member of α is predicative, the relation made with the chain of predicative classes correlates α with β. R and T are any functions. -/
theorem with_units : QThm S (imp (QF.and (crossedOf R T α δ β γ) (.all fun x => imp (α x) (unitGiven x))) (oneOne (joined1 R T) α β)) :=
  let X := QF.and (crossedOf R T α δ β γ) (.all fun x => imp (α x) (unitGiven x))
  have cr : QThm S (imp X (crossedOf R T α δ β γ)) := QL.t3_26 _ _
  have r := qsyl cr (x_R (S := S) R T (α := α) (β := β) δ γ)
  have t := qsyl cr (x_T (S := S) R T (α := α) (β := β) δ γ)
  have same1 (μ : V (Ty.pred1 a)) (z w : V a) : QThm S (imp (ident z w) (imp (.app1 μ z) (.app1 μ w))) := byLogic% 2000
  have same (x x' : V a) : QThm S (imp (ident x x') (imp (chain1 R T x) (chain1 R T x'))) := qsyl (q10_11_21 fun μ => same1 μ x x') (c_same R T x x')
  have back (x : V a) (y : V b) : QThm S (imp X (imp (chain1 R T x) (imp (T y x) (ex fun w => QF.and (chain1 R T w) (R w y))))) :=
    have m (c u a ch ty d g ey : QF V) : QThm S (imp (imp (QF.and (QF.and c u) (QF.and ch ty)) g) (imp (imp c (iff d ey)) (imp (imp ty ey) (imp (imp c (imp d a)) (imp (QF.and c (imp a u)) (imp ch (imp ty g))))))) := byLogic% 4000
    have h1 := x_back1 hS R T (α := α) (β := β) δ γ x y
    have h2 : QThm S (imp (crossedOf R T α δ β γ) (iff (δ x) (ex fun y => T y x))) := qsyl (x_T R T δ γ) (o_cdom T x)
    have h3 : QThm S (imp (crossedOf R T α δ β γ) (imp (δ x) (α x))) := qsyl (QL.t3_27 _ _) (q10_1 _ x)
    have h4 := QThm.mp h3 (QThm.mp (q10_24 (fun y => T y x) y) (QThm.mp h2 (QThm.mp h1 (m _ _ _ _ _ _ _ _))))
    have only : QThm S (imp X (QF.and (crossedOf R T α δ β γ) (imp (α x) (unitGiven x)))) := qcomp cr (qsyl (QL.t3_27 _ _) (q10_1 _ x))
    qsyl only h4
  o_intro hS (joined1 R T)
    (fun x x' y => qput (c_next R T x' x y) ▹ qput (c_next R T x x' y) ▹ qsyl t (o_one' hS T y x x') ▹ qsyl r (o_one hS R x x' y) ▹ qput (st_left R T ident (chain1 R T) x x' y))
    (fun x x' y => QThm.mp (
      let H := QF.and X (ident x x')
      have e : QThm S (imp H (ident x x')) := QL.t3_27 _ _
      have e' : QThm S (imp H (ident x' x)) := qsyl e (ident_sym hS x x')
      have h : QThm S (imp H X) := QL.t3_26 _ _
      (e' ▹ qput (same x' x)) ▹ (e ▹ qput (same x x')) ▹ (e ▹ qsyl h (qsyl t (o_inv' hS T y x x'))) ▹ q10_11_21 (fun y => e' ▹ qsyl h (qsyl r (o_inv hS R x' x y))) ▹
        q10_11_21 (fun y => e ▹ qsyl h (qsyl r (o_inv hS R x x' y))) ▹ qput (st_same R T (chain1 R T) x x' y)) (QL.t3_3 _ _ _))
    (fun x y y' => qsyl t (o_one hS T y y' x) ▹ qsyl r (o_one' hS R x y y') ▹ qput (st_right R T ident (chain1 R T) x y y'))
    (fun x y y' => QThm.mp (
      let H := QF.and X (ident y y')
      have e : QThm S (imp H (ident y y')) := QL.t3_27 _ _
      have h : QThm S (imp H X) := QL.t3_26 _ _
      (e ▹ qsyl h (qsyl t (o_inv hS T y y' x))) ▹ (e ▹ qsyl h (qsyl r (o_inv' hS R x y y'))) ▹ qput (st_same' R T (chain1 R T) x y y')) (QL.t3_3 _ _ _))
    (fun x => qput (c_first R T x) ▹ qsyl r (o_dom R x) ▹ qput (st_dom R T (chain1 R T) α x))
    (fun y => q10_11_21 (fun x => back x y) ▹ q10_11_21 (fun x => qsyl cr (x_into R T δ γ x y)) ▹
      q10_11_21 (fun x => qsyl cr (x_onto R T δ γ x y)) ▹ qsyl t (o_dom T y) ▹ qput (st_cdom R T (chain1 R T) β y))
end
end

/-! ## The order of the relation -/
section
variable {V : Ty → Type} {a b : Ty} {Γ : List Ty} {i j : Nat} (R : V (.fn2 a b i)) (T : V (.fn2 b a j))
def fChain1 (x : Place Γ a) : Frm V Γ := .all (Ty.pred1 a) (.imp (.and
    (.all a (.imp (.ex b (.app2 (.var R) (.place (.s .z)) (.place .z))) (.imp (.neg (.ex b (.app2 (.var T) (.place .z) (.place (.s .z))))) (.app1 (.place (.s .z)) (.place .z)))))
    (.all a (.all b (.all a (.imp (.app1 (.place (.s (.s (.s .z)))) (.place (.s (.s .z)))) (.imp (.app2 (.var R) (.place (.s (.s .z))) (.place (.s .z)))
      (.imp (.app2 (.var T) (.place (.s .z)) (.place .z)) (.app1 (.place (.s (.s (.s .z)))) (.place .z)))))))))
    (.app1 (.place .z) (.place x.s)))
/-- `joined1 R T`, for variables R and T, as a formula -/
def fJoinedU : Frm V [a, b] := .or (.and (fChain1 R T .z) (.app2 (.var R) (.place .z) (.place (.s .z))))
  (.and (.and (.ex b (.app2 (.var R) (.place (.s .z)) (.place .z))) (.neg (fChain1 R T .z))) (.app2 (.var T) (.place (.s .z)) (.place .z)))
theorem fJoinedU_den (x : V a) (y : V b) : (fJoinedU R T).den (x, y, ()) = joined1 (fun x y => .app2 R x y) (fun y x => .app2 T y x) x y := rfl
/-- Its apparent variables are for terms and for predicative classes of terms. -/
theorem fJoinedU_vars {P : Ty → Prop} (h1 : P a) (h2 : P b) (h3 : P (Ty.pred1 a)) : (fJoinedU R T).Vars P := by
  repeat' first | exact trivial | exact h1 | exact h2 | exact h3 | apply And.intro
theorem fJoinedU_applied {P : Ty → Prop} (h1 : P (.fn2 a b i)) (h2 : P (.fn2 b a j)) (h3 : P (Ty.pred1 a)) : (fJoinedU R T).Applied P := by
  repeat' first | exact trivial | exact h1 | exact h2 | exact h3 | apply And.intro
/-- The system has comprehension at the type `fn2 a b m` at least for the formulas of the order of that type. -/
def GrantsOrder (m : Nat) (S : Sys V) : Prop := S.compr = true ∧ ∀ {a b : Ty} (A : Frm V [a, b]), A.OfOrder (Ty.fn2 a b m).ord → S.style.adm2 m fun x y => A.den (x, y, ())
theorem grants_orders (m : Nat) : GrantsOrder m (sysOrdersFrm (V := V)) := ⟨rfl, fun A h => ⟨A, h, rfl⟩⟩
/-- What correlates α with β, if it is a formula of an order that the system grants, agrees with a function of that order. -/
theorem of_formula_in {S : Sys V} {m : Nat} (hS : GrantsOrder m S) (A : Frm V [a, b]) (h : A.OfOrder (Ty.fn2 a b m).ord) {X : QF V} {α : V a → QF V} {β : V b → QF V}
    (k : QThm S (imp X (oneOne (fun x y => A.den (x, y, ())) α β))) : QThm S (imp X (ex fun U : V (.fn2 a b m) => oneOne (fun x y => .app2 U x y) α β)) :=
  from_ex_imp (.compr2 (k := m) hS.1 _ (hS.2 A h)) fun U =>
    have e : QThm S (imp (QF.and X (fiff2 (fun x y => A.den (x, y, ())) fun x y => .app2 U x y)) (ex fun U : V (.fn2 a b m) => oneOne (fun x y => .app2 U x y) α β)) :=
      qsyl (qsyl (QL.t3_26 _ _) k ▹ qsyl (QL.t3_27 _ _) (agree_oneOne _ _ α β)) (q10_24 (fun U : V (.fn2 a b m) => oneOne (fun x y => .app2 U x y) α β) U)
    QThm.mp e (QL.t3_3 _ _ _)
/-- the hypothesis of ✱73·88 for the relations R and T, and: the unit class of every member of α is predicative -/
@[reducible] def crossedU (R : V a → V b → QF V) (T : V b → V a → QF V) (α δ : V a → QF V) (β γ : V b → QF V) : QF V := QF.and (crossedOf R T α δ β γ) (.all fun x => imp (α x) (unitGiven x))
/-- ✱73·88, for classes of terms of any types, where the unit classes of the members of α are predicative: if R and T are of the orders of `fn2 a b i` and `fn2 b a j`, there is a correlation of the order of `fn2 a b m`, m being at least i and j, and at least 1. So for relations between individuals, given correlations of
    order n, n ≥ 2, there is one of order n. -/
theorem order_kept_with_units {S : Sys V} (hL : Low false S) {m : Nat} (hG : GrantsOrder m S) (hi : i ≤ m) (hj : j ≤ m) (hm : 1 ≤ m) (α δ : V a → QF V) (β γ : V b → QF V) :
    QThm S (imp (crossedU (fun x y => .app2 R x y) (fun y x => .app2 T y x) α δ β γ) (ex fun U : V (.fn2 a b m) => oneOne (fun x y => .app2 U x y) α β)) :=
  have ha : a.ord ≤ max a.ord b.ord := le_max_left' _ _
  have hb : b.ord ≤ max a.ord b.ord := le_max_right' _ _
  have sw : max b.ord a.ord ≤ max a.ord b.ord := max_le' hb ha
  have one {n : Nat} (h : n ≤ max a.ord b.ord) : n < max a.ord b.ord + 1 + m := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le h) (Nat.le_add_right _ _)
  have mid : a.ord + 1 + 0 < max a.ord b.ord + 1 + m := Nat.add_le_add (Nat.add_le_add_right ha 1) hm
  of_formula_in hG (fJoinedU R T) ⟨fJoinedU_vars R T (one ha) (one hb) mid, fJoinedU_applied R T (Nat.add_le_add_left hi _) (Nat.add_le_add (Nat.add_le_add_right sw 1) hj) (Nat.le_of_lt mid)⟩ (with_units hL _ _ δ γ)
end
/-- In the system of orders, for classes of individuals and correlations of the second order: if the unit class of every member of α is predicative, there is a correlation of the second order. -/
theorem second_order_with_units {V : Ty → Type} (R T : V (.fn2 .ind .ind 1)) (α δ β γ : V .ind → QF V) : QThm sysOrdersFrm
    (imp (crossedU (fun x y => .app2 R x y) (fun y x => .app2 T y x) α δ β γ) (ex fun U : V (.fn2 .ind .ind 1) => oneOne (fun x y => .app2 U x y) α β)) :=
  order_kept_with_units R T low_orders (grants_orders 1) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) α δ β γ
/-- If identity is a predicative relation, every unit class is predicative, where matrices are granted. -/
theorem units_from_identity {V : Ty → Type} {S : Sys V} (hS : Low false S) {a : Ty} (x : V a) : QThm S (imp (ex fun I : V (Ty.pred2 a a) => .all fun z => .all fun w => iff (.app2 I z w) (ident z w)) (unitGiven x)) :=
  QThm.mp (q10_11 fun I => from_ex_imp (rep1_built hS (fun z => .app2 I z x) (.left I x (Nat.le_refl _))) fun φ =>
    have l (p q r : V a → QF V) (z : V a) : QThm S (imp (iff (p z) (q z)) (imp (iff (p z) (r z)) (iff (r z) (q z)))) := byLogic% 2000
    QThm.mp (qsyl (q10_11_21 fun z => qsyl (QL.t3_27 _ _) (q10_1 _ z) ▹ qsyl (QL.t3_26 _ _) (qsyl (q10_1 _ z) (q10_1 _ x)) ▹ qput (l (fun z => .app2 I z x) (fun z => ident z x) (fun z => .app1 φ z) z))
      (q10_24 (fun φ : V (Ty.pred1 a) => .all fun z => iff (.app1 φ z) (ident z x)) φ)) (QL.t3_3 _ _ _)) (qiffMp (q10_23 _ _))

/-! ## The pointwise reading of ✱70·11, retaining ✱20·01 for each fibre and unit class -/
section
variable {V : Ty → Type} {S : Sys V} {a b : Ty}
/-- `x̂ψx ∈ 1`, class signs being taken away by ✱20·01: (∃c) . x̂ψx = ι‘c. E stands for the identity of terms, F for that of classes. -/
@[reducible] def isUnitG (E : V a → V a → QF V) (F : V (Ty.pred1 a) → V (Ty.pred1 a) → QF V) (ψ : V a → QF V) : QF V :=
  cls ψ fun φ => ex fun c : V a => cls (fun z => E z c) fun χ => F φ χ
@[reducible] def isUnitP (ψ : V a → QF V) : QF V := isUnitG ident ident ψ
/-- U correlates α with β, by the pointwise reading of ✱70·11, retaining ✱20·01 for each fibre and unit class: if x has U to y, the class of what has U to y is a unit class, and so on the other side. By ✱20·01 a proposition about a class says that some predicative function has its extension. The domains are written out, and no predicative representative is required for U or for the signs 1 and 1 → 1. -/
@[reducible] def oneOneP (U : V a → V b → QF V) (α : V a → QF V) (β : V b → QF V) : QF V :=
  QF.and (QF.and (QF.and (.all fun x => .all fun y => imp (U x y) (isUnitP fun x' => U x' y)) (.all fun x => .all fun y => imp (U x y) (isUnitP fun y' => U x y')))
    (.all fun x => iff (α x) (ex fun y => U x y))) (.all fun y => iff (β y) (ex fun x => U x y))
section
variable (E : V a → V a → QF V) (F : V (Ty.pred1 a) → V (Ty.pred1 a) → QF V) (ψ : V a → QF V)
theorem p1 : QThm S (imp (.all fun φ : V (Ty.pred1 a) => .all fun χ : V (Ty.pred1 a) => .all fun z => imp (F φ χ) (iff (.app1 φ z) (.app1 χ z)))
    (imp (isUnitG E F ψ) (ex fun c => .all fun z => iff (ψ z) (E z c)))) := byLogic% 60000
theorem p2 (x : V a) : QThm S (imp (.all fun φ : V (Ty.pred1 a) => .all fun χ : V (Ty.pred1 a) => .all fun z => imp (F φ χ) (iff (.app1 φ z) (.app1 χ z)))
    (imp (.all fun u => .all fun v => imp (E u v) (E v u)) (imp (.all fun u => .all fun v => .all fun w => imp (E u v) (imp (E v w) (E u w)))
      (imp (isUnitG E F ψ) (imp (ψ x) (ex fun φ : V (Ty.pred1 a) => .all fun z => iff (.app1 φ z) (E z x))))))) := byLogic% 200000
theorem p3 : QThm S (imp (.all fun φ : V (Ty.pred1 a) => F φ φ) (imp (.all fun c => E c c) (imp (ex fun c => .all fun z => iff (ψ z) (E z c))
    (imp (.all fun x => imp (ψ x) (ex fun φ : V (Ty.pred1 a) => .all fun z => iff (.app1 φ z) (E z x))) (isUnitG E F ψ))))) := byLogic% 60000
end
theorem unit_to (ψ : V a → QF V) : QThm S (imp (ex fun c => .all fun z => iff (ψ z) (ident z c)) (imp (.all fun x => imp (ψ x) (unitGiven x)) (isUnitP ψ))) :=
  QThm.mp (q10_11 fun _ => q10_11 fun _ => QL.t2_08 _) (QThm.mp (q10_11 fun _ => q10_11 fun _ => QL.t2_08 _) (p3 ident ident ψ))
section
variable (hS : Low false S)
include hS
theorem pw : QThm S (.all fun φ : V (Ty.pred1 a) => .all fun χ : V (Ty.pred1 a) => .all fun z => imp (ident φ χ) (iff (.app1 φ z) (.app1 χ z))) :=
  q10_11 fun φ => q10_11 fun χ => q10_11 fun z =>
    have f (φ χ : V (Ty.pred1 a)) : QThm S (imp (ident φ χ) (imp (.app1 φ z) (.app1 χ z))) := mono_rep (fun φ : V (Ty.pred1 a) => .app1 φ z) (rep1_built hS _ (.arg1 z)) φ χ
    qcomp (f φ χ) (qsyl (ident_sym hS φ χ) (f χ φ))
theorem unit_of (ψ : V a → QF V) : QThm S (imp (isUnitP ψ) (ex fun c => .all fun z => iff (ψ z) (ident z c))) := QThm.mp (pw hS) (p1 ident ident ψ)
theorem unit_given (ψ : V a → QF V) (x : V a) : QThm S (imp (isUnitP ψ) (imp (ψ x) (unitGiven x))) := QThm.mp all_tr (QThm.mp (all_sym hS) (QThm.mp (pw hS) (p2 ident ident ψ x)))
/-- The pointwise reading implies the condition with the extensions written out, and that the unit class of each member of either class is predicative. -/
theorem pointwise_gives (U : V a → V b → QF V) (α : V a → QF V) (β : V b → QF V) : QThm S (imp (oneOneP U α β)
    (QF.and (oneOne U α β) (QF.and (.all fun x => imp (α x) (unitGiven x)) (.all fun y => imp (β y) (unitGiven y))))) :=
  have t1 : QThm S (imp (oneOneP U α β) (.all fun x => .all fun y => imp (U x y) (isUnitP fun x' => U x' y))) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
  have t2 : QThm S (imp (oneOneP U α β) (.all fun x => .all fun y => imp (U x y) (isUnitP fun y' => U x y'))) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
  have t3 : QThm S (imp (oneOneP U α β) (.all fun x => iff (α x) (ex fun y => U x y))) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have t4 : QThm S (imp (oneOneP U α β) (.all fun y => iff (β y) (ex fun x => U x y))) := QL.t3_27 _ _
  have g1 (x : V a) (y : V b) : QThm S (imp (oneOneP U α β) (imp (U x y) (isUnitP fun x' => U x' y))) := qsyl t1 (qsyl (q10_1 _ x) (q10_1 _ y))
  have g2 (x : V a) (y : V b) : QThm S (imp (oneOneP U α β) (imp (U x y) (isUnitP fun y' => U x y'))) := qsyl t2 (qsyl (q10_1 _ x) (q10_1 _ y))
  have l3 (p u q : QF V) : QThm S (imp (imp p (imp u q)) (imp (imp u p) (imp u q))) := byLogic% 2000
  have e2 {c : Ty} (f : V c → QF V) (p q : QF V) : QThm S (imp (iff p (ex f)) (imp (.all fun y => imp (f y) q) (imp p q))) := byLogic% 2000
  have u1 (x : V a) (y : V b) : QThm S (imp (oneOneP U α β) (imp (U x y) (unitGiven x))) := qsyl (g1 x y) (QThm.mp (unit_given hS (fun x' => U x' y) x) (l3 _ _ _))
  have u2 (x : V a) (y : V b) : QThm S (imp (oneOneP U α β) (imp (U x y) (unitGiven y))) := qsyl (g2 x y) (QThm.mp (unit_given hS (fun y' => U x y') y) (l3 _ _ _))
  qcomp (qcomp (qcomp (qcomp
      (q10_11_21 fun x => q10_11_21 fun y => qsyl (g1 x y) (QThm.mp (unit_of hS _) (QL.t2_05 _ _ _)))
      (q10_11_21 fun x => q10_11_21 fun y => qsyl (g2 x y) (QThm.mp (unit_of hS _) (QL.t2_05 _ _ _)))) t3) t4)
    (qcomp (q10_11_21 fun x => q10_11_21 (fun y => u1 x y) ▹ qsyl t3 (q10_1 _ x) ▹ qput (e2 (fun y => U x y) _ _))
      (q10_11_21 fun y => q10_11_21 (fun x => u2 x y) ▹ qsyl t4 (q10_1 _ y) ▹ qput (e2 (fun x => U x y) _ _)))
end
/-- And conversely. -/
theorem gives_pointwise (U : V a → V b → QF V) (α : V a → QF V) (β : V b → QF V) : QThm S (imp
    (QF.and (oneOne U α β) (QF.and (.all fun x => imp (α x) (unitGiven x)) (.all fun y => imp (β y) (unitGiven y)))) (oneOneP U α β)) :=
  let H := QF.and (oneOne U α β) (QF.and (.all fun x => imp (α x) (unitGiven x)) (.all fun y => imp (β y) (unitGiven y)))
  have o : QThm S (imp H (oneOne U α β)) := QL.t3_26 _ _
  have ua (x : V a) : QThm S (imp H (imp (α x) (unitGiven x))) := qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (q10_1 _ x))
  have ub (y : V b) : QThm S (imp H (imp (β y) (unitGiven y))) := qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (q10_1 _ y))
  have m {c : Ty} (f : V c → QF V) (y : V c) (p q : QF V) : QThm S (imp (iff p (ex f)) (imp (imp p q) (imp (f y) q))) := byLogic% 2000
  have l4 (u e w q : QF V) : QThm S (imp (imp u e) (imp w (imp (imp e (imp w q)) (imp u q)))) := byLogic% 2000
  have a1 (y : V b) : QThm S (imp H (.all fun x => imp (U x y) (unitGiven x))) := q10_11_21 fun x => ua x ▹ qsyl o (o_dom U x) ▹ qput (m (fun y => U x y) y _ _)
  have a2 (x : V a) : QThm S (imp H (.all fun y => imp (U x y) (unitGiven y))) := q10_11_21 fun y => ub y ▹ qsyl o (o_cdom U y) ▹ qput (m (fun x => U x y) x _ _)
  qcomp (qcomp (qcomp
    (q10_11_21 fun x => q10_11_21 fun y => qput (unit_to fun x' => U x' y) ▹ a1 y ▹ qsyl o (o_left U x y) ▹ qput (l4 _ _ _ _))
    (q10_11_21 fun x => q10_11_21 fun y => qput (unit_to fun y' => U x y') ▹ a2 x ▹ qsyl o (o_right U x y) ▹ qput (l4 _ _ _ _)))
    (qsyl o (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))) (qsyl o (QL.t3_27 _ _))
end
/-- the hypothesis of ✱73·88 with the pointwise reading -/
@[reducible] def crossedP {V : Ty → Type} {a b : Ty} (R : V a → V b → QF V) (T : V b → V a → QF V) (α δ : V a → QF V) (β γ : V b → QF V) : QF V :=
  QF.and (QF.and (QF.and (oneOneP R α γ) (oneOneP T β δ)) (.all fun y => imp (γ y) (β y))) (.all fun x => imp (δ x) (α x))
/-- ✱73·88 with the pointwise reading: given correlations of order n, there is one of order n, for every n ≥ 2 if the terms are individuals; for arguments of arbitrary types, counting from the greater of their orders, as in `order_kept_with_units` -/
theorem pointwise_order_kept {V : Ty → Type} {a b : Ty} {S : Sys V} (hL : Low false S) {i j m : Nat} (hG : GrantsOrder m S) (hi : i ≤ m) (hj : j ≤ m) (hm : 1 ≤ m) (R : V (.fn2 a b i)) (T : V (.fn2 b a j)) (α δ : V a → QF V) (β γ : V b → QF V) :
    QThm S (imp (crossedP (fun x y => .app2 R x y) (fun y x => .app2 T y x) α δ β γ) (ex fun U : V (.fn2 a b m) => oneOneP (fun x y => .app2 U x y) α β)) :=
  let X := crossedP (fun x y => .app2 R x y) (fun y x => .app2 T y x) α δ β γ
  have pr : QThm S (imp X _) := qsyl (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (pointwise_gives hL _ α γ)
  have pt : QThm S (imp X _) := qsyl (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (pointwise_gives hL _ β δ)
  have ua := qsyl pr (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
  have ub := qsyl pt (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
  have cr : QThm S (imp X (crossedOf (fun x y => .app2 R x y) (fun y x => .app2 T y x) α δ β γ)) :=
    qcomp (qcomp (qcomp (qsyl pr (QL.t3_26 _ _)) (qsyl pt (QL.t3_26 _ _))) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (QL.t3_27 _ _)
  have some_ := qsyl (qcomp cr ua) (order_kept_with_units R T hL hG hi hj hm α δ β γ)
  have l (f g : V (.fn2 a b m) → QF V) : QThm S (imp (ex f) (imp (.all fun u => imp (f u) (g u)) (ex g))) := byLogic% 2000
  have ap (p q r : QF V) : QThm S (imp (imp (QF.and p q) r) (imp q (imp p r))) := byLogic% 2000
  have each : QThm S (imp X (.all fun U : V (.fn2 a b m) => imp (oneOne (fun x y => .app2 U x y) α β) (oneOneP (fun x y => .app2 U x y) α β))) :=
    q10_11_21 fun U => qsyl (qcomp ua ub) (QThm.mp (gives_pointwise (fun x y => .app2 U x y) α β) (ap _ _ _))
  each ▹ some_ ▹ qput (l _ _)
/-- In the system of orders, for classes of individuals and relations of the second order: with the pointwise reading, ✱73·88 is a theorem. -/
theorem pointwise_second_order {V : Ty → Type} (R T : V (.fn2 .ind .ind 1)) (α δ β γ : V .ind → QF V) : QThm sysOrdersFrm
    (imp (crossedP (fun x y => .app2 R x y) (fun y x => .app2 T y x) α δ β γ) (ex fun U : V (.fn2 .ind .ind 1) => oneOneP (fun x y => .app2 U x y) α β)) :=
  pointwise_order_kept low_orders (grants_orders 1) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) R T α δ β γ

/-! ## The structure of PM/WithoutRed/SchroederBernsteinSecondOrder.lean -/
/-- In it no unit class is predicative, -/
theorem no_unit (x : ManyRows.Pt) : ¬ ManyRows.holds (unitGiven (V := ManyRows.den) (a := .ind) x) := fun h =>
  ManyRows.struct.holds_ex.mp h fun ⟨φ, h⟩ => (ManyRows.ok1 φ).1 rfl fun ⟨L, hφ⟩ => by
    let r := ManyRows.newRow L (fun m => ManyRows.mark (x.1, m)) (x.2 + 1) [x.1] .nil
    have al : ManyRows.Agree L (x.1, x.2) (r, x.2) := fun q hq =>
      (ManyRows.mark_new (L := L) (W := fun m => ManyRows.mark (x.1, m)) (l := x.2 + 1) (ex := [x.1]) (t := .nil) (m := x.2) (Nat.lt_succ_self _) hq).symm
    have hx := (ManyRows.struct.holds_iff.mp (h x)).mpr (ManyRows.holds_ident.mpr fun k => k rfl)
    have hr := (hφ x (r, x.2) (ManyRows.agree_iff.mpr al)).mp hx
    exact ManyRows.holds_ident.mp ((ManyRows.struct.holds_iff.mp (h (r, x.2))).mp hr) fun e =>
      ManyRows.newRow_new (L := L) (W := fun m => ManyRows.mark (x.1, m)) (l := x.2 + 1) (ex := [x.1]) (t := .nil)
        (by have e1 : r = x.1 := congrArg (fun p : ManyRows.Pt => p.1) e; exact (fun q (h : q = x.1) => (by rw [h]; exact .head _ : q ∈ [x.1])) _ e1)
/-- and so no relation between individuals, of any order, that something has to something is one-one by the pointwise reading. -/
theorem none_pointwise (U : ManyRows.Pt → ManyRows.Pt → QF ManyRows.den) (α β : ManyRows.Pt → QF ManyRows.den) (x y : ManyRows.Pt) (h : ManyRows.holds (U x y)) :
    ¬ ManyRows.holds (oneOneP (V := ManyRows.den) (a := .ind) (b := .ind) U α β) := fun k => by
  have k := ManyRows.struct.holds_imp.mp (ManyRows.sound (pointwise_gives (V := ManyRows.den) (a := .ind) (b := .ind) low_orders U α β)) k
  have ⟨k1, k2⟩ := ManyRows.struct.holds_and.mp k
  have ⟨k3, _⟩ := ManyRows.struct.holds_and.mp k2
  have ax : ManyRows.holds (α x) := (((ManyRows.holds_oneOne U α β).mp k1).dom x).mpr fun c => c ⟨y, h⟩
  exact no_unit x (ManyRows.struct.holds_imp.mp (k3 x) ax)
end WithoutRed
end PM

import PM.WithoutRed.SchroederBernsteinAnyOrder
import PM.WithoutRed.FormulaSigns
/-!
  The order of the correlation of ✱73·88, without the axioms of reducibility (docs/SCHROEDER_BERNSTEIN.md).

  The system. `sysOrdersFrm` is one reconstruction of the orders of the Introduction, pp. 51 to 57, with functions of one and of two arguments only. It grants, at every type of functions, predicative or not, the formulas of the order of that type (`Frm.OfOrder`): the apparent variables are of lower orders, and the functions applied in the formula, which may be real variables, of
  that order at most. "Order" is as on p. 56, and a real variable counts at its own order (p. 55). The systems of PM/WithoutRed/Presupposed.lean grant nothing at types that are not predicative, so that in them a proposition about functions of the second order says little.
  What `sysOrdersFrm` grants at predicative types includes all that those do (`presupposes_orders`). There are points on which another reconstruction may differ. F!(c, x), c being assigned, is here of the order of F! at least; PM/WithoutRed/AssignedSections.lean has two systems in which it is predicative. And that "x is identical with a" agrees with a predicative function of x is not granted;
  if it were, the third line of the table would be another (PM/WithoutRed/UnitClasses.lean).

  The table. Let α, β, γ and δ be predicative classes of individuals, and R and T two relations as ✱73·88 supposes them, both of order n, "correlation" being written out (`oneOne`). With the signs of ✱70·01 and ✱33·01·02 taken as they are defined there need be no correlation of any order (PM/WithoutRed/SchroederBernsteinSigns.lean).

  | n | correlation of order n | correlation of order n + 1 |
  |---|---|---|
  | 1 | there need be none (`first_order_fails`) | there is one (`order_raised`) |
  | 2 | there need be none (`second_order_fails_predicative`, PM/WithoutRed/SchroederBernsteinPredicativeClasses.lean); there is one if the unit classes of the members of α are predicative (`second_order_with_units`) | there is one (`order_kept`) |
  | 3 and more | there is one (`order_kept`) | |

  `order_kept` allows arbitrary argument types, counting from the greater argument order. For n = 2 and n ≥ 3 the relation is that of PM/WithoutRed/SchroederBernsteinAnyOrder.lean, written out as the formula `fJoined`. That it correlates α with β needs matrices only; that a variable of the order has it for a value needs that the system grants functions of that order. Its apparent variables are for terms, for predicative classes of terms and for predicative
  classes of such classes, and for nothing else (`fJoined_vars`). For individuals these are of orders 0, 1 and 2, so the relation is of the third order if R and T are of no higher one.
-/
namespace PM
namespace WithoutRed
open QF
local infixr:60 " ▹ " => detach
/-! ## Order, and apparent variables, of a formula written out -/
section
variable {V : Ty → Type}
/-- P holds for the type of each of its apparent variables. -/
def Frm.Vars (P : Ty → Prop) : {Γ : List Ty} → Frm V Γ → Prop
  | _, .atom _ _ => True
  | _, .app1 _ _ => True
  | _, .app2 _ _ _ => True
  | _, .neg A => A.Vars P
  | _, .or A B => A.Vars P ∧ B.Vars P
  | _, .all τ A => P τ ∧ A.Vars P
/-- P holds for the type of each function that is applied in it. -/
def Frm.Applied (P : Ty → Prop) : {Γ : List Ty} → Frm V Γ → Prop
  | _, .atom _ _ => True
  | _, @Frm.app1 _ _ a k _ _ => P (.fn1 a k)
  | _, @Frm.app2 _ _ a b k _ _ _ => P (.fn2 a b k)
  | _, .neg A => A.Applied P
  | _, .or A B => A.Applied P ∧ B.Applied P
  | _, .all _ A => A.Applied P
/-- The formula may be a value of a function of order N (Introduction, pp. 55 and 56): its apparent variables are of lower orders, and the functions applied in it, which may be real variables, of order N at most. -/
def Frm.OfOrder (N : Nat) {Γ : List Ty} (A : Frm V Γ) : Prop := A.Vars (fun τ => τ.ord < N) ∧ A.Applied fun τ => τ.ord ≤ N
theorem Frm.lvl_of {N : Nat} (h0 : 0 < N) : {Γ : List Ty} → (A : Frm V Γ) → A.OfOrder N → ∀ e, Lvl (A.den e) N
  | _, .atom _ _, _, _ => .atom h0
  | _, .app1 _ _, h, _ => .app1 h.2
  | _, .app2 _ _ _, h, _ => .app2 h.2
  | _, .neg A, h, e => .neg (lvl_of h0 A h e)
  | _, .or A B, h, e => .or (lvl_of h0 A ⟨h.1.1, h.2.1⟩ e) (lvl_of h0 B ⟨h.1.2, h.2.2⟩ e)
  | _, .all _ A, h, e => .all h.1.1 fun z => lvl_of h0 A ⟨h.1.2, h.2⟩ (z, e)

/-- What the system of orders grants: at every type of functions, predicative or not, the formulas of the order of that type. -/
def styleOrdersFrm : Style V where
  adm1 {a} k ψ := ∃ A : Frm V [a], A.OfOrder (Ty.fn1 a k).ord ∧ ψ = fun x => A.den (x, ())
  adm2 {a b} k ψ := ∃ A : Frm V [a, b], A.OfOrder (Ty.fn2 a b k).ord ∧ ψ = fun x y => A.den (x, y, ())
/-- A reconstruction of the hierarchy of functions of the Introduction, pp. 51 to 57, for functions of one and of two arguments, "order" being that of p. 56 and a real variable counting at its own order (p. 55), without ✱12·1 and ✱12·11 -/
abbrev sysOrdersFrm : Sys V := Sys.predicative styleOrdersFrm
/-- What it grants the style of the Introduction grants. -/
theorem orders_le {p : QF V} (h : QThm sysOrdersFrm p) : QThm (Sys.predicative (Style.of .lowestOrder .ownOrder)) p :=
  QThm.mono (S := sysOrdersFrm) (S' := Sys.predicative (Style.of .lowestOrder .ownOrder)) id id
    (fun _ ⟨A, h, e⟩ x => e ▸ A.lvl_of (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)) h (x, ()))
    (fun _ ⟨A, h, e⟩ x y => e ▸ A.lvl_of (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)) h (x, y, ())) h
theorem Frm.Ok.ofOrder {P : Ty → Bool} {n : Nat} (hP : ∀ τ, P τ = true → τ.ord ≤ n) : {Γ : List Ty} → (A : Frm V Γ) → A.Ok P n → A.OfOrder (n + 1)
  | _, .atom _ _, _ => ⟨trivial, trivial⟩
  | _, .app1 _ _, h => ⟨trivial, h.1⟩
  | _, .app2 _ _ _, h => ⟨trivial, h.1⟩
  | _, .neg A, h => ofOrder hP A h
  | _, .or A B, h => have h1 := ofOrder hP A h.1; have h2 := ofOrder hP B h.2; ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  | _, .all _ A, h => have h1 := ofOrder hP A h.2; ⟨⟨Nat.lt_succ_of_le (hP _ h.1), h1.1⟩, h1.2⟩
/-- All that the third reading grants, on either account of what an argument presupposes -/
theorem presupposes_orders (w : Apparent) : Presupposes w (sysOrdersFrm (V := V)) := ⟨rfl, fun _ ⟨A, h, e⟩ => ⟨A, h.ofOrder (fun _ => w.ord) A, e⟩, fun _ ⟨A, h, e⟩ => ⟨A, h.ofOrder (fun _ => w.ord2) A, e⟩⟩
theorem low_orders : Low false (sysOrdersFrm (V := V)) := (presupposes_orders .individuals).low
/-- Among functions of the first order it grants only formulas with apparent variables for individuals. -/
theorem Frm.OfOrder.ok1 : {Γ : List Ty} → (A : Frm V Γ) → A.OfOrder 1 → A.Ok (fun τ => Nat.ble τ.ord 0) 0
  | _, .atom _ _, _ => trivial
  | _, @Frm.app1 _ _ _ _ _ _, h => ⟨h.2, .inr (zero_of_ord h.2)⟩
  | _, @Frm.app2 _ _ _ _ _ _ _ _, h => ⟨h.2, .inr (zero_of_ord h.2)⟩
  | _, .neg A, h => ok1 A h
  | _, .or A B, h => ⟨ok1 A ⟨h.1.1, h.2.1⟩, ok1 B ⟨h.1.2, h.2.2⟩⟩
  | _, .all _ A, h => ⟨Nat.ble_eq_true_of_le (Nat.le_of_lt_succ h.1.1), ok1 A ⟨h.1.2, h.2⟩⟩
theorem individualsOnly_orders : IndividualsOnly .second (sysOrdersFrm (V := V)) where
  red := rfl
  one := fun _ ψ ⟨A, h, e⟩ => (individualsOnly_within .orders).one rfl ψ ⟨rfl, A, (Frm.OfOrder.ok1 A h).mono fun τ h => (congrArg (isInd τ || ·) h).trans (by cases isInd τ <;> rfl), e⟩
  two := fun _ ψ ⟨A, h, e⟩ => (individualsOnly_within .orders).two rfl ψ ⟨rfl, A, (Frm.OfOrder.ok1 A h).mono fun τ h => have k : Apparent.orders.at_ .ind τ = true := (congrArg (isInd τ || ·) h).trans (by cases isInd τ <;> rfl); (congrArg (· || Apparent.orders.at_ .ind τ) k), e⟩
  left := fun _ h => nomatch h
  right := fun _ h => nomatch h
end

/-! ## The relation, written out -/
section
variable {V : Ty → Type} {a b : Ty} {Γ : List Ty}
def fIn (κ : Place Γ (Ty.pred1 (Ty.pred1 a))) (z : Place Γ a) : Frm V Γ := .ex (Ty.pred1 a) (.and (.app1 (.place κ.s) (.place .z)) (.app1 (.place .z) (.place z.s)))
def fHer (κ : Place Γ (Ty.pred1 (Ty.pred1 a))) : Frm V Γ := .all (Ty.pred1 a) (.all (Ty.pred1 a) (.imp (.app1 (.place κ.s.s) (.place (.s .z)))
  (.imp (.all a (.imp (.app1 (.place (.s .z)) (.place .z)) (.app1 (.place (.s (.s .z))) (.place .z)))) (.app1 (.place κ.s.s) (.place .z)))))
variable {i j : Nat} (R : V (.fn2 a b i)) (T : V (.fn2 b a j))
def fClosed (κ : Place Γ (Ty.pred1 (Ty.pred1 a))) : Frm V Γ :=
  .and (.all a (.imp (.ex b (.app2 (.var R) (.place (.s .z)) (.place .z))) (.imp (.neg (.ex b (.app2 (.var T) (.place .z) (.place (.s .z))))) (fIn κ.s .z))))
    (.all a (.all b (.all a (.imp (fIn κ.s.s.s (.s (.s .z))) (.imp (.app2 (.var R) (.place (.s (.s .z))) (.place (.s .z))) (.imp (.app2 (.var T) (.place (.s .z)) (.place .z)) (fIn κ.s.s.s .z)))))))
def fChain (x : Place Γ a) : Frm V Γ := .all (Ty.pred1 (Ty.pred1 a)) (.imp (.and (fHer .z) (fClosed R T .z)) (fIn .z x.s))
/-- `joinedOf R T`, for variables R and T, as a formula -/
def fJoined : Frm V [a, b] := .or (.and (fChain R T .z) (.app2 (.var R) (.place .z) (.place (.s .z))))
  (.and (.and (.ex b (.app2 (.var R) (.place (.s .z)) (.place .z))) (.neg (fChain R T .z))) (.app2 (.var T) (.place (.s .z)) (.place .z)))
theorem fJoined_den (x : V a) (y : V b) : (fJoined R T).den (x, y, ()) = joinedOf (fun x y => .app2 R x y) (fun y x => .app2 T y x) x y := rfl
/-- Its apparent variables are of four types only: terms of the domain and of the converse domain, predicative classes μ of terms of the domain, and predicative classes κ of such classes. -/
theorem fJoined_vars {P : Ty → Prop} (h1 : P a) (h2 : P b) (h3 : P (Ty.pred1 a)) (h4 : P (Ty.pred1 (Ty.pred1 a))) : (fJoined R T).Vars P := by
  repeat' first | exact trivial | exact h1 | exact h2 | exact h3 | exact h4 | apply And.intro
theorem fJoined_applied {P : Ty → Prop} (h1 : P (.fn2 a b i)) (h2 : P (.fn2 b a j)) (h3 : P (Ty.pred1 a)) (h4 : P (Ty.pred1 (Ty.pred1 a))) : (fJoined R T).Applied P := by
  repeat' first | exact trivial | exact h1 | exact h2 | exact h3 | exact h4 | apply And.intro
end

/-! ## A correlation of the order asked for -/
section
variable {V : Ty → Type} {S : Sys V} {a b : Ty}
section
variable (U ρ : V a → V b → QF V) (E : V a → V a → QF V) (F : V b → V b → QF V) (α : V a → QF V) (β : V b → QF V)
theorem ag_left : QThm S (imp (fiff2 U ρ) (imp (.all fun x => .all fun y => imp (U x y) (ex fun c => .all fun x' => iff (U x' y) (E x' c)))
    (.all fun x => .all fun y => imp (ρ x y) (ex fun c => .all fun x' => iff (ρ x' y) (E x' c))))) := byLogic% 20000
theorem ag_right : QThm S (imp (fiff2 U ρ) (imp (.all fun x => .all fun y => imp (U x y) (ex fun c => .all fun y' => iff (U x y') (F y' c)))
    (.all fun x => .all fun y => imp (ρ x y) (ex fun c => .all fun y' => iff (ρ x y') (F y' c))))) := byLogic% 20000
theorem ag_dom : QThm S (imp (fiff2 U ρ) (imp (.all fun x => iff (α x) (ex fun y => U x y)) (.all fun x => iff (α x) (ex fun y => ρ x y)))) := byLogic% 20000
theorem ag_cdom : QThm S (imp (fiff2 U ρ) (imp (.all fun y => iff (β y) (ex fun x => U x y)) (.all fun y => iff (β y) (ex fun x => ρ x y)))) := byLogic% 20000
end
/-- A relation that agrees with one that correlates α with β does so too. -/
theorem agree_oneOne (U ρ : V a → V b → QF V) (α : V a → QF V) (β : V b → QF V) : QThm S (imp (fiff2 U ρ) (imp (oneOne U α β) (oneOne ρ α β))) :=
  QThm.mp (ag_cdom U ρ β) (QThm.mp (ag_dom U ρ α) (QThm.mp (ag_right U ρ ident) (QThm.mp (ag_left U ρ ident) (agree_four _ _ _ _ _ _ _ _ _))))
/-- What correlates α with β, if it is a formula of an order that the system grants, agrees with a function of that order, -/
theorem of_formula {m : Nat} (A : Frm V [a, b]) (h : A.OfOrder (Ty.fn2 a b m).ord) {X : QF V} {α : V a → QF V} {β : V b → QF V}
    (k : QThm sysOrdersFrm (imp X (oneOne (fun x y => A.den (x, y, ())) α β))) : QThm sysOrdersFrm (imp X (ex fun U : V (.fn2 a b m) => oneOne (fun x y => .app2 U x y) α β)) :=
  from_ex_imp (.compr2 (k := m) rfl _ ⟨A, h, rfl⟩) fun U =>
    have e : QThm sysOrdersFrm (imp (QF.and X (fiff2 (fun x y => A.den (x, y, ())) fun x y => .app2 U x y)) (ex fun U : V (.fn2 a b m) => oneOne (fun x y => .app2 U x y) α β)) :=
      qsyl (qsyl (QL.t3_26 _ _) k ▹ qsyl (QL.t3_27 _ _) (agree_oneOne _ _ α β)) (q10_24 (fun U : V (.fn2 a b m) => oneOne (fun x y => .app2 U x y) α β) U)
    QThm.mp e (QL.t3_3 _ _ _)
/-- ✱73·88, for classes of terms of any types: if R and T are of the orders of `fn2 a b i` and `fn2 b a j`, and m is at least i and j, and at least 2, there is a correlation of the order of `fn2 a b m`. So for relations between individuals
    given correlations of order n, n ≥ 3, there is one of order n, and for given ones of order 2 there is one of order 3. -/
theorem order_kept {i j m : Nat} (hi : i ≤ m) (hj : j ≤ m) (hm : 2 ≤ m) (R : V (.fn2 a b i)) (T : V (.fn2 b a j)) (α δ : V a → QF V) (β γ : V b → QF V) :
    QThm sysOrdersFrm (imp (crossedOf (fun x y => .app2 R x y) (fun y x => .app2 T y x) α δ β γ) (ex fun U : V (.fn2 a b m) => oneOne (fun x y => .app2 U x y) α β)) :=
  have ha : a.ord ≤ max a.ord b.ord := le_max_left' _ _
  have hb : b.ord ≤ max a.ord b.ord := le_max_right' _ _
  have sw : max b.ord a.ord ≤ max a.ord b.ord := max_le' hb ha
  have big : a.ord + 1 + 0 + 1 + 0 < max a.ord b.ord + 1 + m := Nat.add_le_add (Nat.add_le_add_right ha 1) hm
  have one {n : Nat} (h : n ≤ max a.ord b.ord) : n < max a.ord b.ord + 1 + m := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le h) (Nat.le_add_right _ _)
  have mid : a.ord + 1 + 0 < max a.ord b.ord + 1 + m := Nat.lt_trans (Nat.lt_succ_self _) big
  of_formula (fJoined R T) ⟨fJoined_vars R T (one ha) (one hb) mid big, fJoined_applied R T (Nat.add_le_add_left hi _) (Nat.add_le_add (Nat.add_le_add_right sw 1) hj) (Nat.le_of_lt mid) (Nat.le_of_lt big)⟩
    (any_order_73_88 low_orders _ _ δ γ)
end
/-! ## Given correlations of the first order -/
section
variable {V : Ty → Type} {S : Sys V}
/-- Where the formula U respects identity, `correlatesBy U` implies `oneOne U`. -/
theorem oneOne_of (hS : Low false S) {X : QF V} (U : V .ind → V .ind → QF V) (α β : V (Ty.pred1 .ind)) (l : ∀ y, OfPred fun x => U x y) (r : ∀ x, OfPred (U x))
    (h : QThm S (imp X (correlatesBy U α β))) : QThm S (imp X (oneOne U (fun x => .app1 α x) fun y => .app1 β y)) :=
  have l1 := qsyl h (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
  have r1 := qsyl h (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
  o_intro hS U (fun x x' y => qsyl l1 (qsyl (q10_1 _ x) (qsyl (q10_1 _ x') (q10_1 _ y)))) (fun x x' y => qput (qsyl (iff_ofPred hS (l y) x x') (QL.t3_26 _ _)))
    (fun x y y' => qsyl r1 (qsyl (q10_1 _ x) (qsyl (q10_1 _ y) (q10_1 _ y')))) (fun x y y' => qput (qsyl (iff_ofPred hS (r x) y y') (QL.t3_26 _ _)))
    (fun x => qsyl h (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (q10_1 _ x)))) (fun y => qsyl h (qsyl (QL.t3_27 _ _) (q10_1 _ y)))
/-- And conversely, for any U. -/
theorem correlatesBy_of (hS : Low false S) (U : V .ind → V .ind → QF V) (α β : V (Ty.pred1 .ind)) :
    QThm S (imp (oneOne U (fun x => .app1 α x) fun y => .app1 β y) (correlatesBy U α β)) :=
  qcomp (qcomp (qcomp (q10_11_21 fun x => q10_11_21 fun x' => q10_11_21 fun y => o_one hS U x x' y) (q10_11_21 fun x => q10_11_21 fun y => q10_11_21 fun y' => o_one' hS U x y y'))
    (q10_11_21 fun x => o_dom U x)) (q10_11_21 fun y => o_cdom U y)
/-- For predicative relations between individuals the two are equivalent. -/
theorem correlates_iff (hS : Low false S) (R : V (Ty.pred2 .ind .ind)) (α β : V (Ty.pred1 .ind)) :
    QThm S (iff (correlates R α β) (oneOne (fun x y => .app2 R x y) (fun x => .app1 α x) fun y => .app1 β y)) :=
  qiffI (oneOne_of hS _ α β (fun y => .left R y) (fun x => .right R x) (QL.t2_08 _)) (correlatesBy_of hS _ α β)
variable (R T : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind))
theorem joined_left_ofPred (y : V .ind) : OfPred fun x => joined R T α x y :=
  have a {p q : V .ind → QF V} (h : OfPred p) (k : OfPred q) : OfPred fun x => QF.and (p x) (q x) := .neg (.or (.neg h) (.neg k))
  have c : OfPred (chain R T α) := .all fun μ => .or (.const _) (.app1 μ)
  .or (a c (.left R y)) (a (a (.app1 α) (.neg c)) (.right T y))
theorem joined_right_ofPred (x : V .ind) : OfPred fun y => joined R T α x y :=
  have a {p q : V .ind → QF V} (h : OfPred p) (k : OfPred q) : OfPred fun x => QF.and (p x) (q x) := .neg (.or (.neg h) (.neg k))
  .or (a (.const _) (.right R x)) (a (.const _) (.left T x))
/-- `joined R T α` as a formula -/
def fJoined1 : Frm V [.ind, .ind] :=
  let c {Γ : List Ty} (x : Place Γ .ind) : Frm V Γ := .all (Ty.pred1 .ind) (.imp (.and
    (.all .ind (.imp (.app1 (.var α) (.place .z)) (.imp (.neg (.ex .ind (.app2 (.var T) (.place .z) (.place (.s .z))))) (.app1 (.place (.s .z)) (.place .z)))))
    (.all .ind (.all .ind (.all .ind (.imp (.app1 (.place (.s (.s (.s .z)))) (.place (.s (.s .z)))) (.imp (.app2 (.var R) (.place (.s (.s .z))) (.place (.s .z)))
      (.imp (.app2 (.var T) (.place (.s .z)) (.place .z)) (.app1 (.place (.s (.s (.s .z)))) (.place .z)))))))))
    (.app1 (.place .z) (.place x.s)))
  .or (.and (c .z) (.app2 (.var R) (.place .z) (.place (.s .z)))) (.and (.and (.app1 (.var α) (.place .z)) (.neg (c .z))) (.app2 (.var T) (.place (.s .z)) (.place .z)))
/-- For given correlations of the first order there is one of the second. -/
theorem order_raised (β γ δ : V (Ty.pred1 .ind)) : QThm sysOrdersFrm (imp (crossed R T α β γ δ) (ex fun U : V (.fn2 .ind .ind 1) => oneOne (fun x y => .app2 U x y) (fun x => .app1 α x) fun y => .app1 β y)) :=
  of_formula (fJoined1 R T α) (by unfold fJoined1; constructor <;> repeat' first | exact trivial | exact (by decide : (1 : Nat) < 2) | exact (by decide : (0 : Nat) < 2) | exact (by decide : (1 : Nat) ≤ 2) | apply And.intro)
    (oneOne_of low_orders (joined R T α) α β (joined_left_ofPred R T α) (joined_right_ofPred R T α) (second_order_73_88 low_orders R T γ δ))
/-- But there need be none of the first order. -/
theorem first_order_fails : ¬ ∀ (V : Ty → Type) (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)), QThm (sysOrdersFrm (V := V)) (written_73_88 R T α β γ δ) :=
  fails_written .second _ fun _ => individualsOnly_orders
/-- The same with the sign sm (✱73·02), for the ✱73·88 of the library. -/
theorem first_order_fails_signs : ¬ ∀ (V : Ty → Type) (α β γ δ : V (Ty.pred1 .ind)), QThm (sysOrdersFrm (V := V)) (prop_73_88 α β γ δ) :=
  fails_73_88 .second _ fun _ => individualsOnly_orders
end
end WithoutRed
end PM

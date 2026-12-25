import PM.WithoutRed.UnitClasses
import PM.WithoutRed.Assigned
import PM.WithoutRed.CorrelationsOfEachOrder
/-!
  Two systems of orders in which F!(c, x), c being assigned, is a predicative function of x (docs/SCHROEDER_BERNSTEIN.md).

  In `sysOrdersFrm` a formula in which F! is applied is of the order of F! at least, also as a function of x alone. PM distinguishes (p. 55): "If our function contains no first-order function as apparent variable, we shall obtain a predicative function of x if we assign a value to φ!ẑ"; "but if f!(φ!ẑ, x) contains a first-order
  function as apparent variable, the assignment of a value to φ!ẑ gives us a second-order function of x". Both kinds are predicative functions of φ!ẑ and x there: p. 56 calls (ψ) . f!(φ!ẑ, ψ!ẑ, x) one. `sysOrdersFrm` grants both, and the section of neither.

  `sysOrdersAssigned` is a second reconstruction, and a restricted one: it is not what p. 55 has. Predicative binary comprehension is restricted in it to formulas with only individual apparent variables, and predicative functions applied to variable places (`Frm.Plain`); so it does not grant that (ψ) . f!(φ!ẑ, ψ!ẑ, x) is a predicative function of φ!ẑ and x. In return the sections
  F!(c, x) and F!(x, c) of every predicative letter F! are predicative functions of x, of whatever order c is (`section_left`, `section_right`). At the types that are not predicative it grants what `sysOrdersFrm` does. Neither of the two systems grants all that the other does.

  `sysOrdersAllAssigned` retains the original comprehension and grants every predicative section: it grants what `sysOrdersFrm` does, and besides F!(c, x) as a predicative function of x for every predicative F and every c. Then every unit class is predicative (`unit_given_assigned`): let F!(φ!ẑ, x) be "x is identical with a", in which φ does not occur, and assign φ. In the same way ✱12·1 holds in it for the functions of one argument, of whatever order (`red1_allAssigned`). And ✱73·88, written out, holds in it for every order: for the first by the rule on assigned functions of PM/WithoutRed/SchroederBernsteinAssigned.lean (`all_assigned_first_order`), and from the second on by the unit classes (`all_assigned_order_kept`). A system that made the distinction of p. 55, and kept the original comprehension, would have to tell the letters F! of the two kinds apart; there is none here.

  In `sysOrdersAssigned` ✱73·88 is not a theorem for correlations of the first order (`assigned_first_order_fails`; there is one of the second, `assigned_order_raised`), nor for correlations of the second order (`second_order_fails_assigned`, PM/WithoutRed/SchroederBernsteinPredicativeClasses.lean), and there is a correlation of the third (`assigned_order_kept`).
-/
namespace PM
namespace WithoutRed
open QF
local infixr:60 " ▹ " => detach
section
variable {V : Ty → Type}
/-! ## All sections -/
abbrev sysOrdersAllAssigned : Sys V := Sys.predicative ⟨fun k ψ => styleOrdersFrm.adm1 k ψ ∨ (k = 0 ∧ Assigned ψ), fun k ψ => styleOrdersFrm.adm2 k ψ⟩
theorem low_allAssigned : Low false (sysOrdersAllAssigned (V := V)) := ⟨rfl, fun ψ h => .inl (low_orders.b1 ψ h), fun ψ h => low_orders.b2 ψ h⟩
/-- some predicative class of terms -/
theorem some_class {S : Sys V} (hS : Low false S) {c : Ty} : QThm S (ex fun μ : V (Ty.pred1 c) => .all fun z => .app1 μ z) :=
  have l (μ : V (Ty.pred1 c)) : QThm S (imp (fiff (fun _ => WithoutRed.T) fun z => .app1 μ z) (.all fun z => .app1 μ z)) := byLogic% 2000
  QThm.mp (rep1_built hS (fun _ => WithoutRed.T) (.const (.or (.atom (Nat.succ_pos _)) (.neg (.atom (Nat.succ_pos _)))) fun _ => .or .atom (.neg .atom))) (q10_11_28 l)
/-- Every unit class is predicative there. -/
theorem unit_given_assigned {a : Ty} (x : V a) : QThm sysOrdersAllAssigned (unitGiven x) :=
  have big : a.ord + 1 + 0 < max (a.ord + 1 + 0) a.ord + 1 + 0 := Nat.lt_succ_of_le (le_max_left' _ _)
  have rep : Rep2 (sysOrdersAllAssigned (V := V)) fun (_ : V (Ty.pred1 a)) (z : V a) => ident z x := .compr2 (k := 0) rfl _
    ⟨.all (Ty.pred1 a) (.imp (.app1 (.place .z) (.place (.s (.s .z)))) (.app1 (.place .z) (.var x))), ⟨⟨big, trivial, trivial⟩, ⟨Nat.le_of_lt big, Nat.le_of_lt big⟩⟩, rfl⟩
  from_ex (some_class low_allAssigned (c := a)) fun c => QThm.mp (from_ex rep fun F =>
    from_ex_imp (.compr1 (k := 0) rfl (fun z => .app2 F c z) (.inr ⟨rfl, _, F, c, rfl⟩)) fun φ =>
      have l (p q r : V a → QF V) (z : V a) : QThm (sysOrdersAllAssigned (V := V)) (imp (iff (q z) (p z)) (imp (iff (p z) (r z)) (iff (r z) (q z)))) := byLogic% 2000
      QThm.mp (qsyl (q10_11_21 fun z => qsyl (QL.t3_27 _ _) (q10_1 _ z) ▹ qsyl (QL.t3_26 _ _) (qsyl (q10_1 _ c) (q10_1 _ z)) ▹ qput (l (fun z => .app2 F c z) (fun z => ident z x) (fun z => .app1 φ z) z))
        (q10_24 (fun φ : V (Ty.pred1 a) => .all fun z => iff (.app1 φ z) (ident z x)) φ)) (QL.t3_3 _ _ _)) (QL.t2_02 _ _)
/-- ✱12·1 is back in it, for functions of one argument, of whatever order: a function gx is some F!(φ!ẑ, x) in which φ does not matter. In PM/WithoutRed/Induction/Grant.lean the same is shown of the systems there (`red_of_grant`). -/
theorem red1_allAssigned {a : Ty} {i : Nat} (g : V (.fn1 a i)) : Rep1 (sysOrdersAllAssigned (V := V)) fun x => .app1 g x :=
  have big : (Ty.fn1 a i).ord ≤ max (Ty.fn1 a i).ord a.ord + 1 + 0 := Nat.le_succ_of_le (le_max_left' _ _)
  have rep : Rep2 (sysOrdersAllAssigned (V := V)) fun (_ : V (.fn1 a i)) (z : V a) => .app1 g z := .compr2 (k := 0) rfl _
    ⟨.app1 (.var g) (.place (.s .z)), ⟨trivial, big⟩, rfl⟩
  from_ex rep fun F =>
    from_ex_imp (.compr1 (k := 0) rfl (fun z => .app2 F g z) (.inr ⟨rfl, _, F, g, rfl⟩)) fun φ =>
      have l (p q r : V a → QF V) (z : V a) : QThm (sysOrdersAllAssigned (V := V)) (imp (iff (q z) (p z)) (imp (iff (p z) (r z)) (iff (q z) (r z)))) := byLogic% 2000
      QThm.mp (qsyl (q10_11_21 fun z => qsyl (QL.t3_27 _ _) (q10_1 _ z) ▹ qsyl (QL.t3_26 _ _) (qsyl (q10_1 _ g) (q10_1 _ z)) ▹ qput (l (fun z => .app2 F g z) (fun z => .app1 g z) (fun z => .app1 φ z) z))
        (q10_24 (fun φ : V (Ty.pred1 a) => fiff (fun z => .app1 g z) fun z => .app1 φ z) φ)) (QL.t3_3 _ _ _)
/-- ✱73·88 there: given correlations of order n there is one of order n, for every n ≥ 2 if the terms are individuals -/
theorem all_assigned_order_kept {a b : Ty} {i j m : Nat} (hi : i ≤ m) (hj : j ≤ m) (hm : 1 ≤ m) (R : V (.fn2 a b i)) (T : V (.fn2 b a j)) (α δ : V a → QF V) (β γ : V b → QF V) :
    QThm sysOrdersAllAssigned (imp (crossedOf (fun x y => .app2 R x y) (fun y x => .app2 T y x) α δ β γ) (ex fun U : V (.fn2 a b m) => oneOne (fun x y => .app2 U x y) α β)) :=
  qsyl (qcomp (QL.t2_08 _) (qput (q10_11 fun x => QThm.mp (unit_given_assigned x) (QL.t2_02 _ _)))) (order_kept_with_units R T low_allAssigned ⟨rfl, fun A h => ⟨A, h, rfl⟩⟩ hi hj hm α δ β γ)

/-- With the original comprehension and every predicative section granted, there is already a predicative correlation: ✱73·88, written out, is a theorem for the first order too. For the system contains that of `assigned_73_88`. -/
theorem all_assigned_first_order {V : Ty → Type} (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)) : QThm sysOrdersAllAssigned (written_73_88 R T α β γ δ) :=
  QThm.mono (S := sysWithinAssigned) (S' := sysOrdersAllAssigned) id id (fun {_ _ ψ} ⟨e, h⟩ => h.elim (fun h => .inl (by subst e; exact (presupposes_orders .presupposed).b1 ψ h)) fun h => .inr ⟨e, h⟩)
    (fun {_ _ _ ψ} ⟨e, h⟩ => by subst e; exact (presupposes_orders .presupposed).b2 ψ h) (assigned_73_88 R T α β γ δ)

/-! ## The sections of functions without apparent variables for functions -/
/-- A formula without apparent variables but for individuals. What is applied to a place is predicative; it, and what else it is applied to, may be of any order. -/
def Frm.Plain : {Γ : List Ty} → Frm V Γ → Prop
  | _, .atom _ _ => True
  | _, @Frm.app1 _ _ _ k _ x => x.IsPlace → k = 0
  | _, @Frm.app2 _ _ _ _ k _ x y => (x.IsPlace ∨ y.IsPlace) → k = 0
  | _, .neg A => A.Plain
  | _, .or A B => A.Plain ∧ B.Plain
  | _, .all τ A => τ = .ind ∧ A.Plain
def styleOrdersAssigned : Style V where
  adm1 {a} k ψ := styleOrdersFrm.adm1 k ψ ∨ (k = 0 ∧ ∃ A : Frm V [a], A.Plain ∧ ψ = fun x => A.den (x, ()))
  adm2 {a b} k ψ := (k ≠ 0 ∧ styleOrdersFrm.adm2 k ψ) ∨ (k = 0 ∧ ∃ A : Frm V [a, b], A.Plain ∧ ψ = fun x y => A.den (x, y, ()))
abbrev sysOrdersAssigned : Sys V := Sys.predicative styleOrdersAssigned
theorem Frm.Ok.plain {P : Ty → Bool} {n : Nat} (hP : ∀ τ, P τ = true → τ = .ind) : {Γ : List Ty} → (A : Frm V Γ) → A.Ok P n → A.Plain
  | _, .atom _ _, _ => trivial
  | _, .app1 _ _, h => fun i => h.2.elim (fun k => (k i).elim) id
  | _, .app2 _ _ _, h => fun i => h.2.elim (fun k => (i.elim k.1 k.2).elim) id
  | _, .neg A, h => plain hP A h
  | _, .or A B, h => ⟨plain hP A h.1, plain hP B h.2⟩
  | _, .all _ A, h => ⟨hP _ h.1, plain hP A h.2⟩
theorem individual_of {a τ : Ty} (h : Apparent.individuals.at_ a τ = true) : τ = .ind := ind_of_ord (Nat.le_trans (Apparent.individuals.ord (a := .ind) h) (Nat.le_refl 0))
/-- It grants the matrices, and apparent variables for individuals. -/
theorem presupposes_ordersAssigned : Presupposes .individuals (sysOrdersAssigned (V := V)) := ⟨rfl, fun _ ⟨A, h, e⟩ => .inr ⟨rfl, A, h.plain (fun _ => individual_of) A, e⟩,
  fun {a b} _ ⟨A, h, e⟩ => .inr ⟨rfl, A, h.plain (fun τ h => match o : Apparent.individuals.at_ a τ with
    | true => individual_of o
    | false => individual_of (a := b) (by rw [o] at h; exact h)) A, e⟩⟩
theorem low_ordersAssigned : Low false (sysOrdersAssigned (V := V)) := presupposes_ordersAssigned.low
/-- F!(c, x), c assigned, is a predicative function of x, -/
theorem section_right {a c : Ty} (F : V (Ty.pred2 c a)) (z : V c) : Rep1 (sysOrdersAssigned (V := V)) fun x => .app2 F z x := .compr1 (k := 0) rfl _ (.inr ⟨rfl, .app2 (.var F) (.var z) (.place .z), fun _ => rfl, rfl⟩)
/-- and so is F!(x, c). -/
theorem section_left {a c : Ty} (F : V (Ty.pred2 a c)) (z : V c) : Rep1 (sysOrdersAssigned (V := V)) fun x => .app2 F x z := .compr1 (k := 0) rfl _ (.inr ⟨rfl, .app2 (.var F) (.place .z) (.var z), fun _ => rfl, rfl⟩)
theorem grants_assigned {m : Nat} (hm : 1 ≤ m) : GrantsOrder m (sysOrdersAssigned (V := V)) := ⟨rfl, fun A h => .inl ⟨fun e => absurd (Nat.le_trans hm (Nat.le_of_eq e)) (by decide), A, h, rfl⟩⟩
/-- For relations between individuals, given correlations of order n, there is one of order n if n ≥ 3, and one of the third order if they are of the second. -/
theorem assigned_order_kept {i j m : Nat} (hi : i ≤ m) (hj : j ≤ m) (hm : 2 ≤ m) (R : V (.fn2 .ind .ind i)) (T : V (.fn2 .ind .ind j)) (α δ β γ : V .ind → QF V) :
    QThm sysOrdersAssigned (imp (crossedOf (fun x y => .app2 R x y) (fun y x => .app2 T y x) α δ β γ) (ex fun U : V (.fn2 .ind .ind m) => oneOne (fun x y => .app2 U x y) α β)) :=
  have two : 2 < 0 + 1 + m := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hm) (Nat.le_of_eq (Nat.add_comm m 1))
  of_formula_in (grants_assigned (Nat.le_trans (by decide) hm)) (fJoined R T) ⟨fJoined_vars R T (Nat.lt_trans (by decide) two) (Nat.lt_trans (by decide) two) (Nat.lt_trans (by decide) two) two,
    fJoined_applied R T (Nat.add_le_add_left hi _) (Nat.add_le_add_left hj _) (Nat.le_trans (by decide) (Nat.le_of_lt two)) (Nat.le_of_lt two)⟩ (any_order_73_88 low_ordersAssigned _ _ δ γ)
/-- For given correlations of the first order there is one of the second. -/
theorem assigned_order_raised (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)) : QThm sysOrdersAssigned (imp (crossed R T α β γ δ) (correlated 1 α β)) :=
  of_formula_in (grants_assigned (Nat.le_refl _)) (fJoined1 R T α) (by unfold fJoined1; constructor <;> repeat' first | exact trivial | exact (by decide : (1 : Nat) < 2) | exact (by decide : (0 : Nat) < 2) | exact (by decide : (1 : Nat) ≤ 2) | apply And.intro)
    (oneOne_of low_ordersAssigned (joined R T α) α β (joined_left_ofPred R T α) (joined_right_ofPred R T α) (second_order_73_88 low_ordersAssigned R T γ δ))
/-! Among functions of individuals it grants as predicative only formulas with apparent variables for individuals, also if a function of any order is assigned. -/
theorem term_plain {Γ : List Ty} {b : Ty} {k : Nat} (e : Vec V k → Env V Γ) : (t : Term V Γ b) → (∃ c, (fun v => t.get (e v)) = fun _ => c) ∨ t.IsPlace
  | .var c => .inl ⟨c, rfl⟩
  | .place _ => .inr trivial
theorem Frm.Plain.fi : {Γ : List Ty} → (A : Frm V Γ) → A.Plain → {k : Nat} → (e : Vec V k → Env V Γ) → (∀ {b : Ty} (i : Place Γ b), ViewV V k fun v => i.get (e v)) → Fi .first k fun v => A.den (e v)
  | _, .atom P xs, _, _, e, _ => .atom P fun v => xs.map fun t => t.get (e v)
  | _, .app1 f x, h, _, e, he => first_app1 (viewV_term he f) (viewV_term he x) ((term_plain e x).imp id h)
  | _, .app2 f x y, h, _, e, he => first_app2 (viewV_term he f) (viewV_term he x) (viewV_term he y) (match term_plain e x, term_plain e y with
    | .inr p, _ => .inr (h (.inl p))
    | _, .inr p => .inr (h (.inr p))
    | .inl c, .inl d => .inl ⟨c, d⟩)
  | _, .neg A, h, _, e, he => .neg (Plain.fi A h e he)
  | _, .or A B, h, _, e, he => .or (Plain.fi A h.1 e he) (Plain.fi B h.2 e he)
  | _, .all .ind A, h, k, e, he => .all (Plain.fi A h.2 (fun v : Vec V (k + 1) => (v.1, e v.2)) fun
      | .z => .pos .z
      | .s i => viewV_snd (he i))
  | _, .all (.fn1 _ _) _, h, _, _, _ => nomatch h.1
  | _, .all (.fn2 _ _ _) _, h, _, _, _ => nomatch h.1
theorem individualsOnly_ordersAssigned : IndividualsOnly .first (sysOrdersAssigned (V := V)) where
  red := rfl
  one := fun _ ψ h => match h with
    | .inl h => (individualsOnly_orders.one rfl ψ h).first
    | .inr ⟨_, A, hA, e⟩ => by
      subst e
      exact Frm.Plain.fi A hA (fun v : Vec V 1 => (v.1, ())) fun
        | .z => .pos .z
  two := fun _ ψ h => match h with
    | .inl h => (h.1 rfl).elim
    | .inr ⟨_, A, hA, e⟩ => by
      subst e
      exact Frm.Plain.fi A hA (fun v : Vec V 2 => (v.1, v.2.1, ())) fun
        | .z => .pos .z
        | .s .z => .pos (.s .z)
  left := fun _ _ _ _ ψ h y => match h with
    | .inl h => (h.1 rfl).elim
    | .inr ⟨_, A, hA, e⟩ => by
      subst e
      exact Frm.Plain.fi A hA (fun v : Vec V 1 => (v.1, y, ())) fun
        | .z => .pos .z
        | .s .z => .const y
  right := fun _ _ _ _ ψ h x => match h with
    | .inl h => (h.1 rfl).elim
    | .inr ⟨_, A, hA, e⟩ => by
      subst e
      exact Frm.Plain.fi A hA (fun v : Vec V 1 => (x, v.1, ())) fun
        | .z => .const x
        | .s .z => .pos .z
end
/-- For given correlations of the first order there need be none of the first: ✱73·88 for predicative classes of individuals, the correlations being written out, is not a theorem of this system; -/
theorem assigned_first_order_fails : ¬ ∀ (V : Ty → Type) (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)), QThm (sysOrdersAssigned (V := V)) (written_73_88 R T α β γ δ) := fails_written .first _ fun _ => individualsOnly_ordersAssigned
/-- nor is it with the sign sm (✱73·02), as the library states it. -/
theorem assigned_first_order_fails_signs : ¬ ∀ (V : Ty → Type) (α β γ δ : V (Ty.pred1 .ind)), QThm (sysOrdersAssigned (V := V)) (prop_73_88 α β γ δ) := fails_73_88 .first _ fun _ => individualsOnly_ordersAssigned
end WithoutRed
end PM

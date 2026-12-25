import PM.WithoutRed.SchroederBernsteinOrders
import PM.Reducibility.Extension
/-!
  ✱73·88, the Schröder-Bernstein theorem, is weaker than the axiom of reducibility (docs/SCHROEDER_BERNSTEIN.md).

  With ✱12·1 and ✱12·11 it is a theorem (`with_axiom_73_88`). Add it instead, as a further primitive proposition, to a system without them: for all classes of individuals as the library states it, with the sign sm, and for predicative classes and relations of terms of any types written out
  (`SBAx`). Then ✱12·11 does not follow (`weaker_than_12_11`). This is for each system within the bound `IndividualsOnly r` of PM/WithoutRed/Periodic.lean, and so for the three readings of "predicative" of docs/REDUCIBILITY_MAP_RELATIONS.md.
  The function at which ✱12·11 fails is (∃φ) . M!(φ!ẑ, x) . φ!y, with a variable M for a predicative function. It does not follow either if ✱12·1 is added besides (`weaker_with_12_1`): it is ✱12·11, and that for two individuals, that ✱73·88 falls short of.

  The structure. The individuals are the numbers 0, 1, 2, …. Every class of individuals is predicative. A relation between individuals is predicative if there are finitely many classes such that, whenever two individuals i and j are in the same of these classes, the relation does not change if i and j change places
  everywhere (`Inv`). For all other types every function is predicative. Identity is such a relation, and what is made of such relations by ∼, ∨ and quantifiers over individuals is one (`fi_firm`). The relation of a number to the next is none (`next_not`): among more numbers than there are combinations of the classes two are in
  the same classes.

  In this structure the correlation of PM/WithoutRed/SchroederBernsteinAnyOrder.lean agrees with a predicative one, because the chain, being a class of individuals, is predicative (`joined_given`).
-/
namespace PM
namespace WithoutRed
open QF
namespace Swaps
/-! ## Changing places -/
/-- i and j change places -/
def sw (i j x : Nat) : Nat := match Nat.decEq x i with
  | .isTrue _ => j
  | .isFalse _ => match Nat.decEq x j with
    | .isTrue _ => i
    | .isFalse _ => x
theorem sw_left (i j : Nat) : sw i j i = j := by
  unfold sw
  cases Nat.decEq i i with
  | isTrue _ => rfl
  | isFalse h => exact (h rfl).elim
theorem sw_right (i j : Nat) : sw i j j = i := by
  unfold sw
  cases Nat.decEq j i with
  | isTrue h => exact h
  | isFalse _ => cases Nat.decEq j j with
    | isTrue _ => rfl
    | isFalse h => exact (h rfl).elim
theorem sw_other {i j x : Nat} (hi : x ≠ i) (hj : x ≠ j) : sw i j x = x := by
  unfold sw
  cases Nat.decEq x i with
  | isTrue h => exact (hi h).elim
  | isFalse _ => cases Nat.decEq x j with
    | isTrue h => exact (hj h).elim
    | isFalse _ => rfl
theorem sw_sw (i j x : Nat) : sw i j (sw i j x) = x := match Nat.decEq x i with
  | .isTrue h => h ▸ (congrArg (sw x j) (sw_left x j)).trans (sw_right x j)
  | .isFalse hi => match Nat.decEq x j with
    | .isTrue h => h ▸ (congrArg (sw i x) (sw_right i x)).trans (sw_left i x)
    | .isFalse hj => (congrArg (sw i j) (sw_other hi hj)).trans (sw_other hi hj)
/-- i and j are in the same of the classes of the list. -/
def Alike (F : List (Nat → Prop)) (i j : Nat) : Prop := ∀ f, f ∈ F → (¬¬ f i ↔ ¬¬ f j)
theorem Alike.left {F G : List (Nat → Prop)} {i j : Nat} (h : Alike (F ++ G) i j) : Alike F i j := fun f m => h f (List.mem_append_left _ m)
theorem mem_right {α : Type} {a : α} : (l : List α) → {m : List α} → a ∈ m → a ∈ l ++ m
  | [], _, h => h
  | _ :: l, _, h => .tail _ (mem_right l h)
theorem Alike.right {F G : List (Nat → Prop)} {i j : Nat} (h : Alike (F ++ G) i j) : Alike G i j := fun f m => h f (mem_right F m)
theorem alike_one {F : List (Nat → Prop)} {i j : Nat} (h : Alike F i j) {f : Nat → Prop} (m : f ∈ F) (x : Nat) : ¬¬ f x ↔ ¬¬ f (sw i j x) := match Nat.decEq x i with
  | .isTrue e => by
    subst e
    rw [sw_left]
    exact h f m
  | .isFalse hi => match Nat.decEq x j with
    | .isTrue e => by
      subst e
      rw [sw_right]
      exact (h f m).symm
    | .isFalse hj => by
      rw [sw_other hi hj]
/-- For finitely many classes: R does not change if two individuals change places that are in the same of them. -/
def Inv (R : Nat → Nat → Prop) : Prop := ¬¬ ∃ F, ∀ i j, Alike F i j → ∀ x y, (¬¬ R x y ↔ ¬¬ R (sw i j x) (sw i j y))
/-- a list of numbers of which each is greater than those after it -/
def Down : List Nat → Prop
  | [] => True
  | a :: l => (∀ b, b ∈ l → b < a) ∧ Down l
/-- the list n, n − 1, …, 1 -/
def downFrom : Nat → List Nat
  | 0 => []
  | n + 1 => (n + 1) :: downFrom n
theorem of_downFrom {a : Nat} : {n : Nat} → a ∈ downFrom n → 0 < a ∧ a ≤ n
  | n + 1, h => by
    cases h with
    | head => exact ⟨Nat.succ_pos n, Nat.le_refl _⟩
    | tail _ h => exact ⟨(of_downFrom h).1, Nat.le_succ_of_le (of_downFrom h).2⟩
theorem down_downFrom : (n : Nat) → Down (downFrom n) ∧ (downFrom n).length = n
  | 0 => ⟨trivial, rfl⟩
  | n + 1 => ⟨⟨fun _ h => Nat.lt_succ_of_le (of_downFrom h).2, (down_downFrom n).1⟩, congrArg Nat.succ (down_downFrom n).2⟩
/-- the members that are in the class f, and those that are not -/
theorem parted (f : Nat → Prop) : (l : List Nat) → Down l → ¬¬ ∃ A B, A.length + B.length = l.length ∧ (Down A ∧ Down B) ∧ (∀ a, a ∈ A → a ∈ l ∧ f a) ∧ ∀ b, b ∈ B → b ∈ l ∧ ¬ f b
  | [], _ => fun k => k ⟨[], [], rfl, ⟨trivial, trivial⟩, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | c :: l, d => fun k => parted f l d.2 fun ⟨A, B, e, ⟨dA, dB⟩, hA, hB⟩ =>
    have no : ¬ f c := fun hc => k ⟨c :: A, B, (Nat.succ_add _ _).trans (congrArg Nat.succ e), ⟨⟨fun b m => d.1 b (hA b m).1, dA⟩, dB⟩, fun a m => by
      cases m with
      | head => exact ⟨.head _, hc⟩
      | tail _ m => exact ⟨.tail _ (hA a m).1, (hA a m).2⟩, fun b m => ⟨.tail _ (hB b m).1, (hB b m).2⟩⟩
    k ⟨A, c :: B, congrArg Nat.succ e, ⟨dA, ⟨fun b m => d.1 b (hB b m).1, dB⟩⟩, fun a m => ⟨.tail _ (hA a m).1, (hA a m).2⟩, fun b m => by
      cases m with
      | head => exact ⟨.head _, no⟩
      | tail _ m => exact ⟨.tail _ (hB b m).1, (hB b m).2⟩⟩
/-- Among more individuals than there are combinations of finitely many classes, two are in the same of them. -/
theorem two_alike : (F : List (Nat → Prop)) → ∃ N, ∀ l, Down l → N < l.length → ¬¬ ∃ i j, i ∈ l ∧ j ∈ l ∧ i < j ∧ Alike F i j
  | [] => ⟨1, fun l d h k => match l, d, h with
    | [], _, h => Nat.not_lt_zero _ h
    | [_], _, h => Nat.lt_irrefl _ h
    | a :: b :: _, d, _ => k ⟨b, a, .tail _ (.head _), .head _, d.1 b (.head _), fun _ h => (nomatch h)⟩⟩
  | f :: F => have ⟨N, hN⟩ := two_alike F
    ⟨N + N, fun l d h k => parted f l d fun ⟨A, B, e, ⟨dA, dB⟩, hA, hB⟩ => match Nat.lt_or_ge N A.length with
      | .inl g => hN A dA g fun ⟨i, j, mi, mj, lt, al⟩ => k ⟨i, j, (hA i mi).1, (hA j mj).1, lt, fun g m => by
          cases m with
          | head => exact ⟨fun _ k => k (hA j mj).2, fun _ k => k (hA i mi).2⟩
          | tail _ m => exact al g m⟩
      | .inr g => hN B dB (Nat.lt_of_not_le fun g' => Nat.not_lt_of_le (Nat.add_le_add g g') (e ▸ h)) fun ⟨i, j, mi, mj, lt, al⟩ => k ⟨i, j, (hB i mi).1, (hB j mj).1, lt, fun g m => by
          cases m with
          | head => exact ⟨fun h => (h (hB i mi).2).elim, fun h => (h (hB j mj).2).elim⟩
          | tail _ m => exact al g m⟩⟩
/-- The relation of a number to the next one is not of this kind. -/
theorem next_not : ¬ Inv fun x y => y = x + 1 := fun h => h fun ⟨F, h⟩ =>
  have ⟨N, hN⟩ := two_alike F
  have d := down_downFrom (N + 1)
  hN _ d.1 (Nat.lt_of_lt_of_eq (Nat.lt_succ_self N) d.2.symm) fun ⟨i, j, mi, _, lt, al⟩ => match i, (of_downFrom mi).1 with
    | p + 1, _ => by
      have k := (h (p + 1) j al p (p + 1)).mp fun k => k rfl
      rw [sw_left, sw_other (Nat.ne_of_lt (Nat.lt_succ_self p)) (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self p) lt))] at k
      exact k fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq lt e)

/-! ## The structure -/
set_option genInjectivity false in
/-- The values of a type; whether they are the individuals; and what a value becomes if two individuals change places, a function remaining what it is. -/
structure Dom where
  T : Type
  pt : Bool
  ch : Nat → Nat → T → T
def Ok (A B : Dom) (k : Nat) (f : A.T → B.T → Prop) : Prop := k = 0 → A.pt = true → B.pt = true → ¬¬ ∃ F, ∀ i j, Alike F i j → ∀ x y, (¬¬ f x y ↔ ¬¬ f (A.ch i j x) (B.ch i j y))
def dom : Ty → Dom
  | .ind => ⟨Nat, true, sw⟩
  | .fn1 a _ => ⟨(dom a).T → Prop, false, fun _ _ f => f⟩
  | .fn2 a b k => ⟨{ f : (dom a).T → (dom b).T → Prop // Ok (dom a) (dom b) k f }, false, fun _ _ f => f⟩
def struct : PStruct where
  den τ := (dom τ).T
  ap1 f x := f x
  ap2 {a b k} f x y := Subtype.val (p := Ok (dom a) (dom b) k) f x y
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
theorem ok (f : den (Ty.pred2 .ind .ind)) : Inv (struct.ap2 f) := Subtype.property (p := Ok (dom .ind) (dom .ind) 0) f rfl rfl rfl
/-- `Inv` for a formula with k places -/
def Firm {k : Nat} (φ : Vec den k → QF den) : Prop := ¬¬ ∃ F, ∀ i j, Alike F i j → ∀ v w : Vec den k, (∀ p : Pos k, p.get w = sw i j (p.get v)) → (holds (φ v) ↔ holds (φ w))
theorem firm_class {k : Nat} (f : Nat → Prop) (φ : Vec den k → QF den) (p : Pos k) (e : ∀ v, holds (φ v) ↔ ¬¬ f (p.get v)) : Firm φ :=
  fun c => c ⟨[f], fun _ _ h v w hv => (e v).trans ((alike_one h (.head _) _).trans ((hv p) ▸ (e w).symm))⟩
theorem fi_firm {r : Reading} {k : Nat} {φ : Vec den k → QF den} (h : Fi r k φ) : Firm φ := by
  induction h with
  | const p => exact fun c => c ⟨[], fun _ _ _ _ _ _ => Iff.rfl⟩
  | atom _ _ => exact fun c => c ⟨[], fun _ _ _ _ _ _ => Iff.rfl⟩
  | app1 f i => exact firm_class f _ i fun _ => Iff.rfl
  | app2 f i j => exact fun c => ok f fun ⟨F, h⟩ => c ⟨F, fun a b al v w hv => by
      show ¬¬ struct.ap2 f (i.get v) (j.get v) ↔ ¬¬ struct.ap2 f (i.get w) (j.get w)
      rw [hv i, hv j]
      exact h a b al _ _⟩
  | left f i z _ => exact firm_class (fun x => struct.ap2 f x z) _ i fun _ => Iff.rfl
  | right f z i _ => exact firm_class (fun x => struct.ap2 f z x) _ i fun _ => Iff.rfl
  | neg _ ih => exact fun c => ih fun ⟨F, h⟩ => c ⟨F, fun i j al v w hv => not_congr (h i j al v w hv)⟩
  | or _ _ ih1 ih2 => exact fun c => ih1 fun ⟨F, h⟩ => ih2 fun ⟨G, k⟩ => c ⟨F ++ G, fun i j al v w hv => not_congr (and_congr (not_congr (h i j al.left v w hv)) (not_congr (k i j al.right v w hv)))⟩
  | @all k φ _ ih => exact fun c => ih fun ⟨F, h⟩ => c ⟨F, fun i j al v w hv =>
      have put (z z' : Nat) (e : z' = sw i j z) : holds (φ (z, v)) ↔ holds (φ (z', w)) := h i j al (z, v) (z', w) fun p => match p with
        | none => e
        | some p => hv p
      ⟨fun t (z : Nat) => (put (sw i j z) z (sw_sw i j z).symm).mp (t (sw i j z)), fun t (z : Nat) => (put z (sw i j z) rfl).mpr (t (sw i j z))⟩⟩
theorem inv_of {ψ : den .ind → den .ind → QF den} (h : Firm fun v : Vec den 2 => ψ v.1 v.2.1) : Inv fun x y => holds (ψ x y) := fun c => h fun ⟨F, h⟩ => c ⟨F, fun i j al x y =>
  not_congr (not_congr (h i j al (x, y, ()) (sw i j x, sw i j y, ()) fun p => match p with
    | none => rfl
    | some none => rfl))⟩
/-- What each system within the bound grants is true there, and with it every theorem of the system. -/
theorem sound {r : Reading} {S : Sys den} (hS : IndividualsOnly r S) {p : QF den} (h : QThm S p) : holds p :=
  have nn (q : QF den) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, struct.stable q⟩
  struct.sound hS.red (fun _ => fun ψ _ => ⟨fun x => holds (ψ x), fun x => nn (ψ x)⟩)
    (fun hc => fun {a b k} ψ hψ => ⟨⟨fun x y => holds (ψ x y), fun hk ha hb => match a, b, ha, hb, ψ, hψ with
      | .ind, .ind, _, _, ψ, hψ => by subst hk; exact inv_of (fi_firm (hS.two hc ψ hψ))⟩, fun x y => nn (ψ x y)⟩) h
/-- Identity is identity. -/
theorem holds_ident : {τ : Ty} → {x y : den τ} → (holds (ident x y) ↔ ¬¬ x = y)
  | _, x, _ => ⟨fun h => struct.holds_imp.mp (h fun z => x = z) fun c => c rfl, fun h => struct.stable _ fun k => h fun h => k (h ▸ fun _ => struct.holds_imp.mpr id)⟩
instance : struct.Leibniz := ⟨holds_ident⟩

/-! ## The correlation is given -/
/-- `joinedOf R T` has the values of a predicative function. -/
theorem joined_given {a b : Ty} (R : den (Ty.pred2 a b)) (T : den (Ty.pred2 b a)) : ∃ U : den (Ty.pred2 a b), ∀ x y, holds (joinedOf (fun x y => .app2 R x y) (fun y x => .app2 T y x) x y) ↔ holds (.app2 U x y) := by
  refine ⟨⟨fun x y => holds (joinedOf (fun x y => .app2 R x y) (fun y x => .app2 T y x) x y), fun _ ha hb => ?_⟩, fun x y => ⟨fun h k => k h, struct.stable _⟩⟩
  match a, b, ha, hb, R, T with
  | .ind, .ind, _, _, R, T =>
    let C : Nat → Prop := fun x => holds (chainOf (V := den) (a := .ind) (b := .ind) (fun x y => .app2 R x y) (fun y x => .app2 T y x) x)
    let D : Nat → Prop := fun x => holds (ex fun y : den .ind => .app2 R x y)
    refine fun c => ok R fun ⟨F, hF⟩ => ok T fun ⟨G, hG⟩ => c ⟨[C, D] ++ (F ++ G), fun i j al x y => not_congr (not_congr ?_)⟩
    have an {p q p' q' : QF den} (h : holds p ↔ holds p') (k : holds q ↔ holds q') : holds (QF.and p q) ↔ holds (QF.and p' q') := struct.holds_and.trans ((and_congr h k).trans struct.holds_and.symm)
    have nn (q : QF den) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, struct.stable q⟩
    have hC := (nn _).trans ((alike_one al.left (f := C) (.head _) x).trans (nn _).symm)
    have hD := (nn _).trans ((alike_one al.left (f := D) (.tail _ (.head _)) x).trans (nn _).symm)
    exact not_congr (and_congr (not_congr (an hC (hF i j al.right.left x y))) (not_congr (an (an hD (not_congr hC)) (hG i j al.right.right y x))))
/-- ✱73·88 written out, for predicative relations and classes of terms of any types -/
@[reducible] def written {V : Ty → Type} {a b : Ty} (R : V (Ty.pred2 a b)) (T : V (Ty.pred2 b a)) (α δ : V (Ty.pred1 a)) (β γ : V (Ty.pred1 b)) : QF V :=
  imp (crossedOf (fun x y => .app2 R x y) (fun y x => .app2 T y x) (fun x => .app1 α x) (fun x => .app1 δ x) (fun y => .app1 β y) fun y => .app1 γ y)
    (ex fun U : V (Ty.pred2 a b) => oneOne (fun x y => .app2 U x y) (fun x => .app1 α x) fun y => .app1 β y)
theorem true_written {a b : Ty} (R : den (Ty.pred2 a b)) (T : den (Ty.pred2 b a)) (α δ : den (Ty.pred1 a)) (β γ : den (Ty.pred1 b)) : holds (written R T α δ β γ) :=
  struct.holds_imp.mpr fun h => struct.holds_ex.mpr fun k =>
    have ⟨U, hU⟩ := joined_given R T
    k ⟨U, struct.holds_imp.mp (struct.holds_imp.mp (sound individualsOnly_matrices (agree_oneOne (joinedOf (fun x y => .app2 R x y) fun y x => .app2 T y x) (fun x y => .app2 U x y) (fun x => .app1 α x) fun y => .app1 β y))
      fun x y => struct.holds_iff.mpr (hU x y)) (struct.holds_imp.mp (sound individualsOnly_matrices (any_order_73_88 low_matrices _ _ (fun x => .app1 δ x) fun y => .app1 γ y)) h)⟩

/-! ## ✱12·11 is false there -/
/-- M!(φ!ẑ, x) if φ is true of the next number after x and of no other -/
def nextOnly : den (Ty.pred2 (Ty.pred1 .ind) .ind) := ⟨fun (φ : Nat → Prop) (x : Nat) => ∀ y, φ y ↔ y = x + 1, fun _ h => nomatch h⟩
/-- (∃φ) . M!(φ!ẑ, x) . φ!y -/
@[reducible] def through1 {V : Ty → Type} (M : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (x y : V .ind) : QF V := ex fun φ : V (Ty.pred1 .ind) => QF.and (.app2 M φ x) (.app1 φ y)
theorem through_next (x y : Nat) : holds (through1 (V := den) nextOnly x y) ↔ ¬¬ y = x + 1 := struct.holds_ex.trans (not_congr (not_congr ⟨fun h => h, fun h => h⟩)) |>.trans
  ⟨fun h k => h fun ⟨_, h⟩ => have h := struct.holds_and.mp h; h.1 fun h1 => h.2 fun h2 => k ((h1 y).mp h2), fun h k => h fun h => k ⟨fun z : Nat => z = x + 1, struct.holds_and.mpr ⟨fun k => k fun _ => Iff.rfl, fun k => k h⟩⟩⟩
theorem false_12_11 : ¬ holds (ex fun f : den (Ty.pred2 .ind .ind) => fiff2 (through1 nextOnly) fun x y => .app2 f x y) := fun h => struct.holds_ex.mp h fun ⟨f, h⟩ =>
  next_not fun c => ok f fun ⟨F, k⟩ => c ⟨F, fun i j al x y =>
    have e (x y : Nat) : ¬¬ y = x + 1 ↔ ¬¬ struct.ap2 f x y := (through_next x y).symm.trans (struct.holds_iff.mp (h x y))
    (e x y).trans ((k i j al x y).trans (e _ _).symm)⟩

/-! ## The signs of ✱73 are given, and ✱73·88 is true as the library states it -/
open Arg (Sym)
open PStruct (Given Plain Like like_cls like_app eq_like holds_likeL holds_likeR mem_like given_app given_cls given_rel eq_app Mem Rel I K L SimSigns SimClasses)
theorem free_cls {k : Arg} (X : Sym den (.cls k)) (h : ∀ θ χ, Given k (Arg.app k θ) χ → (holds (X (Arg.app k θ)) ↔ holds (X (Arg.app k χ)))) : ∃ φ, Given (M := struct) (.cls k) X φ :=
  ⟨fun θ => holds (X (Arg.app k θ)), given_cls fun θ χ i => (h θ χ i).trans ⟨fun h k => k h, struct.stable _⟩⟩
theorem free_rel {k l : Arg} (p : Plain k ∨ Plain l) (X : Sym den (.rel k l))
    (h : ∀ θ χ η ζ, Given k (Arg.app k θ) χ → Given l (Arg.app l η) ζ → (holds (X (Arg.app k θ) (Arg.app l η)) ↔ holds (X (Arg.app k χ) (Arg.app l ζ)))) : ∃ φ, Given (M := struct) (.rel k l) X φ :=
  ⟨⟨fun θ η => holds (X (Arg.app k θ) (Arg.app l η)), fun _ ha hb => match k, l, p, ha, hb with
    | .cls _, _, _, ha, _ => nomatch ha
    | .rel _ _, _, _, ha, _ => nomatch ha
    | .ind _, .cls _, _, _, hb => nomatch hb
    | .ind _, .rel _ _, _, _, hb => nomatch hb
    | .ind _, .ind _, p, _, _ => (p.elim id id : False).elim⟩, given_rel fun θ χ η ζ i j => (h θ χ η ζ i j).trans ⟨fun h k => k h, struct.stable _⟩⟩
theorem half_rel (X : Sym den (.rel K I)) (h : ∀ θ χ (y : Nat), Given K (Arg.app K θ) χ → (holds (X (Arg.app K θ) y) ↔ holds (X (Arg.app K χ) y))) : ∃ φ, Given (M := struct) (.rel K I) X φ :=
  ⟨⟨fun θ (y : Nat) => holds (X (Arg.app K θ) y), fun _ ha _ => nomatch ha⟩, given_rel fun θ χ (y : Nat) ζ i (j : y = ζ) => j ▸ (h θ χ y i).trans ⟨fun h k => k h, struct.stable _⟩⟩
theorem sw_inj {i j x y : Nat} : x = y ↔ sw i j x = sw i j y := ⟨congrArg _, fun e => (sw_sw i j x).symm.trans ((congrArg (sw i j) e).trans (sw_sw i j y))⟩
/-- identity, as a predicative relation -/
def same : den (Ty.pred2 .ind .ind) := ⟨fun (x : Nat) (y : Nat) => x = y, fun _ _ _ c => c ⟨[], fun _ _ _ _ _ => not_congr (not_congr sw_inj)⟩⟩
theorem given_same : Given (M := struct) (.rel I I) 𝐈ₖ same := given_rel fun (x : Nat) x' (y : Nat) y' (h : x = x') (h' : y = y') => h ▸ h' ▸ holds_ident
theorem signs : SimSigns struct :=
  have domL {ρ σ : den (Ty.pred2 .ind .ind)} (h : Given (M := struct) L (Arg.app L ρ) σ) : Like (M := struct) (symDomCls (Arg.app L ρ)) (symDomCls (Arg.app L σ)) :=
    like_cls fun _ => struct.holds_ex.trans ((not_congr (not_congr (exists_congr fun _ => PStruct.holds_likeRel (like_app h) _ _))).trans struct.holds_ex.symm)
  have cdomL {ρ σ : den (Ty.pred2 .ind .ind)} (h : Given (M := struct) L (Arg.app L ρ) σ) : Like (M := struct) (symCdomCls (Arg.app L ρ)) (symCdomCls (Arg.app L σ)) :=
    like_cls fun _ => struct.holds_ex.trans ((not_congr (not_congr (exists_congr fun _ => PStruct.holds_likeRel (like_app h) _ _))).trans struct.holds_ex.symm)
  have rl (A : Sym (den) (.rel K L)) : ∃ φ, Given (M := struct) (.rel (.cls L) K) (symRelata A) φ :=
    free_rel (.inl .cls) _ fun _ _ _ _ h h' => eq_like .cls (like_app h) (like_cls fun _ => holds_likeL (like_app h') _ _)
  have wd (A : Sym (den) (.rel K L)) (α) : ∃ φ, Given (M := struct) (.cls L) (symRelCls A (Arg.app K α)) φ :=
    free_cls _ fun _ _ h => holds_likeR (like_app h) _ _
  have hr (R : Sym den (.rel I I)) : ∃ φ, Given (M := struct) (.rel K I) (symReferents R) φ :=
    half_rel _ fun _ _ _ h => eq_like .cls (like_app h) (.refl _)
  { ident := holds_ident
    same := ⟨same, given_same⟩
    dom := free_rel (.inl .cls) _ fun _ _ _ _ h h' => eq_like .cls (like_app h) (domL h')
    cdom := free_rel (.inl .cls) _ fun _ _ _ _ h h' => eq_like .cls (like_app h) (cdomL h')
    ofDom := rl _
    ofCdom := rl _
    withDom := wd _
    withCdom := wd _
    iota := hr _
    one := free_cls _ fun _ _ h => struct.holds_ex.trans ((not_congr (not_congr (exists_congr fun _ => struct.holds_ex.trans
      ((not_congr (not_congr (exists_congr fun _ => struct.holds_and.trans ((and_congr Iff.rfl (eq_like .cls (like_app h) (.refl _))).trans struct.holds_and.symm)))).trans
        struct.holds_ex.symm)))).trans struct.holds_ex.symm)
    ref := fun _ => hr _
    rela := fun _ => half_rel _ fun _ _ _ h => eq_like .cls (like_app h) (.refl _)
    refs := fun _ _ => free_cls _ fun _ _ h => struct.holds_ex.trans ((not_congr (not_congr (exists_congr fun _ => struct.holds_and.trans
      ((and_congr Iff.rfl (holds_likeL (like_app h) _ _)).trans struct.holds_and.symm)))).trans struct.holds_ex.symm)
    relas := fun _ _ => free_cls _ fun _ _ h => struct.holds_ex.trans ((not_congr (not_congr (exists_congr fun _ => struct.holds_and.trans
      ((and_congr Iff.rfl (holds_likeL (like_app h) _ _)).trans struct.holds_and.symm)))).trans struct.holds_ex.symm)
    at_ := fun ρ (y : Nat) => ⟨fun x : Nat => holds (.app2 ρ x y), fun _ => ⟨fun h => struct.stable _ h, fun h c => c h⟩⟩
    from_ := fun ρ (x : Nat) => ⟨fun y : Nat => holds (.app2 ρ x y), fun _ => ⟨fun h => struct.stable _ h, fun h c => c h⟩⟩ }
theorem rel_iff {ρ σ : den (Ty.pred2 .ind .ind)} (h : Given (M := struct) L (Arg.app L ρ) σ) (x y : Nat) : Rel (M := struct) ρ x y ↔ Rel (M := struct) σ x y :=
  h x y
theorem classes : SimClasses struct :=
  have ofL (A : Sym (den) (.rel K L)) (α : den (Ty.pred1 .ind)) {ρ σ : den (Ty.pred2 .ind .ind)} (h : Given (M := struct) L (Arg.app L ρ) σ) :
      holds (symDesc (symFn (symRelata A) (Arg.app K α)) fun μ => symMem (Arg.app L ρ) μ) ↔ holds (symDesc (symFn (symRelata A) (Arg.app K α)) fun μ => symMem (Arg.app L σ) μ) :=
    struct.holds_ex.trans ((not_congr (not_congr (exists_congr fun _ => struct.holds_and.trans ((and_congr Iff.rfl (mem_like (like_app h) _)).trans
      struct.holds_and.symm)))).trans struct.holds_ex.symm)
  have inter (X Y : Sym (den) (.cls L)) : ∃ φ, Given (M := struct) (.cls L) (symInter X Y) φ := free_cls _ fun _ _ h =>
    struct.holds_and.trans ((and_congr (mem_like (like_app h) _) (mem_like (like_app h) _)).trans struct.holds_and.symm)
  { oneOne := free_cls _ fun ρ σ h => (signs.holds_oneOne ρ).trans (Iff.trans
      (and_congr (and_congr (not_congr (not_congr (exists_congr fun _ => forall_congr' fun y => PStruct.iff_both Iff.rfl (not_congr (not_congr (exists_congr fun x => rel_iff h x y))))))
          (forall_congr' fun x => forall_congr' fun x' => forall_congr' fun y => imp_congr (rel_iff h x y) (imp_congr (rel_iff h x' y) Iff.rfl)))
        (and_congr (not_congr (not_congr (exists_congr fun _ => forall_congr' fun x => PStruct.iff_both Iff.rfl (not_congr (not_congr (exists_congr fun y => rel_iff h x y))))))
          (forall_congr' fun x => forall_congr' fun y => forall_congr' fun y' => imp_congr (rel_iff h x y) (imp_congr (rel_iff h x y') Iff.rfl))))
      (signs.holds_oneOne σ).symm)
    left := fun α => free_cls _ fun _ _ h => ofL 𝐃ₖ α h
    right := fun β => free_cls _ fun _ _ h => ofL ᗡₖ β h
    both := fun _ => inter _ _
    corr := fun _ _ => inter _ _ }
theorem given_sim : ∃ φ, Given (M := struct) (.rel K K) 𝐬𝐦ₖ φ := free_rel (.inl .cls) _ fun α α' β β' h h' => struct.holds_ex.trans
  ((not_congr (not_congr (exists_congr fun ρ => (PStruct.mem_corr signs classes α β ρ).trans (Iff.trans
    ⟨.of h h', .of (fun x => (h x).symm) fun x => (h' x).symm⟩ (PStruct.mem_corr signs classes α' β' ρ).symm)))).trans struct.holds_ex.symm)
theorem true_73_88 (α β γ δ : den (Ty.pred1 .ind)) : holds (prop_73_88 α β γ δ) :=
  have s (α β) := PStruct.holds_sim signs classes given_sim α β
  have k (R α β) := (PStruct.holds_correlates (M := struct) holds_ident R α β).symm.trans (struct.holds_iff.mp (sound individualsOnly_matrices (correlates_iff low_matrices R α β)))
  struct.holds_imp.mpr fun h => (s α β).mpr fun c => by
    have ⟨h, h4⟩ := struct.holds_and.mp h
    have ⟨h, h3⟩ := struct.holds_and.mp h
    have ⟨h1, h2⟩ := struct.holds_and.mp h
    exact (s α γ).mp h1 fun ⟨R, h1⟩ => (s β δ).mp h2 fun ⟨T, h2⟩ =>
      struct.holds_ex.mp (struct.holds_imp.mp (true_written R T α δ β γ) (struct.holds_and.mpr ⟨struct.holds_and.mpr ⟨struct.holds_and.mpr ⟨(k R α γ).mp h1, (k T β δ).mp h2⟩,
        fun x => struct.holds_imp.mpr ((PStruct.holds_sub γ β).mp h3 x)⟩, fun x => struct.holds_imp.mpr ((PStruct.holds_sub δ α).mp h4 x)⟩)) fun ⟨U, h⟩ => c ⟨U, (k U α β).mpr h⟩
end Swaps
open Swaps

/-! ## ✱73·88 as a further primitive proposition -/
/-- ✱73·88 for all predicative classes of individuals, with the sign sm; and for predicative relations and classes of terms of any types, written out -/
inductive SBAx {V : Ty → Type} : QF V → Prop where
  | printed (α β γ δ : V (Ty.pred1 .ind)) : SBAx (prop_73_88 α β γ δ)
  | written {a b : Ty} (R : V (Ty.pred2 a b)) (T : V (Ty.pred2 b a)) (α δ : V (Ty.pred1 a)) (β γ : V (Ty.pred1 b)) : SBAx (Swaps.written R T α δ β γ)
theorem true_with {r : Reading} {S : Sys den} (hS : IndividualsOnly r S) {p : QF den} (h : QThmWith S SBAx p) : holds p := by
  induction h with
  | base h => exact Swaps.sound hS h
  | ax h => cases h with
    | printed α β γ δ => exact true_73_88 α β γ δ
    | written R T α δ β γ => exact true_written R T α δ β γ
  | mp _ _ h k => exact struct.holds_imp.mp k h
  | gen _ h => exact h
/-- From ✱73·88 ✱12·11 does not follow: not at (∃φ) . M!(φ!ẑ, x) . φ!y, as a function of the individuals x and y. -/
theorem weaker_than_12_11 (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualsOnly r (Sf V)) : ¬ ∀ (V : Ty → Type) (M : V (Ty.pred2 (Ty.pred1 .ind) .ind)),
    QThmWith (Sf V) SBAx (ex fun f : V (Ty.pred2 .ind .ind) => fiff2 (through1 M) fun x y => .app2 f x y) := fun h => false_12_11 (true_with (hS _) (h den nextOnly))
/-- An instance of ✱12·1, for a function of a term of any type -/
def Red1Ax {V : Ty → Type} (p : QF V) : Prop := ∃ (a : Ty) (φ : V a → QF V), p = ex fun f : V (Ty.pred1 a) => fiff φ fun x => .app1 f x
/-- From ✱73·88 and ✱12·1 together ✱12·11 does not follow. -/
theorem weaker_with_12_1 (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualsOnly r (Sf V)) : ¬ ∀ (V : Ty → Type) (M : V (Ty.pred2 (Ty.pred1 .ind) .ind)),
    QThmWith (Sf V) (fun p => SBAx p ∨ Red1Ax p) (ex fun f : V (Ty.pred2 .ind .ind) => fiff2 (through1 M) fun x y => .app2 f x y) := fun h => false_12_11 (by
  have go {p : QF den} (h : QThmWith (Sf den) (fun p => SBAx p ∨ Red1Ax p) p) : holds p := by
    induction h with
    | base h => exact Swaps.sound (hS _) h
    | ax h => cases h with
      | inl h => exact true_with (hS _) (.ax h)
      | inr h =>
        have ⟨a, φ, e⟩ := h
        subst e
        exact struct.holds_ex.mpr fun k => k ⟨fun x => holds (φ x), fun x => struct.holds_iff.mpr ⟨fun h k => k h, struct.stable _⟩⟩
    | mp _ _ h k => exact struct.holds_imp.mp k h
    | gen _ h => exact h
  exact go (h den nextOnly))
/-- The other way about, all of it follows from the axioms of reducibility, where matrices are granted. -/
theorem from_reducibility {V : Ty → Type} {S : Sys V} [Reducibility S] (hS : Low false S) {p : QF V} (h : SBAx p) : QThm S p := by
  cases h with
  | printed α β γ δ => exact with_axiom_73_88 α β γ δ
  | @written a b R T α δ β γ =>
    exact from_ex_imp (q12_11 (joinedOf (fun x y => .app2 R x y) fun y x => .app2 T y x)) fun U =>
      have k := any_order_73_88 hS (fun x y => .app2 R x y) (fun y x => .app2 T y x) (α := fun x => .app1 α x) (β := fun y => .app1 β y) (fun x => .app1 δ x) fun y => .app1 γ y
      have e := qsyl (detach (qsyl (QL.t3_26 _ _) k) (qsyl (QL.t3_27 _ _) (agree_oneOne _ (fun x y => .app2 U x y) _ _))) (q10_24 (fun U : V (Ty.pred2 a b) => oneOne (fun x y => .app2 U x y) (fun x => .app1 α x) fun y => .app1 β y) U)
      QThm.mp e (QL.t3_3 _ _ _)
end WithoutRed
end PM

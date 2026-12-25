import PM.WithoutRed.ManyRowsCount
import PM.WithoutRed.SchroederBernsteinOrders
/-!
  The Schröder-Bernstein theorem, ✱73·88, for correlations of the second order, without the axioms of reducibility (docs/SCHROEDER_BERNSTEIN.md).

  It is not a theorem of the system of orders (`second_order_fails`; `sysOrdersFrm`, PM/WithoutRed/SchroederBernsteinOrders.lean): from relations of the second order that correlate α with a part of β, and β with a part of α, it does not follow that there is a relation of the second order that
  correlates α with β. There is then one of the third order (`order_kept`). In the structure of this file two classes have a correlation of the third order and none of the second (`third_not_second`).

  Two things should be kept in view. The classes α, β, γ and δ are here of the second order themselves; in PM/WithoutRed/SchroederBernsteinPredicativeClasses.lean they are predicative. And "correlates" is written out (`oneOne`). In this structure no unit class is predicative, and no relation that something has to something is one-one by the
  pointwise reading of ✱70·11 that retains ✱20·01 for each fibre and unit class (`no_unit`, `none_pointwise`, PM/WithoutRed/UnitClasses.lean). With that reading ✱73·88 is a theorem for relations of the second order (`pointwise_second_order`).

  The structure. The individuals are those of PM/WithoutRed/ManyRows.lean. A function of the first order is one that finitely many marks decide. One of the second order, whether of individuals or of functions of the first order, is one that does not tell apart
  what corresponds at a position, for some distance, and with finitely many individuals and marks held fast (`Ok1`, `Ok2`). Of higher order there is every function. The relation of each individual to the next in its row is so of the second order and not of the first.

  All that the system grants is true in it (`sound`). What has to be shown is that a formula of the second order, with real variables of the first and second orders and apparent variables for individuals and for functions of the first order, does not tell apart what corresponds
  (`frm_firm`): this is by the form of the formula, a quantifier over individuals dividing the distance by three, and one over functions of the first order leaving it as it is (`step`). And that a formula of the first order is decided by finitely many marks (`frm_marks`). Identity,
  by ✱13·01, is identity (`holds_ident`).

  For α take all the individuals, for β all but one, which is the first of its row. The relation to the next correlates α with a part of β, and identity β with itself.
-/
namespace PM
namespace WithoutRed
open QF
namespace ManyRows
/-! ## The structure -/
set_option genInjectivity false in
/-- The values of a type; which of them correspond at a position; and, for individuals, which are alike by J. -/
structure Dom where
  T : Type
  mat : List (Pt × Pt) → (Pt → Pt → Bool) → T → T → Prop
  lik : (Pt → Pt → Bool) → T → T → Prop
/-- A position in which each of c stands for itself, and likeness includes agreement in L. -/
structure Fits (n : Nat) (c : List Pt) (L : List Q) (M : List (Pt × Pt)) (J : Pt → Pt → Bool) : Prop where
  good : Good J
  pos : Pos n M J
  own : ∀ p, p ∈ c → (p, p) ∈ M
  marks : ∀ x x', J x x' = true → Agree L x x'
/-- What a function of order N satisfies: of the first order, that finitely many marks decide; of the second, that it does not tell apart what corresponds at a position that fits some n, c and L; of a higher one, nothing. -/
def Ok1 (A : Dom) (N : Nat) (f : A.T → Prop) : Prop := (N = 1 → ¬¬ ∃ L, ∀ x x', A.lik (agree L) x x' → (¬¬ f x ↔ ¬¬ f x')) ∧
  (N = 2 → ¬¬ ∃ n c L, ∀ M J, Fits n c L M J → ∀ x x', A.mat M J x x' → (¬¬ f x ↔ ¬¬ f x'))
def Ok2 (A B : Dom) (N : Nat) (f : A.T → B.T → Prop) : Prop := (N = 1 → ¬¬ ∃ L, ∀ x x' y y', A.lik (agree L) x x' → B.lik (agree L) y y' → (¬¬ f x y ↔ ¬¬ f x' y')) ∧
  (N = 2 → ¬¬ ∃ n c L, ∀ M J, Fits n c L M J → ∀ x x' y y', A.mat M J x x' → B.mat M J y y' → (¬¬ f x y ↔ ¬¬ f x' y'))
def vals : Ty → Dom
  | .ind => ⟨Pt, fun M _ x y => (x, y) ∈ M, fun J x y => J x y = true⟩
  | .fn1 a k => ⟨{ f : (vals a).T → Prop // Ok1 (vals a) (Ty.fn1 a k).ord f }, fun _ J f f' => ∀ x x', (vals a).lik J x x' → (¬¬ f.1 x ↔ ¬¬ f'.1 x'), fun _ _ _ => False⟩
  | .fn2 a b k => ⟨{ f : (vals a).T → (vals b).T → Prop // Ok2 (vals a) (vals b) (Ty.fn2 a b k).ord f },
      fun _ J f f' => ∀ x x' y y', (vals a).lik J x x' → (vals b).lik J y y' → (¬¬ f.1 x y ↔ ¬¬ f'.1 x' y'), fun _ _ _ => False⟩
def struct : PStruct where
  den τ := (vals τ).T
  ap1 {a k} f x := Subtype.val (p := Ok1 (vals a) (Ty.fn1 a k).ord) f x
  ap2 {a b k} f x y := Subtype.val (p := Ok2 (vals a) (vals b) (Ty.fn2 a b k).ord) f x y
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
abbrev mat (M : List (Pt × Pt)) (J : Pt → Pt → Bool) {a : Ty} (x y : den a) : Prop := (vals a).mat M J x y
theorem ok1 {a : Ty} {k : Nat} (f : den (.fn1 a k)) : Ok1 (vals a) (Ty.fn1 a k).ord (struct.ap1 f) := Subtype.property (p := Ok1 (vals a) (Ty.fn1 a k).ord) f
theorem ok2 {a b : Ty} {k : Nat} (f : den (.fn2 a b k)) : Ok2 (vals a) (vals b) (Ty.fn2 a b k).ord (struct.ap2 f) := Subtype.property (p := Ok2 (vals a) (vals b) (Ty.fn2 a b k).ord) f

/-! ## Types of order 1 at most -/
theorem fn1_low {a : Ty} {k : Nat} (h : (Ty.fn1 a k).ord ≤ 1) : a = .ind ∧ k = 0 :=
  ⟨ind_of_ord (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right _ _) h)), zero_of_ord h⟩
theorem fn2_low {a b : Ty} {k : Nat} (h : (Ty.fn2 a b k).ord ≤ 1) : a = .ind ∧ b = .ind ∧ k = 0 :=
  have m : max a.ord b.ord ≤ 0 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right _ _) h)
  ⟨ind_of_ord (Nat.le_trans (le_max_left' _ _) m), ind_of_ord (Nat.le_trans (le_max_right' _ _) m), zero_of_ord h⟩
theorem arg_low {m k N : Nat} (h : m + 1 + k ≤ N + 1) : m ≤ N := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right _ _) h)

/-! ## Positions that fit -/
section
variable {n m : Nat} {c c' : List Pt} {L L' : List Q} {M : List (Pt × Pt)} {J : Pt → Pt → Bool}
theorem Fits.left (h : Fits (n + m) (c ++ c') (L ++ L') M J) : Fits n c L M J :=
  ⟨h.good, h.pos.less (Nat.le_add_right _ _), fun p k => h.own p (app_left _ k), fun x x' j => (h.marks x x' j).less fun _ => app_left _⟩
theorem Fits.right (h : Fits (n + m) (c ++ c') (L ++ L') M J) : Fits m c' L' M J :=
  ⟨h.good, h.pos.less (Nat.le_add_left _ _), fun p k => h.own p (app_right _ k), fun x x' j => (h.marks x x' j).less fun _ => app_right _⟩
theorem Fits.symm (h : Fits n c L M J) : Fits n c L (M.map fun z => (z.2, z.1)) fun x y => J y x :=
  ⟨h.good.symm, h.pos.symm, fun p k => to_map (fun z : Pt × Pt => (z.2, z.1)) (h.own p k), fun x x' j => (h.marks x' x j).symm⟩
theorem lik_symm {a : Ty} {x y : den a} (h : (vals a).lik (fun x y => J y x) x y) : (vals a).lik J y x := match a, x, y, h with
  | .ind, _, _, h => h
theorem mat_symm : {a : Ty} → {x y : den a} → mat M J x y → mat (M.map fun z => (z.2, z.1)) (fun x y => J y x) y x
  | .ind, _, _, h => to_map (fun z : Pt × Pt => (z.2, z.1)) h
  | .fn1 _ _, _, _, h => fun x x' k => (h x' x (lik_symm k)).symm
  | .fn2 _ _ _, _, _, h => fun x x' y y' k k' => (h x' x y' y (lik_symm k) (lik_symm k')).symm
theorem lik_less {J' : Pt → Pt → Bool} (hJ : ∀ x y, J' x y = true → J x y = true) {a : Ty} {x y : den a} (h : (vals a).lik J' x y) : (vals a).lik J x y := match a, x, y, h with
  | .ind, x, y, h => hJ x y h
theorem mat_more {M' : List (Pt × Pt)} {J' : Pt → Pt → Bool} (hM : ∀ z, z ∈ M → z ∈ M') (hJ : ∀ x y, J' x y = true → J x y = true) : {a : Ty} → {x y : den a} → mat M J x y → mat M' J' x y
  | .ind, _, _, h => hM _ h
  | .fn1 _ _, _, _, h => fun x x' k => h x x' (lik_less hJ k)
  | .fn2 _ _ _, _, _, h => fun x x' y y' k k' => h x x' y y' (lik_less hJ k) (lik_less hJ k')
/-- To every value of a type of order 1 at most there is one that corresponds, at a position of a third of the distance. -/
theorem step (h : Fits (n + n + n) c L M J) : {τ : Ty} → τ.ord ≤ 1 → (z : den τ) → ¬¬ ∃ (z' : den τ) (M' : List (Pt × Pt)) (J' : Pt → Pt → Bool), Fits n c L M' J' ∧ mat M' J' z z' ∧
    (∀ w, w ∈ M → w ∈ M') ∧ ∀ x y, J' x y = true → J x y = true
  | .ind, _, x => fun k => have ⟨y, P⟩ := move h.good h.pos x; k ⟨y, (x, y) :: M, J, ⟨h.good, P, fun p m => .tail _ (h.own p m), h.marks⟩, .head _, fun _ => .tail _, fun _ _ => id⟩
  | .fn1 a i, o, f => by
    have ⟨ea, ei⟩ := fn1_low o
    subst ea
    subst ei
    intro k
    refine (ok1 f).1 rfl fun ⟨L1, hf⟩ => ?_
    have ⟨J', g, good, P, less, hg, L2, dep⟩ := move_marks h.good (h.pos.less (Nat.le_add_left _ _)) L1
    exact k ⟨⟨fun y => struct.ap1 f (g y), fun _ k => k ⟨L2, fun (y : Pt) (y' : Pt) (j : agree L2 y y' = true) => iff_of_eq (congrArg (fun z => ¬¬ struct.ap1 f z) (dep y y' (agree_iff.mp j)))⟩, fun e => absurd e (by decide)⟩, M, J',
      ⟨good, P, h.own, fun x x' j => h.marks x x' (less x x' j)⟩, fun (x : Pt) (x' : Pt) (j : J' x x' = true) => hf x (g x') (agree_iff.mpr (hg x x' j)), fun _ => id, less⟩
  | .fn2 a b i, o, f => by
    have ⟨ea, eb, ei⟩ := fn2_low o
    subst ea
    subst eb
    subst ei
    intro k
    refine (ok2 f).1 rfl fun ⟨L1, hf⟩ => ?_
    have ⟨J', g, good, P, less, hg, L2, dep⟩ := move_marks h.good (h.pos.less (Nat.le_add_left _ _)) L1
    exact k ⟨⟨fun x y => struct.ap2 f (g x) (g y), fun _ k => k ⟨L2, fun (x : Pt) (x' : Pt) (y : Pt) (y' : Pt) (j : agree L2 x x' = true) (j' : agree L2 y y' = true) =>
        iff_of_eq ((congrArg (fun z => ¬¬ struct.ap2 f z (g y)) (dep x x' (agree_iff.mp j))).trans (congrArg (fun z => ¬¬ struct.ap2 f (g x') z) (dep y y' (agree_iff.mp j'))))⟩, fun e => absurd e (by decide)⟩, M, J',
      ⟨good, P, h.own, fun x x' j => h.marks x x' (less x x' j)⟩,
      fun (x : Pt) (x' : Pt) (y : Pt) (y' : Pt) (j : J' x x' = true) (j' : J' y y' = true) => hf x (g x') y (g y') (agree_iff.mpr (hg x x' j)) (agree_iff.mpr (hg y y' j')), fun _ => id, less⟩
end

/-! ## Formulas of the second order do not tell apart what corresponds -/
section
variable {Γ : List Ty}
/-- P, at the values of the places, for every position that fits -/
def Always (P : List (Pt × Pt) → (Pt → Pt → Bool) → Env den Γ → Env den Γ → Prop) : Prop := ¬¬ ∃ n c L, ∀ M J, Fits n c L M J → ∀ v w : Env den Γ, (∀ {a : Ty} (i : Place Γ a), mat M J (i.get v) (i.get w)) → P M J v w
theorem Always.both {P P' R : List (Pt × Pt) → (Pt → Pt → Bool) → Env den Γ → Env den Γ → Prop} (h : Always P) (h' : Always P') (r : ∀ {M J v w}, Good J → Pos 0 M J → P M J v w → P' M J v w → R M J v w) : Always R :=
  fun k => h fun ⟨n, c, L, h⟩ => h' fun ⟨n', c', L', h'⟩ => k ⟨n + n', c ++ c', L ++ L', fun M J f v w e => r f.good (f.pos.less (Nat.zero_le _)) (h M J f.left v w e) (h' M J f.right v w e)⟩
def Firm (φ : Env den Γ → QF den) : Prop := Always fun _ _ v w => (holds (φ v) ↔ holds (φ w))
/-- A value of a type of order 1 at most corresponds to itself. -/
theorem own_mat : {a : Ty} → a.ord ≤ 1 → (x : den a) → ¬¬ ∃ n c L, ∀ M J, Fits n c L M J → mat M J x x
  | .ind, _, x => fun k => k ⟨0, [x], [], fun _ _ f => f.own x (.head _)⟩
  | .fn1 a i, o, f => by
    have ⟨ea, ei⟩ := fn1_low o
    subst ea
    subst ei
    exact fun k => (ok1 f).1 rfl fun ⟨L, h⟩ => k ⟨0, [], L, fun M J g (x : Pt) (x' : Pt) (j : J x x' = true) => h x x' (agree_iff.mpr (g.marks x x' j))⟩
  | .fn2 a b i, o, f => by
    have ⟨ea, eb, ei⟩ := fn2_low o
    subst ea
    subst eb
    subst ei
    exact fun k => (ok2 f).1 rfl fun ⟨L, h⟩ => k ⟨0, [], L, fun M J g (x : Pt) (x' : Pt) (y : Pt) (y' : Pt) (j : J x x' = true) (j' : J y y' = true) =>
      h x x' y y' (agree_iff.mpr (g.marks x x' j)) (agree_iff.mpr (g.marks y y' j'))⟩
theorem term_mat {a : Ty} (o : a.ord ≤ 1) : (t : Term den Γ a) → Always fun M J v w => mat M J (t.get v) (t.get w)
  | .place i => fun k => k ⟨0, [], [], fun _ _ _ _ _ e => e i⟩
  | .var x => fun k => own_mat o x fun ⟨n, c, L, h⟩ => k ⟨n, c, L, fun M J f _ _ _ => h M J f⟩
theorem place_low (hΓ : ∀ {a : Ty}, Place Γ a → a.ord ≤ 1) {a : Ty} (t : Term den Γ a) (h : a.ord = 2) : ∃ x, t = .var x := match t with
  | .place i => (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_of_eq h.symm) (hΓ i))).elim
  | .var x => ⟨x, rfl⟩
end
theorem frm_firm : {Γ : List Ty} → (∀ {a : Ty}, Place Γ a → a.ord ≤ 1) → (A : Frm den Γ) → A.OfOrder 2 → Firm A.den
  | _, _, .atom _ _, _ => fun k => k ⟨0, [], [], fun _ _ _ _ _ _ => Iff.rfl⟩
  | _, hΓ, @Frm.app1 _ _ a i f x, h => match Nat.lt_or_eq_of_le h.2 with
    | .inl o => by
      have o : (Ty.fn1 a i).ord ≤ 1 := Nat.le_of_lt_succ o
      have ⟨ea, ei⟩ := fn1_low o
      subst ea
      subst ei
      exact (term_mat o f).both (term_mat (Nat.zero_le _) x) fun _ P hf hx => hf _ _ (P.at hx)
    | .inr o => by
      have ⟨F, e⟩ := place_low hΓ f o
      subst e
      exact fun k => term_mat (arg_low h.2) x fun ⟨n, c, L, hx⟩ => (ok1 F).2 o fun ⟨n', c', L', hF⟩ => k ⟨n + n', c ++ c', L ++ L', fun M J g v w e => hF M J g.right _ _ (hx M J g.left v w e)⟩
  | _, hΓ, @Frm.app2 _ _ a b i f x y, h => match Nat.lt_or_eq_of_le h.2 with
    | .inl o => by
      have o : (Ty.fn2 a b i).ord ≤ 1 := Nat.le_of_lt_succ o
      have ⟨ea, eb, ei⟩ := fn2_low o
      subst ea
      subst eb
      subst ei
      exact (term_mat o f).both ((term_mat (Nat.zero_le _) x).both (term_mat (Nat.zero_le _) y) fun _ _ h k => And.intro h k) fun _ P hf hx => hf _ _ _ _ (P.at hx.1) (P.at hx.2)
    | .inr o => by
      have ⟨F, e⟩ := place_low hΓ f o
      subst e
      have m : max a.ord b.ord ≤ 1 := arg_low h.2
      exact fun k => ((term_mat (Nat.le_trans (le_max_left' _ _) m) x).both (term_mat (Nat.le_trans (le_max_right' _ _) m) y) fun _ _ h k => And.intro h k) fun ⟨n, c, L, hx⟩ =>
        (ok2 F).2 o fun ⟨n', c', L', hF⟩ => k ⟨n + n', c ++ c', L ++ L', fun M J g v w e => hF M J g.right _ _ _ _ (hx M J g.left v w e).1 (hx M J g.left v w e).2⟩
  | _, hΓ, .neg A, h => fun k => frm_firm hΓ A h fun ⟨n, c, L, hA⟩ => k ⟨n, c, L, fun M J g v w e => not_congr (hA M J g v w e)⟩
  | _, hΓ, .or A B, h => (frm_firm hΓ A ⟨h.1.1, h.2.1⟩).both (frm_firm hΓ B ⟨h.1.2, h.2.2⟩) fun _ _ h k => not_congr (and_congr (not_congr h) (not_congr k))
  | Γ, hΓ, .all τ A, h => fun k => by
    have o : τ.ord ≤ 1 := Nat.le_of_lt_succ h.1.1
    have hΓ' {a : Ty} (i : Place (τ :: Γ) a) : a.ord ≤ 1 := match i with
      | .z => o
      | .s i => hΓ i
    refine frm_firm hΓ' A ⟨h.1.2, h.2⟩ fun ⟨n, c, L, hA⟩ => k ⟨n + n + n, c, L, fun M J g v w e => ?_⟩
    -- one half, at any position
    have half {M : List (Pt × Pt)} {J : Pt → Pt → Bool} (g : Fits (n + n + n) c L M J) {v w : Env den Γ} (e : ∀ {a : Ty} (i : Place Γ a), mat M J (i.get v) (i.get w))
        (t : ∀ z : den τ, holds (A.den (z, w))) (z : den τ) : holds (A.den (z, v)) := struct.stable _ fun k => step g o z fun ⟨z', M', J', g', hz, hM, hJ⟩ =>
      k ((hA M' J' g' (z, v) (z', w) fun i => match i with
        | .z => hz
        | .s i => mat_more hM hJ (e i)).mpr (t z'))
    exact ⟨half g.symm fun i => mat_symm (e i), half g e⟩

/-! ## Formulas of the first order are decided by finitely many marks -/
theorem lik_refl {a : Ty} (o : a.ord ≤ 0) (L : List Q) (x : den a) : (vals a).lik (agree L) x x := match a, ind_of_ord o, x with
  | .ind, _, x => agree_iff.mpr (.refl L x)
theorem lik_part {L L' : List Q} (hL : ∀ q, q ∈ L → q ∈ L') {a : Ty} {x y : den a} (h : (vals a).lik (agree L') x y) : (vals a).lik (agree L) x y := match a, x, y, h with
  | .ind, _, _, h => agree_iff.mpr ((agree_iff.mp h).less hL)
theorem term_lik {Γ : List Ty} {L : List Q} {v w : Env den Γ} (e : ∀ {a : Ty} (i : Place Γ a), (vals a).lik (agree L) (i.get v) (i.get w)) {a : Ty} (o : a.ord ≤ 0) :
    (t : Term den Γ a) → (vals a).lik (agree L) (t.get v) (t.get w)
  | .place i => e i
  | .var x => lik_refl o L x
theorem frm_marks : {Γ : List Ty} → (∀ {a : Ty}, Place Γ a → a.ord ≤ 0) → (A : Frm den Γ) → A.OfOrder 1 →
    ¬¬ ∃ L, ∀ v w : Env den Γ, (∀ {a : Ty} (i : Place Γ a), (vals a).lik (agree L) (i.get v) (i.get w)) → (holds (A.den v) ↔ holds (A.den w))
  | _, _, .atom _ _, _ => fun k => k ⟨[], fun _ _ _ => Iff.rfl⟩
  | _, hΓ, @Frm.app1 _ _ a i f x, h => match f with
    | .place j => (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right _ _) (hΓ j))).elim
    | .var F => fun k => (ok1 F).1 (Nat.le_antisymm h.2 (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_add_right _ _))) fun ⟨L, hF⟩ => k ⟨L, fun _ _ e => hF _ _ (term_lik e (arg_low h.2) x)⟩
  | _, hΓ, @Frm.app2 _ _ a b i f x y, h => match f with
    | .place j => (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right _ _) (hΓ j))).elim
    | .var F => have m : max a.ord b.ord ≤ 0 := arg_low h.2
      fun k => (ok2 F).1 (Nat.le_antisymm h.2 (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_add_right _ _))) fun ⟨L, hF⟩ =>
        k ⟨L, fun _ _ e => hF _ _ _ _ (term_lik e (Nat.le_trans (le_max_left' _ _) m) x) (term_lik e (Nat.le_trans (le_max_right' _ _) m) y)⟩
  | _, hΓ, .neg A, h => fun k => frm_marks hΓ A h fun ⟨L, hA⟩ => k ⟨L, fun v w e => not_congr (hA v w e)⟩
  | _, hΓ, .or A B, h => fun k => frm_marks hΓ A ⟨h.1.1, h.2.1⟩ fun ⟨L, hA⟩ => frm_marks hΓ B ⟨h.1.2, h.2.2⟩ fun ⟨L', hB⟩ => k ⟨L ++ L', fun v w e =>
      not_congr (and_congr (not_congr (hA v w fun i => lik_part (fun _ => app_left _) (e i))) (not_congr (hB v w fun i => lik_part (fun _ => app_right _) (e i))))⟩
  | Γ, hΓ, .all τ A, h => fun k => by
    have o : τ.ord ≤ 0 := Nat.le_of_lt_succ h.1.1
    refine frm_marks (Γ := τ :: Γ) (fun i => match i with
      | .z => o
      | .s i => hΓ i) A ⟨h.1.2, h.2⟩ fun ⟨L, hA⟩ => k ⟨L, fun v w e => forall_congr' fun z => hA (z, v) (z, w) fun i => match i with
        | .z => lik_refl o L z
        | .s i => e i⟩

/-! ## Every theorem of the system of orders is true there -/
theorem sound {p : QF den} (h : QThm sysOrdersFrm p) : holds p :=
  have nn (q : QF den) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, struct.stable q⟩
  have nn2 {p q : QF den} (h : holds p ↔ holds q) : ¬¬ holds p ↔ ¬¬ holds q := not_congr (not_congr h)
  struct.sound (S := sysOrdersFrm) rfl
    (fun _ => fun {a k} ψ ⟨A, hA, e⟩ => ⟨⟨fun x => holds (ψ x), fun o k => by
        subst e
        refine frm_marks (Γ := [a]) (fun i => match i with
          | .z => arg_low (Nat.le_of_eq o)) A (o ▸ hA) fun ⟨L, h⟩ => k ⟨L, fun x x' l => nn2 (h (x, ()) (x', ()) fun i => match i with
            | .z => l)⟩, fun o k => by
        subst e
        refine frm_firm (Γ := [a]) (fun i => match i with
          | .z => arg_low (Nat.le_of_eq o)) A (o ▸ hA) fun ⟨n, c, L, h⟩ => k ⟨n, c, L, fun M J g x x' l => nn2 (h M J g (x, ()) (x', ()) fun i => match i with
            | .z => l)⟩⟩, fun x => nn (ψ x)⟩)
    (fun _ => fun {a b k} ψ ⟨A, hA, e⟩ => ⟨⟨fun x y => holds (ψ x y), fun o k => by
        subst e
        have m : max a.ord b.ord ≤ 0 := arg_low (Nat.le_of_eq o)
        refine frm_marks (Γ := [a, b]) (fun i => match i with
          | .z => Nat.le_trans (le_max_left' _ _) m
          | .s .z => Nat.le_trans (le_max_right' _ _) m) A (o ▸ hA) fun ⟨L, h⟩ => k ⟨L, fun x x' y y' l l' => nn2 (h (x, y, ()) (x', y', ()) fun i => match i with
            | .z => l
            | .s .z => l')⟩, fun o k => by
        subst e
        have m : max a.ord b.ord ≤ 1 := arg_low (Nat.le_of_eq o)
        refine frm_firm (Γ := [a, b]) (fun i => match i with
          | .z => Nat.le_trans (le_max_left' _ _) m
          | .s .z => Nat.le_trans (le_max_right' _ _) m) A (o ▸ hA) fun ⟨n, c, L, h⟩ => k ⟨n, c, L, fun M J g x x' y y' l l' => nn2 (h M J g (x, y, ()) (x', y', ()) fun i => match i with
            | .z => l
            | .s .z => l')⟩⟩, fun x y => nn (ψ x y)⟩) h
/-! ## Two correlations of the second order, and none -/
theorem pt_eq {x y : Pt} (h : ¬¬ x = y) : x = y := match (inferInstance : Decidable (x = y)) with
  | .isTrue k => k
  | .isFalse k => (h k).elim
theorem pt_of {x y : Pt} (h : x.1 = y.1) (k : x.2 = y.2) : x = y := match x, y, h, k with
  | (_, _), (_, _), rfl, rfl => rfl
/-- Identity is identity: finitely many marks distinguish an individual from any other given one. -/
theorem holds_ident {x y : Pt} : holds (ident (a := .ind) x y) ↔ ¬¬ x = y :=
  ⟨fun h c => c (agree_eq (L := [code x, code y]) (.head _) (.tail _ (.head _)) (agree_iff.mp (match e : agree [code x, code y] x y with
      | true => rfl
      | false => ((struct.holds_imp.mp (h ⟨fun z : Pt => agree [code x, code y] x z = true, fun _ k => k ⟨[code x, code y], fun (u : Pt) (w : Pt) (j : agree [code x, code y] u w = true) =>
          not_congr (not_congr ⟨fun i => agree_iff.mpr ((agree_iff.mp i).trans (agree_iff.mp j)), fun i => agree_iff.mpr ((agree_iff.mp i).trans (agree_iff.mp j).symm)⟩)⟩, fun o => absurd o (by decide)⟩)
        (fun k => k (agree_iff.mpr (.refl _ x)))) fun i => (nomatch e.symm.trans i)).elim))),
    fun h => struct.stable _ fun k => h fun h => k (h ▸ fun _ => struct.holds_imp.mpr id)⟩
/-- What it comes to that U correlates α with β -/
structure Corr (U : Pt → Pt → Prop) (α β : Pt → Prop) : Prop where
  left : ∀ {x x' y}, U x y → U x' y → x = x'
  right : ∀ {x y y'}, U x y → U x y' → y = y'
  dom : ∀ x, α x ↔ ¬¬ ∃ y, U x y
  cdom : ∀ y, β y ↔ ¬¬ ∃ x, U x y
theorem holds_unit (u : Pt → QF den) : (∀ x, holds (imp (u x) (ex fun c : den .ind => .all fun x' : den .ind => iff (u x') (ident x' c)))) ↔ ∀ x x', holds (u x) → holds (u x') → x = x' := by
  constructor
  · intro h x x' hx hx'
    refine pt_eq fun k => struct.holds_ex.mp (struct.holds_imp.mp (h x) hx) fun ⟨(c : Pt), hc⟩ => ?_
    exact holds_ident.mp ((struct.holds_iff.mp (hc x)).mp hx) fun e => holds_ident.mp ((struct.holds_iff.mp (hc x')).mp hx') fun e' => k (e.trans e'.symm)
  · intro h x
    refine struct.holds_imp.mpr fun hx => struct.holds_ex.mpr fun k => k ⟨x, fun (x' : Pt) => struct.holds_iff.mpr ⟨fun hx' => holds_ident.mpr fun k => k (h x' x hx' hx), fun e => ?_⟩⟩
    exact pt_eq (holds_ident.mp e) ▸ hx
theorem holds_oneOne (U : Pt → Pt → QF den) (α β : Pt → QF den) :
    holds (oneOne (V := den) (a := .ind) (b := .ind) U α β) ↔ Corr (fun x y => holds (U x y)) (fun x => holds (α x)) fun y => holds (β y) := by
  have d (φ : Pt → QF den) (W : Pt → Pt → QF den) : holds (.all fun x : den .ind => iff (φ x) (ex fun y : den .ind => W x y)) ↔ ∀ x, holds (φ x) ↔ ¬¬ ∃ y : Pt, holds (W x y) :=
    forall_congr' fun x =>
      have e : holds (ex fun y : den .ind => W x y) ↔ ¬¬ ∃ y : Pt, holds (W x y) := struct.holds_ex (φ := fun y : den .ind => W x y)
      struct.holds_iff.trans ⟨fun h => h.trans e, fun h => h.trans e.symm⟩
  constructor
  · intro h
    have ⟨h, h4⟩ := struct.holds_and.mp h
    have ⟨h, h3⟩ := struct.holds_and.mp h
    have ⟨h1, h2⟩ := struct.holds_and.mp h
    exact ⟨fun {x x' y} => (holds_unit fun x => U x y).mp (fun x => h1 x y) x x', fun {x y y'} => (holds_unit (U x)).mp (h2 x) y y', (d α U).mp h3, (d β fun y x => U x y).mp h4⟩
  · intro h
    exact struct.holds_and.mpr ⟨struct.holds_and.mpr ⟨struct.holds_and.mpr ⟨fun (x : Pt) (y : Pt) => (holds_unit fun x => U x y).mpr (fun _ _ => h.left) x, fun (x : Pt) => (holds_unit (U x)).mpr fun _ _ => h.right⟩,
      (d α U).mpr h.dom⟩, (d β fun y x => U x y).mpr h.cdom⟩
/-- Of two pairs in a like position, the one is of an individual and the i-th after it if the other is. -/
theorem after_like {n i : Nat} {M : List (Pt × Pt)} {J : Pt → Pt → Bool} (P : Pos n M J) (hi : i ≤ n + n) {x x' y y' : Pt} (hx : (x, x') ∈ M) (hy : (y, y') ∈ M) : y = (x.1, x.2 + i) ↔ y' = (x'.1, x'.2 + i) := by
  have ex : x.2 = x'.2 := P.ht _ hx
  have ey : y.2 = y'.2 := P.ht _ hy
  have nr (e : y.2 = x.2 + i) : near (n + n) x.2 y.2 := ⟨e ▸ Nat.le_trans (Nat.le_add_right _ i) (Nat.le_add_right _ _), e ▸ Nat.add_le_add_left hi _⟩
  constructor
  · intro e
    have e2 : y.2 = x.2 + i := congrArg (fun p : Pt => p.2) e
    exact pt_of ((P.row _ _ hx hy (nr e2)).mp (congrArg (fun p : Pt => p.1) e).symm).symm (ey.symm.trans (e2.trans (congrArg (· + i) ex)))
  · intro e
    have e2 : y.2 = x.2 + i := ey.trans ((congrArg (fun p : Pt => p.2) e).trans (congrArg (· + i) ex.symm))
    exact pt_of ((P.row _ _ hx hy (nr e2)).mpr (congrArg (fun p : Pt => p.1) e).symm).symm e2
/-- x has it to the next individual of its row. -/
def nextRel : den (.fn2 .ind .ind 1) := ⟨fun (x y : Pt) => y = (x.1, x.2 + 1), fun o => absurd o (by decide), fun _ k => k ⟨1, [], [], fun _ _ g (_ : Pt) (_ : Pt) (_ : Pt) (_ : Pt) hx hy =>
  not_congr (not_congr (after_like g.pos (by decide) hx hy))⟩⟩
theorem b0_like {n : Nat} {c : List Pt} {L : List Q} {M : List (Pt × Pt)} {J : Pt → Pt → Bool} (g : Fits n c L M J) (hc : b0 ∈ c) {x x' : Pt} (hx : (x, x') ∈ M) : x = b0 ↔ x' = b0 :=
  after_like g.pos (Nat.zero_le _) (g.own b0 hc) hx
/-- identity, between individuals other than b0 -/
def sameRel : den (.fn2 .ind .ind 1) := ⟨fun (x y : Pt) => y = x ∧ x ≠ b0, fun o => absurd o (by decide), fun _ k => k ⟨0, [b0], [], fun _ _ g (_ : Pt) (_ : Pt) (_ : Pt) (_ : Pt) hx hy =>
  not_congr (not_congr (and_congr (after_like g.pos (Nat.zero_le _) hx hy) (not_congr (b0_like g (.head _) hx))))⟩⟩
def every : den (.fn1 .ind 1) := ⟨fun _ => True, fun o => absurd o (by decide), fun _ k => k ⟨0, [], [], fun _ _ _ _ _ _ => Iff.rfl⟩⟩
def most : den (.fn1 .ind 1) := ⟨fun (x : Pt) => x ≠ b0, fun o => absurd o (by decide), fun _ k => k ⟨0, [b0], [], fun _ _ g (_ : Pt) (_ : Pt) hx => not_congr (not_congr (not_congr (b0_like g (.head _) hx)))⟩⟩
/-- all that are not the first of their row -/
def later : den (.fn1 .ind 1) := ⟨fun (x : Pt) => x.2 ≠ 0, fun o => absurd o (by decide), fun _ k => k ⟨0, [], [], fun _ _ g (x : Pt) (x' : Pt) hx =>
  not_congr (not_congr (not_congr (have e : x.2 = x'.2 := g.pos.ht _ hx; e ▸ Iff.rfl)))⟩⟩
theorem corr_next : Corr (fun x y => holds (.app2 nextRel x y)) (fun x => holds (.app1 every x)) fun y => holds (.app1 later y) where
  left h h' := pt_eq fun k => h fun h => h' fun h' => k (have e := h.symm.trans h'; have e1 := congrArg (fun p : Pt => p.1) e; pt_of e1 (Nat.succ.inj (congrArg (fun p : Pt => p.2) e)))
  right h h' := pt_eq fun k => h fun h => h' fun h' => k (h.trans h'.symm)
  dom x := ⟨fun _ k => k ⟨(x.1, x.2 + 1), fun k => k rfl⟩, fun _ k => k trivial⟩
  cdom y := ⟨fun h k => h fun h => match y, h with
      | (_, 0), h => h rfl
      | (r, m + 1), _ => k ⟨(r, m), fun k => k rfl⟩,
    fun h k => h fun ⟨_, h⟩ => h fun h => k fun e => nomatch (congrArg (fun p : Pt => p.2) h).symm.trans e⟩
theorem corr_same : Corr (fun x y => holds (.app2 sameRel x y)) (fun x => holds (.app1 most x)) fun y => holds (.app1 most y) where
  left h h' := pt_eq fun k => h fun h => h' fun h' => k (h.1.symm.trans h'.1)
  right h h' := pt_eq fun k => h fun h => h' fun h' => k (h.1.trans h'.1.symm)
  dom x := ⟨fun h k => h fun h => k ⟨x, fun k => k ⟨rfl, h⟩⟩, fun h k => h fun ⟨_, h⟩ => h fun h => k h.2⟩
  cdom y := ⟨fun h k => h fun h => k ⟨y, fun k => k ⟨rfl, h⟩⟩, fun h k => h fun ⟨_, h⟩ => h fun h => k (h.1 ▸ h.2)⟩
/-- No function of the second order correlates all individuals with all but b0. -/
theorem no_correlation (U : den (.fn2 .ind .ind 1)) : ¬ Corr (fun x y => holds (.app2 U x y)) (fun x => holds (.app1 every x)) fun y => holds (.app1 most y) := fun h =>
  no_bijection (T := fun x y => holds (.app2 U x y)) (fun k => (ok2 U).2 rfl fun ⟨n, c, L, h⟩ => k ⟨n, c, L, fun M J g P o m x x' y y' hx hy => h M J ⟨g, P, o, m⟩ x x' y y' hx hy⟩)
    h.left h.right (fun x => (h.dom x).mp fun k => k trivial) (fun y ne => (h.cdom y).mp fun k => k ne) fun x t => (h.cdom b0).mpr (fun k => k ⟨x, t⟩) fun h => h rfl
abbrev rel (U : den (.fn2 .ind .ind 1)) (α β : den (.fn1 .ind 1)) : QF den := oneOne (fun x y => .app2 U x y) (fun x => .app1 α x) fun y => .app1 β y
theorem crossed_true : holds (crossedOf (fun x y => .app2 nextRel x y) (fun y x => .app2 sameRel y x) (fun x => .app1 every x) (fun x => .app1 most x) (fun y => .app1 most y) fun y => .app1 later y) :=
  struct.holds_and.mpr ⟨struct.holds_and.mpr ⟨struct.holds_and.mpr ⟨(holds_oneOne _ _ _).mpr corr_next, (holds_oneOne _ _ _).mpr corr_same⟩,
    fun (_ : Pt) => struct.holds_imp.mpr fun h k => h fun h => k fun e => h (e ▸ rfl)⟩, fun (_ : Pt) => struct.holds_imp.mpr fun _ k => k trivial⟩
/-- All the individuals, and all but b0, have in the structure a correlation of the third order and none of the second. -/
theorem third_not_second : holds (ex fun U : den (.fn2 .ind .ind 2) => oneOne (fun x y => .app2 U x y) (fun x => .app1 every x) fun y => .app1 most y) ∧
    ¬ holds (ex fun U : den (.fn2 .ind .ind 1) => rel U every most) :=
  ⟨struct.holds_imp.mp (sound (order_kept (i := 1) (j := 1) (m := 2) (by decide) (by decide) (by decide) nextRel sameRel (fun x => .app1 every x) (fun x => .app1 most x) (fun y => .app1 most y) fun y => .app1 later y)) crossed_true,
    fun h => struct.holds_ex.mp h fun ⟨U, h⟩ => no_correlation U ((holds_oneOne _ _ _).mp h)⟩
end ManyRows

/-- ✱73·88 for classes of individuals and given correlations, all of the second order: that there is a correlation of the second order is not a theorem of the system of orders. -/
theorem second_order_fails : ¬ ∀ (V : Ty → Type) (R T : V (.fn2 .ind .ind 1)) (α β γ δ : V (.fn1 .ind 1)), QThm (sysOrdersFrm (V := V))
    (imp (crossedOf (fun x y => .app2 R x y) (fun y x => .app2 T y x) (fun x => .app1 α x) (fun x => .app1 δ x) (fun y => .app1 β y) fun y => .app1 γ y)
      (ex fun U : V (.fn2 .ind .ind 1) => oneOne (fun x y => .app2 U x y) (fun x => .app1 α x) fun y => .app1 β y)) := fun h =>
  ManyRows.third_not_second.2 (ManyRows.struct.holds_imp.mp (ManyRows.sound (h ManyRows.den ManyRows.nextRel ManyRows.sameRel ManyRows.every ManyRows.most ManyRows.later ManyRows.most)) ManyRows.crossed_true)
end WithoutRed
end PM

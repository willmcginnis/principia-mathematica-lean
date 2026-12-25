import PM.WithoutRed.ColouredRows
import PM.WithoutRed.AssignedSections
/-!
  The Schröder-Bernstein theorem, ✱73·88, for predicative classes and correlations of the second order, without the axioms of reducibility (docs/SCHROEDER_BERNSTEIN.md). "Correlation" is written out (`oneOne`, PM/WithoutRed/SchroederBernsteinAnyOrder.lean).

  In PM/WithoutRed/SchroederBernsteinSecondOrder.lean the classes α, β, γ, δ are themselves of the second order. Here all four are predicative, and still it is not a theorem that there is a correlation of the second order (`second_order_fails_predicative`). So it is also in a second reconstruction, a restricted one, in which every F!(c, x), c being assigned, is a predicative function of x
  (`second_order_fails_assigned`; the system is `sysOrdersAssigned` of PM/WithoutRed/AssignedSections.lean). PM/WithoutRed/UnitClasses.lean shows on what this depends: in neither system is the unit class of each individual predicative.

  The structure is made from the individuals of PM/WithoutRed/ColouredRows.lean. A function of the first order is one that is decided by finitely many marks and by the three permanent classes. So V, V without b0, and the class of all that are not the first of their row, are predicative. The unit class of b0 is, that of no other individual (`unit_b0`, `no_unit`). Otherwise the structure
  is that of PM/WithoutRed/SchroederBernsteinSecondOrder.lean. For the second of the two systems it is made with a further condition: a predicative function of two arguments must be, for each value of the one, a predicative function of the other (`vals true`). That a formula without apparent variables for functions satisfies it, whatever the order of the values
  assigned, is `plain_marks` and `plain_firm`.
-/
namespace PM
namespace WithoutRed
open QF
namespace ManyRows
namespace Coloured
/-! ## The structure -/
/-- A position in which b0 and each of c stands for itself, and likeness includes agreement in L. -/
structure Fits (n : Nat) (c : List Pt) (L : List Q) (M : List (Pt × Pt)) (J : Pt → Pt → Bool) : Prop where
  good : Good J
  pos : Pos n M J
  own : ∀ p, p ∈ b0 :: c → (p, p) ∈ M
  marks : ∀ x x', J x x' = true → Same L x x'
/-- What a function of order N satisfies: of the first order, that it is decided by the three classes and finitely many marks; of the second, that it does not tell apart what corresponds at a position that fits some n, c and L; of a higher one, nothing. -/
def Ok1 (A : Dom) (N : Nat) (f : A.T → Prop) : Prop := (N = 1 → ¬¬ ∃ L, ∀ x x', A.lik (same L) x x' → (¬¬ f x ↔ ¬¬ f x')) ∧
  (N = 2 → ¬¬ ∃ n c L, ∀ M J, Fits n c L M J → ∀ x x', A.mat M J x x' → (¬¬ f x ↔ ¬¬ f x'))
/-- For functions of two arguments, of orders oa and ob, the same; and, if e, also that for each value of the one argument it satisfies as a function of the other what a predicative function of that satisfies. -/
def Ok2 (e : Prop) (A B : Dom) (oa ob N : Nat) (f : A.T → B.T → Prop) : Prop := (N = 1 → ¬¬ ∃ L, ∀ x x' y y', A.lik (same L) x x' → B.lik (same L) y y' → (¬¬ f x y ↔ ¬¬ f x' y')) ∧
  (N = 2 → ¬¬ ∃ n c L, ∀ M J, Fits n c L M J → ∀ x x' y y', A.mat M J x x' → B.mat M J y y' → (¬¬ f x y ↔ ¬¬ f x' y')) ∧
  (e → (∀ y, Ok1 A (oa + 1) fun x => f x y) ∧ ∀ x, Ok1 B (ob + 1) (f x))
/-- The structure is made in two ways. If s is `true`, the condition on the values of one argument is laid on every predicative function of two arguments. -/
def vals (s : Bool) : Ty → Dom
  | .ind => ⟨Pt, fun M _ x y => (x, y) ∈ M, fun J x y => J x y = true⟩
  | .fn1 a k => ⟨{ f : (vals s a).T → Prop // Ok1 (vals s a) (Ty.fn1 a k).ord f }, fun _ J f f' => ∀ x x', (vals s a).lik J x x' → (¬¬ f.1 x ↔ ¬¬ f'.1 x'), fun _ _ _ => False⟩
  | .fn2 a b k => ⟨{ f : (vals s a).T → (vals s b).T → Prop // Ok2 (s = true ∧ k = 0) (vals s a) (vals s b) a.ord b.ord (Ty.fn2 a b k).ord f },
      fun _ J f f' => ∀ x x' y y', (vals s a).lik J x x' → (vals s b).lik J y y' → (¬¬ f.1 x y ↔ ¬¬ f'.1 x' y'), fun _ _ _ => False⟩
def struct (s : Bool) : PStruct where
  den τ := (vals s τ).T
  ap1 {a k} f x := Subtype.val (p := Ok1 (vals s a) (Ty.fn1 a k).ord) f x
  ap2 {a b k} f x y := Subtype.val (p := Ok2 (s = true ∧ k = 0) (vals s a) (vals s b) a.ord b.ord (Ty.fn2 a b k).ord) f x y
abbrev den (s : Bool) : Ty → Type := (struct s).den
abbrev holds {s : Bool} : QF (den s) → Prop := (struct s).holds
variable {s : Bool}
abbrev mat (M : List (Pt × Pt)) (J : Pt → Pt → Bool) {a : Ty} (x y : den s a) : Prop := (vals s a).mat M J x y
theorem ok1 {a : Ty} {k : Nat} (f : den s (.fn1 a k)) : Ok1 (vals s a) (Ty.fn1 a k).ord ((struct s).ap1 f) := Subtype.property (p := Ok1 (vals s a) (Ty.fn1 a k).ord) f
theorem ok2 {a b : Ty} {k : Nat} (f : den s (.fn2 a b k)) : Ok2 (s = true ∧ k = 0) (vals s a) (vals s b) a.ord b.ord (Ty.fn2 a b k).ord ((struct s).ap2 f) :=
  Subtype.property (p := Ok2 (s = true ∧ k = 0) (vals s a) (vals s b) a.ord b.ord (Ty.fn2 a b k).ord) f

/-! ## Positions that fit -/
section
variable {n m : Nat} {c c' : List Pt} {L L' : List Q} {M : List (Pt × Pt)} {J : Pt → Pt → Bool}
theorem Fits.left (h : Fits (n + m) (c ++ c') (L ++ L') M J) : Fits n c L M J :=
  ⟨h.good, h.pos.less (Nat.le_add_right _ _), fun p k => h.own p (by cases k with | head => exact .head _ | tail _ k => exact .tail _ (app_left _ k)), fun x x' j => (h.marks x x' j).less fun _ => app_left _⟩
theorem Fits.right (h : Fits (n + m) (c ++ c') (L ++ L') M J) : Fits m c' L' M J :=
  ⟨h.good, h.pos.less (Nat.le_add_left _ _), fun p k => h.own p (by cases k with | head => exact .head _ | tail _ k => exact .tail _ (app_right _ k)), fun x x' j => (h.marks x x' j).less fun _ => app_right _⟩
theorem Fits.symm (h : Fits n c L M J) : Fits n c L (M.map fun z => (z.2, z.1)) fun x y => J y x :=
  ⟨h.good.symm, h.pos.symm, fun p k => to_map (fun z : Pt × Pt => (z.2, z.1)) (h.own p k), fun x x' j => (h.marks x' x j).symm⟩
theorem lik_symm {a : Ty} {x y : den s a} (h : (vals s a).lik (fun x y => J y x) x y) : (vals s a).lik J y x := match a, x, y, h with
  | .ind, _, _, h => h
theorem mat_symm : {a : Ty} → {x y : den s a} → mat M J x y → mat (M.map fun z => (z.2, z.1)) (fun x y => J y x) y x
  | .ind, _, _, h => to_map (fun z : Pt × Pt => (z.2, z.1)) h
  | .fn1 _ _, _, _, h => fun x x' k => (h x' x (lik_symm k)).symm
  | .fn2 _ _ _, _, _, h => fun x x' y y' k k' => (h x' x y' y (lik_symm k) (lik_symm k')).symm
theorem lik_less {J' : Pt → Pt → Bool} (hJ : ∀ x y, J' x y = true → J x y = true) {a : Ty} {x y : den s a} (h : (vals s a).lik J' x y) : (vals s a).lik J x y := match a, x, y, h with
  | .ind, x, y, h => hJ x y h
theorem mat_more {M' : List (Pt × Pt)} {J' : Pt → Pt → Bool} (hM : ∀ z, z ∈ M → z ∈ M') (hJ : ∀ x y, J' x y = true → J x y = true) : {a : Ty} → {x y : den s a} → mat M J x y → mat M' J' x y
  | .ind, _, _, h => hM _ h
  | .fn1 _ _, _, _, h => fun x x' k => h x x' (lik_less hJ k)
  | .fn2 _ _ _, _, _, h => fun x x' y y' k k' => h x x' y y' (lik_less hJ k) (lik_less hJ k')
/-- To every value of a type of order 1 at most there is one that corresponds, at a position of a third of the distance. -/
theorem step (h : Fits (n + n + n) c L M J) : {τ : Ty} → τ.ord ≤ 1 → (z : den s τ) → ¬¬ ∃ (z' : den s τ) (M' : List (Pt × Pt)) (J' : Pt → Pt → Bool), Fits n c L M' J' ∧ mat M' J' z z' ∧
    (∀ w, w ∈ M → w ∈ M') ∧ ∀ x y, J' x y = true → J x y = true
  | .ind, _, x => fun k => have ⟨y, P⟩ := move h.good h.pos (h.own b0 (.head _)) x; k ⟨y, (x, y) :: M, J, ⟨h.good, P, fun p m => .tail _ (h.own p m), h.marks⟩, .head _, fun _ => .tail _, fun _ _ => id⟩
  | .fn1 a i, o, f => by
    have ⟨ea, ei⟩ := fn1_low o
    subst ea
    subst ei
    intro k
    refine (ok1 f).1 rfl fun ⟨L1, hf⟩ => ?_
    have ⟨J', g, good, P, less, hg, L2, dep⟩ := move_marks h.good (h.pos.less (Nat.le_add_left _ _)) L1
    exact k ⟨⟨fun y => (struct s).ap1 f (g y), fun _ k => k ⟨L2, fun (y : Pt) (y' : Pt) (j : same L2 y y' = true) => iff_of_eq (congrArg (fun z => ¬¬ (struct s).ap1 f z) (dep y y' (same_iff.mp j)))⟩, fun e => absurd e (by decide)⟩, M, J',
      ⟨good, P, h.own, fun x x' j => h.marks x x' (less x x' j)⟩, fun (x : Pt) (x' : Pt) (j : J' x x' = true) => hf x (g x') (same_iff.mpr (hg x x' j)), fun _ => id, less⟩
  | .fn2 a b i, o, f => by
    have ⟨ea, eb, ei⟩ := fn2_low o
    subst ea
    subst eb
    subst ei
    intro k
    refine (ok2 f).1 rfl fun ⟨L1, hf⟩ => ?_
    have ⟨J', g, good, P, less, hg, L2, dep⟩ := move_marks h.good (h.pos.less (Nat.le_add_left _ _)) L1
    exact k ⟨⟨fun x y => (struct s).ap2 f (g x) (g y), fun _ k => k ⟨L2, fun (x : Pt) (x' : Pt) (y : Pt) (y' : Pt) (j : same L2 x x' = true) (j' : same L2 y y' = true) =>
        iff_of_eq ((congrArg (fun z => ¬¬ (struct s).ap2 f z (g y)) (dep x x' (same_iff.mp j))).trans (congrArg (fun z => ¬¬ (struct s).ap2 f (g x') z) (dep y y' (same_iff.mp j'))))⟩, fun e => absurd e (by decide),
        fun _ => ⟨fun (y : Pt) => ⟨fun _ k => k ⟨L2, fun (x : Pt) (x' : Pt) (j : same L2 x x' = true) => iff_of_eq (congrArg (fun z => ¬¬ (struct s).ap2 f z (g y)) (dep x x' (same_iff.mp j)))⟩, fun e => absurd e (by decide)⟩,
          fun (x : Pt) => ⟨fun _ k => k ⟨L2, fun (y : Pt) (y' : Pt) (j : same L2 y y' = true) => iff_of_eq (congrArg (fun z => ¬¬ (struct s).ap2 f (g x) z) (dep y y' (same_iff.mp j)))⟩, fun e => absurd e (by decide)⟩⟩⟩, M, J',
      ⟨good, P, h.own, fun x x' j => h.marks x x' (less x x' j)⟩,
      fun (x : Pt) (x' : Pt) (y : Pt) (y' : Pt) (j : J' x x' = true) (j' : J' y y' = true) => hf x (g x') y (g y') (same_iff.mpr (hg x x' j)) (same_iff.mpr (hg y y' j')), fun _ => id, less⟩
end

/-! ## Formulas of the second order do not tell apart what corresponds -/
section
variable {Γ : List Ty}
/-- P, at the values of the places, for every position that fits -/
def Always (P : List (Pt × Pt) → (Pt → Pt → Bool) → Env (den s) Γ → Env (den s) Γ → Prop) : Prop := ¬¬ ∃ n c L, ∀ M J, Fits n c L M J → ∀ v w : Env (den s) Γ, (∀ {a : Ty} (i : Place Γ a), mat M J (i.get v) (i.get w)) → P M J v w
theorem Always.both {P P' R : List (Pt × Pt) → (Pt → Pt → Bool) → Env (den s) Γ → Env (den s) Γ → Prop} (h : Always P) (h' : Always P') (r : ∀ {M J v w}, Good J → Pos 0 M J → P M J v w → P' M J v w → R M J v w) : Always R :=
  fun k => h fun ⟨n, c, L, h⟩ => h' fun ⟨n', c', L', h'⟩ => k ⟨n + n', c ++ c', L ++ L', fun M J f v w e => r f.good (f.pos.less (Nat.zero_le _)) (h M J f.left v w e) (h' M J f.right v w e)⟩
def Firm (φ : Env (den s) Γ → QF (den s)) : Prop := Always fun _ _ v w => (holds (φ v) ↔ holds (φ w))
/-- A value of a type of order 1 at most corresponds to itself. -/
theorem own_mat : {a : Ty} → a.ord ≤ 1 → (x : den s a) → ¬¬ ∃ n c L, ∀ M J, Fits n c L M J → mat M J x x
  | .ind, _, x => fun k => k ⟨0, [x], [], fun _ _ f => f.own x (.tail _ (.head _))⟩
  | .fn1 a i, o, f => by
    have ⟨ea, ei⟩ := fn1_low o
    subst ea
    subst ei
    exact fun k => (ok1 f).1 rfl fun ⟨L, h⟩ => k ⟨0, [], L, fun M J g (x : Pt) (x' : Pt) (j : J x x' = true) => h x x' (same_iff.mpr (g.marks x x' j))⟩
  | .fn2 a b i, o, f => by
    have ⟨ea, eb, ei⟩ := fn2_low o
    subst ea
    subst eb
    subst ei
    exact fun k => (ok2 f).1 rfl fun ⟨L, h⟩ => k ⟨0, [], L, fun M J g (x : Pt) (x' : Pt) (y : Pt) (y' : Pt) (j : J x x' = true) (j' : J y y' = true) =>
      h x x' y y' (same_iff.mpr (g.marks x x' j)) (same_iff.mpr (g.marks y y' j'))⟩
theorem term_mat {a : Ty} (o : a.ord ≤ 1) : (t : Term (den s) Γ a) → Always fun M J v w => mat M J (t.get v) (t.get w)
  | .place i => fun k => k ⟨0, [], [], fun _ _ _ _ _ e => e i⟩
  | .var x => fun k => own_mat o x fun ⟨n, c, L, h⟩ => k ⟨n, c, L, fun M J f _ _ _ => h M J f⟩
theorem place_low (hΓ : ∀ {a : Ty}, Place Γ a → a.ord ≤ 1) {a : Ty} (t : Term (den s) Γ a) (h : a.ord = 2) : ∃ x, t = .var x := match t with
  | .place i => (Nat.not_succ_le_self 1 (Nat.le_trans (Nat.le_of_eq h.symm) (hΓ i))).elim
  | .var x => ⟨x, rfl⟩
end
theorem frm_firm : {Γ : List Ty} → (∀ {a : Ty}, Place Γ a → a.ord ≤ 1) → (A : Frm (den s) Γ) → A.OfOrder 2 → Firm A.den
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
        (ok2 F).2.1 o fun ⟨n', c', L', hF⟩ => k ⟨n + n', c ++ c', L ++ L', fun M J g v w e => hF M J g.right _ _ _ _ (hx M J g.left v w e).1 (hx M J g.left v w e).2⟩
  | _, hΓ, .neg A, h => fun k => frm_firm hΓ A h fun ⟨n, c, L, hA⟩ => k ⟨n, c, L, fun M J g v w e => not_congr (hA M J g v w e)⟩
  | _, hΓ, .or A B, h => (frm_firm hΓ A ⟨h.1.1, h.2.1⟩).both (frm_firm hΓ B ⟨h.1.2, h.2.2⟩) fun _ _ h k => not_congr (and_congr (not_congr h) (not_congr k))
  | Γ, hΓ, .all τ A, h => fun k => by
    have o : τ.ord ≤ 1 := Nat.le_of_lt_succ h.1.1
    have hΓ' {a : Ty} (i : Place (τ :: Γ) a) : a.ord ≤ 1 := match i with
      | .z => o
      | .s i => hΓ i
    refine frm_firm hΓ' A ⟨h.1.2, h.2⟩ fun ⟨n, c, L, hA⟩ => k ⟨n + n + n, c, L, fun M J g v w e => ?_⟩
    -- one half, at any position
    have half {M : List (Pt × Pt)} {J : Pt → Pt → Bool} (g : Fits (n + n + n) c L M J) {v w : Env (den s) Γ} (e : ∀ {a : Ty} (i : Place Γ a), mat M J (i.get v) (i.get w))
        (t : ∀ z : den s τ, holds (A.den (z, w))) (z : den s τ) : holds (A.den (z, v)) := (struct s).stable _ fun k => step g o z fun ⟨z', M', J', g', hz, hM, hJ⟩ =>
      k ((hA M' J' g' (z, v) (z', w) fun i => match i with
        | .z => hz
        | .s i => mat_more hM hJ (e i)).mpr (t z'))
    exact ⟨half g.symm fun i => mat_symm (e i), half g e⟩

/-! ## Formulas of the first order are decided by finitely many marks -/
theorem lik_refl {a : Ty} (o : a.ord ≤ 0) (L : List Q) (x : den s a) : (vals s a).lik (same L) x x := match a, ind_of_ord o, x with
  | .ind, _, x => same_iff.mpr (.refl L x)
theorem lik_part {L L' : List Q} (hL : ∀ q, q ∈ L → q ∈ L') {a : Ty} {x y : den s a} (h : (vals s a).lik (same L') x y) : (vals s a).lik (same L) x y := match a, x, y, h with
  | .ind, _, _, h => same_iff.mpr ((same_iff.mp h).less hL)
theorem term_lik {Γ : List Ty} {L : List Q} {v w : Env (den s) Γ} (e : ∀ {a : Ty} (i : Place Γ a), (vals s a).lik (same L) (i.get v) (i.get w)) {a : Ty} (o : a.ord ≤ 0) :
    (t : Term (den s) Γ a) → (vals s a).lik (same L) (t.get v) (t.get w)
  | .place i => e i
  | .var x => lik_refl o L x
theorem frm_marks : {Γ : List Ty} → (∀ {a : Ty}, Place Γ a → a.ord ≤ 0) → (A : Frm (den s) Γ) → A.OfOrder 1 →
    ¬¬ ∃ L, ∀ v w : Env (den s) Γ, (∀ {a : Ty} (i : Place Γ a), (vals s a).lik (same L) (i.get v) (i.get w)) → (holds (A.den v) ↔ holds (A.den w))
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

/-! ## What the system of orders grants -/
theorem nn (q : QF (den s)) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, (struct s).stable q⟩
theorem nn2 {p q : QF (den s)} (h : holds p ↔ holds q) : ¬¬ holds p ↔ ¬¬ holds q := not_congr (not_congr h)
theorem ok1_orders {a : Ty} {N : Nat} (o : a.ord + 1 ≤ N) (A : Frm (den s) [a]) (hA : A.OfOrder N) : Ok1 (vals s a) N fun x => holds (A.den (x, ())) := by
  refine ⟨fun e k => ?_, fun e k => ?_⟩
  · subst e
    refine frm_marks (Γ := [a]) (fun i => match i with
      | .z => Nat.le_of_succ_le_succ o) A hA fun ⟨L, h⟩ => k ⟨L, fun x x' l => nn2 (h (x, ()) (x', ()) fun i => match i with
        | .z => l)⟩
  · subst e
    refine frm_firm (Γ := [a]) (fun i => match i with
      | .z => Nat.le_of_succ_le_succ o) A hA fun ⟨n, c, L, h⟩ => k ⟨n, c, L, fun M J g x x' l => nn2 (h M J g (x, ()) (x', ()) fun i => match i with
        | .z => l)⟩
theorem ok2_orders {a b : Ty} {N : Nat} {e : Prop} (o : max a.ord b.ord + 1 ≤ N) (A : Frm (den s) [a, b]) (hA : A.OfOrder N) (he : ¬ e) : Ok2 e (vals s a) (vals s b) a.ord b.ord N fun x y => holds (A.den (x, y, ())) := by
  refine ⟨fun e k => ?_, fun e k => ?_, fun h => (he h).elim⟩
  · subst e
    have m : max a.ord b.ord ≤ 0 := Nat.le_of_succ_le_succ o
    refine frm_marks (Γ := [a, b]) (fun i => match i with
      | .z => Nat.le_trans (le_max_left' _ _) m
      | .s .z => Nat.le_trans (le_max_right' _ _) m) A hA fun ⟨L, h⟩ => k ⟨L, fun x x' y y' l l' => nn2 (h (x, y, ()) (x', y', ()) fun i => match i with
        | .z => l
        | .s .z => l')⟩
  · subst e
    have m : max a.ord b.ord ≤ 1 := Nat.le_of_succ_le_succ o
    refine frm_firm (Γ := [a, b]) (fun i => match i with
      | .z => Nat.le_trans (le_max_left' _ _) m
      | .s .z => Nat.le_trans (le_max_right' _ _) m) A hA fun ⟨n, c, L, h⟩ => k ⟨n, c, L, fun M J g x x' y y' l l' => nn2 (h M J g (x, y, ()) (x', y', ()) fun i => match i with
        | .z => l
        | .s .z => l')⟩
/-- Every theorem of the system of orders is true in the structure without the further condition. -/
theorem sound_orders {p : QF (den false)} (h : QThm sysOrdersFrm p) : holds p :=
  (struct false).sound (S := sysOrdersFrm) rfl
    (fun _ => fun {a k} ψ ⟨A, hA, e⟩ => ⟨⟨fun x => holds (ψ x), by subst e; exact ok1_orders (Nat.le_add_right _ _) A hA⟩, fun x => nn (ψ x)⟩)
    (fun _ => fun {a b k} ψ ⟨A, hA, e⟩ => ⟨⟨fun x y => holds (ψ x y), by subst e; exact ok2_orders (Nat.le_add_right _ _) A hA fun h => Bool.noConfusion h.1⟩, fun x y => nn (ψ x y)⟩) h

/-- a value of each type -/
def anyOf : (a : Ty) → den s a
  | .ind => b0
  | .fn1 _ _ => ⟨fun _ => False, fun _ k => k ⟨[], fun _ _ _ => Iff.rfl⟩, fun _ k => k ⟨0, [], [], fun _ _ _ _ _ _ => Iff.rfl⟩⟩
  | .fn2 _ _ _ => ⟨fun _ _ => False, fun _ k => k ⟨[], fun _ _ _ _ _ _ => Iff.rfl⟩, fun _ k => k ⟨0, [], [], fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩,
      fun _ => ⟨fun _ => ⟨fun _ k => k ⟨[], fun _ _ _ => Iff.rfl⟩, fun _ k => k ⟨0, [], [], fun _ _ _ _ _ _ => Iff.rfl⟩⟩, fun _ => ⟨fun _ k => k ⟨[], fun _ _ _ => Iff.rfl⟩, fun _ k => k ⟨0, [], [], fun _ _ _ _ _ _ => Iff.rfl⟩⟩⟩⟩

/-! ## Formulas without apparent variables but for individuals

  In the structure with the further condition such a formula satisfies what a predicative function does as a function of any of its places, the others being given a value of any order. -/
section
variable {Γ : List Ty}
/-- Individuals have the same marks and are of the same of the three classes; at the other places the values are those of e. -/
def Still (L : List Q) (e v w : Env (den s) Γ) : Prop := ∀ {a : Ty} (i : Place Γ a), (a.ord ≤ 0 → (vals s a).lik (same L) (i.get v) (i.get w)) ∧ (0 < a.ord → i.get v = i.get e ∧ i.get w = i.get e)
theorem Still.less {L L' : List Q} (hL : ∀ q, q ∈ L → q ∈ L') {e v w : Env (den s) Γ} (h : Still L' e v w) : Still L e v w := fun i => ⟨fun o => lik_part hL ((h i).1 o), (h i).2⟩
/-- A term has a fixed value, or it is a place for an individual. -/
theorem view_still (e : Env (den s) Γ) {a : Ty} : (t : Term (den s) Γ a) → (∃ c, ∀ L v w, Still L e v w → t.get v = c ∧ t.get w = c) ∨ (a.ord ≤ 0 ∧ t.IsPlace ∧ ∀ L v w, Still L e v w → (vals s a).lik (same L) (t.get v) (t.get w))
  | .var c => .inl ⟨c, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  | .place i => match Nat.eq_zero_or_pos a.ord with
    | .inl o => .inr ⟨Nat.le_of_eq o, trivial, fun _ _ _ h => (h i).1 (Nat.le_of_eq o)⟩
    | .inr o => .inl ⟨i.get e, fun _ _ _ h => (h i).2 o⟩
/-- a function is applied: it has a fixed value -/
theorem fixed_still (e : Env (den s) Γ) {a : Ty} (o : 0 < a.ord) (t : Term (den s) Γ a) : ∃ c, ∀ L v w, Still L e v w → t.get v = c ∧ t.get w = c :=
  (view_still e t).elim id fun h => (Nat.not_lt_of_le h.1 o).elim
end
theorem app1_iff {a : Ty} {k : Nat} {f f' F : den s (.fn1 a k)} {x x' : den s a} (hf : f = F) (hf' : f' = F) (h : ¬¬ (struct s).ap1 F x ↔ ¬¬ (struct s).ap1 F x') : holds (.app1 f x) ↔ holds (.app1 f' x') := by
  subst hf
  subst hf'
  exact h
theorem app2_iff {a b : Ty} {k : Nat} {f f' F : den s (.fn2 a b k)} {x x' : den s a} {y y' : den s b} (hf : f = F) (hf' : f' = F) (h : ¬¬ (struct s).ap2 F x y ↔ ¬¬ (struct s).ap2 F x' y') : holds (.app2 f x y) ↔ holds (.app2 f' x' y') := by
  subst hf
  subst hf'
  exact h
theorem same_val {T : Type} (P : T → Prop) {x x' c : T} (h : x = c ∧ x' = c) : P x ↔ P x' := by rw [h.1, h.2]
theorem plain_marks : {Γ : List Ty} → (A : Frm (den true) Γ) → A.Plain → (e : Env (den true) Γ) → ¬¬ ∃ L, ∀ v w, Still L e v w → (holds (A.den v) ↔ holds (A.den w))
  | _, .atom _ _, _, _ => fun k => k ⟨[], fun _ _ _ => Iff.rfl⟩
  | _, @Frm.app1 _ _ a i f x, h, e => fun k =>
    have ⟨F, hF⟩ := fixed_still e (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ i)) f
    match view_still e x with
    | .inl ⟨c, hc⟩ => k ⟨[], fun v w l => app1_iff (hF _ v w l).1 (hF _ v w l).2 (same_val (fun x => ¬¬ (struct true).ap1 F x) (hc _ v w l))⟩
    | .inr ⟨o, p, hx⟩ => (ok1 F).1 (by rw [h p]; exact congrArg (· + 1) (Nat.eq_zero_of_le_zero o)) fun ⟨L, hL⟩ => k ⟨L, fun v w l => app1_iff (hF _ v w l).1 (hF _ v w l).2 (hL _ _ (hx L v w l))⟩
  | _, @Frm.app2 _ _ a b i f x y, h, e => fun k =>
    have ⟨F, hF⟩ := fixed_still e (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ i)) f
    match view_still e x, view_still e y with
    | .inl ⟨c, hc⟩, .inl ⟨d, hd⟩ => k ⟨[], fun v w l => app2_iff (hF _ v w l).1 (hF _ v w l).2
        ((same_val (fun x => ¬¬ (struct true).ap2 F x (y.get v)) (hc _ v w l)).trans (same_val (fun y => ¬¬ (struct true).ap2 F (x.get w) y) (hd _ v w l)))⟩
    | .inr ⟨o, p, hx⟩, .inl ⟨d, hd⟩ => (((ok2 F).2.2 ⟨rfl, h (.inl p)⟩).1 d).1 (congrArg (· + 1) (Nat.eq_zero_of_le_zero o)) fun ⟨L, hL⟩ => k ⟨L, fun v w l => app2_iff (hF _ v w l).1 (hF _ v w l).2 (by
        rw [(hd _ v w l).1, (hd _ v w l).2]
        exact hL _ _ (hx L v w l))⟩
    | .inl ⟨c, hc⟩, .inr ⟨o, p, hy⟩ => (((ok2 F).2.2 ⟨rfl, h (.inr p)⟩).2 c).1 (congrArg (· + 1) (Nat.eq_zero_of_le_zero o)) fun ⟨L, hL⟩ => k ⟨L, fun v w l => app2_iff (hF _ v w l).1 (hF _ v w l).2 (by
        rw [(hc _ v w l).1, (hc _ v w l).2]
        exact hL _ _ (hy L v w l))⟩
    | .inr ⟨o, p, hx⟩, .inr ⟨o', _, hy⟩ => (ok2 F).1 (by rw [h (.inl p)]; exact congrArg (· + 1) (Nat.eq_zero_of_le_zero (max_le' o o'))) fun ⟨L, hL⟩ => k ⟨L, fun v w l => app2_iff (hF _ v w l).1 (hF _ v w l).2 (hL _ _ _ _ (hx L v w l) (hy L v w l))⟩
  | _, .neg A, h, e => fun k => plain_marks A h e fun ⟨L, hA⟩ => k ⟨L, fun v w l => not_congr (hA v w l)⟩
  | _, .or A B, h, e => fun k => plain_marks A h.1 e fun ⟨L, hA⟩ => plain_marks B h.2 e fun ⟨L', hB⟩ => k ⟨L ++ L', fun v w l =>
      not_congr (and_congr (not_congr (hA v w (l.less fun _ => app_left _))) (not_congr (hB v w (l.less fun _ => app_right _))))⟩
  | _, .all τ A, h, e => fun k => plain_marks A h.2 (anyOf τ, e) fun ⟨L, hA⟩ => k ⟨L, fun v w l => forall_congr' fun z => hA (z, v) (z, w) fun i => match i with
      | .z => ⟨fun o => lik_refl o L z, fun o => (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_eq o (congrArg Ty.ord h.1))).elim⟩
      | .s i => l i⟩

/-- what corresponds, for functions that satisfy what a predicative function of an argument of order 1 at most does -/
theorem sec_firm {a : Ty} (o : a.ord ≤ 1) {f : den s a → Prop} (h : Ok1 (vals s a) (a.ord + 1) f) : ¬¬ ∃ n c L, ∀ M J, Fits n c L M J → ∀ x x', mat M J x x' → (¬¬ f x ↔ ¬¬ f x') := match Nat.lt_or_eq_of_le o with
  | .inr o => h.2 (congrArg (· + 1) o)
  | .inl o => by
    have e := ind_of_ord (Nat.le_of_lt_succ o)
    subst e
    exact fun k => h.1 rfl fun ⟨L, hL⟩ => k ⟨0, [], L, fun M J g x x' m => hL x x' (same_iff.mpr (g.marks _ _ (g.pos.at m)))⟩
section
variable {Γ : List Ty}
/-- At the places of order 1 at most the values correspond; at the others they are those of e. -/
def Held (M : List (Pt × Pt)) (J : Pt → Pt → Bool) (e v w : Env (den s) Γ) : Prop := ∀ {a : Ty} (i : Place Γ a), (a.ord ≤ 1 → mat M J (i.get v) (i.get w)) ∧ (1 < a.ord → i.get v = i.get e ∧ i.get w = i.get e)
theorem view_held (e : Env (den s) Γ) {a : Ty} : (t : Term (den s) Γ a) → (∃ c, ∀ M J v w, Held M J e v w → t.get v = c ∧ t.get w = c) ∨ (a.ord ≤ 1 ∧ t.IsPlace ∧ ∀ M J v w, Held M J e v w → mat M J (t.get v) (t.get w))
  | .var c => .inl ⟨c, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  | .place i => match Nat.lt_or_ge 1 a.ord with
    | .inr o => .inr ⟨o, trivial, fun _ _ _ _ h => (h i).1 o⟩
    | .inl o => .inl ⟨i.get e, fun _ _ _ _ h => (h i).2 o⟩
theorem fixed_held (e : Env (den s) Γ) {a : Ty} (o : 1 < a.ord) (t : Term (den s) Γ a) : ∃ c, ∀ M J v w, Held M J e v w → t.get v = c ∧ t.get w = c :=
  (view_held e t).elim id fun h => (Nat.not_lt_of_le h.1 o).elim
theorem term_held (e : Env (den s) Γ) {a : Ty} (o : a.ord ≤ 1) (t : Term (den s) Γ a) : ¬¬ ∃ n c L, ∀ M J, Fits n c L M J → ∀ v w, Held M J e v w → mat M J (t.get v) (t.get w) := fun k => match view_held e t with
  | .inl ⟨c, hc⟩ => own_mat o c fun ⟨n, d, L, h⟩ => k ⟨n, d, L, fun M J g v w l => by
      rw [(hc M J v w l).1, (hc M J v w l).2]
      exact h M J g⟩
  | .inr ⟨_, _, h⟩ => k ⟨0, [], [], fun M J _ v w l => h M J v w l⟩
theorem Held.symm {M : List (Pt × Pt)} {J : Pt → Pt → Bool} {e v w : Env (den s) Γ} (h : Held M J e v w) : Held (M.map fun z => (z.2, z.1)) (fun x y => J y x) e w v := fun i => ⟨fun o => mat_symm ((h i).1 o), fun o => ((h i).2 o).symm⟩
end
theorem plain_firm : {Γ : List Ty} → (A : Frm (den true) Γ) → A.Plain → (e : Env (den true) Γ) → ¬¬ ∃ n c L, ∀ M J, Fits n c L M J → ∀ v w, Held M J e v w → (holds (A.den v) ↔ holds (A.den w))
  | _, .atom _ _, _, _ => fun k => k ⟨0, [], [], fun _ _ _ _ _ _ => Iff.rfl⟩
  | _, @Frm.app1 _ _ a i f x, h, e => fun k => match Nat.lt_or_ge 1 (Ty.fn1 a i).ord with
    | .inr o => by
      have ⟨ea, ei⟩ := fn1_low o
      subst ea
      subst ei
      exact term_held e o f fun ⟨n, c, L, hf⟩ => term_held e (Nat.zero_le _) x fun ⟨n', c', L', hx⟩ => k ⟨n + n', c ++ c', L ++ L', fun M J g v w l => hf M J g.left v w l _ _ (g.pos.at (hx M J g.right v w l))⟩
    | .inl o =>
      have ⟨F, hF⟩ := fixed_held e o f
      match view_held e x with
      | .inl ⟨c, hc⟩ => k ⟨0, [], [], fun M J _ v w l => app1_iff (hF M J v w l).1 (hF M J v w l).2 (same_val (fun x => ¬¬ (struct true).ap1 F x) (hc M J v w l))⟩
      | .inr ⟨oa, p, hx⟩ => by
        have ek := h p
        subst ek
        exact sec_firm oa (ok1 F) fun ⟨n, c, L, hL⟩ => k ⟨n, c, L, fun M J g v w l => app1_iff (hF M J v w l).1 (hF M J v w l).2 (hL M J g _ _ (hx M J v w l))⟩
  | _, @Frm.app2 _ _ a b i f x y, h, e => fun k => match Nat.lt_or_ge 1 (Ty.fn2 a b i).ord with
    | .inr o => by
      have ⟨ea, eb, ei⟩ := fn2_low o
      subst ea
      subst eb
      subst ei
      exact term_held e o f fun ⟨n, c, L, hf⟩ => term_held e (Nat.zero_le _) x fun ⟨n', c', L', hx⟩ => term_held e (Nat.zero_le _) y fun ⟨n'', c'', L'', hy⟩ =>
        k ⟨n + (n' + n''), c ++ (c' ++ c''), L ++ (L' ++ L''), fun M J g v w l => hf M J g.left v w l _ _ _ _ (g.pos.at (hx M J g.right.left v w l)) (g.pos.at (hy M J g.right.right v w l))⟩
    | .inl o =>
      have ⟨F, hF⟩ := fixed_held e o f
      match view_held e x, view_held e y with
      | .inl ⟨c, hc⟩, .inl ⟨d, hd⟩ => k ⟨0, [], [], fun M J _ v w l => app2_iff (hF M J v w l).1 (hF M J v w l).2
          ((same_val (fun x => ¬¬ (struct true).ap2 F x (y.get v)) (hc M J v w l)).trans (same_val (fun y => ¬¬ (struct true).ap2 F (x.get w) y) (hd M J v w l)))⟩
      | .inr ⟨o, p, hx⟩, .inl ⟨d, hd⟩ => sec_firm o (((ok2 F).2.2 ⟨rfl, h (.inl p)⟩).1 d) fun ⟨n, c, L, hL⟩ => k ⟨n, c, L, fun M J g v w l => app2_iff (hF M J v w l).1 (hF M J v w l).2 (by
          rw [(hd M J v w l).1, (hd M J v w l).2]
          exact hL M J g _ _ (hx M J v w l))⟩
      | .inl ⟨c, hc⟩, .inr ⟨o, p, hy⟩ => sec_firm o (((ok2 F).2.2 ⟨rfl, h (.inr p)⟩).2 c) fun ⟨n, d, L, hL⟩ => k ⟨n, d, L, fun M J g v w l => app2_iff (hF M J v w l).1 (hF M J v w l).2 (by
          rw [(hc M J v w l).1, (hc M J v w l).2]
          exact hL M J g _ _ (hy M J v w l))⟩
      | .inr ⟨o1, p, hx⟩, .inr ⟨o2, _, hy⟩ => by
        have ek := h (.inl p)
        subst ek
        exact (ok2 F).2.1 (Nat.le_antisymm (Nat.succ_le_succ (max_le' o1 o2)) o) fun ⟨n, c, L, hL⟩ => k ⟨n, c, L, fun M J g v w l => app2_iff (hF M J v w l).1 (hF M J v w l).2 (hL M J g _ _ _ _ (hx M J v w l) (hy M J v w l))⟩
  | _, .neg A, h, e => fun k => plain_firm A h e fun ⟨n, c, L, hA⟩ => k ⟨n, c, L, fun M J g v w l => not_congr (hA M J g v w l)⟩
  | _, .or A B, h, e => fun k => plain_firm A h.1 e fun ⟨n, c, L, hA⟩ => plain_firm B h.2 e fun ⟨n', c', L', hB⟩ => k ⟨n + n', c ++ c', L ++ L', fun M J g v w l =>
      not_congr (and_congr (not_congr (hA M J g.left v w l)) (not_congr (hB M J g.right v w l)))⟩
  | Γ, .all τ A, h, e => fun k => by
    have o0 : τ.ord = 0 := congrArg Ty.ord h.1
    refine plain_firm A h.2 (anyOf τ, e) fun ⟨n, c, L, hA⟩ => k ⟨n + n + n, c, L, fun M J g v w l => ?_⟩
    have half {M : List (Pt × Pt)} {J : Pt → Pt → Bool} (g : Fits (n + n + n) c L M J) {v w : Env (den true) Γ} (l : Held M J e v w) (t : ∀ z : den true τ, holds (A.den (z, w))) (z : den true τ) : holds (A.den (z, v)) :=
      (struct true).stable _ fun k => step g (Nat.le_trans (Nat.le_of_eq o0) (Nat.zero_le _)) z fun ⟨z', M', J', g', hz, hM, hJ⟩ => k ((hA M' J' g' (z, v) (z', w) fun i => match i with
        | .z => ⟨fun _ => hz, fun o => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq o o0)).elim⟩
        | .s i => ⟨fun o => mat_more hM hJ ((l i).1 o), (l i).2⟩).mpr (t z'))
    exact ⟨half g.symm l.symm, half g l⟩

/-! ## What the system with sections grants -/
theorem still_own (L : List Q) {a : Ty} (y : den s a) : (a.ord ≤ 0 → (vals s a).lik (same L) y y) ∧ (0 < a.ord → y = y ∧ y = y) := ⟨fun o => lik_refl o L y, fun _ => ⟨rfl, rfl⟩⟩
theorem ok1_plain {a : Ty} (A : Frm (den true) [a]) (h : A.Plain) : Ok1 (vals true a) (a.ord + 1) fun x => holds (A.den (x, ())) :=
  ⟨fun o k => plain_marks A h (anyOf a, ()) fun ⟨L, hL⟩ => k ⟨L, fun x x' l => nn2 (hL (x, ()) (x', ()) fun i => match i with
      | .z => ⟨fun _ => l, fun p => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq p (Nat.succ.inj o))).elim⟩)⟩,
   fun o k => plain_firm A h (anyOf a, ()) fun ⟨n, c, L, hL⟩ => k ⟨n, c, L, fun M J g x x' m => nn2 (hL M J g (x, ()) (x', ()) fun i => match i with
      | .z => ⟨fun _ => m, fun p => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq p (Nat.succ.inj o))).elim⟩)⟩⟩
theorem held_own {a : Ty} (y : den s a) : ¬¬ ∃ n c L, ∀ M J, Fits n c L M J → (a.ord ≤ 1 → mat M J y y) ∧ (1 < a.ord → y = y ∧ y = y) := fun k => match Nat.lt_or_ge 1 a.ord with
  | .inl o => k ⟨0, [], [], fun _ _ _ => ⟨fun p => (Nat.not_lt_of_le p o).elim, fun _ => ⟨rfl, rfl⟩⟩⟩
  | .inr o => own_mat o y fun ⟨n, c, L, h⟩ => k ⟨n, c, L, fun M J g => ⟨fun _ => h M J g, fun _ => ⟨rfl, rfl⟩⟩⟩
theorem ok2_plain {a b : Ty} {e : Prop} (A : Frm (den true) [a, b]) (h : A.Plain) : Ok2 e (vals true a) (vals true b) a.ord b.ord (max a.ord b.ord + 1) fun x y => holds (A.den (x, y, ())) := by
  have la (n : Nat) (o : max a.ord b.ord = n) (p : n < a.ord) : False := Nat.lt_irrefl _ (Nat.lt_of_lt_of_le p (Nat.le_trans (le_max_left' _ _) (Nat.le_of_eq o)))
  have lb (n : Nat) (o : max a.ord b.ord = n) (p : n < b.ord) : False := Nat.lt_irrefl _ (Nat.lt_of_lt_of_le p (Nat.le_trans (le_max_right' _ _) (Nat.le_of_eq o)))
  refine ⟨fun o k => ?_, fun o k => ?_, fun _ => ⟨fun y => ⟨fun o k => ?_, fun o k => ?_⟩, fun x => ⟨fun o k => ?_, fun o k => ?_⟩⟩⟩
  · exact plain_marks A h (anyOf a, anyOf b, ()) fun ⟨L, hL⟩ => k ⟨L, fun x x' y y' l l' => nn2 (hL (x, y, ()) (x', y', ()) fun i => match i with
      | .z => ⟨fun _ => l, fun p => (la 0 (Nat.succ.inj o) p).elim⟩
      | .s .z => ⟨fun _ => l', fun p => (lb 0 (Nat.succ.inj o) p).elim⟩)⟩
  · exact plain_firm A h (anyOf a, anyOf b, ()) fun ⟨n, c, L, hL⟩ => k ⟨n, c, L, fun M J g x x' y y' l l' => nn2 (hL M J g (x, y, ()) (x', y', ()) fun i => match i with
      | .z => ⟨fun _ => l, fun p => (la 1 (Nat.succ.inj o) p).elim⟩
      | .s .z => ⟨fun _ => l', fun p => (lb 1 (Nat.succ.inj o) p).elim⟩)⟩
  · exact plain_marks A h (anyOf a, y, ()) fun ⟨L, hL⟩ => k ⟨L, fun x x' l => nn2 (hL (x, y, ()) (x', y, ()) fun i => match i with
      | .z => ⟨fun _ => l, fun p => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq p (Nat.succ.inj o))).elim⟩
      | .s .z => still_own L y)⟩
  · exact plain_firm A h (anyOf a, y, ()) fun ⟨n, c, L, hL⟩ => held_own y fun ⟨n', c', L', hy⟩ => k ⟨n + n', c ++ c', L ++ L', fun M J g x x' l => nn2 (hL M J g.left (x, y, ()) (x', y, ()) fun i => match i with
      | .z => ⟨fun _ => l, fun p => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq p (Nat.succ.inj o))).elim⟩
      | .s .z => hy M J g.right)⟩
  · exact plain_marks A h (x, anyOf b, ()) fun ⟨L, hL⟩ => k ⟨L, fun y y' l => nn2 (hL (x, y, ()) (x, y', ()) fun i => match i with
      | .z => still_own L x
      | .s .z => ⟨fun _ => l, fun p => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq p (Nat.succ.inj o))).elim⟩)⟩
  · exact plain_firm A h (x, anyOf b, ()) fun ⟨n, c, L, hL⟩ => held_own x fun ⟨n', c', L', hx⟩ => k ⟨n + n', c ++ c', L ++ L', fun M J g y y' l => nn2 (hL M J g.left (x, y, ()) (x, y', ()) fun i => match i with
      | .z => hx M J g.right
      | .s .z => ⟨fun _ => l, fun p => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq p (Nat.succ.inj o))).elim⟩)⟩
/-- Every theorem of the system with sections is true in the structure with the further condition. -/
theorem sound_assigned {p : QF (den true)} (h : QThm sysOrdersAssigned p) : holds p :=
  (struct true).sound (S := sysOrdersAssigned) rfl
    (fun _ => fun {a k} ψ hψ => ⟨⟨fun x => holds (ψ x), match hψ with
      | .inl ⟨A, hA, e⟩ => by subst e; exact ok1_orders (Nat.le_add_right _ _) A hA
      | .inr ⟨o, A, hA, e⟩ => by subst o; subst e; exact ok1_plain A hA⟩, fun x => nn (ψ x)⟩)
    (fun _ => fun {a b k} ψ hψ => ⟨⟨fun x y => holds (ψ x y), match hψ with
      | .inl ⟨o, A, hA, e⟩ => by subst e; exact ok2_orders (Nat.le_add_right _ _) A hA fun h => o h.2
      | .inr ⟨o, A, hA, e⟩ => by subst o; subst e; exact ok2_plain A hA⟩, fun x y => nn (ψ x y)⟩) h

/-! ## Classes of the first order, correlations of the second, and none of the second -/
theorem pt_st {x y : den s .ind} (h : ¬¬ x = y) : x = y := pt_eq h
/-- Identity is identity: finitely many marks distinguish an individual from any other given one. -/
theorem holds_ident {x y : Pt} : holds (s := s) (ident (a := .ind) x y) ↔ ¬¬ x = y :=
  ⟨fun h c => c (agree_eq (L := [code x, code y]) (.head _) (.tail _ (.head _)) (same_iff.mp (match e : same [code x, code y] x y with
      | true => rfl
      | false => (((struct s).holds_imp.mp (h ⟨fun z : Pt => same [code x, code y] x z = true, fun _ k => k ⟨[code x, code y], fun (u : Pt) (w : Pt) (j : same [code x, code y] u w = true) =>
          not_congr (not_congr ⟨fun i => same_iff.mpr ((same_iff.mp i).trans (same_iff.mp j)), fun i => same_iff.mpr ((same_iff.mp i).trans (same_iff.mp j).symm)⟩)⟩, fun o => absurd o (by decide)⟩)
        (fun k => k (same_iff.mpr (.refl _ x)))) fun i => (nomatch e.symm.trans i)).elim)).2),
    fun h => (struct s).stable _ fun k => h fun h => k (h ▸ fun _ => (struct s).holds_imp.mpr id)⟩
/-- x has it to the next individual of its row. -/
def nextRel : den s (.fn2 .ind .ind 1) := ⟨fun (x y : Pt) => y = (x.1, x.2 + 1), fun o => absurd o (by decide), fun _ k => k ⟨1, [], [], fun _ _ g (_ : Pt) (_ : Pt) (_ : Pt) (_ : Pt) hx hy =>
  not_congr (not_congr (after_like g.pos (by decide) hx hy))⟩, fun h => absurd h.2 (by decide)⟩
theorem b0_like {n : Nat} {c : List Pt} {L : List Q} {M : List (Pt × Pt)} {J : Pt → Pt → Bool} (g : Fits n c L M J) {x x' : Pt} (hx : (x, x') ∈ M) : x = b0 ↔ x' = b0 :=
  after_like g.pos (Nat.zero_le _) (g.own b0 (.head _)) hx
/-- identity, between individuals other than b0 -/
def sameRel : den s (.fn2 .ind .ind 1) := ⟨fun (x y : Pt) => y = x ∧ x ≠ b0, fun o => absurd o (by decide), fun _ k => k ⟨0, [], [], fun _ _ g (_ : Pt) (_ : Pt) (_ : Pt) (_ : Pt) hx hy =>
  not_congr (not_congr (and_congr (after_like g.pos (Nat.zero_le _) hx hy) (not_congr (b0_like g hx))))⟩, fun h => absurd h.2 (by decide)⟩
/-! The four classes are predicative: they are made of the three classes. -/
def every : den s (Ty.pred1 .ind) := ⟨fun _ => True, fun _ k => k ⟨[], fun _ _ _ => Iff.rfl⟩, fun o => absurd o (by decide)⟩
theorem col_iff {x : Pt} : col x = 0 ↔ x = b0 := ⟨col_b0, fun h => h ▸ rfl⟩
/-- all but b0 -/
def most : den s (Ty.pred1 .ind) := ⟨fun (x : Pt) => x ≠ b0, fun _ k => k ⟨[], fun (x : Pt) (x' : Pt) (j : same [] x x' = true) => not_congr (not_congr (not_congr (col_iff.symm.trans
  ⟨fun h => col_iff.mp ((same_iff.mp j).1.symm.trans h), fun h => (same_iff.mp j).1.trans (col_iff.mpr h)⟩)))⟩, fun o => absurd o (by decide)⟩
theorem col_head (r : Q) : col (r, 0) ≠ 2 := by
  cases r with
  | nil => exact fun h => absurd (show 0 = 2 from h) (by decide)
  | cons _ _ => exact fun h => absurd (show 1 = 2 from h) (by decide)
theorem col_number (r : Q) : (m : Nat) → (col (r, m) = 2 ↔ m ≠ 0)
  | 0 => ⟨fun h => (col_head r h).elim, fun h => (h rfl).elim⟩
  | m + 1 => ⟨fun _ h => Nat.noConfusion h, fun _ => col_succ r .nil m⟩
theorem col_two {x : Pt} : col x = 2 ↔ x.2 ≠ 0 := col_number x.1 x.2
/-- all that are not the first of their row -/
def later : den s (Ty.pred1 .ind) := ⟨fun (x : Pt) => x.2 ≠ 0, fun _ k => k ⟨[], fun (x : Pt) (x' : Pt) (j : same [] x x' = true) => not_congr (not_congr (col_two.symm.trans
  ⟨fun h => col_two.mp ((same_iff.mp j).1.symm.trans h), fun h => (same_iff.mp j).1.trans (col_two.mpr h)⟩))⟩, fun o => absurd o (by decide)⟩
theorem corr_next : PStruct.Matched (T := Pt) (fun x y => holds (s := s) (.app2 nextRel x y)) (fun x => holds (s := s) (.app1 every x)) fun y => holds (s := s) (.app1 later y) :=
  ⟨ManyRows.corr_next.left, ManyRows.corr_next.right, ManyRows.corr_next.dom, ManyRows.corr_next.cdom⟩
theorem corr_same : PStruct.Matched (T := Pt) (fun x y => holds (s := s) (.app2 sameRel x y)) (fun x => holds (s := s) (.app1 most x)) fun y => holds (s := s) (.app1 most y) :=
  ⟨ManyRows.corr_same.left, ManyRows.corr_same.right, ManyRows.corr_same.dom, ManyRows.corr_same.cdom⟩
theorem oneOne_iff (U : Pt → Pt → QF (den s)) (α β : Pt → QF (den s)) : holds (oneOne (V := den s) (a := .ind) (b := .ind) U α β) ↔ PStruct.Matched (fun x y => holds (U x y)) (fun x => holds (α x)) fun y => holds (β y) :=
  PStruct.holds_oneOne (M := struct s) (fun _ _ => holds_ident) pt_st U α β
/-- No function of the second order correlates all individuals with all but b0. -/
theorem no_correlation (U : den s (.fn2 .ind .ind 1)) : ¬ PStruct.Matched (T := Pt) (fun x y => holds (s := s) (.app2 U x y)) (fun x => holds (s := s) (.app1 every x)) fun y => holds (s := s) (.app1 most y) := fun h =>
  no_bijection (T := fun x y => holds (s := s) (.app2 U x y)) (fun k => (ok2 U).2.1 rfl fun ⟨n, c, L, h⟩ => k ⟨n, c, L, fun M J g P h0 o m x x' y y' hx hy => h M J ⟨g, P, fun p hp => (by cases hp with
      | head => exact h0
      | tail _ hp => exact o p hp), m⟩ x x' y y' hx hy⟩)
    h.left h.right (fun x => (h.dom x).mp fun k => k trivial) (fun y ne => (h.cdom y).mp fun k => k ne) fun x t => (h.cdom b0).mpr (fun k => k ⟨x, t⟩) fun h => h rfl
/-- The unit class of an individual other than b0 is not predicative. -/
theorem no_unit {x : Pt} (hx : x ≠ b0) : ¬ holds (s := s) (unitGiven (V := den s) (a := .ind) x) := fun h => (struct s).holds_ex.mp h fun ⟨φ, h⟩ => (ok1 φ).1 rfl fun ⟨L, hφ⟩ => by
  let r := newRow L (fun m => mark (x.1, m)) (x.2 + 1) [x.1] .nil
  have al : Same L (x.1, x.2) (r, x.2) := ⟨col_same (fun e => nomatch e) fun e0 e1 => hx (pt_of e1 e0), fun q hq => (mark_new (W := fun m => mark (x.1, m)) (Nat.lt_succ_self _) hq).symm⟩
  have h1 := ((struct s).holds_iff.mp (h x)).mpr (holds_ident.mpr fun k => k rfl)
  have h2 := (hφ x (r, x.2) (same_iff.mpr al)).mp h1
  exact holds_ident.mp (((struct s).holds_iff.mp (h (r, x.2))).mp h2) fun e => newRow_new (L := L) (W := fun m => mark (x.1, m)) (l := x.2 + 1) (ex := [x.1]) (t := .nil)
    ((fun q (h : q = x.1) => (by rw [h]; exact .head _ : q ∈ [x.1])) _ (congrArg (fun p : Pt => p.1) e))
/-- That of b0 is. -/
theorem unit_b0 : holds (s := s) (unitGiven (V := den s) (a := .ind) b0) :=
  (struct s).holds_ex.mpr fun k => k ⟨⟨fun (x : Pt) => x = b0, fun _ k => k ⟨[], fun (x : Pt) (x' : Pt) (j : same [] x x' = true) => not_congr (not_congr (col_iff.symm.trans
    ⟨fun h => col_iff.mp ((same_iff.mp j).1.symm.trans h), fun h => (same_iff.mp j).1.trans (col_iff.mpr h)⟩))⟩, fun o => absurd o (by decide)⟩,
    fun _ => (struct s).holds_iff.mpr holds_ident.symm⟩
end Coloured
end ManyRows

/-- ✱73·88 for predicative classes of individuals α, β, γ, δ, and correlations of the second order, given and asserted, written out -/
@[reducible] def second_73_88 {V : Ty → Type} (R T : V (.fn2 .ind .ind 1)) (α β γ δ : V (Ty.pred1 .ind)) : QF V :=
  imp (crossedOf (fun x y => .app2 R x y) (fun y x => .app2 T y x) (fun x => .app1 α x) (fun x => .app1 δ x) (fun y => .app1 β y) fun y => .app1 γ y) (correlated 1 α β)
namespace ManyRows.Coloured
variable {s : Bool}
theorem crossed_true : holds (s := s) (crossedOf (fun x y => .app2 nextRel x y) (fun y x => .app2 sameRel y x) (fun x => .app1 every x) (fun x => .app1 most x) (fun y => .app1 most y) fun y => .app1 later y) :=
  (struct s).holds_and.mpr ⟨(struct s).holds_and.mpr ⟨(struct s).holds_and.mpr ⟨(oneOne_iff _ _ _).mpr corr_next, (oneOne_iff _ _ _).mpr corr_same⟩,
    fun (_ : Pt) => (struct s).holds_imp.mpr fun h k => h fun h => k fun e => h (e ▸ rfl)⟩, fun (_ : Pt) => (struct s).holds_imp.mpr fun _ k => k trivial⟩
theorem false_second : ¬ holds (s := s) (second_73_88 nextRel sameRel every most later most) := fun h =>
  (struct s).holds_ex.mp ((struct s).holds_imp.mp h crossed_true) fun ⟨U, h⟩ => no_correlation U ((oneOne_iff _ _ _).mp h)
/-- Two predicative classes, all the individuals and all but b0, have in the structure for the system of orders a correlation of the third order and none of the second. -/
theorem third_not_second : holds (s := false) (correlated 2 every most) ∧ ¬ holds (s := false) (correlated 1 every most) :=
  ⟨(struct false).holds_imp.mp (sound_orders (order_kept (i := 1) (j := 1) (m := 2) (by decide) (by decide) (by decide) nextRel sameRel (fun x => .app1 every x) (fun x => .app1 most x) (fun y => .app1 most y) fun y => .app1 later y)) crossed_true,
    fun h => (struct false).holds_ex.mp h fun ⟨U, h⟩ => no_correlation U ((oneOne_iff _ _ _).mp h)⟩
end ManyRows.Coloured
/-- ✱73·88 for predicative classes of individuals and given correlations of the second order: that there is a correlation of the second order is not a theorem of the system of orders. -/
theorem second_order_fails_predicative : ¬ ∀ (V : Ty → Type) (R T : V (.fn2 .ind .ind 1)) (α β γ δ : V (Ty.pred1 .ind)), QThm (sysOrdersFrm (V := V)) (second_73_88 R T α β γ δ) := fun h =>
  ManyRows.Coloured.false_second (ManyRows.Coloured.sound_orders (h _ _ _ _ _ _ _))
/-- Nor is it one of the system in which F!(c, x), c being assigned, is a predicative function of x for every F! that has no apparent variables but individuals. -/
theorem second_order_fails_assigned : ¬ ∀ (V : Ty → Type) (R T : V (.fn2 .ind .ind 1)) (α β γ δ : V (Ty.pred1 .ind)), QThm (sysOrdersAssigned (V := V)) (second_73_88 R T α β γ δ) := fun h =>
  ManyRows.Coloured.false_second (ManyRows.Coloured.sound_assigned (h _ _ _ _ _ _ _))
end WithoutRed
end PM

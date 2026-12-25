import PM.WithoutRed.Struct
/-!
  Moves of a block of three rows, for PM/WithoutRed/Blocks.lean (docs/REDUCIBILITY_MAP_RELATIONS.md).

  A block has the individuals a₀, a₁, …, d₀, d₁, … and f₀, f₁, …. aₖ and dₖ are partners. A move (`Mv`) is a one-one map of the block onto itself that, like its inverse, takes late partners to late partners, and late f's to
  late f's: `Away`. A small move of degree n (`Small n`) takes partners to partners and f's to f's throughout, and leaves the individuals with numbers below n where they are.

  `conj`: if g is a move, then g s g⁻¹ is small of degree n for every s that is small of some great enough degree.

  The shift h (`hTo`, `hOf`) takes aₖ to aₖ₊₁, d₀ to a₀, dₖ₊₁ to dₖ, and leaves the f's. It is no move. But `one_class`: if a class of individuals of the block has all or none of the a's from some number on, and so for the d's and the f's, then
  some move takes this class to the class to which h takes it. And `two_points`: h agrees with some move on any two individuals.
-/
namespace PM
namespace WithoutRed
namespace Blocks
-- No injectivity lemmas are generated for the types here: none is used, and Lean's would use `propext`.
set_option genInjectivity false in
inductive W where
  | a (k : Nat)
  | d (k : Nat)
  | f (k : Nat)
def num : W → Nat
  | .a k => k
  | .d k => k
  | .f k => k
theorem a_inj {j k : Nat} (h : W.a j = .a k) : j = k := congrArg num h
theorem d_inj {j k : Nat} (h : W.d j = .d k) : j = k := congrArg num h
theorem f_inj {j k : Nat} (h : W.f j = .f k) : j = k := congrArg num h
/-- Late partners go to late partners, late f's to late f's. -/
def Away (g : W → W) : Prop := ∀ M, ∃ N, ∀ k, N ≤ k → ∃ j i, M ≤ j ∧ M ≤ i ∧ g (.a k) = .a j ∧ g (.d k) = .d j ∧ g (.f k) = .f i
theorem Away.comp {g h : W → W} (p : Away g) (q : Away h) : Away fun w => g (h w) := fun M =>
  have ⟨N, p⟩ := p M
  have ⟨N', q⟩ := q N
  ⟨N', fun k hk => have ⟨j, i, hj, hi, e1, e2, e3⟩ := q k hk
    have ⟨j', _, hj', _, e1', e2', _⟩ := p j hj
    have ⟨_, i', _, hi', _, _, e3'⟩ := p i hi
    ⟨j', i', hj', hi', (congrArg g e1).trans e1', (congrArg g e2).trans e2', (congrArg g e3).trans e3'⟩⟩
theorem Away.id : Away fun w => w := fun M => ⟨M, fun k hk => ⟨k, k, hk, hk, rfl, rfl, rfl⟩⟩
set_option genInjectivity false in
structure Mv where
  to : W → W
  of : W → W
  to_of : ∀ w, to (of w) = w
  of_to : ∀ w, of (to w) = w
  far : Away to
  far' : Away of
def Mv.one : Mv := ⟨fun w => w, fun w => w, fun _ => rfl, fun _ => rfl, Away.id, Away.id⟩
def Mv.inv (g : Mv) : Mv := ⟨g.of, g.to, g.of_to, g.to_of, g.far', g.far⟩
/-- first h, then g -/
def Mv.comp (g h : Mv) : Mv := ⟨fun w => g.to (h.to w), fun w => h.of (g.of w), fun w => (congrArg g.to (h.to_of _)).trans (g.to_of w), fun w => (congrArg h.of (g.of_to _)).trans (h.of_to w), g.far.comp h.far, h.far'.comp g.far'⟩
def Small (n : Nat) (s : Mv) : Prop := ∀ k, ∃ j i, s.to (.a k) = .a j ∧ s.to (.d k) = .d j ∧ s.to (.f k) = .f i ∧ (k < n → j = k ∧ i = k)
theorem Small.one (n : Nat) : Small n .one := fun k => ⟨k, k, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem Small.less {m n : Nat} (h : n ≤ m) {s : Mv} (p : Small m s) : Small n s := fun k =>
  have ⟨j, i, e1, e2, e3, l⟩ := p k
  ⟨j, i, e1, e2, e3, fun hk => l (Nat.lt_of_lt_of_le hk h)⟩
/-- What has a number below the degree stays. -/
theorem Small.stays {m : Nat} {s : Mv} (p : Small m s) : ∀ w, num w < m → s.to w = w
  | .a k, h => have ⟨_, _, e, _, _, l⟩ := p k; e.trans (congrArg W.a (l h).1)
  | .d k, h => have ⟨_, _, _, e, _, l⟩ := p k; e.trans (congrArg W.d (l h).1)
  | .f k, h => have ⟨_, _, _, _, e, l⟩ := p k; e.trans (congrArg W.f (l h).2)
theorem Mv.inj (g : Mv) {v w : W} (h : g.to v = g.to w) : v = w := (g.of_to v).symm.trans ((congrArg g.of h).trans (g.of_to w))
theorem Mv.to_eq (g : Mv) {v w : W} (h : g.of w = v) : g.to v = w := (congrArg g.to h.symm).trans (g.to_of w)
/-- finitely many numbers have a bound -/
theorem bound (F : Nat → Nat) : ∀ N, ∃ B, ∀ k, k < N → F k < B
  | 0 => ⟨0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | N + 1 => have ⟨B, h⟩ := bound F N
    ⟨B + (F N + 1), fun k hk => match Nat.lt_or_ge k N with
      | .inl l => Nat.lt_of_lt_of_le (h k l) (Nat.le_add_right _ _)
      | .inr l => (Nat.le_antisymm (Nat.le_of_lt_succ hk) l) ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _)⟩
theorem conj (g : Mv) (n : Nat) : ∃ m, ∀ s, Small m s → Small n ((g.comp s).comp g.inv) :=
  have ⟨N, p⟩ := g.far' 0
  have ⟨N', q⟩ := g.far 0
  have ⟨B₁, b₁⟩ := bound (fun k => num (g.of (.a k))) (N + n)
  have ⟨B₂, b₂⟩ := bound (fun k => num (g.of (.d k))) (N + n)
  have ⟨B₃, b₃⟩ := bound (fun k => num (g.of (.f k))) (N + n)
  have l₁ : B₁ ≤ N' + (B₁ + (B₂ + B₃)) := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have l₂ : B₂ ≤ N' + (B₁ + (B₂ + B₃)) := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)
  have l₃ : B₃ ≤ N' + (B₁ + (B₂ + B₃)) := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)
  ⟨N' + (B₁ + (B₂ + B₃)), fun s hs k =>
    have stay (w : W) (h : num (g.of w) < N' + (B₁ + (B₂ + B₃))) : g.to (s.to (g.of w)) = w := (congrArg g.to (hs.stays _ h)).trans (g.to_of w)
    match Nat.lt_or_ge k (N + n) with
    | .inl hk => ⟨k, k, stay _ (Nat.lt_of_lt_of_le (b₁ k hk) l₁), stay _ (Nat.lt_of_lt_of_le (b₂ k hk) l₂), stay _ (Nat.lt_of_lt_of_le (b₃ k hk) l₃), fun _ => ⟨rfl, rfl⟩⟩
    | .inr hk =>
      have ⟨j, i, _, _, e1, e2, e3⟩ := p k (Nat.le_trans (Nat.le_add_right _ _) hk)
      have x : ∃ j', g.to (s.to (g.of (.a k))) = .a j' ∧ g.to (s.to (g.of (.d k))) = .d j' := match Nat.lt_or_ge j (N' + (B₁ + (B₂ + B₃))) with
        | .inl h => ⟨k, stay _ (e1 ▸ h), stay _ (e2 ▸ h)⟩
        | .inr h =>
          have ⟨j₁, _, u1, u2, _, _⟩ := hs j
          have late : N' ≤ j₁ := match Nat.lt_or_ge j₁ (N' + (B₁ + (B₂ + B₃))) with
            | .inl l => (Nat.not_lt_of_le h ((a_inj (s.inj (u1.trans (hs.stays (.a j₁) l).symm))).symm ▸ l)).elim
            | .inr l => Nat.le_trans (Nat.le_add_right _ _) l
          have ⟨j', _, _, _, v1, v2, _⟩ := q j₁ late
          ⟨j', (congrArg (fun w => g.to (s.to w)) e1).trans ((congrArg g.to u1).trans v1), (congrArg (fun w => g.to (s.to w)) e2).trans ((congrArg g.to u2).trans v2)⟩
      have y : ∃ i', g.to (s.to (g.of (.f k))) = .f i' := match Nat.lt_or_ge i (N' + (B₁ + (B₂ + B₃))) with
        | .inl h => ⟨k, stay _ (e3 ▸ h)⟩
        | .inr h =>
          have ⟨_, i₁, _, _, u3, _⟩ := hs i
          have late : N' ≤ i₁ := match Nat.lt_or_ge i₁ (N' + (B₁ + (B₂ + B₃))) with
            | .inl l => (Nat.not_lt_of_le h ((f_inj (s.inj (u3.trans (hs.stays (.f i₁) l).symm))).symm ▸ l)).elim
            | .inr l => Nat.le_trans (Nat.le_add_right _ _) l
          have ⟨_, i', _, _, _, _, v3⟩ := q i₁ late
          ⟨i', (congrArg (fun w => g.to (s.to w)) e3).trans ((congrArg g.to u3).trans v3)⟩
      have ⟨j', x1, x2⟩ := x
      have ⟨i', y1⟩ := y
      ⟨j', i', x1, x2, y1, fun hn => (Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_left _ _) hk) hn).elim⟩⟩

/-! ## The shift -/
def hTo : W → W
  | .a k => .a (k + 1)
  | .d 0 => .a 0
  | .d (k + 1) => .d k
  | .f k => .f k
def hOf : W → W
  | .a 0 => .d 0
  | .a (k + 1) => .a k
  | .d k => .d (k + 1)
  | .f k => .f k
theorem h_to_of : ∀ w, hTo (hOf w) = w
  | .a 0 => rfl
  | .a (_ + 1) => rfl
  | .d _ => rfl
  | .f _ => rfl
theorem h_of_to : ∀ w, hOf (hTo w) = w
  | .a _ => rfl
  | .d 0 => rfl
  | .d (_ + 1) => rfl
  | .f _ => rfl
/-! ## Three moves, and a move put one place later -/
/-- a₀ ↦ a₁ ↦ d₀ ↦ a₀ -/
def cTo : W → W
  | .a 0 => .a 1
  | .a 1 => .d 0
  | .a (k + 2) => .a (k + 2)
  | .d 0 => .a 0
  | .d (k + 1) => .d (k + 1)
  | .f k => .f k
def cOf : W → W
  | .a 0 => .d 0
  | .a 1 => .a 0
  | .a (k + 2) => .a (k + 2)
  | .d 0 => .a 1
  | .d (k + 1) => .d (k + 1)
  | .f k => .f k
theorem late2 {M k : Nat} (h : M + 2 ≤ k) : ∃ j, k = j + 2 ∧ M ≤ j := match k, h with
  | 0, h => (Nat.not_succ_le_zero _ h).elim
  | 1, h => (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)).elim
  | j + 2, h => ⟨j, rfl, Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)⟩
def cyc : Mv where
  to := cTo
  of := cOf
  to_of | .a 0 => rfl | .a 1 => rfl | .a (_ + 2) => rfl | .d 0 => rfl | .d (_ + 1) => rfl | .f _ => rfl
  of_to | .a 0 => rfl | .a 1 => rfl | .a (_ + 2) => rfl | .d 0 => rfl | .d (_ + 1) => rfl | .f _ => rfl
  far M := ⟨M + 2, fun _ hk => have ⟨j, e, h⟩ := late2 hk; e ▸ ⟨j + 2, j + 2, Nat.le_trans h (Nat.le_add_right _ _), Nat.le_trans h (Nat.le_add_right _ _), rfl, rfl, rfl⟩⟩
  far' M := ⟨M + 2, fun _ hk => have ⟨j, e, h⟩ := late2 hk; e ▸ ⟨j + 2, j + 2, Nat.le_trans h (Nat.le_add_right _ _), Nat.le_trans h (Nat.le_add_right _ _), rfl, rfl, rfl⟩⟩
/-- the a's and the d's go up by one, and the f's down by two: f₀ ↦ a₀, f₁ ↦ d₀ -/
def upTo : W → W
  | .a k => .a (k + 1)
  | .d k => .d (k + 1)
  | .f 0 => .a 0
  | .f 1 => .d 0
  | .f (k + 2) => .f k
def upOf : W → W
  | .a 0 => .f 0
  | .a (k + 1) => .a k
  | .d 0 => .f 1
  | .d (k + 1) => .d k
  | .f k => .f (k + 2)
theorem up_far : Away upTo := fun M => ⟨M + 2, fun _ hk => have ⟨j, e, h⟩ := late2 hk; e ▸ ⟨j + 3, j, Nat.le_trans h (Nat.le_add_right _ _), h, rfl, rfl, rfl⟩⟩
theorem up_far' : Away upOf := fun M => ⟨M + 2, fun _ hk => have ⟨j, e, h⟩ := late2 hk; e ▸ ⟨j + 1, j + 4, Nat.le_trans h (Nat.le_add_right _ _), Nat.le_trans h (Nat.le_add_right _ _), rfl, rfl, rfl⟩⟩
def up : Mv where
  to := upTo
  of := upOf
  to_of | .a 0 => rfl | .a (_ + 1) => rfl | .d 0 => rfl | .d (_ + 1) => rfl | .f _ => rfl
  of_to | .a _ => rfl | .d _ => rfl | .f 0 => rfl | .f 1 => rfl | .f (_ + 2) => rfl
  far := up_far
  far' := up_far'
/-- the a's and the d's go down by one, and the f's up by two, with d₀ ↦ a₀, a₀ ↦ f₀, a₁ ↦ f₁ -/
def downOf : W → W
  | .a 0 => .d 0
  | .a (k + 1) => .a (k + 2)
  | .d k => .d (k + 1)
  | .f 0 => .a 0
  | .f 1 => .a 1
  | .f (k + 2) => .f k
def downTo : W → W
  | .a 0 => .f 0
  | .a 1 => .f 1
  | .a (k + 2) => .a (k + 1)
  | .d 0 => .a 0
  | .d (k + 1) => .d k
  | .f k => .f (k + 2)
def down : Mv where
  to := downTo
  of := downOf
  to_of | .a 0 => rfl | .a (_ + 1) => rfl | .d _ => rfl | .f 0 => rfl | .f 1 => rfl | .f (_ + 2) => rfl
  of_to | .a 0 => rfl | .a 1 => rfl | .a (_ + 2) => rfl | .d 0 => rfl | .d (_ + 1) => rfl | .f _ => rfl
  far M := ⟨M + 2, fun _ hk => have ⟨j, e, h⟩ := late2 hk; e ▸ ⟨j + 1, j + 4, Nat.le_trans h (Nat.le_add_right _ _), Nat.le_trans h (Nat.le_add_right _ _), rfl, rfl, rfl⟩⟩
  far' M := ⟨M + 2, fun _ hk => have ⟨j, e, h⟩ := late2 hk; e ▸ ⟨j + 3, j, Nat.le_trans h (Nat.le_add_right _ _), h, rfl, rfl, rfl⟩⟩
/-- the next in the row -/
def nx : W → W
  | .a k => .a (k + 1)
  | .d k => .d (k + 1)
  | .f k => .f (k + 1)
/-- g one place later: the first of each row stays -/
def later (g : W → W) : W → W
  | .a 0 => .a 0
  | .d 0 => .d 0
  | .f 0 => .f 0
  | .a (k + 1) => nx (g (.a k))
  | .d (k + 1) => nx (g (.d k))
  | .f (k + 1) => nx (g (.f k))
theorem later_nx (g : W → W) : ∀ w, later g (nx w) = nx (g w)
  | .a _ => rfl
  | .d _ => rfl
  | .f _ => rfl
theorem later_comp {g h : W → W} (e : ∀ w, g (h w) = w) : ∀ w, later g (later h w) = w
  | .a 0 => rfl
  | .d 0 => rfl
  | .f 0 => rfl
  | .a (k + 1) => (later_nx g _).trans (congrArg nx (e (.a k)))
  | .d (k + 1) => (later_nx g _).trans (congrArg nx (e (.d k)))
  | .f (k + 1) => (later_nx g _).trans (congrArg nx (e (.f k)))
theorem later_far {g : W → W} (p : Away g) : Away (later g) := fun M =>
  have ⟨N, p⟩ := p M
  ⟨N + 1, fun k hk => match k, hk with
    | 0, hk => (Nat.not_succ_le_zero _ hk).elim
    | k + 1, hk => have ⟨j, i, hj, hi, e1, e2, e3⟩ := p k (Nat.le_of_succ_le_succ hk)
      ⟨j + 1, i + 1, Nat.le_succ_of_le hj, Nat.le_succ_of_le hi, congrArg nx e1, congrArg nx e2, congrArg nx e3⟩⟩
def Mv.later (g : Mv) : Mv := ⟨Blocks.later g.to, Blocks.later g.of, later_comp g.to_of, later_comp g.of_to, later_far g.far, later_far g.far'⟩
/-- h is made of h put one place later, and of the cycle -/
theorem h_later : ∀ w, Blocks.later hOf (cOf w) = hOf w
  | .a 0 => rfl
  | .a 1 => rfl
  | .a (_ + 2) => rfl
  | .d 0 => rfl
  | .d (_ + 1) => rfl
  | .f 0 => rfl
  | .f (_ + 1) => rfl
/-! ## One class -/
/-- From N on, X has all or none of each row. -/
def Late (N : Nat) (X : W → Prop) : Prop := ∀ k, N ≤ k → (X (.a k) ↔ X (.a N)) ∧ (X (.d k) ↔ X (.d N)) ∧ (X (.f k) ↔ X (.f N))
theorem em' (P : Prop) : ¬¬ (P ∨ ¬ P) := fun h => h (.inr fun p => h (.inl p))
theorem one_class : ∀ N (X : W → Prop), Late N X → ¬¬ ∃ g : Mv, ∀ w, X (g.of w) ↔ X (hOf w)
  | 0, X, l => fun c => em' (X (.a 0)) fun α => em' (X (.d 0)) fun δ => em' (X (.f 0)) fun φ =>
    have A k := (l k (Nat.zero_le _)).1
    have D k := (l k (Nat.zero_le _)).2.1
    have F k := (l k (Nat.zero_le _)).2.2
    -- X has the a's if and only if it has the d's
    have like (h : X (.a 0) ↔ X (.d 0)) : ∃ g : Mv, ∀ w, X (g.of w) ↔ X (hOf w) := ⟨.one, fun
      | .a 0 => h
      | .a (k + 1) => (A (k + 1)).trans (A k).symm
      | .d k => (D k).trans (D (k + 1)).symm
      | .f _ => Iff.rfl⟩
    have fd (h : X (.f 0) ↔ X (.d 0)) : ∃ g : Mv, ∀ w, X (g.of w) ↔ X (hOf w) := ⟨up, fun
      | .a 0 => h
      | .a (_ + 1) => Iff.rfl
      | .d 0 => (F 1).trans (h.trans (D 1).symm)
      | .d (k + 1) => (D k).trans (D (k + 2)).symm
      | .f k => (F (k + 2)).trans (F k).symm⟩
    have fa (h : X (.f 0) ↔ X (.a 0)) : ∃ g : Mv, ∀ w, X (g.of w) ↔ X (hOf w) := ⟨down, fun
      | .a 0 => Iff.rfl
      | .a (k + 1) => (A (k + 2)).trans (A k).symm
      | .d _ => Iff.rfl
      | .f 0 => h.symm
      | .f 1 => (A 1).trans (h.symm.trans (F 1).symm)
      | .f (k + 2) => (F k).trans (F (k + 2)).symm⟩
    have yes {P Q : Prop} (p : P) (q : Q) : P ↔ Q := ⟨fun _ => q, fun _ => p⟩
    have no {P Q : Prop} (p : ¬ P) (q : ¬ Q) : P ↔ Q := ⟨fun h => (p h).elim, fun h => (q h).elim⟩
    c (match α, δ, φ with
      | .inl p, .inl q, _ => like (yes p q)
      | .inr p, .inr q, _ => like (no p q)
      | .inl p, .inr _, .inl r => fa (yes r p)
      | .inl _, .inr q, .inr r => fd (no r q)
      | .inr _, .inl q, .inl r => fd (yes r q)
      | .inr p, .inl _, .inr r => fa (no r p))
  | N + 1, X, l => fun c => one_class N (fun w => X (nx w)) (fun k hk => l (k + 1) (Nat.succ_le_succ hk)) fun ⟨g, h⟩ => c ⟨cyc.comp g.later, fun w => by
    show X (Blocks.later g.of (cOf w)) ↔ X (hOf w)
    rw [← h_later w]
    exact match cOf w with
      | .a 0 => Iff.rfl
      | .d 0 => Iff.rfl
      | .f 0 => Iff.rfl
      | .a (k + 1) => h (.a k)
      | .d (k + 1) => h (.d k)
      | .f (k + 1) => h (.f k)⟩
/-- exchange of the a's and the d's -/
def xch : W → W
  | .a k => .d k
  | .d k => .a k
  | .f k => .f k
theorem xch_xch : ∀ w, xch (xch w) = w
  | .a _ => rfl
  | .d _ => rfl
  | .f _ => rfl
theorem xch_h : ∀ w, xch (hOf (xch w)) = hTo w
  | .a _ => rfl
  | .d 0 => rfl
  | .d (_ + 1) => rfl
  | .f _ => rfl
theorem xch_far {g : W → W} (p : Away g) : Away fun w => xch (g (xch w)) := fun M =>
  have ⟨N, p⟩ := p M
  ⟨N, fun k hk => have ⟨j, i, hj, hi, e1, e2, e3⟩ := p k hk; ⟨j, i, hj, hi, congrArg xch e2, congrArg xch e1, congrArg xch e3⟩⟩
theorem xch_comp {g h : W → W} (e : ∀ w, g (h w) = w) (w : W) : xch (g (xch (xch (h (xch w))))) = w := (congrArg (fun v => xch (g v)) (xch_xch _)).trans ((congrArg xch (e _)).trans (xch_xch w))
/-- the same for the inverse of h -/
theorem one_class' (N : Nat) (X : W → Prop) (l : Late N X) : ¬¬ ∃ g : Mv, ∀ w, X (g.of w) ↔ X (hTo w) := fun c =>
  one_class N (fun w => X (xch w)) (fun k hk => ⟨(l k hk).2.1, (l k hk).1, (l k hk).2.2⟩) fun ⟨g, h⟩ =>
    c ⟨⟨fun w => xch (g.to (xch w)), fun w => xch (g.of (xch w)), xch_comp g.to_of, xch_comp g.of_to, xch_far g.far, xch_far g.far'⟩, fun w => (h (xch w)).trans (xch_h w ▸ Iff.rfl)⟩
/-! ## Two individuals -/
/-- the cycle, and so on, each time one place later: it agrees with h below N - 1 -/
def cycles : Nat → Mv
  | 0 => .one
  | N + 1 => cyc.comp (cycles N).later
theorem cycles_h : ∀ N w, w = .a 0 ∨ num w + 1 < N + 1 → (cycles (N + 1)).of w = hOf w
  | 0, _, h => match h with
    | .inl h => h ▸ rfl
    | .inr h => (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h)).elim
  | N + 1, w, h => (match w, h with
    | .a 0, _ => rfl
    | .a 1, _ => rfl
    | .a (_ + 2), .inl h => nomatch h
    | .a (k + 2), .inr h => congrArg nx (cycles_h N (.a (k + 1)) (.inr (Nat.lt_of_succ_lt_succ h)))
    | .d 0, _ => congrArg nx (cycles_h N (.a 0) (.inl rfl))
    | .d (_ + 1), .inl h => nomatch h
    | .d (k + 1), .inr h => congrArg nx (cycles_h N (.d k) (.inr (Nat.lt_of_succ_lt_succ h)))
    | .f 0, _ => rfl
    | .f (_ + 1), .inl h => nomatch h
    | .f (k + 1), .inr h => congrArg nx (cycles_h N (.f k) (.inr (Nat.lt_of_succ_lt_succ h))) : later (cycles (N + 1)).of (cOf w) = hOf w)
theorem two_points (v w : W) : ∃ g : Mv, g.to v = hTo v ∧ g.to w = hTo w :=
  have at_ (u : W) (h : num (hTo u) + 1 < num (hTo v) + num (hTo w) + 1 + 1) : (cycles (num (hTo v) + num (hTo w) + 1 + 1)).to u = hTo u :=
    Mv.to_eq _ ((cycles_h _ _ (.inr h)).trans (h_of_to u))
  ⟨cycles (num (hTo v) + num (hTo w) + 1 + 1), at_ v (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_right _ _))), at_ w (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_left _ _)))⟩
/-! ## Exchange of two numbers in each row -/
def sw (p q k : Nat) : Nat := if k = p then q else if k = q then p else k
theorem sw_p (p q : Nat) : sw p q p = q := ite_eq_left rfl
theorem sw_q (p q : Nat) : sw p q q = p := if h : q = p then (ite_eq_left h).trans h else (ite_eq_right h).trans (ite_eq_left rfl)
theorem sw_else {p q k : Nat} (h : k ≠ p) (h' : k ≠ q) : sw p q k = k := (ite_eq_right h).trans (ite_eq_right h')
theorem sw_sw (p q k : Nat) : sw p q (sw p q k) = k :=
  if h : k = p then h ▸ (congrArg (sw p q) (sw_p p q)).trans (sw_q p q) else if h' : k = q then h' ▸ (congrArg (sw p q) (sw_q p q)).trans (sw_p p q)
    else (congrArg (sw p q) (sw_else h h')).trans (sw_else h h')
def swTo (p q : Nat) : W → W
  | .a k => .a (sw p q k)
  | .d k => .d (sw p q k)
  | .f k => .f (sw p q k)
theorem swTo_twice (p q : Nat) : ∀ w, swTo p q (swTo p q w) = w
  | .a k => congrArg W.a (sw_sw p q k)
  | .d k => congrArg W.d (sw_sw p q k)
  | .f k => congrArg W.f (sw_sw p q k)
theorem sw_far (p q : Nat) : Away (swTo p q) := fun M => ⟨M + (p + q + 1), fun k hk =>
  have l : p + q < k := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _)) hk
  have e : sw p q k = k := sw_else (fun h => Nat.not_lt_of_le (Nat.le_add_right p q) (h ▸ l)) (fun h => Nat.not_lt_of_le (Nat.le_add_left q p) (h ▸ l))
  have m : M ≤ k := Nat.le_trans (Nat.le_add_right _ _) hk
  ⟨k, k, m, m, congrArg W.a e, congrArg W.d e, congrArg W.f e⟩⟩
def swap (p q : Nat) : Mv := ⟨swTo p q, swTo p q, swTo_twice p q, swTo_twice p q, sw_far p q, sw_far p q⟩
theorem swap_small {n p q : Nat} (hp : n ≤ p) (hq : n ≤ q) : Small n (swap p q) := fun k =>
  ⟨sw p q k, sw p q k, rfl, rfl, rfl, fun h =>
    have e : sw p q k = k := sw_else (fun e => Nat.not_lt_of_le hp (e ▸ h)) (fun e => Nat.not_lt_of_le hq (e ▸ h))
    ⟨e, e⟩⟩
/-! ## No m + 1 things correspond to m things -/
theorem pigeon : ∀ (m : Nat) (P : Nat → Nat → Prop), (∀ i, i < m + 1 → ¬¬ ∃ j, j < m ∧ P i j) → (∀ i i' j, i < m + 1 → i' < m + 1 → P i j → P i' j → i = i') → False
  | 0, _, h, _ => h 0 (Nat.lt_succ_self 0) fun ⟨_, hj, _⟩ => Nat.not_lt_zero _ hj
  | m + 1, P, h, u => h (m + 1) (Nat.lt_succ_self _) fun ⟨j₀, h₀, p₀⟩ =>
    -- what the last one has is given to whichever has the number m
    pigeon m (fun i j => ∃ j', P i j' ∧ ((j' = m ∧ j = j₀) ∨ (j' < m ∧ j = j')))
      (fun i hi c => h i (Nat.lt_succ_of_lt hi) fun ⟨j, hj, p⟩ =>
        have ne : i ≠ m + 1 := fun e => Nat.lt_irrefl _ (e ▸ hi)
        match Nat.lt_or_ge j m with
        | .inl l => c ⟨j, l, j, p, .inr ⟨l, rfl⟩⟩
        | .inr l =>
          have e : j = m := Nat.le_antisymm (Nat.le_of_lt_succ hj) l
          have : j₀ < m := match Nat.lt_or_ge j₀ m with
            | .inl l => l
            | .inr l => (ne (u i (m + 1) j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _) p ((e.trans (Nat.le_antisymm (Nat.le_of_lt_succ h₀) l).symm) ▸ p₀))).elim
          c ⟨j₀, this, j, p, .inl ⟨e, rfl⟩⟩)
      (fun i i' _ hi hi' ⟨k, p, a⟩ ⟨k', p', a'⟩ =>
        have ne {i : Nat} (hi : i < m + 1) : i ≠ m + 1 := fun e => Nat.lt_irrefl _ (e ▸ hi)
        have same (e : k = k') : i = i' := u i i' k (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hi') p (e ▸ p')
        match a, a' with
        | .inl a, .inl a' => same (a.1.trans a'.1.symm)
        | .inr a, .inr a' => same (a.2.symm.trans a'.2)
        | .inl a, .inr a' => (ne hi' (u i' (m + 1) j₀ (Nat.lt_succ_of_lt hi') (Nat.lt_succ_self _) ((a'.2.symm.trans a.2) ▸ p') p₀)).elim
        | .inr a, .inl a' => (ne hi (u i (m + 1) j₀ (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _) ((a.2.symm.trans a'.2) ▸ p) p₀)).elim)
end Blocks
end WithoutRed
end PM

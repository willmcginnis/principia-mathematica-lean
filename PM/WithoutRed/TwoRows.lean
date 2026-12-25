/-!
  Two rows of individuals, a₀, a₁, a₂, … and b₀, b₁, b₂, …, and the relations between them that a function without apparent variables but
  individuals can express (docs/SCHROEDER_BERNSTEIN.md). Nothing here speaks of formulas or of PM; PM/WithoutRed/Rows.lean makes a structure of it.

  The number of aₙ and of bₙ is n, and `other` exchanges aₙ and bₙ. `cut p` exchanges them from the number p on, and leaves the others as they
  are. An individual is clear of the gap of n numbers from p on if its number is below p or is p + n at least (`Clear n p`). A relation T has the
  property of the structure (`Even2`) if for some n and every p ≥ n it does not change under `cut p` between individuals that are clear of the gap
  of n numbers from p on: far from the beginning, T cannot tell in which row two individuals stand that are not near one another.

  `no_bijection` and `not_correlates`: a relation with that property does not correlate all the individuals one to one with all but b₀,
  though the relation of each to the next one of its row correlates them with all but a₀ and b₀ (`next_correlates`). The reason is a count. Far
  enough out, T takes two individuals of the same number to two of the same number (or would not be one-one). So, for large N, the individuals
  that T takes to one with a number up to N come in pairs aₙ, bₙ; and they are as many as those they are taken to, 2N + 1, an odd number.
-/
namespace PM
namespace WithoutRed
namespace Rows

-- No injectivity lemmas are generated for the types here: none is used.
set_option genInjectivity false in
/-- the individuals: aₙ and bₙ -/
inductive Pt where
  | a (n : Nat)
  | b (n : Nat)
/-- the number of an individual -/
def ht : Pt → Nat
  | .a n => n
  | .b n => n
/-- the individual of the same number in the other row -/
def other : Pt → Pt
  | .a n => .b n
  | .b n => .a n
theorem other_other : ∀ x, other (other x) = x
  | .a _ => rfl
  | .b _ => rfl
theorem ht_other : ∀ x, ht (other x) = ht x
  | .a _ => rfl
  | .b _ => rfl
theorem other_ne : ∀ x, other x ≠ x
  | .a _ => nofun
  | .b _ => nofun
theorem a_inj {m n : Nat} (h : Pt.a m = Pt.a n) : m = n := by cases h; rfl
theorem b_inj {m n : Nat} (h : Pt.b m = Pt.b n) : m = n := by cases h; rfl
instance ptEq : DecidableEq Pt
  | .a m, .a n => match Nat.decEq m n with
    | .isTrue h => .isTrue (congrArg _ h)
    | .isFalse h => .isFalse fun k => h (a_inj k)
  | .b m, .b n => match Nat.decEq m n with
    | .isTrue h => .isTrue (congrArg _ h)
    | .isFalse h => .isFalse fun k => h (b_inj k)
  | .a _, .b _ => .isFalse nofun
  | .b _, .a _ => .isFalse nofun
theorem pt_stable {x y : Pt} (h : ¬¬ x = y) : x = y := match ptEq x y with
  | .isTrue k => k
  | .isFalse k => (h k).elim

/-! ## The exchange from a number on, and the gap -/
/-- aₙ and bₙ exchanged for n ≥ p -/
def cut (p : Nat) (x : Pt) : Pt := match Nat.decLt (ht x) p with
  | .isTrue _ => x
  | .isFalse _ => other x
theorem cut_lt {p : Nat} {x : Pt} (h : ht x < p) : cut p x = x := by
  unfold cut
  cases Nat.decLt (ht x) p with
  | isTrue _ => rfl
  | isFalse k => exact (k h).elim
theorem cut_ge {p : Nat} {x : Pt} (h : p ≤ ht x) : cut p x = other x := by
  unfold cut
  cases Nat.decLt (ht x) p with
  | isTrue k => exact (Nat.not_lt_of_le h k).elim
  | isFalse _ => rfl
theorem ht_cut (p : Nat) (x : Pt) : ht (cut p x) = ht x := by
  unfold cut
  cases Nat.decLt (ht x) p with
  | isTrue _ => rfl
  | isFalse _ => exact ht_other x
theorem cut_cut (p : Nat) (x : Pt) : cut p (cut p x) = x := match Nat.lt_or_ge (ht x) p with
  | .inl h => (congrArg (cut p) (cut_lt h)).trans (cut_lt h)
  | .inr h => (congrArg (cut p) (cut_ge h)).trans ((cut_ge ((ht_other x).symm ▸ h)).trans (other_other x))
/-- The number of x is not one of p, p + 1, …, p + n − 1. -/
def Clear (n p : Nat) (x : Pt) : Prop := ht x < p ∨ p + n ≤ ht x
theorem Clear.cut {n p : Nat} {x : Pt} (h : Clear n p x) : Clear n p (Rows.cut p x) := by
  unfold Clear
  rw [ht_cut]
  exact h
theorem Clear.less {m n p : Nat} {x : Pt} (hm : m ≤ n) (h : Clear n p x) : Clear m p x := h.imp id fun h => Nat.le_trans (Nat.add_le_add_left hm p) h
/-- Of a gap of n + n numbers either half may be taken, and the exchange from its beginning on is the same for what is clear of the whole. -/
theorem Clear.low {n p : Nat} {x : Pt} (h : Clear (n + n) p x) : Clear n p x := h.less (Nat.le_add_right n n)
theorem Clear.high {n p : Nat} {x : Pt} (h : Clear (n + n) p x) : Clear n (p + n) x :=
  h.imp (fun h => Nat.lt_of_lt_of_le h (Nat.le_add_right p n)) fun h => Nat.add_assoc p n n ▸ h
theorem Clear.cut_high {n p : Nat} {x : Pt} (h : Clear (n + n) p x) : Rows.cut (p + n) x = Rows.cut p x := h.elim
  (fun h => (cut_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right p n))).trans (cut_lt h).symm)
  fun h => (cut_ge (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right n n) p) h)).trans (cut_ge (Nat.le_trans (Nat.le_add_right p _) h)).symm

/-! ## A count -/
section
variable {T : Pt → Pt → Prop}
/-- L without the first y in it -/
def del (y : Pt) : List Pt → List Pt
  | [] => []
  | z :: L => match ptEq z y with
    | .isTrue _ => L
    | .isFalse _ => z :: del y L
/-- no two members of the list are the same -/
def NoDup : List Pt → Prop
  | [] => True
  | z :: L => ¬ z ∈ L ∧ NoDup L
theorem length_del {y : Pt} : {L : List Pt} → y ∈ L → (del y L).length + 1 = L.length
  | z :: L, h => by
    unfold del
    cases ptEq z y with
    | isTrue _ => rfl
    | isFalse k => cases h with
      | head => exact (k rfl).elim
      | tail _ h => exact congrArg (· + 1) (length_del h)
theorem mem_of_del {y x : Pt} : {L : List Pt} → x ∈ del y L → x ∈ L
  | z :: L, h => by
    unfold del at h
    cases hz : ptEq z y with
    | isTrue _ => rw [hz] at h; exact .tail _ h
    | isFalse k =>
      rw [hz] at h
      cases h with
      | head => exact .head _
      | tail _ h => exact .tail _ (mem_of_del h)
theorem mem_del {y x : Pt} (n : x ≠ y) : {L : List Pt} → x ∈ L → x ∈ del y L
  | z :: L, h => by
    unfold del
    cases ptEq z y with
    | isTrue k => cases h with
      | head => exact (n k).elim
      | tail _ h => exact h
    | isFalse k => cases h with
      | head => exact .head _
      | tail _ h => exact .tail _ (mem_del n h)
theorem NoDup.del {y : Pt} : {L : List Pt} → NoDup L → NoDup (del y L)
  | [], _ => trivial
  | z :: L, h => by
    unfold Rows.del
    cases ptEq z y with
    | isTrue _ => exact h.2
    | isFalse _ => exact ⟨fun k => h.1 (mem_of_del k), h.2.del⟩
theorem NoDup.not_mem_del {y : Pt} : {L : List Pt} → NoDup L → ¬ y ∈ Rows.del y L
  | [], _ => nofun
  | z :: L, h => by
    unfold Rows.del
    cases ptEq z y with
    | isTrue k => exact k ▸ h.1
    | isFalse k => exact fun m => match m with
      | .head _ => k rfl
      | .tail _ m => h.2.not_mem_del m
/-- T takes something to each member of the list, and, if x to a member, `other x` to a member. -/
def Paired (T : Pt → Pt → Prop) (L : List Pt) : Prop := (∀ y ∈ L, ¬¬ ∃ x, T x y) ∧ ∀ x y, y ∈ L → T x y → ¬¬ ∃ y' ∈ L, T (other x) y'
/-- Then its members can be taken away two at a time, if T is one-one. -/
theorem Paired.two_less (one : ∀ {x x' y}, T x y → T x' y → x = x') (fn : ∀ {x y y'}, T x y → T x y' → y = y') {y : Pt} {L : List Pt} (nd : NoDup (y :: L))
    (h : Paired T (y :: L)) : ¬¬ ∃ y' ∈ L, Paired T (del y' L) := fun c => h.1 y (.head _) fun ⟨x, t⟩ => h.2 x y (.head _) t fun ⟨y', m, t'⟩ => by
  have ne : y' ≠ y := fun e => other_ne x (one t' (e ▸ t))
  have m : y' ∈ L := by
    cases m with
    | head => exact (ne rfl).elim
    | tail _ m => exact m
  refine c ⟨y', m, fun z k => h.1 z (.tail _ (mem_of_del k)), fun u z k t₁ c => ?_⟩
  refine h.2 u z (.tail _ (mem_of_del k)) t₁ fun ⟨z', k', t₂⟩ => c ⟨z', mem_del ?_ ?_, t₂⟩
  · intro e
    have e₁ : u = x := (other_other u).symm.trans ((congrArg other (one t₂ (e ▸ t'))).trans (other_other x))
    have e₂ : z = y := fn t₁ (e₁ ▸ t)
    exact nd.1 (e₂ ▸ mem_of_del k)
  · cases k' with
    | head =>
      have e₁ : u = other x := (other_other u).symm.trans (congrArg other (one t₂ t))
      have e₂ : z = y' := fn t₁ (e₁ ▸ t')
      exact (nd.2.not_mem_del (e₂ ▸ k)).elim
    | tail _ k' => exact k'
/-- So they are not odd in number. -/
theorem not_odd (one : ∀ {x x' y}, T x y → T x' y → x = x') (fn : ∀ {x y y'}, T x y → T x y' → y = y') : ∀ (j : Nat) (L : List Pt), L.length = j + j + 1 →
    NoDup L → Paired T L → False
  | _, [], h, _, _ => nomatch h
  | 0, _ :: [], _, nd, k => Paired.two_less @one @fn nd k fun ⟨_, m, _⟩ => nomatch m
  | 0, _ :: _ :: _, h, _, _ => nomatch Nat.succ.inj h
  | j + 1, _ :: L, h, nd, k => Paired.two_less @one @fn nd k fun ⟨y', m, k⟩ =>
    have h : L.length = j + j + 1 + 1 := (Nat.succ.inj h).trans (congrArg Nat.succ (Nat.succ_add j j))
    not_odd @one @fn j (del y' L) (Nat.succ.inj ((length_del m).trans h)) nd.2.del k

/-- the individuals with a number up to N, but b₀ -/
def upTo : Nat → List Pt
  | 0 => [.a 0]
  | N + 1 => .a (N + 1) :: .b (N + 1) :: upTo N
theorem length_upTo : ∀ N, (upTo N).length = N + N + 1
  | 0 => rfl
  | N + 1 => congrArg (· + 2) ((length_upTo N).trans (Nat.add_assoc N N 1)) |>.trans (congrArg (· + 1) (Nat.succ_add N (N + 1)).symm)
theorem ht_upTo {x : Pt} : ∀ {N : Nat}, x ∈ upTo N → ht x ≤ N ∧ x ≠ .b 0
  | 0, h => by
    cases h with
    | head => exact ⟨Nat.le_refl 0, nofun⟩
    | tail _ h => cases h
  | N + 1, h => by
    cases h with
    | head => exact ⟨Nat.le_refl _, nofun⟩
    | tail _ h => cases h with
      | head => exact ⟨Nat.le_refl _, fun k => nomatch b_inj k⟩
      | tail _ h => exact ⟨Nat.le_succ_of_le (ht_upTo h).1, (ht_upTo h).2⟩
theorem mem_upTo : ∀ {N : Nat} {x : Pt}, ht x ≤ N → x ≠ .b 0 → x ∈ upTo N
  | 0, .a n, h, _ => by
    have h : n = 0 := Nat.eq_zero_of_le_zero h
    subst h
    exact .head _
  | 0, .b n, h, k => (k (congrArg _ (Nat.eq_zero_of_le_zero h))).elim
  | N + 1, .a n, h, k => match Nat.lt_or_eq_of_le h with
    | .inl h => .tail _ (.tail _ (mem_upTo (Nat.le_of_lt_succ h) k))
    | .inr h => by
      have h : n = N + 1 := h
      subst h
      exact .head _
  | N + 1, .b n, h, k => match Nat.lt_or_eq_of_le h with
    | .inl h => .tail _ (.tail _ (mem_upTo (Nat.le_of_lt_succ h) k))
    | .inr h => by
      have h : n = N + 1 := h
      subst h
      exact .tail _ (.head _)
theorem noDup_upTo : ∀ N, NoDup (upTo N)
  | 0 => ⟨nofun, trivial⟩
  | N + 1 =>
    have big {x : Pt} (h : ht x = N + 1) : ¬ x ∈ upTo N := fun k => Nat.not_succ_le_self N (Nat.le_trans (Nat.le_of_eq h.symm) (ht_upTo k).1)
    ⟨fun h => by
      cases h with
      | tail _ h => exact big rfl h, big rfl, noDup_upTo N⟩

/-! ## No such relation correlates all the individuals with all but b₀ -/
/-- From some n on, T does not change under the exchange from p on, for individuals that are clear of the gap of n numbers. -/
def Even2 (T : Pt → Pt → Prop) : Prop := ¬¬ ∃ n, ∀ p, n ≤ p → ∀ x y, Clear n p x → Clear n p y → (T x y ↔ T (cut p x) (cut p y))
/-- The numbers of what T takes individuals of a number below K to are bounded. -/
theorem bounded (fn : ∀ {x y y'}, T x y → T x y' → y = y') (all : ∀ x, ¬¬ ∃ y, T x y) : ∀ K, ¬¬ ∃ B, ∀ x y, ht x < K → T x y → ht y ≤ B
  | 0 => fun c => c ⟨0, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | K + 1 => fun c => bounded @fn all K fun ⟨B, h⟩ => all (.a K) fun ⟨y, t⟩ => all (.b K) fun ⟨z, t'⟩ => c ⟨B + (ht y + ht z), fun x u hx tu =>
      match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
      | .inl hx => Nat.le_trans (h x u hx tu) (Nat.le_add_right _ _)
      | .inr hx => match x, hx, tu with
        | .a n, hx, tu => by
          have hx : n = K := hx
          subst hx
          exact fn t tu ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
        | .b n, hx, tu => by
          have hx : n = K := hx
          subst hx
          exact fn t' tu ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)⟩
theorem no_bijection (even : Even2 T) (one : ∀ {x x' y}, T x y → T x' y → x = x') (fn : ∀ {x y y'}, T x y → T x y' → y = y')
    (all : ∀ x, ¬¬ ∃ y, T x y) (onto : ∀ y, y ≠ .b 0 → ¬¬ ∃ x, T x y) (but : ∀ x, ¬ T x (.b 0)) : False :=
  even fun ⟨n, even⟩ => bounded @fn all (n + n + (n + n) + 1) fun ⟨N, hN⟩ =>
    not_odd @one @fn N (upTo N) (length_upTo N) (noDup_upTo N) ⟨fun y h => onto y (ht_upTo h).2, fun x y h t c => by
      have ok {y' : Pt} (t' : T (other x) y') (h' : ht y' ≤ N) : False := c ⟨y', mem_upTo h' fun e => but _ (e ▸ t'), t'⟩
      cases Nat.lt_or_ge (ht x) (n + n + (n + n) + 1) with
      | inl hx => exact all (other x) fun ⟨y', t'⟩ => ok t' (hN _ _ ((ht_other x).symm ▸ hx) t')
      | inr hx => cases Nat.lt_or_ge (ht y) (n + n) with
        | inl hy =>
          -- the exchange from the number of y and n + 1 more on leaves y where it is and not x
          have hp : ht y < ht y + n + 1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
          have hq : ht y + n + 1 + n ≤ ht x := Nat.le_trans (by
            rw [Nat.succ_add, Nat.add_assoc]
            exact Nat.succ_le_succ (Nat.add_le_add_right (Nat.le_of_lt hy) (n + n))) hx
          have k := (even (ht y + n + 1) (Nat.le_succ_of_le (Nat.le_add_left _ _)) x y (.inr hq) (.inl hp)).mp t
          rw [cut_lt hp, cut_ge (Nat.le_trans (Nat.le_add_right _ _) hq)] at k
          exact other_ne x (one k t)
        | inr hy =>
          have hx : n + n ≤ ht x := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)) hx
          have k := (even n (Nat.le_refl n) x y (.inr hx) (.inr hy)).mp t
          rw [cut_ge (Nat.le_trans (Nat.le_add_right _ _) hx), cut_ge (Nat.le_trans (Nat.le_add_right _ _) hy)] at k
          exact ok k ((ht_other y).symm ▸ (ht_upTo h).1)⟩
end

/-! ## Two correlations, and one that there is not -/
/-- the individual after x in its row -/
def next : Pt → Pt
  | .a n => .a (n + 1)
  | .b n => .b (n + 1)
theorem ht_next : ∀ x, ht (next x) = ht x + 1
  | .a _ => rfl
  | .b _ => rfl
theorem next_other : ∀ x, next (other x) = other (next x)
  | .a _ => rfl
  | .b _ => rfl
theorem next_inj : ∀ {x y}, next x = next y → x = y
  | .a _, .a _, h => congrArg Pt.a (Nat.succ.inj (a_inj h))
  | .b _, .b _, h => congrArg Pt.b (Nat.succ.inj (b_inj h))
  | .a _, .b _, h => nomatch h
  | .b _, .a _, h => nomatch h
/-- If the individual after x does not have the number p, both keep their row under the exchange from p on, or neither does. -/
theorem next_cut {p : Nat} {x : Pt} (h' : ht x + 1 < p ∨ p + 1 ≤ ht x + 1) : next (cut p x) = cut p (next x) := match Nat.lt_or_ge (ht x) p with
  | .inl k => h'.elim (fun i => (congrArg next (cut_lt k)).trans (cut_lt ((ht_next x).symm ▸ i)).symm) fun i => (Nat.not_lt_of_le (Nat.le_of_succ_le_succ i) k).elim
  | .inr k => (congrArg next (cut_ge k)).trans ((next_other x).trans (cut_ge ((ht_next x).symm ▸ Nat.le_succ_of_le k)).symm)
theorem next_even {p : Nat} {x y : Pt} (hy : Clear 1 p y) : y = next x ↔ cut p y = next (cut p x) := by
  constructor
  · intro e
    subst e
    exact (next_cut (ht_next x ▸ hy)).symm
  · intro e
    have hy : Clear 1 p (cut p y) := hy.cut
    have hy : ht (cut p x) + 1 < p ∨ p + 1 ≤ ht (cut p x) + 1 := by
      rw [e, Clear, ht_next] at hy
      exact hy
    have k := next_cut hy
    rw [cut_cut, ← e, cut_cut] at k
    exact k.symm
theorem cut_eq {p : Nat} {x y : Pt} : x = y ↔ cut p x = cut p y := ⟨congrArg _, fun e => (cut_cut p x).symm.trans ((congrArg (cut p) e).trans (cut_cut p y))⟩
/-- What is said of an individual with a number below p does not change under the exchange from p on. -/
theorem eq_even {d : Pt} {p : Nat} (hd : ht d < p) (x : Pt) : x = d ↔ cut p x = d := by
  refine ⟨fun e => (congrArg (cut p) e).trans (cut_lt hd), fun e => ?_⟩
  have hx : ht x < p := (ht_cut p x).symm.trans (congrArg ht e) ▸ hd
  exact (cut_lt hx).symm.trans e
/-- T is one-one, A is its domain and B its converse domain. -/
structure Correlates (T : Pt → Pt → Prop) (A B : Pt → Prop) : Prop where
  left : ∀ x x' y, T x y → T x' y → ¬¬ x = x'
  right : ∀ x y y', T x y → T x y' → ¬¬ y = y'
  dom : ∀ x, A x ↔ ¬¬ ∃ y, T x y
  cdom : ∀ y, B y ↔ ¬¬ ∃ x, T x y
theorem before : ∀ y, ht y ≠ 0 → ∃ x, y = next x
  | .a 0, h => (h rfl).elim
  | .b 0, h => (h rfl).elim
  | .a (n + 1), _ => ⟨.a n, rfl⟩
  | .b (n + 1), _ => ⟨.b n, rfl⟩
/-- The relation to the next one correlates all individuals with all but a₀ and b₀; -/
theorem next_correlates : Correlates (fun x y => ¬¬ y = next x) (fun _ => ¬¬ True) fun x => ¬¬ ht x ≠ 0 where
  left := fun _ _ _ h h' c => h fun h => h' fun h' => c (next_inj (h.symm.trans h'))
  right := fun _ _ _ h h' c => h fun h => h' fun h' => c (h.trans h'.symm)
  dom := fun x => ⟨fun _ c => c ⟨next x, fun c => c rfl⟩, fun _ c => c trivial⟩
  cdom := fun y => ⟨fun h c => h fun h => have ⟨x, h⟩ := before y h; c ⟨x, fun c => c h⟩,
    fun h c => h fun ⟨x, h⟩ => h fun h => c fun e => nomatch (ht_next x).symm.trans ((congrArg ht h).symm.trans e)⟩
/-- and identity correlates all but b₀ with themselves. -/
theorem same_correlates : Correlates (fun x y => ¬¬ (x = y ∧ x ≠ .b 0)) (fun x => ¬¬ x ≠ .b 0) fun x => ¬¬ x ≠ .b 0 where
  left := fun _ _ _ h h' c => h fun h => h' fun h' => c (h.1.trans h'.1.symm)
  right := fun _ _ _ h h' c => h fun h => h' fun h' => c (h.1.symm.trans h'.1)
  dom := fun x => ⟨fun h c => h fun h => c ⟨x, fun c => c ⟨rfl, h⟩⟩, fun h c => h fun ⟨_, h⟩ => h fun h => c h.2⟩
  cdom := fun y => ⟨fun h c => h fun h => c ⟨y, fun c => c ⟨rfl, h⟩⟩, fun h c => h fun ⟨_, h⟩ => h fun h => c (h.1 ▸ h.2)⟩
/-- No relation with the property correlates all the individuals with all but b₀, -/
theorem not_correlates {T : Pt → Pt → Prop} (even : Even2 T) : ¬ Correlates T (fun _ => ¬¬ True) fun x => ¬¬ x ≠ .b 0 := fun h =>
  no_bijection even (fun t t' => pt_stable (h.left _ _ _ t t')) (fun t t' => pt_stable (h.right _ _ _ t t')) (fun x => (h.dom x).mp fun c => c trivial)
    (fun y hy => (h.cdom y).mp fun c => c hy) fun x t => (h.cdom (.b 0)).mpr (fun c => c ⟨x, t⟩) fun h => h rfl
/-- nor all but b₀ with all. -/
theorem not_correlates' {T : Pt → Pt → Prop} (even : Even2 T) : ¬ Correlates T (fun x => ¬¬ x ≠ .b 0) fun _ => ¬¬ True := fun h =>
  not_correlates (T := fun x y => T y x) (fun c => even fun ⟨n, k⟩ => c ⟨n, fun p hp x y hx hy => k p hp y x hy hx⟩)
    ⟨fun x x' y => h.right y x x', fun x y y' => h.left y y' x, h.cdom, h.dom⟩
end Rows
end WithoutRed
end PM

import PM.Types.Star63To65
import PM.Types.RangeOfSignificance
/-!
  The arithmetic of PM's type indices, with the exact domain of each identity (docs/TYPE_INDICES.md; claim B18 of
  docs/PM_CLAIMS.md).

  p. 421: "We shall have generally tᵐ'tⁿ'κ = tᵐ⁺ⁿ'κ, where we may count suffixes as negative indices, so that tᵐ'tₙ'κ
  = tᵐ⁻ⁿ'κ or tₙ₋ₘ'κ according as m or n is the greater." p. 426, of t³ and t₃, t⁴ and t₄, "etc.": "We shall not prove
  these analogues, but if occasion arises we shall assume them." Proved here: the law, for every row of one or more of
  t, t₀ and t₁, with the kinds at which each side can be read; and the analogues for the comparisons and the chains
  described below. The signs are printed without types, as in PM/Types/Significance.lean.

  - `Word`: a word is a row of steps t, t₀ and t₁, as in t't₁'t₀'κ. `Word.shift` is the sum of its indices, 1 for t, 0
    for t₀ and −1 for t₁. `Word.need` says how deep a class the sign after it has to be. Clsⁿ j (`clsN`) is Cls
    written n times before the kind j.
  - `reads_word`: the exact domain. w'x can be read just when x is of a kind Cls^(need w) j, and its kind is then
    Cls^(depth w) j.
  - `compat_one_sign`, `everywhere_words`: v'x = w'x can be read just when the shifts are equal and x is deep enough
    for both words, and then it is a theorem, in every system with ✱12·1 and ✱12·11 and for all admissible values, if
    neither word is empty. `compat_words` is about two signs, v'x = w'y.
  - `replace_word`, `replace_back`: at fixed kinds, when w may be put for v, and v for w, so that what could be read
    still can and the two formulas are equivalent. `replace_iff`, `replace_both`: for a letter, what is necessary for
    this if it is to hold at all kinds and in every `Form`. `everywhere_of_replace`: from the theorem with w at every
    reading to the theorem with v at every reading. `check_loss_of_truth`, `check_loss_of_truth_one`: two examples in
    which the step from v to w fails. `reduced_same`: a form of each word that asks for the same.
  - `index`, `index_add`, `word_index`: PM's law for any two integers, and for one or more indices. `law421` and
    `law421_suffix_first` have it in PM's own terms, index over suffix and suffix over index. `law421_loses`: with an
    index over a suffix the shorter side can be read where the longer cannot.
  - `Atom.chain`: chains of equivalences between such comparisons of two things, at any indices: when they can be read,
    and that they are then true. `chains63_next`: in PM's chains, from ✱63·21 to ✱63·57, when one member can be read
    where another can. `products63_next`: for the seven implications with products, or about three things, when each conclusion can be read
    where all the things supposed can. `check_rest63`: the propositions of ✱63 in the table that are not treated
    here.
  - `double_add`: PM's law for the double indices of ✱64. `check_dems64`: the steps that PM takes by ✱63·41·39 and by
    ✱63·383·41·55 in the Dem.s of ✱64·32 and ✱64·33.

  That v'x = w'x is then true is the easy half (`everywhere_words`): each side stands for the class of everything of its
  type. What takes work is where each side can be read, and with it the replacements.

  What this rests on is what PM/Types/Significance.lean rests on: the types that this library gives to the signs. What
  is proved is about signs; no proposition of ✱63 to ✱65 counts as proved by it. An identity that can be read nowhere
  is true "wherever it can be read" and says nothing. So each statement of that form stands beside one that says where
  it can be read. Not here: orders, and words with ι, s, Cl, −, ∪ or ∩ in them.

  Every declaration here uses no axiom.
-/
namespace PM
open QF
open Arg (Sym)
namespace Signif
variable {V : Ty → Type} {S : Sys V} {Γ Γ' : Kinds}

/-! ## Numbers and kinds

  Some of these are in Lean's core library too (`Nat.add_left_cancel`, `Nat.sub_eq_zero_of_le`,
  `Nat.add_sub_cancel_left`). The proofs there use the axiom propext, and are given again without it. -/

/-- closes an equation between two sums of the same terms in different orders, without propext -/
macro "sum_ac" : tactic => `(tactic| (
  (conv => lhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]) <;>
  (conv => rhs; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])))

theorem add_cancel {b c : Nat} : (a : Nat) → a + b = a + c → b = c
  | 0, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, h => add_cancel a (Nat.succ.inj (by rw [Nat.succ_add, Nat.succ_add] at h; exact h))
/-- m − n is an integer k ≥ 0 if m = n + k, and −(k + 1) if n = m + (k + 1). -/
theorem diff_cases : (m n : Nat) → (∃ k, m = n + k ∧ Int.subNatNat m n = .ofNat k) ∨
    ∃ k, n = m + (k + 1) ∧ Int.subNatNat m n = .negSucc k
  | m, 0 => .inl ⟨m, (Nat.zero_add m).symm, by
      show Int.subNatNat m 0 = _; unfold Int.subNatNat; rw [Nat.zero_sub]; rfl⟩
  | 0, n + 1 => .inr ⟨n, (Nat.zero_add _).symm, rfl⟩
  | m + 1, n + 1 => by
    have e : Int.subNatNat (m + 1) (n + 1) = Int.subNatNat m n := by
      unfold Int.subNatNat; rw [Nat.succ_sub_succ, Nat.succ_sub_succ]
    rw [e]
    exact (diff_cases m n).elim (fun ⟨k, h, h'⟩ => .inl ⟨k, by rw [h, Nat.succ_add], h'⟩)
      fun ⟨k, h, h'⟩ => .inr ⟨k, by rw [h, Nat.succ_add], h'⟩
theorem diff_of_eq {m n k : Nat} (h : m = n + k) : Int.subNatNat m n = .ofNat k :=
  (diff_cases m n).elim (fun ⟨i, e, e'⟩ => by rw [e', add_cancel n (e.symm.trans h)])
    fun ⟨i, e, _⟩ => by
      have : n + 0 = n + (k + (i + 1)) := by rw [← Nat.add_assoc, ← h, ← e, Nat.add_zero]
      exact absurd (add_cancel n this) (fun h => nomatch h)
theorem diff_of_lt {m n k : Nat} (h : n = m + (k + 1)) : Int.subNatNat m n = .negSucc k :=
  (diff_cases m n).elim (fun ⟨i, e, _⟩ => by
      have : m + 0 = m + (k + 1 + i) := by rw [← Nat.add_assoc, ← h, ← e, Nat.add_zero]
      rw [Nat.succ_add] at this
      exact absurd (add_cancel m this) (fun h => nomatch h))
    fun ⟨i, e, e'⟩ => by rw [e', Nat.succ.inj (add_cancel m (e.symm.trans h))]
/-- m − n = m' − n' just when m + n' = m' + n. -/
theorem diff_eq_iff {m n m' n' : Nat} : Int.subNatNat m n = Int.subNatNat m' n' ↔ m + n' = m' + n := by
  constructor
  · intro h
    cases diff_cases m n with
    | inl a =>
      obtain ⟨k, e, d⟩ := a
      cases diff_cases m' n' with
      | inl b =>
        obtain ⟨k', e', d'⟩ := b
        have : k = k' := Int.ofNat.inj (d.symm.trans (h.trans d'))
        rw [e, e', this, Nat.add_comm n k', Nat.add_comm n' k', Nat.add_right_comm k' n n']
      | inr b =>
        obtain ⟨k', _, d'⟩ := b
        exact nomatch d.symm.trans (h.trans d')
    | inr a =>
      obtain ⟨k, e, d⟩ := a
      cases diff_cases m' n' with
      | inl b =>
        obtain ⟨k', _, d'⟩ := b
        exact nomatch d.symm.trans (h.trans d')
      | inr b =>
        obtain ⟨k', e', d'⟩ := b
        have : k = k' := Int.negSucc.inj (d.symm.trans (h.trans d'))
        rw [e, e', this]; exact Nat.add_left_comm _ _ _
  · intro h
    cases diff_cases m n with
    | inl a =>
      obtain ⟨k, e, d⟩ := a
      refine d.trans (diff_of_eq (add_cancel n ?_)).symm
      rw [Nat.add_comm n m', ← h, e, Nat.add_right_comm, Nat.add_assoc]
    | inr a =>
      obtain ⟨k, e, d⟩ := a
      refine d.trans (diff_of_lt (add_cancel m ?_)).symm
      rw [h, e]; exact Nat.add_left_comm _ _ _
theorem diff_add (a b c d : Nat) : Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a + c) (b + d) := by
  cases diff_cases a b with
  | inl x =>
    obtain ⟨k, e, p⟩ := x
    cases diff_cases c d with
    | inl y =>
      obtain ⟨l, f, q⟩ := y
      rw [p, q, e, f]
      exact (diff_of_eq (by rw [Nat.add_assoc, Nat.add_left_comm k d l, ← Nat.add_assoc])).symm
    | inr y =>
      obtain ⟨l, f, q⟩ := y
      rw [p, q, e, f]
      show Int.subNatNat k (l + 1) = _
      exact diff_eq_iff.2 (by
        rw [Nat.add_left_comm k b, Nat.add_assoc (b + k), Nat.add_assoc b k])
  | inr x =>
    obtain ⟨k, e, p⟩ := x
    cases diff_cases c d with
    | inl y =>
      obtain ⟨l, f, q⟩ := y
      rw [p, q, e, f]
      show Int.subNatNat l (k + 1) = _
      exact diff_eq_iff.2 (by
        rw [Nat.add_comm l, Nat.add_assoc a, Nat.add_comm (k + 1) d, Nat.add_assoc a, Nat.add_assoc a, Nat.add_assoc d,
          Nat.add_assoc d, Nat.add_comm l])
    | inr y =>
      obtain ⟨l, f, q⟩ := y
      rw [p, q, e, f]
      exact (diff_of_lt (k := k + l + 1) (by rw [Nat.add_add_add_comm, Nat.succ_add]; rfl)).symm

/-- The greater of two numbers is one of them, and exceeds the other by some e. -/
theorem max_cases (m n : Nat) : (∃ e, n = m + e ∧ max m n = n) ∨ ∃ e, m = n + e ∧ max m n = m :=
  match Nat.decLe m n with
  | .isTrue h => .inl ((Nat.le.dest h).elim fun e he => ⟨e, he.symm, (Nat.max_def).trans (ite_eq_left h)⟩)
  | .isFalse h => .inr ((Nat.le.dest ((Nat.le_total m n).resolve_left h)).elim fun e he =>
      ⟨e, he.symm, (Nat.max_def).trans (ite_eq_right h)⟩)

theorem le_sub : {m n : Nat} → m ≤ n → m - n = 0
  | 0, n, _ => Nat.zero_sub n
  | m + 1, 0, h => absurd h (Nat.not_succ_le_zero m)
  | m + 1, n + 1, h => by rw [Nat.succ_sub_succ]; exact le_sub (Nat.le_of_succ_le_succ h)
theorem add_sub : (m k : Nat) → m + k - m = k
  | 0, k => Nat.zero_add k
  | m + 1, k => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact add_sub m k

/-- Clsⁿ k: Cls, written n times before the kind k. -/
def clsN : Nat → Arg → Arg
  | 0, k => k
  | n + 1, k => .cls (clsN n k)
theorem clsN_add (k : Arg) : (m n : Nat) → clsN (m + n) k = clsN m (clsN n k)
  | 0, n => by rw [Nat.zero_add]; rfl
  | m + 1, n => by rw [Nat.succ_add]; exact congrArg Arg.cls (clsN_add k m n)
/-- Clsᵐ j = Clsⁿ k only if the one of j and k that has the fewer Cls before it is made from the other by adding the
    difference. -/
theorem clsN_eq {j k : Arg} : (m n : Nat) → clsN m j = clsN n k →
    (∃ i, n = m + i ∧ j = clsN i k) ∨ ∃ i, m = n + i ∧ k = clsN i j
  | 0, n, h => .inl ⟨n, (Nat.zero_add n).symm, h⟩
  | m + 1, 0, h => .inr ⟨m + 1, (Nat.zero_add _).symm, h.symm⟩
  | m + 1, n + 1, h => (clsN_eq m n (cls_iff.1 h)).elim (fun ⟨i, e, e'⟩ => .inl ⟨i, by rw [e, Nat.succ_add], e'⟩)
      fun ⟨i, e, e'⟩ => .inr ⟨i, by rw [e, Nat.succ_add], e'⟩
theorem size_clsN (k : Arg) : (n : Nat) → argSize (clsN n k) = argSize k + n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (size_clsN k n)
/-- No kind is made from itself by writing Cls before it. -/
theorem clsN_ne {i : Nat} {j : Arg} (h : j = clsN i j) : i = 0 :=
  (add_cancel (argSize j) ((congrArg argSize h).trans (size_clsN j i))).symm
/-- So the number of the Cls before one kind is settled. -/
theorem clsN_num {m n : Nat} {j : Arg} (h : clsN m j = clsN n j) : m = n :=
  (clsN_eq m n h).elim (fun ⟨i, e, e'⟩ => by rw [e, clsN_ne e']; rfl) fun ⟨i, e, e'⟩ => by rw [e, clsN_ne e']; rfl

/-! ## Words -/

/-- One step: from x to t'x, from α to t₀'α, from κ to t₁'κ. -/
inductive Step where
  /-- t (✱63·01) -/
  | t
  /-- t₀ (✱63·02) -/
  | t₀
  /-- t₁ (✱63·03) -/
  | t₁
deriving DecidableEq
/-- the sign with one more step before it -/
def Step.on : Step → Sign → Sign
  | .t, x => x.t
  | .t₀, x => x.t0
  | .t₁, x => Print.t₁ x
/-- A word: steps written one after the other, as in t't₁'t₀'κ. The first is the outermost. -/
abbrev Word := List Step
/-- w'x, the word before a sign -/
def Word.on : Word → Sign → Sign
  | [], x => x
  | s :: w, x => s.on (Word.on w x)
theorem on_append (v w : Word) (x : Sign) : Word.on (v ++ w) x = v.on (w.on x) := by
  induction v with
  | nil => rfl
  | cons s v ih => exact congrArg s.on ih
/-- What one step does to the two numbers. (m, h) stands for: x has to be of a kind Clsᵐ j, and what stands before it
    is then of the kind Clsʰ j. t adds a Cls. t₀ asks that there be one. t₁ asks for two, and takes one away. Where
    they are not there, x has to supply them. -/
def Step.after : Step → Nat × Nat → Nat × Nat
  | .t, (m, h) => (m, h + 1)
  | .t₀, (m, 0) => (m + 1, 1)
  | .t₀, (m, h + 1) => (m, h + 1)
  | .t₁, (m, 0) => (m + 2, 1)
  | .t₁, (m, 1) => (m + 1, 1)
  | .t₁, (m, h + 2) => (m, h + 1)
/-- the two numbers of a word -/
def Word.nums : Word → Nat × Nat
  | [] => (0, 0)
  | s :: w => s.after (Word.nums w)
/-- **The need of a word**: how deep a class x has to be if w'x is to be read. 0: anything; 1: a class; 2: a class of
    classes. -/
def Word.need (w : Word) : Nat := w.nums.1
/-- how deep a class w'x then is, if x is no deeper than it has to be -/
def Word.depth (w : Word) : Nat := w.nums.2
/-- the index of a step: 1 for t, 0 for t₀ and −1 for t₁, "where we may count suffixes as negative indices" (p. 421) -/
def Step.index : Step → Int
  | .t => 1
  | .t₀ => 0
  | .t₁ => -1
/-- **The shift of a word**: the sum of its indices. -/
def Word.shift : Word → Int
  | [] => 0
  | s :: w => s.index + Word.shift w
theorem shift_nums : (w : Word) → w.shift = Int.subNatNat w.depth w.need
  | [] => rfl
  | s :: w => by
    show s.index + Word.shift w = Int.subNatNat (s.after (Word.nums w)).2 (s.after (Word.nums w)).1
    rw [shift_nums w]
    show s.index + Int.subNatNat (Word.nums w).2 (Word.nums w).1 = _
    generalize Word.nums w = p
    obtain ⟨m, h⟩ := p
    cases s with
    | t => exact (diff_add 1 0 h m).trans (diff_eq_iff.2 (by
        show 1 + h + m = h + 1 + (0 + m)
        rw [Nat.add_comm 1 h, Nat.zero_add]))
    | t₀ => cases h with
      | zero => exact (diff_add 0 0 0 m).trans (diff_eq_iff.2 (by
          show 0 + 0 + (m + 1) = 1 + (0 + m)
          rw [Nat.zero_add, Nat.zero_add]; exact Nat.add_comm _ _))
      | succ h => exact (diff_add 0 0 (h + 1) m).trans (diff_eq_iff.2 (by
          show 0 + (h + 1) + m = h + 1 + (0 + m)
          rw [Nat.zero_add, Nat.zero_add]))
    | t₁ => match h with
      | 0 => exact (diff_add 0 1 0 m).trans (diff_eq_iff.2 (by
          show 0 + 0 + (m + 2) = 1 + (1 + m)
          rw [Nat.zero_add, ← Nat.add_assoc]; exact Nat.add_comm _ _))
      | 1 => exact (diff_add 0 1 1 m).trans (diff_eq_iff.2 (by
          show 0 + 1 + (m + 1) = 1 + (1 + m)
          rw [Nat.zero_add, Nat.add_comm m 1]))
      | h + 2 => exact (diff_add 0 1 (h + 2) m).trans (diff_eq_iff.2 (by
          show 0 + (h + 2) + m = h + 1 + (1 + m)
          rw [Nat.zero_add, ← Nat.add_assoc]))
/-- Two words have one shift just when depth − need is the same for both. -/
theorem shift_eq_iff {v w : Word} : v.shift = w.shift ↔ v.depth + w.need = w.depth + v.need := by
  rw [shift_nums, shift_nums]; exact diff_eq_iff
/-- **Indices are added.** -/
theorem shift_append : (v w : Word) → Word.shift (v ++ w) = v.shift + w.shift := fun v w => by
  have g : ∀ v : Word, ∃ a b, v.shift = Int.subNatNat a b := fun v => ⟨_, _, shift_nums v⟩
  have o : ∀ s : Step, ∃ a b, s.index = Int.subNatNat a b := fun s => match s with
    | .t => ⟨1, 0, rfl⟩
    | .t₀ => ⟨0, 0, rfl⟩
    | .t₁ => ⟨0, 1, rfl⟩
  obtain ⟨c, d, hw⟩ := g w
  induction v with
  | nil => show w.shift = 0 + w.shift; rw [hw]; exact ((diff_add 0 0 c d).trans
      (by rw [Nat.zero_add, Nat.zero_add])).symm
  | cons s v ih =>
    obtain ⟨a, b, hv⟩ := g v
    obtain ⟨a', b', hs⟩ := o s
    show s.index + Word.shift (v ++ w) = s.index + Word.shift v + w.shift
    rw [ih, hv, hw, hs, diff_add, diff_add, diff_add, diff_add, Nat.add_assoc, Nat.add_assoc]

/-! ## Where a word can be read -/

theorem reads_t {x : Sign} {k : Arg} : Nonempty (Reads Γ x.t k) ↔ ∃ j, Nonempty (Reads Γ x j) ∧ k = .cls j :=
  ⟨fun ⟨r⟩ => match r with | .union (.unit a) _ => ⟨_, ⟨a⟩, rfl⟩, fun ⟨_, ⟨a⟩, e⟩ => e ▸ ⟨a.t⟩⟩
theorem reads_t₀ {x : Sign} {k : Arg} : Nonempty (Reads Γ x.t0 k) ↔ ∃ j, Nonempty (Reads Γ x (.cls j)) ∧ k = .cls j :=
  ⟨fun ⟨r⟩ => match r with | .union a _ => ⟨_, ⟨a⟩, rfl⟩, fun ⟨_, ⟨a⟩, e⟩ => e ▸ ⟨a.t0⟩⟩
theorem reads_t₁ {x : Sign} {k : Arg} : Nonempty (Reads Γ (Print.t₁ x) k) ↔
    ∃ j, Nonempty (Reads Γ x (.cls (.cls j))) ∧ k = .cls j :=
  ⟨fun ⟨r⟩ => match r with | .union (.sum a) _ => ⟨_, ⟨a⟩, rfl⟩, fun ⟨_, ⟨a⟩, e⟩ => e ▸ ⟨(Reads.sum a).t0⟩⟩
theorem deeper {x : Sign} {j : Arg} (m n : Nat) :
    Nonempty (Reads Γ x (clsN (m + n) j)) ↔ Nonempty (Reads Γ x (clsN m (clsN n j))) := by rw [clsN_add]
/-- **The exact domain of a word.** w'x can be read at the kind k just when, for some kind j, x is of the kind
    Cls^(need w) j and k is Cls^(depth w) j. So only the depth of x as a class matters, and the kind of w'x is settled
    by that of x. -/
theorem reads_word : (w : Word) → {x : Sign} → {k : Arg} → (Nonempty (Reads Γ (w.on x) k) ↔
    ∃ j, Nonempty (Reads Γ x (clsN w.need j)) ∧ k = clsN w.depth j)
  | [], _, _ => ⟨fun r => ⟨_, r, rfl⟩, fun ⟨_, r, e⟩ => by cases e; exact r⟩
  | s :: w, x, k => by
    have ih := fun k => reads_word w (x := x) (k := k)
    show Nonempty (Reads Γ (s.on (Word.on w x)) k) ↔ ∃ j, Nonempty (Reads Γ x (clsN (s.after (Word.nums w)).1 j)) ∧
      k = clsN (s.after (Word.nums w)).2 j
    have ih : ∀ k, Nonempty (Reads Γ (Word.on w x) k) ↔ ∃ j,
      Nonempty (Reads Γ x (clsN (Word.nums w).1 j)) ∧ k = clsN (Word.nums w).2 j := ih
    generalize Word.nums w = p at ih
    obtain ⟨m, h⟩ := p
    cases s with
    | t => exact reads_t.trans ⟨fun ⟨_, a, e⟩ => ((ih _).1 a).elim fun j ⟨b, e'⟩ => ⟨j, b, e.trans (congrArg _ e')⟩,
        fun ⟨j, b, e⟩ => ⟨_, (ih _).2 ⟨j, b, rfl⟩, e⟩⟩
    | t₀ => cases h with
      | zero => exact reads_t₀.trans ⟨fun ⟨i, a, e⟩ => ((ih _).1 a).elim fun j ⟨b, e'⟩ => by
            cases (e' : Arg.cls i = j); exact ⟨i, (deeper m 1).2 b, e⟩,
          fun ⟨j, b, e⟩ => ⟨j, (ih _).2 ⟨.cls j, (deeper m 1).1 b, rfl⟩, e⟩⟩
      | succ h => exact reads_t₀.trans ⟨fun ⟨i, a, e⟩ => ((ih _).1 a).elim fun j ⟨b, e'⟩ => ⟨j, b, e.trans e'⟩,
          fun ⟨j, b, e⟩ => ⟨_, (ih _).2 ⟨j, b, rfl⟩, e⟩⟩
    | t₁ => match h with
      | 0 => exact reads_t₁.trans ⟨fun ⟨i, a, e⟩ => ((ih _).1 a).elim fun j ⟨b, e'⟩ => by
            cases (e' : Arg.cls (.cls i) = j); exact ⟨i, (deeper m 2).2 b, e⟩,
          fun ⟨j, b, e⟩ => ⟨j, (ih _).2 ⟨.cls (.cls j), (deeper m 2).1 b, rfl⟩, e⟩⟩
      | 1 => exact reads_t₁.trans ⟨fun ⟨i, a, e⟩ => ((ih _).1 a).elim fun j ⟨b, e'⟩ => by
            cases cls_iff.1 e'; exact ⟨i, (deeper m 1).2 b, e⟩,
          fun ⟨j, b, e⟩ => ⟨j, (ih _).2 ⟨.cls j, (deeper m 1).1 b, rfl⟩, e⟩⟩
      | h + 2 => exact reads_t₁.trans ⟨fun ⟨i, a, e⟩ => ((ih _).1 a).elim fun j ⟨b, e'⟩ =>
            ⟨j, b, e.trans (cls_iff.1 e')⟩,
          fun ⟨j, b, e⟩ => ⟨_, (ih _).2 ⟨j, b, rfl⟩, e⟩⟩
/-- A kind can be written with more or fewer Cls on both sides of an equation. -/
theorem clsN_trade {a b c d : Nat} {j l : Arg} (h : clsN a j = clsN b l) (e : a + d = b + c) : clsN c j = clsN d l :=
  (clsN_eq a b h).elim
    (fun ⟨i, e1, e2⟩ => by
      have : d = c + i := add_cancel a (by rw [e, e1, Nat.add_assoc, Nat.add_comm i c])
      rw [this, e2, clsN_add])
    fun ⟨i, e1, e2⟩ => by
      have : c = d + i := add_cancel b (by rw [← e, e1, Nat.add_assoc, Nat.add_comm i d])
      rw [this, e2, clsN_add]

/-! ## Types compared -/

theorem compat_eq {a b : Sign} : Compat Γ (.eq a b) ↔ ∃ k, Nonempty (Reads Γ a k) ∧ Nonempty (Reads Γ b k) :=
  ⟨fun ⟨r⟩ => match r with | .eq a b => ⟨_, ⟨a⟩, ⟨b⟩⟩, fun ⟨_, ⟨a⟩, ⟨b⟩⟩ => ⟨.eq a b⟩⟩
theorem compat_eq_symm {a b : Sign} : Compat Γ (.eq a b) ↔ Compat Γ (.eq b a) :=
  compat_eq.trans ((exists_congr fun _ => And.comm).trans compat_eq.symm)
/-- a ∈ b can be read just when t'a = b can. -/
theorem compat_mem {a b : Sign} : Compat Γ (.mem a b) ↔ Compat Γ (.eq a.t b) :=
  ⟨fun ⟨r⟩ => match r with | .mem a b => ⟨.eq a.t b⟩,
    fun ⟨r⟩ => match r with | .eq (.union (.unit a) _) b => ⟨.mem a b⟩⟩
/-- a ⊂ b can be read just when t₀'a = t₀'b can. -/
theorem compat_sub {a b : Sign} : Compat Γ (.sub a b) ↔ Compat Γ (.eq a.t0 b.t0) :=
  ⟨fun ⟨r⟩ => match r with | .sub a b => ⟨.eq a.t0 b.t0⟩,
    fun ⟨r⟩ => match r with | .eq (.union a _) (.union b _) => ⟨.sub a b⟩⟩
/-- x is of the type d steps above that of y (below it, if d is negative): x is of the kind Clsⁱ j and y of the kind
    Clsⁱ' j, with i − i' = d. -/
def Above (Γ : Kinds) (d : Int) (x y : Sign) : Prop := ∃ i i' j, Int.subNatNat i i' = d ∧
  Nonempty (Reads Γ x (clsN i j)) ∧ Nonempty (Reads Γ y (clsN i' j))
theorem diff_neg (a b : Nat) : -Int.subNatNat a b = Int.subNatNat b a :=
  (diff_cases a b).elim
    (fun ⟨k, e, h⟩ => by
      rw [h]
      cases k with
      | zero => exact (diff_of_eq (k := 0) e.symm).symm
      | succ k => exact (diff_of_lt e).symm)
    fun ⟨k, e, h⟩ => by rw [h]; exact (diff_of_eq e).symm
theorem shift_sub (v w : Word) : w.shift - v.shift = Int.subNatNat (w.depth + v.need) (w.need + v.depth) := by
  show w.shift + -v.shift = _
  rw [shift_nums, shift_nums, diff_neg, diff_add]
/-- **When two types can be compared.** v'x = w'y can be read just when v'x can, w'y can, and x is of the type
    s(w) − s(v) steps above that of y. -/
theorem compat_words {v w : Word} {x y : Sign} : Compat Γ (.eq (v.on x) (w.on y)) ↔ Above Γ (w.shift - v.shift) x y ∧
    (∃ k, Nonempty (Reads Γ (v.on x) k)) ∧ ∃ k, Nonempty (Reads Γ (w.on y) k) := by
  rw [shift_sub]
  refine compat_eq.trans ⟨fun ⟨k, a, b⟩ => ⟨?_, ⟨k, a⟩, k, b⟩, fun ⟨⟨i, i', j, e, a, b⟩, ⟨k, a'⟩, l, b'⟩ => ⟨k, a', ?_⟩⟩
  · obtain ⟨j, a, e⟩ := (reads_word v).1 a
    obtain ⟨j', b, e'⟩ := (reads_word w).1 b
    exact (clsN_eq _ _ (e.symm.trans e')).elim
      (fun ⟨i, e, e'⟩ => ⟨v.need + i, w.need, j', diff_eq_iff.2 (by rw [e]; sum_ac),
        (deeper _ _).2 (e' ▸ a), b⟩)
      fun ⟨i, e, e'⟩ => ⟨v.need, w.need + i, j, diff_eq_iff.2 (by rw [e]; sum_ac), a, (deeper _ _).2 (e' ▸ b)⟩
  · obtain ⟨j1, a1, e1⟩ := (reads_word v).1 a'
    obtain ⟨j2, b2, e2⟩ := (reads_word w).1 b'
    have ha : clsN v.need j1 = clsN i j := a1.elim fun r => a.elim fun r' => r.unique r'
    have hb : clsN w.need j2 = clsN i' j := b2.elim fun r => b.elim fun r' => r.unique r'
    have hc : clsN (i' + v.need) j1 = clsN (i + w.need) j2 := by
      rw [clsN_add, ha, clsN_add, hb, ← clsN_add, ← clsN_add, Nat.add_comm]
    have := clsN_trade (c := v.depth) (d := w.depth) hc (by
      have := diff_eq_iff.1 e
      exact (by sum_ac : i' + v.need + w.depth = w.depth + v.need + i').trans (this.symm.trans (by sum_ac)))
    rw [e1, this, ← e2]; exact b'
/-- **One sign.** v'x = w'x can be read just when v and w have one shift and x is a class to the depth that the needier
    of the two asks for. So two words with different shifts are never of one kind. -/
theorem compat_one_sign {v w : Word} {x : Sign} : Compat Γ (.eq (v.on x) (w.on x)) ↔
    v.shift = w.shift ∧ ∃ j, Nonempty (Reads Γ x (clsN (max v.need w.need) j)) := by
  refine compat_eq.trans ⟨fun ⟨k, a, b⟩ => ?_, fun ⟨h, j, a⟩ => ?_⟩
  · obtain ⟨j, a, e⟩ := (reads_word v).1 a
    obtain ⟨j', b, e'⟩ := (reads_word w).1 b
    have h : clsN v.need j = clsN w.need j' := a.elim fun r => b.elim fun r' => r.unique r'
    refine ⟨shift_eq_iff.2 ?_, ?_⟩
    · exact (clsN_eq _ _ h).elim
        (fun ⟨i, e1, e2⟩ => by
          have := clsN_num (j := j') (m := v.depth + i) (n := w.depth) (by rw [clsN_add, ← e2, ← e, e'])
          rw [e1, ← this]; sum_ac)
        fun ⟨i, e1, e2⟩ => by
          have := clsN_num (j := j) (m := w.depth + i) (n := v.depth) (by rw [clsN_add, ← e2, ← e', e])
          rw [e1, ← this]; sum_ac
    · exact (max_cases v.need w.need).elim (fun ⟨_, _, e⟩ => ⟨j', e.symm ▸ b⟩) fun ⟨_, _, e⟩ => ⟨j, e.symm ▸ a⟩
  · have h := shift_eq_iff.1 h
    exact (max_cases v.need w.need).elim
      (fun ⟨i, e, m⟩ => by
        rw [m] at a
        have d : w.depth = v.depth + i := (add_cancel v.need (by rw [Nat.add_comm, ← h, e]; sum_ac))
        exact ⟨_, (reads_word v).2 ⟨clsN i j, (deeper _ _).1 (e ▸ a), rfl⟩,
            (reads_word w).2 ⟨j, a, by rw [d, clsN_add]⟩⟩)
      fun ⟨i, e, m⟩ => by
        rw [m] at a
        have d : v.depth = w.depth + i := (add_cancel w.need (by rw [Nat.add_comm, h, e]; sum_ac))
        exact ⟨_, (reads_word v).2 ⟨j, a, rfl⟩, (reads_word w).2 ⟨clsN i j, (deeper _ _).1
            (e ▸ a), by rw [d, clsN_add]⟩⟩

/-! ## They are then identical -/

theorem full_t0 (α : Sign) : α.t0.full = true := by
  show (isCompl α (.compl α) || _) = true
  rw [show isCompl α (.compl α) = true from decide_eq_true rfl]; rfl
/-- A word with at least one step gives a class of which everything of its kind is a member. -/
theorem full_word : {w : Word} → w ≠ [] → (x : Sign) → (w.on x).full = true
  | [], h, _ => absurd rfl h
  | .t :: _, _, _ => full_t0 _
  | .t₀ :: _, _, _ => full_t0 _
  | .t₁ :: _, _, _ => full_t0 _
theorem or_left {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl
/-- **Identity.** If neither word is empty, v'x = w'y is true wherever it can be read. Where that is, `compat_words`
    says, and `compat_one_sign` for one sign: with x for y and different shifts, nowhere. -/
theorem everywhere_words {v w : Word} (hv : v ≠ []) (hw : w ≠ []) (x y : Sign) :
    Everywhere (.eq (v.on x) (w.on y)) := everywhere_of_sure (or_left (by rw [full_word hv, full_word hw]; rfl))
/-- So is a ∈ w'y, -/
theorem everywhere_mem_word (a : Sign) {w : Word} (hw : w ≠ []) (y : Sign) : Everywhere (.mem a (w.on y)) :=
  everywhere_of_sure (full_word hw y)
/-- and a ⊂ w'y. -/
theorem everywhere_sub_word (a : Sign) {w : Word} (hw : w ≠ []) (y : Sign) : Everywhere (.sub a (w.on y)) :=
  everywhere_of_sure (or_left (full_word hw y))

/-! ## One word for another in a formula -/

/-- u' says what u says: wherever u can be read, so can u' at the same kind, and the system proves the two identical. -/
def Stands (Γ : Kinds) (u u' : Sign) : Prop := ∀ ⦃k⦄ (r : Reads Γ u k), ∃ r' : Reads Γ u' k,
  ∀ ⦃V : Ty → Type⦄ (S : Sys V) [Reducibility S] (ρ : Env V Γ), (∀ n, QThm S (symGiven (ρ n))) →
    QThm S (r.den ρ =ₖ r'.den ρ)
/-- a sign stands for itself -/
theorem Stands.refl (u : Sign) : Stands Γ u u := fun _ r => ⟨r, fun _ _ _ _ hρ => (Arg.isKind _).reflX (r.given hρ)⟩
/-- If u' stands for u, then t with u' for the letter z stands for t with u for it. -/
theorem Stands.sign {u u' : Sign} (z : Nat) (h : Stands Γ u u') : (t : Sign) → Stands Γ (t.at z u) (t.at z u')
  | .letter n => by
    show Stands Γ (if n = z then u else .letter n) (if n = z then u' else .letter n)
    split
    · exact h
    · exact .refl _
  | .univ i => .refl (.univ i)
  | .null i => .refl (.null i)
  | .one i => .refl (.one i)
  | .two i => .refl (.two i)
  | .iota i => .refl (.iota i)
  | .compl A => fun _ r => match r with
    | .compl a => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      exact ⟨.compl a', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ
        exact qsymEqI ((Reads.compl a).given hρ) ((Reads.compl a').given hρ) fun φ =>
          qiffTrans ((den_meaning hρ).compl a φ) (qiffTrans (qiffNeg (QThm.mp ea (qextMemCls _ _ _))) (qiffSymm
              ((den_meaning hρ).compl a' φ)))⟩
  | .union A B => fun _ r => match r with
    | .union a b => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      obtain ⟨b', hb⟩ := Stands.sign z h B b
      exact ⟨.union a' b', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ; have eb := hb S ρ hρ
        exact qsymEqI ((Reads.union a b).given hρ) ((Reads.union a' b').given hρ) fun φ =>
          qiffTrans ((den_meaning hρ).union a b φ) (qiffTrans (qorIffCongr (QThm.mp ea (qextMemCls _ _ _))
              (QThm.mp eb (qextMemCls _ _ _))) (qiffSymm ((den_meaning hρ).union a' b' φ)))⟩
  | .inter A B => fun _ r => match r with
    | .inter a b => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      obtain ⟨b', hb⟩ := Stands.sign z h B b
      exact ⟨.inter a' b', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ; have eb := hb S ρ hρ
        exact qsymEqI ((Reads.inter a b).given hρ) ((Reads.inter a' b').given hρ) fun φ =>
          qiffTrans ((den_meaning hρ).inter a b φ) (qiffTrans (qandIffCongr (QThm.mp ea (qextMemCls _ _ _))
              (QThm.mp eb (qextMemCls _ _ _))) (qiffSymm ((den_meaning hρ).inter a' b' φ)))⟩
  | .unit A => fun _ r => match r with
    | .unit a => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      exact ⟨.unit a', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ
        exact qsymEqI ((Reads.unit a).given hρ) ((Reads.unit a').given hρ) fun φ =>
          qiffTrans ((den_meaning hρ).unit a φ) (qiffTrans (QThm.mp ea ((Arg.isKind _).congrR _ _ _)) (qiffSymm
              ((den_meaning hρ).unit a' φ)))⟩
  | .sum A => fun _ r => match r with
    | .sum a => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      exact ⟨.sum a', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ
        exact QThm.mp ea (qmapSum _ _)⟩
  | .dom A => fun _ r => match r with
    | .dom a => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      exact ⟨.dom a', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ
        exact QThm.mp ea (qkfunDom.2 _ _)⟩
  | .cdom A => fun _ r => match r with
    | .cdom a => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      exact ⟨.cdom a', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ
        exact QThm.mp ea (qkfunCdom.2 _ _)⟩
  | .fld A => fun _ r => match r with
    | .fld a => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      exact ⟨.fld a', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ
        exact QThm.mp ea (qkfunField.2 _ _)⟩
  | .ref A => fun _ r => match r with
    | .ref a => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      exact ⟨.ref a', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ
        exact qsymEqRI ((Reads.ref a).given hρ) ((Reads.ref a').given hρ) fun φ θ =>
          qiffTrans ((den_meaning hρ).ref a φ θ) (qiffTrans (q10_11_271 fun _ => qiffIffCongr (QL.t4_2 _) (QThm.mp ea
              (qextHoldsAny _ _ _ _))) (qiffSymm ((den_meaning hρ).ref a' φ θ)))⟩
  | .limDom A B => fun _ r => match r with
    | .limDom a b => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      obtain ⟨b', hb⟩ := Stands.sign z h B b
      exact ⟨.limDom a' b', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ; have eb := hb S ρ hρ
        exact qsymEqRI ((Reads.limDom a b).given hρ) ((Reads.limDom a' b').given hρ) fun φ θ =>
          qiffTrans ((den_meaning hρ).limDom a b φ θ) (qiffTrans (qandIffCongr (QThm.mp ea (qextMemCls _ _ _))
              (QThm.mp eb (qextHoldsAny _ _ _ _))) (qiffSymm ((den_meaning hρ).limDom a' b' φ θ)))⟩
  | .limCdom A B => fun _ r => match r with
    | .limCdom a b => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      obtain ⟨b', hb⟩ := Stands.sign z h B b
      exact ⟨.limCdom a' b', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ; have eb := hb S ρ hρ
        exact qsymEqRI ((Reads.limCdom a b).given hρ) ((Reads.limCdom a' b').given hρ) fun φ θ =>
          qiffTrans ((den_meaning hρ).limCdom a b φ θ) (qiffTrans (qandIffCongr (QThm.mp ea (qextHoldsAny _ _ _ _))
              (QThm.mp eb (qextMemCls _ _ _))) (qiffSymm ((den_meaning hρ).limCdom a' b' φ θ)))⟩
  | .limBoth A B C => fun _ r => match r with
    | .limBoth a b c => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      obtain ⟨b', hb⟩ := Stands.sign z h B b
      obtain ⟨c', hc⟩ := Stands.sign z h C c
      exact ⟨.limBoth a' b' c', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ; have eb := hb S ρ hρ; have ec := hc S ρ hρ
        exact qsymEqRI ((Reads.limBoth a b c).given hρ) ((Reads.limBoth a' b' c').given hρ) fun φ θ =>
          qiffTrans ((den_meaning hρ).limBoth a b c φ θ) (qiffTrans (qandIffCongr (qandIffCongr (QThm.mp ea
              (qextMemCls _ _ _)) (QThm.mp eb (qextHoldsAny _ _ _ _))) (QThm.mp ec (qextMemCls _ _ _))) (qiffSymm
                  ((den_meaning hρ).limBoth a' b' c' φ θ)))⟩
  | .arrow A B => fun _ r => match r with
    | .arrow a b => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      obtain ⟨b', hb⟩ := Stands.sign z h B b
      exact ⟨.arrow a' b', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ; have eb := hb S ρ hρ
        exact qsymEqRI ((Reads.arrow a b).given hρ) ((Reads.arrow a' b').given hρ) fun φ θ =>
          qiffTrans ((den_meaning hρ).arrow a b φ θ) (qiffTrans (qandIffCongr (QThm.mp ea (qextMemCls _ _ _))
              (QThm.mp eb (qextMemCls _ _ _))) (qiffSymm ((den_meaning hρ).arrow a' b' φ θ)))⟩
  | .pair A B => fun _ r => match r with
    | .pair a b => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      obtain ⟨b', hb⟩ := Stands.sign z h B b
      exact ⟨.pair a' b', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ; have eb := hb S ρ hρ
        exact qsymEqRI ((Reads.pair a b).given hρ) ((Reads.pair a' b').given hρ) fun φ θ =>
          qiffTrans ((den_meaning hρ).pair a b φ θ) (qiffTrans (qandIffCongr (QThm.mp ea
              ((Arg.isKind _).congrR _ _ _)) (QThm.mp eb ((Arg.isKind _).congrR _ _ _))) (qiffSymm
                  ((den_meaning hρ).pair a' b' φ θ)))⟩
  | .img A B => fun _ r => match r with
    | .img a b => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      obtain ⟨b', hb⟩ := Stands.sign z h B b
      exact ⟨.img a' b', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ; have eb := hb S ρ hρ
        exact qsymEqI ((Reads.img a b).given hρ) ((Reads.img a' b').given hρ) fun φ =>
          qiffTrans ((den_meaning hρ).img a b φ) (qiffTrans (q10_11_281 fun _ => qandIffCongr (QThm.mp eb
              (qextMemCls _ _ _)) (QThm.mp ea (qextHoldsAny _ _ _ _))) (qiffSymm ((den_meaning hρ).img a' b' φ)))⟩
  | .rinter A B => fun _ r => match r with
    | .rinter a b => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      obtain ⟨b', hb⟩ := Stands.sign z h B b
      exact ⟨.rinter a' b', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ; have eb := hb S ρ hρ
        exact qsymEqRI ((Reads.rinter a b).given hρ) ((Reads.rinter a' b').given hρ) fun φ θ =>
          qiffTrans ((den_meaning hρ).rinter a b φ θ) (qiffTrans (qandIffCongr (QThm.mp ea (qextHoldsAny _ _ _ _))
              (QThm.mp eb (qextHoldsAny _ _ _ _))) (qiffSymm ((den_meaning hρ).rinter a' b' φ θ)))⟩
  | .rsum A => fun _ r => match r with
    | .rsum a => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      exact ⟨.rsum a', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ
        exact QThm.mp ea (qkfunRSum.2 _ _)⟩
  | .cl A => fun _ r => match r with
    | .cl a => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      exact ⟨.cl a', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ
        exact QThm.mp ea (qrelCl.1.2 _ _)⟩
  | .rl A => fun _ r => match r with
    | .rl a => by
      obtain ⟨a', ha⟩ := Stands.sign z h A a
      exact ⟨.rl a', fun _ S _ ρ hρ => by
        have ea := ha S ρ hρ
        exact QThm.mp ea (qrelRl.1.2 _ _)⟩
/-- And φu' says what φu says, for every φẑ of the fragment: if φu can be read under Γ, so can φu', and the two are
    equivalent for all admissible values of the letters, in every system with ✱12·1 and ✱12·11. The letters of u may be
    bound in φ. -/
theorem Stands.form {u u' : Sign} (z : Nat) (h : Stands Γ u u') : (p : Form) → (r : PReads Γ (p.at z u)) →
    ∃ r' : PReads Γ (p.at z u'), ∀ ⦃V : Ty → Type⦄ (S : Sys V) [Reducibility S] (ρ : Env V Γ),
      (∀ n, QThm S (symGiven (ρ n))) → QThm S (iff (r.den ρ) (r'.den ρ))
  | .mem A B, .mem a b => by
    obtain ⟨a', ha⟩ := h.sign z A a
    obtain ⟨b', hb⟩ := h.sign z B b
    exact ⟨.mem a' b', fun _ S _ ρ hρ => qiffTrans (QThm.mp (ha S ρ hρ) (qextMem _ _ _))
      (QThm.mp (hb S ρ hρ) (qextMemCls _ _ _))⟩
  | .eq A B, .eq a b => by
    obtain ⟨a', ha⟩ := h.sign z A a
    obtain ⟨b', hb⟩ := h.sign z B b
    exact ⟨.eq a' b', fun _ S _ ρ hρ => qiffTrans (QThm.mp (ha S ρ hρ) ((Arg.isKind _).congrL _ _ _))
      (QThm.mp (hb S ρ hρ) ((Arg.isKind _).congrR _ _ _))⟩
  | .sub A B, .sub a b => by
    obtain ⟨a', ha⟩ := h.sign z A a
    obtain ⟨b', hb⟩ := h.sign z B b
    exact ⟨.sub a' b', fun _ S _ ρ hρ => qiffTrans (QThm.mp (ha S ρ hρ) (qextSubL _ _ _))
      (QThm.mp (hb S ρ hρ) (qextSubR _ _ _))⟩
  | .ex A, .ex a => by
    obtain ⟨a', ha⟩ := h.sign z A a
    exact ⟨.ex a', fun _ S _ ρ hρ => QThm.mp (ha S ρ hρ) (qextNonempty _ _)⟩
  | .holds A B C, .holds a b c => by
    obtain ⟨a', ha⟩ := h.sign z A a
    obtain ⟨b', hb⟩ := h.sign z B b
    obtain ⟨c', hc⟩ := h.sign z C c
    exact ⟨.holds a' b' c', fun _ S _ ρ hρ => qiffTrans (QThm.mp (ha S ρ hρ) (qextHoldsL _ _ _ _))
      (qiffTrans (QThm.mp (hb S ρ hρ) (qextHoldsAny _ _ _ _)) (QThm.mp (hc S ρ hρ) (qextHoldsR _ _ _ _)))⟩
  | .rsub A B, .rsub a b => by
    obtain ⟨a', ha⟩ := h.sign z A a
    obtain ⟨b', hb⟩ := h.sign z B b
    exact ⟨.rsub a' b', fun _ S _ ρ hρ => qiffTrans (QThm.mp (ha S ρ hρ) (qextRSubL _ _ _))
      (QThm.mp (hb S ρ hρ) (qextRSubR _ _ _))⟩
  | .rex A, .rex a => by
    obtain ⟨a', ha⟩ := h.sign z A a
    exact ⟨.rex a', fun _ S _ ρ hρ => QThm.mp (ha S ρ hρ) (qextRNonempty _ _)⟩
  | .neg P, .neg a => (Stands.form z h P a).elim fun a' ha => ⟨.neg a', fun _ S _ ρ hρ => qiffNeg (ha S ρ hρ)⟩
  | .or P Q, .or a b => (Stands.form z h P a).elim fun a' ha => (Stands.form z h Q b).elim fun b' hb =>
      ⟨.or a' b', fun _ S _ ρ hρ => qorIffCongr (ha S ρ hρ) (hb S ρ hρ)⟩
  | .all n P, .all _ a => (Stands.form z h P a).elim fun a' ha => ⟨.all n a', fun _ S _ ρ hρ =>
      q10_11_271 fun φ => ha S _ (Env.given_put hρ ((Arg.isKind _).red_p φ))⟩
/-- With the same shift and no greater need, w'x can be read wherever v'x can, at the same kind. -/
theorem reads_of_need {v w : Word} (h : v.shift = w.shift) (h' : w.need ≤ v.need) {x : Sign} {k : Arg}
    (r : Nonempty (Reads Γ (v.on x) k)) : Nonempty (Reads Γ (w.on x) k) := by
  obtain ⟨j, a, e⟩ := (reads_word v).1 r
  obtain ⟨i, hi⟩ := Nat.le.dest h'
  have d : v.depth + w.need = w.depth + v.need := shift_eq_iff.1 h
  have d : v.depth = w.depth + i := add_cancel w.need (by rw [Nat.add_comm, d, ← hi]; sum_ac)
  exact (reads_word w).2 ⟨clsN i j, (deeper _ _).1 (hi ▸ a), by rw [e, d, clsN_add]⟩
theorem stands_word {v w : Word} (hv : v ≠ []) (hw : w ≠ []) (h : v.shift = w.shift) (h' : w.need ≤ v.need)
    (x : Sign) : Stands Γ (v.on x) (w.on x) := by
  intro k a
  obtain ⟨b⟩ := reads_of_need h h' ⟨a⟩
  exact ⟨b, fun _ S _ ρ hρ => everywhere_words hv hw x x S Γ (.eq a b) ρ hρ⟩
/-- **Replacement.** Let v and w be words that are not empty, with one shift, and let w need no more than v. If φ(v'x)
    can be read, so can φ(w'x), and the two are then equivalent: under the same assignment, for all admissible values,
    in every system with ✱12·1 and ✱12·11. -/
theorem replace_word {v w : Word} (hv : v ≠ []) (hw : w ≠ []) (h : v.shift = w.shift) (h' : w.need ≤ v.need)
    (p : Form) (z : Nat) (x : Sign) (r : PReads Γ (p.at z (v.on x))) :
    ∃ r' : PReads Γ (p.at z (w.on x)), ∀ ⦃V : Ty → Type⦄ (S : Sys V) [Reducibility S] (ρ : Env V Γ),
      (∀ n, QThm S (symGiven (ρ n))) → QThm S (iff (r.den ρ) (r'.den ρ)) :=
  (stands_word hv hw h h' x).form z p r
/-- **And back.** Let v and w be as in `replace_word`. Under kinds at which v'x can be read, v may also be put for w: if
    φ(w'x) can be read, so can φ(v'x), and the two are then equivalent. -/
theorem replace_back {v w : Word} (hv : v ≠ []) (hw : w ≠ []) (h : v.shift = w.shift) (h' : w.need ≤ v.need)
    (p : Form) (z : Nat) (x : Sign) (d : ∃ k, Nonempty (Reads Γ (v.on x) k)) (r : PReads Γ (p.at z (w.on x))) :
    ∃ r' : PReads Γ (p.at z (v.on x)), ∀ ⦃V : Ty → Type⦄ (S : Sys V) [Reducibility S] (ρ : Env V Γ),
      (∀ n, QThm S (symGiven (ρ n))) → QThm S (iff (r.den ρ) (r'.den ρ)) :=
  have s : Stands Γ (w.on x) (v.on x) := fun _ b => by
    obtain ⟨_, ⟨a⟩⟩ := d
    obtain ⟨b'⟩ := reads_of_need h h' ⟨a⟩
    cases b.unique b'
    exact ⟨a, fun _ S _ ρ hρ => everywhere_words hw hv x x S Γ (.eq b a) ρ hρ⟩
  s.form z p r
/-- **In an inference.** If φ(v'x) is true wherever it can be read, φ(w'x) is true at every assignment at which φ(v'x)
    can be read. At others it may be readable and not true (`check_loss_of_truth`). -/
theorem true_of_replace {v w : Word} (hv : v ≠ []) (hw : w ≠ []) (h : v.shift = w.shift) (h' : w.need ≤ v.need)
    {p : Form} {z : Nat} {x : Sign} (e : Everywhere (p.at z (v.on x))) (c : Compat Γ (p.at z (v.on x)))
    [Reducibility S] (r' : PReads Γ (p.at z (w.on x))) {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n))) :
    QThm S (r'.den ρ) := by
  obtain ⟨r⟩ := c
  obtain ⟨r1, i⟩ := replace_word hv hw h h' p z x r
  cases r1.eq_of r'
  exact QThm.mp (e S Γ r ρ hρ) (qiffMp (i S ρ hρ))
/-- **From a theorem at every reading to another.** Let v and w be as in `replace_word`: one shift, and w needs no
    more than v. If φ(w'x) is true wherever it can be read, so is φ(v'x). The same holds if both are said only of
    systems with something of every type, as PM takes for granted (p. 239). When the step from v to w succeeds
    is not said. -/
theorem everywhere_of_replace {v w : Word} (hv : v ≠ []) (hw : w ≠ []) (h : v.shift = w.shift) (h' : w.need ≤ v.need)
    (p : Form) (z : Nat) (x : Sign) :
    (Everywhere (p.at z (w.on x)) → Everywhere (p.at z (v.on x))) ∧
      (EverywhereIfSomething (p.at z (w.on x)) → EverywhereIfSomething (p.at z (v.on x))) := by
  refine ⟨fun e V S _ Γ r ρ hρ => ?_, fun e V S _ hV Γ r ρ hρ => ?_⟩
  · obtain ⟨r', i⟩ := replace_word hv hw h h' p z x r
    exact QThm.mp (e S Γ r' ρ hρ) (qiffMpr (i S ρ hρ))
  · obtain ⟨r', i⟩ := replace_word hv hw h h' p z x r
    exact QThm.mp (e S hV Γ r' ρ hρ) (qiffMpr (i S ρ hρ))
/-- A letter for a class to the depth d, of individuals, can have a word before it just when the word needs no more
    than d. -/
theorem reads_letter {w : Word} {n d : Nat} {b : Ty} (e : Γ.letter n = clsN d (.ind b)) :
    (∃ k, Nonempty (Reads Γ (w.on (.letter n)) k)) ↔ w.need ≤ d := by
  refine ⟨fun ⟨_, r⟩ => ?_, fun h => ?_⟩
  · obtain ⟨j, a, _⟩ := (reads_word w).1 r
    have : clsN w.need j = clsN d (.ind b) := (a.elim fun r => r.kd_eq.symm).trans e
    cases clsN_eq _ _ this with
    | inl h => obtain ⟨i, h, _⟩ := h; exact h ▸ Nat.le_add_right _ _
    | inr h => obtain ⟨i, h, h'⟩ := h; match i, h, h' with
      | 0, h, _ => exact Nat.le_of_eq h
      | _ + 1, _, h' => exact nomatch h'
  · obtain ⟨i, hi⟩ := Nat.le.dest h
    exact ⟨_, (reads_word w).2 ⟨clsN i (.ind b), ⟨.letter n (e.trans (by rw [← hi, clsN_add]))⟩, rfl⟩⟩
/-- **When one word may be put for another at all kinds.** Let x be a letter, and v and w not empty. That φ(w'x) can be
    read wherever φ(v'x) can, for every φẑ and every assignment of kinds, is so just when v and w have one shift and w
    needs no more than v. Under one assignment less may do (`replace_back`). -/
theorem replace_iff {v w : Word} (hv : v ≠ []) (hw : w ≠ []) (n : Nat) :
    (∀ (Γ : Kinds) (p : Form) (z : Nat), Compat Γ (p.at z (v.on (.letter n))) →
      Compat Γ (p.at z (w.on (.letter n)))) ↔ v.shift = w.shift ∧ w.need ≤ v.need := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ Γ p z ⟨r⟩ => (replace_word hv hw h h' p z _ r).elim fun r' _ => ⟨r'⟩⟩
  let Γ : Kinds := ⟨fun m => if m = n then clsN v.need (.ind .ind) else clsN v.depth (.ind .ind), fun _ => .ind .ind⟩
  have en : Γ.letter n = clsN v.need (.ind .ind) := ite_eq_left rfl
  have em : Γ.letter (n + 1) = clsN v.depth (.ind .ind) := ite_eq_right (Nat.succ_ne_self n)
  have a : Nonempty (Reads Γ (v.on (.letter n)) (clsN v.depth (.ind .ind))) :=
    (reads_word v).2 ⟨_, ⟨.letter n en⟩, rfl⟩
  have e : ∀ u, Form.at (.eq (.letter n) (.letter (n + 1))) n u = .eq u (.letter (n + 1)) := fun u => by
    show Form.eq (if n = n then u else .letter n) (if n + 1 = n then u else .letter (n + 1)) = _
    rw [ite_eq_left rfl, ite_eq_right (Nat.succ_ne_self n)]
  have c := h Γ (.eq (.letter n) (.letter (n + 1))) n
  rw [e, e] at c
  obtain ⟨k, b, b'⟩ := compat_eq.1 (c (a.elim fun a => ⟨.eq a (.letter _ em)⟩))
  have k_ : clsN v.depth (.ind .ind) = k := b'.elim fun r => em.symm.trans r.kd_eq
  exact ⟨(compat_one_sign.1 (compat_eq.2 ⟨_, a, k_ ▸ b⟩)).1, (reads_letter en).1 ⟨_, b⟩⟩

/-- And each may be put for the other, for every φẑ and every assignment, just when they have one shift and one need. -/
theorem replace_both {v w : Word} (hv : v ≠ []) (hw : w ≠ []) (n : Nat) :
    (∀ (Γ : Kinds) (p : Form) (z : Nat), Compat Γ (p.at z (v.on (.letter n))) ↔ Compat Γ (p.at z (w.on (.letter n)))) ↔
      v.shift = w.shift ∧ v.need = w.need :=
  ⟨fun h => have a := (replace_iff hv hw n).1 fun Γ p z => (h Γ p z).1
      have b := (replace_iff hw hv n).1 fun Γ p z => (h Γ p z).2
      ⟨a.1, Nat.le_antisymm b.2 a.2⟩,
    fun h Γ p z => ⟨(replace_iff hv hw n).2 ⟨h.1, Nat.le_of_eq h.2.symm⟩ Γ p z,
      (replace_iff hw hv n).2 ⟨h.1.symm, Nat.le_of_eq h.2⟩ Γ p z⟩⟩

/-! ## PM's indices -/

/-- tⁿ (✱63·011, ·04, ·041 "and so on"): t written n times. For n = 0 it is the empty word, for which PM has no sign. -/
def tSup (n : Nat) : Word := .replicate n .t
/-- tₙ (✱63·02, ·03, ·05, ·051 "and so on"): t₀, and for n > 0 t₁ written n times -/
def tSub : Nat → Word
  | 0 => [.t₀]
  | n + 1 => .replicate (n + 1) .t₁
/-- PM's index, a suffix counted as a negative one: tⁿ for n > 0, t₀ for 0, and tₙ for −n. -/
def index : Int → Word
  | .ofNat 0 => tSub 0
  | .ofNat (n + 1) => tSup (n + 1)
  | .negSucc n => tSub (n + 1)
/-- These are PM's definitions, ✱63·011, ·04, ·041, ·02, ·03, ·05, ·051 and those that follow them. -/
theorem index_defs (x : Sign) (n : Nat) : (tSup 1).on x = x.t ∧ (tSup (n + 1)).on x = ((tSup n).on x).t ∧
    (tSub 0).on x = x.t0 ∧ (tSub 1).on x = Print.t₁ x ∧ (tSub (n + 2)).on x = Print.t₁ ((tSub (n + 1)).on x) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem nums_sup (w : Word) : (n : Nat) → Word.nums (tSup n ++ w) = (w.need, w.depth + n)
  | 0 => rfl
  | n + 1 => by
    show Step.after .t (Word.nums (tSup n ++ w)) = _
    rw [nums_sup w n]; rfl
/-- A suffix before a word that stands for a class of depth h + 1: it takes away what there is, and asks for the rest.
    -/
theorem nums_down {w : Word} {m h : Nat} (e : w.nums = (m, h + 1)) :
    (n : Nat) → Word.nums (List.replicate n .t₁ ++ w) = (m + (n - h), h - n + 1)
  | 0 => by rw [Nat.zero_sub]; exact e
  | n + 1 => by
    show Step.after .t₁ (Word.nums (List.replicate n .t₁ ++ w)) = _
    rw [nums_down e n]
    cases Nat.lt_or_ge n h with
    | inl l =>
      obtain ⟨i, hi⟩ := Nat.le.dest l
      subst hi
      have a : n - (n + 1 + i) = 0 := le_sub (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ _))
      have b : n + 1 - (n + 1 + i) = 0 := le_sub (Nat.le_add_right _ _)
      have c : n + 1 + i - n = i + 1 := by rw [Nat.add_assoc, Nat.add_comm 1 i]; exact add_sub n (i + 1)
      rw [a, b, c, add_sub (n + 1) i]
      rfl
    | inr l =>
      obtain ⟨i, hi⟩ := Nat.le.dest l
      subst hi
      have a : h - (h + i) = 0 := le_sub (Nat.le_add_right _ _)
      have b : h - (h + i + 1) = 0 := le_sub (Nat.le_trans (Nat.le_add_right h i) (Nat.le_succ _))
      rw [a, b, add_sub h i, Nat.add_assoc h i 1, add_sub h (i + 1)]
      rfl
theorem nums_sub {w : Word} {m h : Nat} (e : w.nums = (m, h + 1)) :
    (n : Nat) → Word.nums (tSub n ++ w) = (m + (n - h), h - n + 1)
  | 0 => by
    show Step.after .t₀ (Word.nums w) = _
    rw [e, Nat.zero_sub]; rfl
  | n + 1 => nums_down e (n + 1)
theorem nums_sub_nil : (n : Nat) → Word.nums (tSub n) = (n + 1, 1)
  | 0 => rfl
  | n + 1 => by
    have e : Word.nums [.t₁] = (2, 0 + 1) := rfl
    have r : (k : Nat) → tSub (k + 1) = List.replicate k .t₁ ++ [.t₁] := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg (Step.t₁ :: ·) ih
    rw [r, nums_down e n]
    show (2 + (n - 0), 0 - n + 1) = _
    rw [Nat.zero_sub, Nat.add_comm 2]; rfl
theorem sup_ne (n : Nat) : tSup (n + 1) ≠ [] := fun h => nomatch h
theorem sub_ne : (n : Nat) → tSub n ≠ []
  | 0 => fun h => nomatch h
  | _ + 1 => fun h => nomatch h
theorem index_ne : (a : Int) → index a ≠ []
  | .ofNat 0 => sub_ne 0
  | .ofNat (n + 1) => sup_ne n
  | .negSucc n => sub_ne (n + 1)
theorem nums_sup_nil : (n : Nat) → Word.nums (tSup n) = (0, n)
  | 0 => rfl
  | n + 1 => by
    show Step.after .t (Word.nums (tSup n)) = _
    rw [nums_sup_nil n]; rfl
/-- index a has the shift a, -/
theorem index_shift : (a : Int) → (index a).shift = a
  | .ofNat 0 => rfl
  | .ofNat (n + 1) => by
    rw [shift_nums]; show Int.subNatNat (Word.nums (tSup (n + 1))).2 (Word.nums (tSup (n + 1))).1 = _
    rw [nums_sup_nil]; exact diff_of_eq (Nat.zero_add _).symm
  | .negSucc n => by
    rw [shift_nums]; show Int.subNatNat (Word.nums (tSub (n + 1))).2 (Word.nums (tSub (n + 1))).1 = _
    rw [nums_sub_nil]; exact diff_of_lt (Nat.add_comm _ _)
/-- tⁿ can stand before anything. -/
theorem need_sup (n : Nat) : (tSup n).need = 0 := congrArg Prod.fst (nums_sup_nil n)
/-- tₙ asks for a class to the depth n + 1. -/
theorem need_sub (n : Nat) : (tSub n).need = n + 1 := congrArg Prod.fst (nums_sub_nil n)
theorem depth_pos : {w : Word} → w ≠ [] → ∃ h, w.depth = h + 1
  | [], h => absurd rfl h
  | s :: w, _ => by
    show ∃ h, (s.after (Word.nums w)).2 = h + 1
    generalize Word.nums w = p
    obtain ⟨m, h⟩ := p
    cases s with
    | t => exact ⟨h, rfl⟩
    | t₀ => cases h with
      | zero => exact ⟨0, rfl⟩
      | succ h => exact ⟨h, rfl⟩
    | t₁ => match h with
      | 0 => exact ⟨0, rfl⟩
      | 1 => exact ⟨0, rfl⟩
      | h + 2 => exact ⟨h, rfl⟩
/-- No word with the same shift needs less than PM's single index. -/
theorem need_index_le {w : Word} (hw : w ≠ []) : (index w.shift).need ≤ w.need := by
  obtain ⟨h, hd⟩ := depth_pos hw
  rw [shift_nums, hd]
  cases diff_cases (h + 1) w.need with
  | inl a =>
    obtain ⟨k, e, d⟩ := a
    rw [d]
    cases k with
    | zero => show 1 ≤ w.need; rw [← show h + 1 = w.need from e]; exact Nat.succ_le_succ (Nat.zero_le h)
    | succ k => show (tSup (k + 1)).need ≤ _; rw [need_sup]; exact Nat.zero_le _
  | inr a =>
    obtain ⟨k, e, d⟩ := a
    rw [d, e]
    show (tSub (k + 1)).need ≤ _
    rw [need_sub]
    exact Nat.succ_le_succ (show k + 1 ≤ h + 1 + k by rw [Nat.add_right_comm]; exact Nat.le_add_left (k + 1) h)
/-- Let v and w have one shift, and let w need no more. Then "v'x = w'x" can be read just when its left side can. -/
theorem compat_left {v w : Word} (h : v.shift = w.shift) (h' : w.need ≤ v.need) {x : Sign} :
    Compat Γ (.eq (v.on x) (w.on x)) ↔ ∃ k, Nonempty (Reads Γ (v.on x) k) :=
  ⟨fun c => (compat_eq.1 c).elim fun k ⟨a, _⟩ => ⟨k, a⟩, fun ⟨k, a⟩ => compat_eq.2 ⟨k, a, reads_of_need h h' a⟩⟩
/-- **Every word is one index.** Let w be a word with at least one step, and let its indices add up to a. Then w'x =
    index a'x is true wherever it can be read, it can be read just when w'x can, and a formula that can be read with w'x
    can be read with index a'x (`replace_word`). -/
theorem word_index {w : Word} (hw : w ≠ []) (x : Sign) :
    Everywhere (.eq (w.on x) ((index w.shift).on x)) ∧
      ∀ Γ, Compat Γ (.eq (w.on x) ((index w.shift).on x)) ↔ ∃ k, Nonempty (Reads Γ (w.on x) k) :=
  ⟨everywhere_words hw (index_ne _) x x, fun _ => compat_left (index_shift _).symm (need_index_le hw)⟩
/-- **PM's law of indices** (p. 421): "generally tᵐ'tⁿ'κ = tᵐ⁺ⁿ'κ, where we may count suffixes as negative indices". For
    any two integers a and b the identity is true wherever it can be read, and it can be read just when its left side
    can. -/
theorem index_add (a b : Int) (x : Sign) :
    Everywhere (.eq ((index a).on ((index b).on x)) ((index (a + b)).on x)) ∧
      ∀ Γ, Compat Γ (.eq ((index a).on ((index b).on x)) ((index (a + b)).on x)) ↔
        ∃ k, Nonempty (Reads Γ ((index a).on ((index b).on x)) k) := by
  have h : index a ++ index b ≠ [] := by
    have := index_ne a
    cases hl : index a with
    | nil => exact absurd hl this
    | cons s l => exact fun h => nomatch h
  have := word_index h x
  rw [shift_append, index_shift, index_shift, on_append] at this
  exact this
theorem need_sup_sup (m n : Nat) : (tSup m ++ tSup n).need = 0 := by
  show (Word.nums (tSup m ++ tSup n)).1 = 0
  rw [nums_sup]; exact need_sup n
/-- An index before a suffix leaves the need of the suffix. -/
theorem need_sup_sub (m n : Nat) : (tSup m ++ tSub n).need = n + 1 := by
  show (Word.nums (tSup m ++ tSub n)).1 = n + 1
  rw [nums_sup]; exact need_sub n
theorem need_sub_sub (m n : Nat) : (tSub m ++ tSub n).need = m + n + 1 := by
  show (Word.nums (tSub m ++ tSub n)).1 = _
  rw [nums_sub (nums_sub_nil n) m]; show n + 1 + m = _; sum_ac
/-- A suffix before an index asks for what the index does not supply. -/
theorem need_sub_sup (m n : Nat) : (tSub m ++ tSup (n + 1)).need = m - n := by
  show (Word.nums (tSub m ++ tSup (n + 1))).1 = _
  rw [nums_sub (nums_sup_nil (n + 1)) m]; exact Nat.zero_add _
/-- "according as m or n is the greater" (p. 421); if neither is, t₀ -/
def diffIndex (m n : Nat) : Word := if n < m then tSup (m - n) else tSub (n - m)
theorem diffIndex_eq (m n : Nat) : diffIndex m n = index (Int.subNatNat m n) := by
  cases diff_cases m n with
  | inl a =>
    obtain ⟨k, e, d⟩ := a
    rw [d]; subst e
    cases k with
    | zero =>
      show (if n < n then _ else _) = _
      rw [ite_eq_right (Nat.lt_irrefl n)]; show tSub (n - n) = _; rw [Nat.sub_self]; rfl
    | succ k =>
      show (if n < n + (k + 1) then _ else _) = _
      have l : n < n + (k + 1) := Nat.succ_le_succ (Nat.le_add_right n k)
      rw [ite_eq_left l, add_sub]; rfl
  | inr a =>
    obtain ⟨k, e, d⟩ := a
    rw [d]; subst e
    show (if m + (k + 1) < m then _ else _) = _
    have l : ¬ m + (k + 1) < m := Nat.not_le_of_gt (Nat.lt_succ_of_le (Nat.le_add_right m (k + 1)))
    rw [ite_eq_right l, add_sub]; rfl
theorem need_diffIndex (m n : Nat) : (diffIndex m n).need = n + 1 - m := by
  unfold diffIndex
  split
  · next h => rw [need_sup]; exact (le_sub h).symm
  · next h =>
    obtain ⟨i, hi⟩ := Nat.le.dest ((Nat.lt_or_ge n m).resolve_left h)
    subst hi
    rw [need_sub, add_sub, Nat.add_assoc, add_sub]
theorem sup_shift (n : Nat) : (tSup n).shift = Int.subNatNat n 0 := by
  rw [shift_nums]; show Int.subNatNat (Word.nums (tSup n)).2 (Word.nums (tSup n)).1 = _
  rw [nums_sup_nil]
theorem sub_shift (n : Nat) : (tSub n).shift = Int.subNatNat 0 n := by
  rw [shift_nums]; show Int.subNatNat (Word.nums (tSub n)).2 (Word.nums (tSub n)).1 = _
  rw [nums_sub_nil]; exact diff_eq_iff.2 (by rw [Nat.zero_add]; exact Nat.add_comm 1 n)
theorem append_ne {v : Word} (w : Word) (h : v ≠ []) : v ++ w ≠ [] := by
  cases v with
  | nil => exact absurd rfl h
  | cons s v => exact fun h => nomatch h
theorem diffIndex_ne (m n : Nat) : diffIndex m n ≠ [] := by rw [diffIndex_eq]; exact index_ne _
theorem deep_iff (w : Word) (x : Sign) : (∃ k, Nonempty (Reads Γ (w.on x) k)) ↔
    ∃ j, Nonempty (Reads Γ x (clsN w.need j)) :=
  ⟨fun ⟨_, r⟩ => ((reads_word w).1 r).elim fun j h => ⟨j, h.1⟩, fun ⟨j, r⟩ => ⟨_, (reads_word w).2 ⟨j, r, rfl⟩⟩⟩
/-- **p. 421, index before suffix**: "tᵐ'tₙ'κ = tᵐ⁻ⁿ'κ or tₙ₋ₘ'κ according as m or n is the greater", and t₀'κ if
    neither is (✱63·383, ✱63·42). It is true wherever it can be read, and it can be read just when κ is a class to the
    depth n + 1. The right side alone asks for the depth n + 1 − m only (`need_diffIndex`). -/
theorem law421 {m : Nat} (hm : m ≠ 0) (n : Nat) (κ : Sign) :
    Everywhere (.eq ((tSup m).on ((tSub n).on κ)) ((diffIndex m n).on κ)) ∧
      ∀ Γ, Compat Γ (.eq ((tSup m).on ((tSub n).on κ)) ((diffIndex m n).on κ)) ↔
        ∃ j, Nonempty (Reads Γ κ (clsN (n + 1) j)) := by
  have h0 : tSup m ≠ [] := match m, hm with
    | 0, h => absurd rfl h
    | m + 1, _ => sup_ne m
  have h1 : Word.shift (tSup m ++ tSub n) = (diffIndex m n).shift := by
    rw [shift_append, sup_shift, sub_shift, diff_add, diffIndex_eq, index_shift, Nat.zero_add]; rfl
  have h2 : (diffIndex m n).need ≤ (tSup m ++ tSub n).need := by
    rw [need_sup_sub, need_diffIndex]; exact Nat.sub_le _ _
  rw [← on_append]
  exact ⟨everywhere_words (append_ne _ h0) (diffIndex_ne m n) κ κ, fun Γ => (compat_left h1 h2).trans
    ((deep_iff _ κ).trans (by rw [need_sup_sub]))⟩
/-- **Suffix before index** (✱63·34, ·43, ·44): tₘ'tⁿ'x = tⁿ⁻ᵐ'x or tₘ₋ₙ'x. Here the two sides ask for the same, a
    class to the depth m + 1 − n, so that nothing is lost. -/
theorem law421_suffix_first (m : Nat) {n : Nat} (hn : n ≠ 0) (x : Sign) :
    Everywhere (.eq ((tSub m).on ((tSup n).on x)) ((diffIndex n m).on x)) ∧
      (tSub m ++ tSup n).need = (diffIndex n m).need ∧
      ∀ Γ, Compat Γ (.eq ((tSub m).on ((tSup n).on x)) ((diffIndex n m).on x)) ↔
        ∃ j, Nonempty (Reads Γ x (clsN (m + 1 - n) j)) := by
  have h2 : (tSub m ++ tSup n).need = m + 1 - n := match n, hn with
    | 0, h => absurd rfl h
    | n + 1, _ => (need_sub_sup m n).trans (Nat.succ_sub_succ m n).symm
  have h1 : Word.shift (tSub m ++ tSup n) = (diffIndex n m).shift := by
    rw [shift_append, sup_shift, sub_shift, diff_add, diffIndex_eq, index_shift, Nat.zero_add]; rfl
  have h3 := h2.trans (need_diffIndex n m).symm
  rw [← on_append]
  exact ⟨everywhere_words (append_ne _ (sub_ne m)) (diffIndex_ne n m) x x, h3, fun Γ =>
    (compat_left h1 (Nat.le_of_eq h3.symm)).trans ((deep_iff _ x).trans (by rw [h2]))⟩
/-- **What cancelling loses.** Let κ be a letter and m > 0. There is an assignment at which the right side of p. 421 can
    be read and the left side cannot. For ✱63·383, t't₁'κ = t₀'κ: κ is a class of individuals. For ✱63·42, t²'t₂'λ =
    t₀'λ: so is λ. -/
theorem law421_loses {m : Nat} (hm : m ≠ 0) (n l : Nat) : ∃ Γ, (∃ k, Nonempty (Reads Γ ((diffIndex m n).on
    (.letter l)) k)) ∧
    ¬ ∃ k, Nonempty (Reads Γ ((tSup m).on ((tSub n).on (.letter l))) k) := by
  refine ⟨⟨fun _ => clsN (n + 1 - m) (.ind .ind), fun _ => .ind .ind⟩, (reads_letter rfl).2 ?_, fun h => ?_⟩
  · rw [need_diffIndex]; exact Nat.le_refl _
  · rw [← on_append] at h
    have h := (reads_letter rfl).1 h
    rw [need_sup_sub] at h
    match m, hm with
    | 0, hm => exact hm rfl
    | m + 1, _ =>
      rw [Nat.succ_sub_succ] at h
      exact Nat.not_succ_le_self n (Nat.le_trans h (Nat.sub_le n m))
/-- So the two formulas do not say the same. With x an individual and κ a class of individuals, x ∈ t₀'κ can be read,
    and x ∈ t't₁'κ cannot: it says besides that x is a class. -/
theorem check_lost : ∃ Γ, Compat Γ (.mem (.letter 0) ((tSub 0).on (.letter 1))) ∧
    ¬ Compat Γ (.mem (.letter 0) ((tSup 1).on ((tSub 1).on (.letter 1)))) := by
  refine ⟨⟨fun n => match n with | 0 => .ind .ind | _ + 1 => .cls (.ind .ind), fun _ => .ind .ind⟩,
    ⟨.mem (.letter 0 rfl) (Reads.t0 (.letter 1 rfl))⟩, fun ⟨r⟩ => ?_⟩
  cases r with
  | mem a b =>
    have h := (reads_letter (w := tSup 1 ++ tSub 1) (d := 1) (b := .ind) rfl).1 ⟨_, ⟨b⟩⟩
    exact Nat.not_succ_le_self 1 h
/-- With ✱63·383 one may pass from t't₁'α to t₀'α only where the first can be read. ∃!t't₁'α is true wherever it can be
    read, since t₁'α is a member. ∃!t₀'α (✱63·18) is not: of a class of individuals it says that there is an individual.
    PM takes that for granted (p. 239), so for PM this is no example. `check_loss_of_truth_one` is one. -/
theorem check_loss_of_truth : Everywhere (.ex ((tSup 1).on ((tSub 1).on (.letter 3)))) ∧
    ¬ Everywhere (.ex ((tSub 0).on (.letter 3))) :=
  ⟨everywhere_of_sure (by decide), not_everywhere_thing _ (.head _)⟩
/-- A class D of classes, of which every class of its kind is a member, is not a unit class if there is something of the
    kind k: Λ and V are two members (✱24·1, ✱52·16). -/
theorem total_not_one [Reducibility S] {k : Arg} (y : V k.ty) {D : Sym V (.cls (.cls k))}
    (h : ∀ X : Sym V (.cls k), QThm S (symGiven X) → QThm S (X ∈ₖ D)) : QThm S (.neg (D ∈ₖ 𝟏ₖ)) := by
  let G (X Y : Sym V (.cls k)) : QF V := imp (QF.and (X ∈ₖ D) (Y ∈ₖ D)) (X =ₖ Y)
  have h1 : ∀ Y, Kind.Ext S (Arg.el (.cls k)) fun X => G X Y := fun Y => Kind.ext_imp
    (Kind.ext_and (qextMem D) (Kind.ext_const _)) (Kind.ext_eqL (Arg.isKind (.cls k)) Y)
  have h2 : ∀ X, Kind.Ext S (Arg.el (.cls k)) (G X) := fun X => Kind.ext_imp
    (Kind.ext_and (Kind.ext_const _) (qextMem D)) (Kind.ext_eqR (Arg.isKind (.cls k)) X)
  have e : QThm S (imp (D ∈ₖ 𝟏ₖ) (G Λₖ 𝐕ₖ)) := qsyl (qsyl (qiffMp (q52_16 D)) (QL.t3_27 _ _))
    (qsyl (Kind.all_at (G := fun X => symAll fun Y => G X Y) (Kind.ext_all fun φ => h1 (Arg.app (.cls k) φ)) qgivenNull)
      (Kind.all_at (h2 Λₖ) qgivenUniv))
  exact QThm.mp (qsym24_1 y) (QThm.mp (qimpMpH (qput (qandI (h _ qgivenNull) (h _ qgivenUniv))) e) (QL.t2_16 _ _))
/-- In the structure with one individual there is something of every type. -/
theorem something_oneModel (a : Ty) : Nonempty (oneModel.den a) := match a with
  | .ind => ⟨()⟩
  | .fn1 a _ => ⟨Sh.lam (a.sh .unit) .bool fun _ => true⟩
  | .fn2 a b _ => ⟨Sh.lam (a.sh .unit) ((b.sh .unit).pow .bool) fun _ => Sh.lam (b.sh .unit) .bool fun _ => true⟩
/-- **A theorem in which t₀'κ may not be put for t't₁'κ, with what PM takes for granted**: that there is something of
    every type (p. 239). t't₁'κ ∼∈ 1 is then true wherever it can be read. Its members are classes, and of these there
    are at least Λ and V. t₀'κ ∼∈ 1 is not: of a class κ of individuals it says that there is not just one individual.
    PM says on pp. 351 and 352 that this cannot be proved from its primitive propositions. -/
theorem check_loss_of_truth_one :
    EverywhereIfSomething (.neg (.mem ((tSup 1).on ((tSub 1).on (.letter 7))) (.one 0))) ∧
      ¬ EverywhereIfSomething (.neg (.mem ((tSub 0).on (.letter 7)) (.one 0))) := by
  refine ⟨fun V S _ hV Γ r ρ _ => ?_, fun h => ?_⟩
  · exact match r with
      | .neg (.mem (.union (.unit (.union a b)) c) (.one _ _)) => (hV _).elim fun y =>
        total_not_one y (full_total (.union (.unit (.union a b)) c)
          (full_word (w := tSup 1 ++ tSub 1) (fun h => nomatch h) (.letter 7)))
  · let Γ : Kinds := ⟨fun _ => .cls (.ind .ind), fun _ => .ind .ind⟩
    let ρ : Env oneModel.den Γ := fun _ => (symNull : Sym oneModel.den (.cls (.ind .ind)))
    exact not_qthm_of_countermodel oneModel (by decide +kernel) (h (redOnly oneModel.den) something_oneModel
      Γ (.neg (.mem (Reads.t0 (.letter 7 rfl)) (.one 0 rfl))) ρ fun _ => qgivenNull)
/-- The empty word is left out of the identities with reason. Its shift is that of t₀, but t₀'α = α is not true wherever
    it can be read: in a structure with one individual it is false when α is the empty class of individuals. -/
theorem check_empty_word : Word.shift [] = (tSub 0).shift ∧ ¬ Everywhere (.eq ((tSub 0).on (.letter 0)) (Word.on []
    (.letter 0))) := by
  refine ⟨rfl, fun h => ?_⟩
  let Γ : Kinds := ⟨fun _ => .cls (.ind .ind), fun _ => .ind .ind⟩
  let ρ : Env oneModel.den Γ := fun _ => (symNull : Sym oneModel.den (.cls (.ind .ind)))
  exact not_qthm_of_countermodel oneModel (by decide +kernel) (h (redOnly oneModel.den)
      Γ (.eq (Reads.t0 (.letter 0 rfl)) (.letter 0 rfl)) ρ fun _ => qgivenNull)

/-! ## A normal form that asks for the same -/

/-- The word with the same shift and the same need: tʰ if w needs nothing, else tʰ⁻¹'tₘ, for the need m + 1 and the
    depth h. -/
def Word.reduced (w : Word) : Word := match w.need with
  | 0 => tSup w.depth
  | m + 1 => tSup (w.depth - 1) ++ tSub m
theorem nums_reduced {w : Word} (hw : w ≠ []) : w.reduced.nums = w.nums := by
  obtain ⟨h, hd⟩ := depth_pos hw
  have e : w.nums = (w.need, w.depth) := rfl
  rw [e]
  unfold Word.reduced
  rw [hd]
  cases w.need with
  | zero => exact nums_sup_nil (h + 1)
  | succ m =>
    show Word.nums (tSup h ++ tSub m) = _
    rw [nums_sup]
    show ((Word.nums (tSub m)).1, (Word.nums (tSub m)).2 + h) = _
    rw [nums_sub_nil, Nat.add_comm 1 h]
theorem reduced_ne {w : Word} (hw : w ≠ []) : w.reduced ≠ [] := fun h => by
  obtain ⟨d, hd⟩ := depth_pos hw
  have e : (w.reduced).depth = w.depth := congrArg Prod.snd (nums_reduced hw)
  rw [h, hd] at e
  exact nomatch e
/-- **Every word is some tʰ or some tʰ'tₘ, without loss**: it can be put for w in every formula expressible by `Form`,
    and w for it. -/
theorem reduced_same {w : Word} (hw : w ≠ []) (p : Form) (z : Nat) (x : Sign) :
    (Compat Γ (p.at z (w.on x)) ↔ Compat Γ (p.at z (w.reduced.on x))) ∧
      Everywhere (.eq (w.on x) (w.reduced.on x)) := by
  have e := nums_reduced hw
  have n : w.reduced.need = w.need := congrArg Prod.fst e
  have s : w.reduced.shift = w.shift := by
    rw [shift_nums, shift_nums]; show Int.subNatNat w.reduced.nums.2 w.reduced.nums.1 = _; rw [e]; rfl
  exact ⟨⟨fun ⟨r⟩ => (replace_word hw (reduced_ne hw) s.symm (Nat.le_of_eq n) p z x r).elim fun r' _ => ⟨r'⟩,
    fun ⟨r⟩ => (replace_word (reduced_ne hw) hw s (Nat.le_of_eq n.symm) p z x r).elim fun r' _ => ⟨r'⟩⟩,
    everywhere_words hw (reduced_ne hw) x x⟩

/-! ## Chains of equivalences between types of two things -/

/-- How far one thing is above another is settled. -/
theorem Above.unique {d e : Int} {x y : Sign} : Above Γ d x y → Above Γ e x y → d = e
  | ⟨i, i', j, h, ⟨a⟩, ⟨b⟩⟩, ⟨l, l', j', h', ⟨a'⟩, ⟨b'⟩⟩ => by
    have ea := a.unique a'
    have eb := b.unique b'
    rw [← h, ← h']
    exact diff_eq_iff.2 ((clsN_eq _ _ ea).elim
      (fun ⟨n, e1, e2⟩ => by
        have := clsN_num (j := j') (m := i' + n) (n := l') (by rw [clsN_add, ← e2, eb])
        rw [e1, ← this]; sum_ac)
      fun ⟨n, e1, e2⟩ => by
        have := clsN_num (j := j) (m := l' + n) (n := i') (by rw [clsN_add, ← e2, eb])
        rw [e1, ← this]; sum_ac)
/-- If x is d above y, and y is e above z, x is d + e above z (✱63·4). -/
theorem Above.trans {d e : Int} {x y z : Sign} : Above Γ d x y → Above Γ e y z → Above Γ (d + e) x z
  | ⟨i, i', j, h, a, ⟨b⟩⟩, ⟨l, l', j', h', ⟨b'⟩, c⟩ => by
    rw [← h, ← h', diff_add]
    exact (clsN_eq _ _ (b.unique b')).elim
      (fun ⟨n, e1, e2⟩ => ⟨i + n, l', j', diff_eq_iff.2 (by rw [e1]; sum_ac), (deeper _ _).2 (e2 ▸ a), c⟩)
      fun ⟨n, e1, e2⟩ => ⟨i, l' + n, j, diff_eq_iff.2 (by rw [e1]; sum_ac), a, (deeper _ _).2 (e2 ▸ c)⟩

/-- The ways in which PM compares types, x being named first and y second. -/
inductive Compare where
  /-- v'x = w'y -/
  | eq
  /-- v'x ∈ w'y -/
  | mem
  /-- v'x ⊂ w'y -/
  | sub
  /-- w'y ∈ v'x -/
  | has
  /-- w'y ⊂ v'x -/
  | sup
set_option genInjectivity false in
/-- v'x and w'y compared; x and y are letters. -/
structure Atom where
  /-- the way -/
  by_ : Compare
  /-- the word before x -/
  v : Word
  /-- the letter x -/
  x : Nat
  /-- the word before y -/
  w : Word
  /-- the letter y -/
  y : Nat
/-- the formula -/
def Atom.form (a : Atom) : Form := match a.by_ with
  | .eq => .eq (a.v.on (.letter a.x)) (a.w.on (.letter a.y))
  | .mem => .mem (a.v.on (.letter a.x)) (a.w.on (.letter a.y))
  | .sub => .sub (a.v.on (.letter a.x)) (a.w.on (.letter a.y))
  | .has => .mem (a.w.on (.letter a.y)) (a.v.on (.letter a.x))
  | .sup => .sub (a.w.on (.letter a.y)) (a.v.on (.letter a.x))
/-- v or, as ∈ and ⊂ ask it, v with one more step. The formula can be read just when left'x = right'y can: t'v'x = w'y
    for v'x ∈ w'y, and t₀'v'x = t₀'w'y for v'x ⊂ w'y. -/
def Atom.left (a : Atom) : Word := match a.by_ with
  | .eq => a.v
  | .mem => .t :: a.v
  | .sub => .t₀ :: a.v
  | .has => a.v
  | .sup => .t₀ :: a.v
/-- the word on the other side -/
def Atom.right (a : Atom) : Word := match a.by_ with
  | .eq => a.w
  | .mem => a.w
  | .sub => .t₀ :: a.w
  | .has => .t :: a.w
  | .sup => .t₀ :: a.w
/-- how far x has to be above y -/
def Atom.diff (a : Atom) : Int := a.right.shift - a.left.shift
/-- **The exact domain of a member of a chain**: x is `diff` types above y, x is a class to the depth that the left asks
    for, and y to the depth that the right asks for. -/
theorem Atom.compat (a : Atom) : Compat Γ a.form ↔ Above Γ a.diff (.letter a.x) (.letter a.y) ∧
    (∃ j, Nonempty (Reads Γ (.letter a.x) (clsN a.left.need j))) ∧
      ∃ j, Nonempty (Reads Γ (.letter a.y) (clsN a.right.need j)) := by
  have g : Compat Γ a.form ↔ Compat Γ (.eq (a.left.on (.letter a.x)) (a.right.on (.letter a.y))) := by
    obtain ⟨b, v, x, w, y⟩ := a
    cases b with
    | eq => exact Iff.rfl
    | mem => exact compat_mem
    | sub => exact compat_sub
    | has => exact compat_mem.trans compat_eq_symm
    | sup => exact compat_sub.trans compat_eq_symm
  exact g.trans (compat_words.trans (and_congr Iff.rfl (and_congr (deep_iff _ _) (deep_iff _ _))))
/-- **From one member of a chain to another.** Let two such formulas about x and y ask for the same distance. Where the
    one can be read, the other can just when x and y are deep enough for it. -/
theorem Atom.next {a b : Atom} (hx : b.x = a.x) (hy : b.y = a.y) (h : a.diff = b.diff) (c : Compat Γ a.form) :
    Compat Γ b.form ↔ (∃ j, Nonempty (Reads Γ (.letter a.x) (clsN b.left.need j))) ∧
      ∃ j, Nonempty (Reads Γ (.letter a.y) (clsN b.right.need j)) := by
  have c := (a.compat.1 c).1
  rw [h] at c
  refine b.compat.trans ?_
  rw [hx, hy]
  exact ⟨fun h => h.2, fun h => ⟨c, h⟩⟩
/-- two formulas that ask for different distances cannot be read together -/
theorem Atom.apart {a b : Atom} (hx : b.x = a.x) (hy : b.y = a.y) (c : Compat Γ a.form) (c' : Compat Γ b.form) :
    a.diff = b.diff := by
  have c' := (b.compat.1 c').1
  rw [hx, hy] at c'
  exact (a.compat.1 c).1.unique c'
/-- the test for `Atom.true`: what has to be a type has a step before it, both sides of = and the right side of ∈ and
    ⊂ -/
def Atom.ok (a : Atom) : Bool := match a.by_ with
  | .eq => !a.v.isEmpty && !a.w.isEmpty
  | .mem => !a.w.isEmpty
  | .sub => !a.w.isEmpty
  | .has => !a.v.isEmpty
  | .sup => !a.v.isEmpty
/-- And they are true wherever they can be read. -/
theorem Atom.true {a : Atom} (h : a.ok = true) : Everywhere a.form := by
  have g : ∀ {w : Word}, (!w.isEmpty) = Bool.true → w ≠ [] := fun h e => by subst e; exact nomatch h
  obtain ⟨b, v, x, w, y⟩ := a
  cases b with
  | eq => exact everywhere_words (g (and_true' h).1) (g (and_true' h).2) _ _
  | mem => exact everywhere_mem_word _ (g h) _
  | sub => exact everywhere_sub_word _ (g h) _
  | has => exact everywhere_mem_word _ (g h) _
  | sup => exact everywhere_sub_word _ (g h) _
/-- how deep the two letters of a member have to be -/
def Atom.Deep (Γ : Kinds) (a : Atom) : Prop := (∃ j, Nonempty (Reads Γ (.letter a.x) (clsN a.left.need j))) ∧
  ∃ j, Nonempty (Reads Γ (.letter a.y) (clsN a.right.need j))
/-- p ≡ q . q ≡ r …, a chain of equivalences, can be read just when each member can. -/
theorem compat_links : (l : List Form) → l ≠ [] → (Compat Γ (links l) ↔ ∀ p, p ∈ l → Compat Γ p)
  | [], h => absurd rfl h
  | [p], _ => ⟨fun h _ hq => match hq with | .head _ => h, fun h => h p (.head _)⟩
  | [p, q], _ => compat_iff.trans ⟨fun h _ hr => match hr with
      | .head _ => h.1
      | .tail _ (.head _) => h.2, fun h => ⟨h p (.head _), h q (.tail _ (.head _))⟩⟩
  | p :: q :: r :: l, _ => compat_and.trans ((and_congr compat_iff
      (compat_links (q :: r :: l) fun h => nomatch h)).trans ⟨fun h s hs => match hs with
        | .head _ => h.1.1
        | .tail _ hs => h.2 s hs,
        fun h => ⟨⟨h p (.head _), h q (.tail _ (.head _))⟩, fun s hs => h s (.tail _ hs)⟩⟩)
/-- It is true wherever it can be read, if each member is. -/
theorem everywhere_links : (l : List Form) → (∀ p, p ∈ l → Everywhere p) → Everywhere (links l)
  | [], _ => everywhere_of_sure rfl
  | [p], h => h p (.head _)
  | [p, q], h => (h p (.head _)).iff (h q (.tail _ (.head _)))
  | p :: q :: r :: l, h => ((h p (.head _)).iff (h q (.tail _ (.head _)))).and
      (everywhere_links (q :: r :: l) fun s hs => h s (.tail _ hs))
theorem mem_forms {l : List Atom} {p : Form} (h : p ∈ l.map Atom.form) : ∃ a, a ∈ l ∧ a.form = p := by
  induction l with
  | nil => cases h
  | cons a l ih => cases h with
    | head => exact ⟨a, .head _, rfl⟩
    | tail _ h => exact (ih h).elim fun b hb => ⟨b, .tail _ hb.1, hb.2⟩
theorem forms_mem {l : List Atom} {a : Atom} (h : a ∈ l) : a.form ∈ l.map Atom.form := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih
/-- **A whole chain, at any indices.** Let the members be such formulas about the same x and y, and let them ask for one
    distance. The chain of equivalences is then true wherever it can be read. It can be read just when x is that far
    above y, and both are deep enough for every member. -/
theorem Atom.chain {a : Atom} {l : List Atom} (h : ∀ b, b ∈ l → b.x = a.x ∧ b.y = a.y ∧ b.diff = a.diff)
    (ok : ∀ b, b ∈ a :: l → b.ok = Bool.true) :
    Everywhere (links ((a :: l).map Atom.form)) ∧ ∀ Γ, Compat Γ (links ((a :: l).map Atom.form)) ↔
      Above Γ a.diff (.letter a.x) (.letter a.y) ∧ ∀ b, b ∈ a :: l → b.Deep Γ := by
  refine ⟨everywhere_links _ fun p hp => (mem_forms hp).elim fun b hb => hb.2 ▸ Atom.true (ok b hb.1), fun Γ =>
    (compat_links ((a :: l).map Atom.form) fun h => nomatch h).trans ⟨fun c => ⟨(a.compat.1 (c _ (.head _))).1,
      fun b hb => (b.compat.1 (c _ (forms_mem hb))).2⟩, fun c p hp => ?_⟩⟩
  obtain ⟨b, hb, e⟩ := mem_forms hp
  subst e
  refine b.compat.2 ⟨?_, c.2 b hb⟩
  cases hb with
  | head => exact c.1
  | tail _ hb => obtain ⟨e1, e2, e3⟩ := h b hb; rw [e1, e2, e3]; exact c.1
/-- **Any distance of types can be expressed** (p. 420: "given any two objects …, we can express the type of either of
    our two objects by means of its relation to the other object"). x is b − a types above y just when tᵃ⁺¹'x = tᵇ⁺¹'y
    can be read. Indices are enough, and they ask nothing further of x and y. -/
theorem above_iff (a b : Nat) {x y : Sign} : Above Γ (Int.subNatNat b a) x y ↔
    Compat Γ (.eq ((tSup (a + 1)).on x) ((tSup (b + 1)).on y)) := by
  have e : (tSup (b + 1)).shift - (tSup (a + 1)).shift = Int.subNatNat b a := by
    rw [sup_shift, sup_shift]; show _ + -_ = _; rw [diff_neg, diff_add]
    exact diff_eq_iff.2 (by rw [Nat.zero_add]; show b + 1 + a = b + (a + 1); sum_ac)
  refine Iff.symm (compat_words.trans ?_)
  rw [e]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨_, _, _, _, c, d⟩ := h
  exact ⟨(deep_iff _ x).2 ⟨_, by rw [need_sup]; exact c⟩, (deep_iff _ y).2 ⟨_, by rw [need_sup]; exact d⟩⟩

section
open Step
/-- Propositions of ✱63 that speak of the types of one thing: products of such formulas with one letter. -/
def laws63 : List (String × List Atom) :=
  let e v w n : Atom := ⟨.eq, v, n, w, n⟩
  [("63·103", [⟨.mem, [], 0, [t], 0⟩]), ("63·105", [⟨.sub, [], 3, [t₀], 3⟩]), ("63·15", [e [t₀, t] [t] 0]),
    ("63·151", [e [t₀, t₀] [t₀] 3]), ("63·152", [⟨.mem, [], 0, [t₀, t], 0⟩]), ("63·19", [e [t, t₀] [t] 3]),
    ("63·191", [⟨.mem, [t₀], 3, [t], 3⟩]), ("63·321", [e [t₁] [t₁, t₀] 7, e [t₁, t₀] [t₀, t₁] 7]),
    ("63·383", [e [t, t₁] [t₀] 7]), ("63·41", [e [t, t₁, t₁] [t₁] 8]), ("63·42", [e [t, t, t₁, t₁] [t₀] 8]),
    ("63·43", [e [t₁, t, t] [t] 0]), ("63·44", [e [t₁, t₁, t, t] [t₀] 3])]
/-- The implications and the chains of equivalences of ✱63 whose members are such formulas about two things. -/
def chains63 : List (String × List Atom) :=
  let e x y v w : Atom := ⟨.eq, v, x, w, y⟩
  let m x y v w : Atom := ⟨.mem, v, x, w, y⟩
  let s x y v w : Atom := ⟨.sub, v, x, w, y⟩
  let h x y v w : Atom := ⟨.has, v, x, w, y⟩
  let c x y v w : Atom := ⟨.sup, v, x, w, y⟩
  [("63·21", [s 3 0 [] [t], e 3 0 [t₀] [t]]),
    ("63·22", [c 0 3 [t] [], m 0 3 [] [t₀], e 0 3 [t] [t₀]]),
    ("63·33", [e 7 8 [t₀] [t₀], e 7 8 [t₁] [t₁]]),
    ("63·35", [e 3 4 [t] [t], e 3 4 [t₀] [t₀]]),
    ("63·36", [e 7 8 [t] [t], e 7 8 [t₁] [t₁]]),
    ("63·361", [e 3 4 [t₀] [t₀], e 3 4 [t] [t]]),
    ("63·37", [e 3 4 [t₀] [t₀], e 3 4 [t] [t]]),
    ("63·371", [s 4 3 [] [t₀], m 4 3 [] [t]]),
    ("63·381", [m 0 7 [] [t₁], e 0 7 [t] [t₁]]),
    ("63·39", [e 7 8 [t₁] [t₁], e 7 8 [t₀] [t₀], e 7 8 [t] [t]]),
    ("63·391", [e 0 1 [t] [t], e 0 1 [t, t] [t, t]]),
    ("63·392", [e 7 8 [t₁, t₁] [t₁, t₁], e 7 8 [t₁] [t₁], e 7 8 [t₀] [t₀]]),
    ("63·5", [m 0 3 [] [t₀], h 0 3 [t, t] [], c 0 3 [t] [], e 0 3 [t] [t₀]]),
    ("63·51", [m 3 7 [] [t₀], s 3 7 [] [t₁], c 3 7 [t] [], e 3 7 [t] [t₀]]),
    ("63·52", [m 3 8 [] [t₁], s 3 8 [] [t₁, t₁], c 3 8 [t, t] [], e 3 8 [t] [t₁], e 3 8 [t, t] [t₀]]),
    ("63·53", [m 0 3 [] [t₀], e 0 3 [t, t] [t], e 0 3 [t] [t₀]]),
    ("63·54", [m 3 7 [] [t₀], e 3 7 [t₀] [t₁], e 3 7 [t] [t₀], e 3 7 [t, t] [t]]),
    ("63·55", [m 7 8 [] [t₀], e 7 8 [t₁] [t₁, t₁], e 7 8 [t₀] [t₁], e 7 8 [t] [t₀], e 7 8 [t, t] [t]]),
    ("63·56", [m 0 7 [] [t₁], e 0 7 [t] [t₁], e 0 7 [t, t] [t₀]]),
    ("63·57", [m 3 8 [] [t₁], e 3 8 [t₀] [t₁, t₁], e 3 8 [t] [t₁], e 3 8 [t, t] [t₀]])]
end
/-- the same formulas in the same order -/
def sameForms : List Form → List Form → Bool
  | [], [] => true
  | p :: l, q :: m => decide (p = q) && sameForms l m
  | [], _ :: _ => false
  | _ :: _, [] => false
/-- p is the product of the formulas (of one, or of two: no more are needed) -/
def isProduct (p : Form) : List Atom → Bool
  | [] => false
  | [a] => decide (a.form = p)
  | [a, b] => decide (.and a.form b.form = p)
  | _ :: _ :: _ :: _ => false
/-- The two lists are PM's propositions: each is the row of `table63` with its number. -/
theorem laws63_table : (laws63.all fun c => table63.any fun r => r.number == c.1 && isProduct r.form c.2) = true ∧
    (chains63.all fun c => table63.any fun r => r.number == c.1 && sameForms (c.2.map Atom.form) r.body.sides) =
      true := by decide +kernel
/-- In each law the distance asked for is 0, as it has to be for one thing. In each chain all members ask for the same
    distance, so that `Atom.next` leads from each of them to each other. And all these formulas pass `Atom.ok`. -/
theorem laws63_diff : (laws63.all fun c => c.2.all fun a => a.ok && (decide (a.x = a.y) && decide
    (a.diff = 0))) = true ∧
    (chains63.all fun c => c.2.all fun a => a.ok && c.2.all fun b =>
      decide (a.x = b.x) && (decide (a.y = b.y) && decide (a.diff = b.diff))) = true := by decide +kernel

/-- **PM's chains, member by member.** Let a and b be two members of one of these chains, or the two sides of one of the
    implications, and let a be readable. Then b is readable just when its two letters are classes to the depths that its
    own words ask for. -/
theorem chains63_next : ∀ c, c ∈ chains63 → ∀ a, a ∈ c.2 → ∀ b, b ∈ c.2 → ∀ Γ, Compat Γ a.form → (Compat Γ b.form ↔
    (∃ j, Nonempty (Reads Γ (.letter b.x) (clsN b.left.need j))) ∧
      ∃ j, Nonempty (Reads Γ (.letter b.y) (clsN b.right.need j))) := fun c hc a ha b hb Γ r => by
  have h := all_true (all_true laws63_diff.2 c hc) a ha
  have h := and_true' (all_true (and_true' h).2 b hb)
  have ex : a.x = b.x := of_decide_eq_true h.1
  have ey : a.y = b.y := of_decide_eq_true (and_true' h.2).1
  rw [← ex, ← ey]
  exact Atom.next ex.symm ey.symm (of_decide_eq_true (and_true' h.2).2) r

section
open Step
/-- The propositions of ✱63 that have a product of such formulas on one side or are about three things: first what is
    supposed, then what follows. a = b = c is a = b . b = c. -/
def products63 : List (String × List Atom × List Atom) :=
  let e x y v w : Atom := ⟨.eq, v, x, w, y⟩
  let m x y v w : Atom := ⟨.mem, v, x, w, y⟩
  let s x y v w : Atom := ⟨.sub, v, x, w, y⟩
  let c x y v w : Atom := ⟨.sup, v, x, w, y⟩
  [("63·17", [m 1 0 [] [t], m 2 1 [] [t]], [m 2 0 [] [t]]),
    ("63·182", [s 3 4 [] [t₀], s 4 5 [] [t₀]], [s 3 5 [] [t₀]]),
    ("63·2", [m 0 3 [] [t₀], m 3 7 [] [t₀]], [e 0 3 [t, t] [t], e 3 7 [t] [t₀]]),
    ("63·23", [c 0 3 [t] [], c 3 7 [t] []], [e 0 3 [t, t] [t], e 3 7 [t] [t₀]]),
    ("63·38", [m 3 7 [] [t₀], m 0 3 [] [t₀]], [e 0 3 [t] [t₀], e 3 7 [t₀] [t₁]]),
    ("63·384", [e 7 8 [t₁] [t₁]], [e 7 8 [t₀] [t₀], e 7 8 [t] [t]]),
    ("63·4", [m 3 7 [] [t₀], m 7 8 [] [t₀]], [e 3 7 [t₀] [t₁], e 7 8 [t₁] [t₁, t₁]])]
end
/-- the distance that b asks for is asked by a member of the list, or by two together, as in `Above.trans` -/
def Atom.settled (l : List Atom) (b : Atom) : Bool := l.any fun a => decide (a.x = b.x) &&
  ((decide (a.y = b.y) && decide (a.diff = b.diff)) ||
    l.any fun c => decide (a.y = c.x) && (decide (c.y = b.y) && decide (a.diff + c.diff = b.diff)))
theorem mem_of_any {α : Type} {f : α → Bool} : {l : List α} → l.any f = true → ∃ a, a ∈ l ∧ f a = true
  | a :: _, h => (or_true' h).elim (fun h => ⟨a, .head _, h⟩) fun h => (mem_of_any h).elim fun b hb =>
      ⟨b, .tail _ hb.1, hb.2⟩
/-- Where all of l can be read, b can just when its two letters are deep enough. -/
theorem Atom.next_of {l : List Atom} {b : Atom} (h : b.settled l = Bool.true) (c : ∀ a, a ∈ l → Compat Γ a.form) :
    Compat Γ b.form ↔ b.Deep Γ := by
  refine b.compat.trans ⟨fun h => h.2, fun d => ⟨?_, d⟩⟩
  obtain ⟨a, ha, h⟩ := mem_of_any h
  have h := and_true' h
  have ex : a.x = b.x := of_decide_eq_true h.1
  have ca := (a.compat.1 (c a ha)).1
  rw [ex] at ca
  cases or_true' h.2 with
  | inl h =>
    have h := and_true' h
    have ey : a.y = b.y := of_decide_eq_true h.1
    have ed : a.diff = b.diff := of_decide_eq_true h.2
    rw [ey, ed] at ca; exact ca
  | inr h =>
    obtain ⟨a', ha', h⟩ := mem_of_any h
    have h := and_true' h
    have e1 : a.y = a'.x := of_decide_eq_true h.1
    have e2 : a'.y = b.y := of_decide_eq_true (and_true' h.2).1
    have e3 : a.diff + a'.diff = b.diff := of_decide_eq_true (and_true' h.2).2
    have ca' := (a'.compat.1 (c a' ha')).1
    rw [← e1, e2] at ca'
    exact e3 ▸ ca.trans ca'
/-- Each is the row of `table63` with its number, and what follows asks for a distance that what is supposed asks for.
    -/
theorem products63_table : (products63.all fun c => table63.any fun r => r.number == c.1 && match r.body with
    | .imp p q => isProduct p c.2.1 && isProduct q c.2.2
    | .one _ => false
    | .iffs _ => false) = true ∧
    (products63.all fun c => c.2.2.all fun b => b.ok && b.settled c.2.1) = true := by decide +kernel
/-- **PM's products, one conclusion at a time.** Each member of what follows is true wherever it can be read. Where all
    that is supposed can be read, it can be read just when its two letters are classes to the depths that its own words
    ask for. -/
theorem products63_next : ∀ c, c ∈ products63 → ∀ Γ, (∀ a, a ∈ c.2.1 → Compat Γ a.form) → ∀ b, b ∈ c.2.2 →
    Everywhere b.form ∧ (Compat Γ b.form ↔ b.Deep Γ) := fun c hc _ h b hb =>
  have g := and_true' (all_true (all_true products63_table.2 c hc) b hb)
  ⟨Atom.true g.1, Atom.next_of g.2 h⟩
/-- The propositions of `table63` that are not in the three lists. They have ι, s, Cl, −, ∪, ∃! or an apparent variable
    in them. -/
def rest63 : List String := ["63·1", "63·101", "63·102", "63·106", "63·11", "63·14", "63·16", "63·18", "63·181",
  "63·3", "63·31", "63·32", "63·34", "63·382", "63·61", "63·62", "63·621", "63·63", "63·64", "63·65", "63·66", "63·661",
  "63·67", "63·68"]
/-- Every row of `table63` is in one of the four lists, and no row in two. -/
theorem check_rest63 : (let l := laws63.map (·.1) ++ (chains63.map (·.1) ++ (products63.map (·.1) ++ rest63))
    (table63.all fun r => l.any fun s => s == r.number) && decide (l.length = table63.length)) = true := by
  decide +kernel

/-! ## The double indices of ✱64 -/

/-- PM's types of relations: t'(v'α ↑ w'α). With tᵐ and tⁿ for v and w it is tᵐⁿ'α, with tₘ and tₙ it is tₘₙ'α, and
    likewise for the mixed ones (p. 429). -/
def double (v w : Word) (x : Sign) : Sign := Print.tArrow (v.on x) (w.on x)
/-- t'(a ↑ b) = t'(c ↑ d) is true wherever it can be read, -/
theorem everywhere_double (a b c d : Sign) : Everywhere (.eq (Print.tArrow a b) (Print.tArrow c d)) :=
  everywhere_of_sure (or_left (by
    show ((Print.tArrow a b).full && (Print.tArrow c d).full) = true
    rw [show (Print.tArrow a b).full = true from full_t0 _, show (Print.tArrow c d).full = true from full_t0 _]; rfl))
/-- and it can be read just when a ⊂ c and b ⊂ d can: the two places are independent. -/
theorem compat_double {a b c d : Sign} : Compat Γ (.eq (Print.tArrow a b) (Print.tArrow c d)) ↔
    Compat Γ (.sub a c) ∧ Compat Γ (.sub b d) :=
  ⟨fun ⟨r⟩ => match r with
    | .eq (.union (.unit (.arrow a b)) _) (.union (.unit (.arrow c d)) _) => ⟨⟨.sub a c⟩, ⟨.sub b d⟩⟩,
    fun ⟨⟨r⟩, ⟨r'⟩⟩ => match r, r' with
    | .sub a c, .sub b d => ⟨.eq (Reads.t (.arrow a b)) (Reads.t (.arrow c d))⟩⟩
/-- v'x ⊂ w'y, with a step in v, can be read just when v'x = w'y can. -/
theorem compat_sub_words {v w : Word} (hv : v ≠ []) {x y : Sign} :
    Compat Γ (.sub (v.on x) (w.on y)) ↔ Compat Γ (.eq (v.on x) (w.on y)) := by
  refine ⟨fun ⟨r⟩ => match r with | .sub a b => ⟨.eq a b⟩, fun ⟨r⟩ => ?_⟩
  cases r with
  | eq a b =>
    obtain ⟨h, hd⟩ := depth_pos hv
    obtain ⟨j, _, e⟩ := (reads_word v).1 ⟨a⟩
    rw [hd] at e
    subst e
    exact ⟨.sub a b⟩
/-- **Indices are added in both places**: with c for x, tᵃᵇ'tᶜ'x = tᵃ⁺ᶜ ᵇ⁺ᶜ'x, for all integers a, b and c (✱64·31 to
    ·313). It is true wherever it can be read, and it can be read just when its left side can. -/
theorem double_add (a b c : Int) (x : Sign) :
    Everywhere (.eq (double (index a) (index b) ((index c).on x)) (double (index (a + c)) (index (b + c)) x)) ∧
      ∀ Γ, Compat Γ (.eq (double (index a) (index b) ((index c).on x)) (double (index (a + c)) (index (b + c)) x)) ↔
        ∃ k, Nonempty (Reads Γ (double (index a) (index b) ((index c).on x)) k) := by
  refine ⟨everywhere_double _ _ _ _, fun Γ => ⟨fun h => (compat_eq.1 h).elim fun k h => ⟨k, h.1⟩, fun ⟨k, ⟨r⟩⟩ => ?_⟩⟩
  have g : ∀ a : Int, ∀ {k}, Reads Γ ((index a).on ((index c).on x)) (.cls k) →
      Compat Γ (.sub ((index a).on ((index c).on x)) ((index (a + c)).on x)) := fun a k r => by
    have := ((index_add a c x).2 Γ).2 ⟨_, ⟨r⟩⟩
    rw [← on_append] at this ⊢
    exact (compat_sub_words (append_ne _ (index_ne a))).2 this
  exact match r with
    | .union (.unit (.arrow r r')) _ => compat_double.2 ⟨g a r, g b r'⟩
/-- **The exact domain of a double index**: x is a class to the depth that the needier of the two words asks for. -/
theorem deep_double {v w : Word} (hv : v ≠ []) (hw : w ≠ []) (x : Sign) :
    (∃ k, Nonempty (Reads Γ (double v w x) k)) ↔ ∃ j, Nonempty (Reads Γ x (clsN (max v.need w.need) j)) := by
  have g : ∀ {v : Word}, v ≠ [] → (∃ k, Nonempty (Reads Γ (v.on x) k)) → ∃ k, Nonempty (Reads Γ (v.on x) (.cls k)) :=
    fun {v} hv ⟨k, r⟩ => by
      obtain ⟨h, hd⟩ := depth_pos hv
      obtain ⟨j, _, e⟩ := (reads_word v).1 r
      rw [hd] at e
      subst e
      exact ⟨clsN h j, r⟩
  refine ⟨fun ⟨_, ⟨r⟩⟩ => ?_, fun ⟨j, r⟩ => ?_⟩
  · have ⟨a, b⟩ : (∃ k, Nonempty (Reads Γ (v.on x) k)) ∧ ∃ k, Nonempty (Reads Γ (w.on x) k) := match r with
      | .union (.unit (.arrow a b)) _ => ⟨⟨_, ⟨a⟩⟩, _, ⟨b⟩⟩
    exact (max_cases v.need w.need).elim (fun ⟨_, _, e⟩ => by rw [e]; exact (deep_iff w x).1 b)
      fun ⟨_, _, e⟩ => by rw [e]; exact (deep_iff v x).1 a
  · have ⟨a, b⟩ : (∃ j, Nonempty (Reads Γ x (clsN v.need j))) ∧ ∃ j, Nonempty (Reads Γ x (clsN w.need j)) :=
      (max_cases v.need w.need).elim
        (fun ⟨i, e, m⟩ => by rw [m] at r; exact ⟨⟨_, (deeper _ i).1 (e ▸ r)⟩, _, r⟩)
        fun ⟨i, e, m⟩ => by rw [m] at r; exact ⟨⟨_, r⟩, _, (deeper _ i).1 (e ▸ r)⟩
    obtain ⟨_, ⟨a⟩⟩ := g hv ((deep_iff v x).2 a)
    obtain ⟨_, ⟨b⟩⟩ := g hw ((deep_iff w x).2 b)
    exact ⟨_, ⟨Reads.t (.arrow a b)⟩⟩
/-- p. 431: "t₀'tₛⁱ'α = tₛⁱ'α", if tₛⁱ is a double index. (If it is one index or one suffix, it is a case of
    `index_add`.) It can be read just when its right side can. -/
theorem double_t0 (v w : Word) (x : Sign) : Everywhere (.eq (double v w x).t0 (double v w x)) ∧
    ∀ Γ, Compat Γ (.eq (double v w x).t0 (double v w x)) ↔ ∃ k, Nonempty (Reads Γ (double v w x) k) :=
  ⟨everywhere_of_sure (or_left (by
      rw [show (double v w x).t0.full = true from full_t0 _, show (double v w x).full = true from full_t0 _]; rfl)),
    fun _ => ⟨fun h => (compat_eq.1 h).elim fun k h => ⟨k, h.2⟩, fun ⟨_, ⟨r⟩⟩ => match r with
      | .union a b => ⟨.eq (Reads.t0 (.union a b)) (.union a b)⟩⟩⟩
/-- ✱64·31 to ·313 are such sums: here they are written with double indices. -/
def laws64 : List (String × Form) :=
  let x : Sign := .letter 0
  let α : Sign := .letter 3
  [("64·31", .eq (double (tSup 1) (tSup 1) x) (double (tSub 0) (tSub 0) ((tSup 1).on x))),
    ("64·311", .eq (double (tSub 1) (tSub 1) α) (double (tSub 0) (tSub 0) ((tSub 1).on α))),
    ("64·312", Print.eq3 (double (tSup 2) (tSup 2) x) (double (tSup 1) (tSup 1) ((tSup 1).on x))
      (double (tSub 0) (tSub 0) ((tSup 2).on x))),
    ("64·313", Print.eq3 (double (tSub 2) (tSub 2) α) (double (tSub 1) (tSub 1) ((tSub 1).on α))
      (double (tSub 0) (tSub 0) ((tSub 2).on α)))]
theorem laws64_table : (laws64.all fun c => table64.any fun r => r.number == c.1 && decide (c.2 = r.form)) = true := by
  decide +kernel
section
open Step
/-- The steps for which the Dem.s of ✱64·32 and ✱64·33 cite ✱63·41·39 and ✱63·383·41·55 (p. 432), with the middle member
    that PM does not print. t't₂'α = t't₂'β . ≡ . t₁'α = t₁'β by ·41, and . ≡ . t'α = t'β by ·39. t't₁'α = t't₂'μ . ≡ .
    t₀'α = t₁'μ by ·383 and ·41, and . ≡ . t'α = t₀'μ by ·55. -/
def dems64 : List (List Atom) :=
  let e x y v w : Atom := ⟨.eq, v, x, w, y⟩
  [[e 3 4 [t, t₁, t₁] [t, t₁, t₁], e 3 4 [t₁] [t₁], e 3 4 [t] [t]],
    [e 3 9 [t, t₁] [t, t₁, t₁], e 3 9 [t₀] [t₁], e 3 9 [t] [t₀]]]
end
/-- They are true wherever they can be read. The members ask for less and less: for ✱64·32 that both letters be classes
    to the depth 3, then 2, then 0; for ✱64·33 that α and μ be so to the depths 2 and 3, then 1 and 2, then 0 and 1. -/
theorem check_dems64 : (dems64.all fun l => l.all fun a => a.ok) = true ∧
    (dems64.map fun l => l.map fun a => (a.left.need, a.right.need)) =
      [[(3, 3), (2, 2), (0, 0)], [(2, 3), (1, 2), (0, 1)]] ∧ ∀ l, l ∈ dems64 → Everywhere (links (l.map Atom.form)) :=
  have h : (dems64.all fun l => l.all fun a => a.ok) = true := by decide +kernel
  ⟨h, by decide +kernel, fun _ hl => everywhere_links _ fun _ hp => (mem_forms hp).elim fun _ hb =>
    hb.2 ▸ Atom.true (all_true (all_true h _ hl) _ hb.1)⟩
end Signif
end PM

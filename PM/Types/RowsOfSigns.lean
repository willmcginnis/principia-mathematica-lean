import PM.Types.IndexArithmetic
/-!
  The arithmetic of type indices with ι, s, Cl, ∃! and E! added: where a row of these signs can be read.

  PM/Types/IndexArithmetic.lean gives the exact domain of a row of t, t₀ and t₁, such as t't₁'κ, and leaves out ι, s and
  Cl. Here they are in the row, as in t'ι'x (✱63·61), Cl't₁'κ (✱63·67) and s'Cl'α (✱60·5); and ∃! or E! may stand before
  it. What each sign asks for is taken from its definition: ✱63·01·02·03 for t, t₀, t₁, ✱51·01 for ι, ✱40·02 for s,
  ✱60·01 for Cl, ✱24·03 for ∃!, ✱14·02 for E!.

  - `Op`, `Op.Rule`: the six signs that make a class, and the typing rule of each. `Ops`: a row of them.
  - `reads_ops`: the exact domain. w'x can be read just when x is of a kind Cls^(need w) j, and its kind is then
    Cls^(depth w) j. The form of `reads_word` is kept. ι counts as t does, s as t₁, and Cl as t't₀ (`Op.steps`), so that
    what is proved of where words can be read holds of rows (`reads_ops_word`, `compat_ops`, `compat_one_ops`).
  - `ops_unique`, `ops_letter`: how far a reading is settled.
  - `Mark`, `Says`: the six signs with ∃! and E!, in any order. ∃! and E! do not make a class but a proposition, so
    they break the form of the theorem: what they give has no kind, and nothing of the eight can stand before it.
    `says_iff` is the exact condition for any row of the eight signs.
  - `exists_true`: E!w'x is true wherever it can be read.

  When two rows stand for the same is in PM/Types/RowsCompared.lean. As in PM/Types/IndexArithmetic.lean all this is
  about signs, with the types that this library gives to them; no proposition of PM counts as proved by it, and orders
  are not treated.

  Every declaration here uses no axiom.
-/
namespace PM
open QF
open Arg (Sym)
namespace Signif
variable {V : Ty → Type} {S : Sys V} {Γ Γ' : Kinds}

/-! ## The signs and what each asks for -/

/-- The signs that can stand before a class or a thing and give a class. -/
inductive Op where
  /-- t (✱63·01) -/
  | t
  /-- t₀ (✱63·02) -/
  | t₀
  /-- t₁ (✱63·03) -/
  | t₁
  /-- ι (✱51·01), in ι'x -/
  | iota
  /-- s (✱40·02) -/
  | s
  /-- Cl (✱60·01) -/
  | cl
deriving DecidableEq
/-- the sign with one more before it -/
def Op.on : Op → Sign → Sign
  | .t, x => x.t
  | .t₀, x => x.t0
  | .t₁, x => Print.t₁ x
  | .iota, x => .unit x
  | .s, x => .sum x
  | .cl, x => .cl x
/-- **The typing rules.** From a thing of the first kind the sign makes one of the second. t'x = ι'x ∪ −ι'x: any x, and
    a class of such things. t₀'α = α ∪ −α: a class, and one of the same kind. t₁'κ = t₀'s'κ: a class of classes, and one
    of their kind. ι'x = ŷ(y = x) by ✱51·01: any x, and a class of such things. s'κ = x̂{(∃α) . α ∈ κ . x ∈ α} (✱40·02):
    a class of classes, and one of their kind. Cl'α = β̂(β ⊂ α) by ✱60·01: a class, and a class of such classes. -/
inductive Op.Rule : Op → Arg → Arg → Prop where
  | t (k : Arg) : Op.Rule .t k (.cls k)
  | t₀ (k : Arg) : Op.Rule .t₀ (.cls k) (.cls k)
  | t₁ (k : Arg) : Op.Rule .t₁ (.cls (.cls k)) (.cls k)
  | iota (k : Arg) : Op.Rule .iota k (.cls k)
  | s (k : Arg) : Op.Rule .s (.cls (.cls k)) (.cls k)
  | cl (k : Arg) : Op.Rule .cl (.cls k) (.cls (.cls k))
/-- They are the rules by which this library reads the signs. -/
theorem reads_op (o : Op) {x : Sign} {l : Arg} :
    Nonempty (Reads Γ (o.on x) l) ↔ ∃ k, Nonempty (Reads Γ x k) ∧ o.Rule k l :=
  match o with
  | .t => reads_t.trans ⟨fun ⟨_, a, e⟩ => ⟨_, a, e ▸ .t _⟩, fun ⟨_, a, h⟩ => match h with | .t _ => ⟨_, a, rfl⟩⟩
  | .t₀ => reads_t₀.trans ⟨fun ⟨_, a, e⟩ => ⟨_, a, e ▸ .t₀ _⟩, fun ⟨_, a, h⟩ => match h with | .t₀ _ => ⟨_, a, rfl⟩⟩
  | .t₁ => reads_t₁.trans ⟨fun ⟨_, a, e⟩ => ⟨_, a, e ▸ .t₁ _⟩, fun ⟨_, a, h⟩ => match h with | .t₁ _ => ⟨_, a, rfl⟩⟩
  | .iota => ⟨fun ⟨r⟩ => match r with | .unit a => ⟨_, ⟨a⟩, .iota _⟩,
      fun ⟨_, ⟨a⟩, h⟩ => match h with | .iota _ => ⟨.unit a⟩⟩
  | .s => ⟨fun ⟨r⟩ => match r with | .sum a => ⟨_, ⟨a⟩, .s _⟩, fun ⟨_, ⟨a⟩, h⟩ => match h with | .s _ => ⟨.sum a⟩⟩
  | .cl => ⟨fun ⟨r⟩ => match r with | .cl a => ⟨_, ⟨a⟩, .cl _⟩, fun ⟨_, ⟨a⟩, h⟩ => match h with | .cl _ => ⟨.cl a⟩⟩

/-- A row of the six signs, written one after the other, as in Cl't₁'ι'κ. The first is the outermost. -/
abbrev Ops := List Op
/-- w'x, the row before a sign -/
def Ops.on : Ops → Sign → Sign
  | [], x => x
  | o :: w, x => o.on (Ops.on w x)
theorem ops_append (v w : Ops) (x : Sign) : Ops.on (v ++ w) x = v.on (w.on x) := by
  induction v with
  | nil => rfl
  | cons o v ih => exact congrArg o.on ih
/-- What one sign does to the two numbers, as in `Step.after`. (m, h) stands for: x has to be of a kind Clsᵐ j, and what
    stands before it is then of the kind Clsʰ j. ι adds a Cls as t does. s asks for two and takes one away as t₁ does.
    Cl asks for one and adds one. -/
def Op.after : Op → Nat × Nat → Nat × Nat
  | .t, (m, h) => (m, h + 1)
  | .t₀, (m, 0) => (m + 1, 1)
  | .t₀, (m, h + 1) => (m, h + 1)
  | .t₁, (m, 0) => (m + 2, 1)
  | .t₁, (m, 1) => (m + 1, 1)
  | .t₁, (m, h + 2) => (m, h + 1)
  | .iota, (m, h) => (m, h + 1)
  | .s, (m, 0) => (m + 2, 1)
  | .s, (m, 1) => (m + 1, 1)
  | .s, (m, h + 2) => (m, h + 1)
  | .cl, (m, 0) => (m + 1, 2)
  | .cl, (m, h + 1) => (m, h + 2)
/-- the two numbers of a row -/
def Ops.nums : Ops → Nat × Nat
  | [] => (0, 0)
  | o :: w => o.after (Ops.nums w)
/-- **The need of a row**: how deep a class x has to be if w'x is to be read. -/
def Ops.need (w : Ops) : Nat := w.nums.1
/-- how deep a class w'x then is, if x is no deeper than it has to be -/
def Ops.depth (w : Ops) : Nat := w.nums.2
/-- the index of a sign: 1 for t, ι and Cl, 0 for t₀, and −1 for t₁ and s -/
def Op.index : Op → Int
  | .t => 1
  | .t₀ => 0
  | .t₁ => -1
  | .iota => 1
  | .s => -1
  | .cl => 1
/-- **The shift of a row**: the sum of its indices. -/
def Ops.shift : Ops → Int
  | [] => 0
  | o :: w => o.index + Ops.shift w

/-! ## The exact domain -/

/-- **The exact domain of a row.** w'x can be read at the kind k just when, for some kind j, x is of the kind
    Cls^(need w) j and k is Cls^(depth w) j. In both directions by induction on the row, as `reads_word`. -/
theorem reads_ops : (w : Ops) → {x : Sign} → {k : Arg} → (Nonempty (Reads Γ (w.on x) k) ↔
    ∃ j, Nonempty (Reads Γ x (clsN w.need j)) ∧ k = clsN w.depth j)
  | [], _, _ => ⟨fun r => ⟨_, r, rfl⟩, fun ⟨_, r, e⟩ => by cases e; exact r⟩
  | o :: w, x, k => by
    have ih := fun k => reads_ops w (x := x) (k := k)
    show Nonempty (Reads Γ (o.on (Ops.on w x)) k) ↔ ∃ j, Nonempty (Reads Γ x (clsN (o.after (Ops.nums w)).1 j)) ∧
      k = clsN (o.after (Ops.nums w)).2 j
    have ih : ∀ k, Nonempty (Reads Γ (Ops.on w x) k) ↔ ∃ j,
      Nonempty (Reads Γ x (clsN (Ops.nums w).1 j)) ∧ k = clsN (Ops.nums w).2 j := ih
    generalize Ops.nums w = p at ih
    obtain ⟨m, h⟩ := p
    refine (reads_op o).trans ⟨fun ⟨i, a, q⟩ => ?_, fun ⟨j, b, e⟩ => ?_⟩
    · obtain ⟨j, b, e'⟩ := (ih _).1 a
      cases q with
      | t => exact ⟨j, b, congrArg _ e'⟩
      | iota => exact ⟨j, b, congrArg _ e'⟩
      | t₀ i => cases h with
        | zero => cases (e' : Arg.cls i = j); exact ⟨i, (deeper m 1).2 b, rfl⟩
        | succ h => exact ⟨j, b, e'⟩
      | cl i => cases h with
        | zero => cases (e' : Arg.cls i = j); exact ⟨i, (deeper m 1).2 b, rfl⟩
        | succ h => exact ⟨j, b, congrArg _ e'⟩
      | t₁ i => match h with
        | 0 => cases (e' : Arg.cls (.cls i) = j); exact ⟨i, (deeper m 2).2 b, rfl⟩
        | 1 => cases cls_iff.1 e'; exact ⟨i, (deeper m 1).2 b, rfl⟩
        | h + 2 => exact ⟨j, b, cls_iff.1 e'⟩
      | s i => match h with
        | 0 => cases (e' : Arg.cls (.cls i) = j); exact ⟨i, (deeper m 2).2 b, rfl⟩
        | 1 => cases cls_iff.1 e'; exact ⟨i, (deeper m 1).2 b, rfl⟩
        | h + 2 => exact ⟨j, b, cls_iff.1 e'⟩
    · subst e
      cases o with
      | t => exact ⟨_, (ih _).2 ⟨j, b, rfl⟩, .t _⟩
      | iota => exact ⟨_, (ih _).2 ⟨j, b, rfl⟩, .iota _⟩
      | t₀ => cases h with
        | zero => exact ⟨_, (ih _).2 ⟨.cls j, (deeper m 1).1 b, rfl⟩, .t₀ _⟩
        | succ h => exact ⟨_, (ih _).2 ⟨j, b, rfl⟩, .t₀ _⟩
      | cl => cases h with
        | zero => exact ⟨_, (ih _).2 ⟨.cls j, (deeper m 1).1 b, rfl⟩, .cl _⟩
        | succ h => exact ⟨_, (ih _).2 ⟨j, b, rfl⟩, .cl _⟩
      | t₁ => match h with
        | 0 => exact ⟨_, (ih _).2 ⟨.cls (.cls j), (deeper m 2).1 b, rfl⟩, .t₁ _⟩
        | 1 => exact ⟨_, (ih _).2 ⟨.cls j, (deeper m 1).1 b, rfl⟩, .t₁ _⟩
        | h + 2 => exact ⟨_, (ih _).2 ⟨j, b, rfl⟩, .t₁ _⟩
      | s => match h with
        | 0 => exact ⟨_, (ih _).2 ⟨.cls (.cls j), (deeper m 2).1 b, rfl⟩, .s _⟩
        | 1 => exact ⟨_, (ih _).2 ⟨.cls j, (deeper m 1).1 b, rfl⟩, .s _⟩
        | h + 2 => exact ⟨_, (ih _).2 ⟨j, b, rfl⟩, .s _⟩
/-- So whether it can be read at all goes by the depth of x alone. -/
theorem deep_ops (w : Ops) (x : Sign) : (∃ k, Nonempty (Reads Γ (w.on x) k)) ↔
    ∃ j, Nonempty (Reads Γ x (clsN w.need j)) :=
  ⟨fun ⟨_, r⟩ => ((reads_ops w).1 r).elim fun j h => ⟨j, h.1⟩, fun ⟨j, r⟩ => ⟨_, (reads_ops w).2 ⟨j, r, rfl⟩⟩⟩

/-- Rows that PM writes: ι'x (✱51·12), s'ι'α (✱53·02), Cl'α (✱60·14), s'Cl'α (✱60·5), Cl's'κ (✱60·57) and Cl't₂'κ
    (✱63·68), each with its need and its depth. -/
theorem check_pm_rows : Ops.nums [.iota] = (0, 1) ∧ Ops.nums [.s, .iota] = (1, 1) ∧ Ops.nums [.cl] = (1, 2) ∧
    Ops.nums [.s, .cl] = (1, 1) ∧ Ops.nums [.cl, .s] = (2, 2) ∧ Ops.nums [.cl, .t₁, .t₁] = (3, 2) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The words of t, t₀ and t₁ that ask for the same -/

/-- For each sign, steps t, t₀, t₁ with the same typing rule: t for ι, t₁ for s, and t't₀ for Cl. -/
def Op.steps : Op → Word
  | .t => [.t]
  | .t₀ => [.t₀]
  | .t₁ => [.t₁]
  | .iota => [.t]
  | .s => [.t₁]
  | .cl => [.t, .t₀]
/-- the row with these steps for its signs -/
def Ops.word : Ops → Word
  | [] => []
  | o :: w => o.steps ++ Ops.word w
theorem nums_word : (w : Ops) → w.word.nums = w.nums
  | [] => rfl
  | o :: w => by
    have ih := nums_word w
    show Word.nums (o.steps ++ Ops.word w) = o.after (Ops.nums w)
    rw [← ih]
    cases o with
    | cl =>
      show Step.after .t (Step.after .t₀ (Word.nums (Ops.word w))) = _
      generalize Word.nums (Ops.word w) = p
      obtain ⟨m, h⟩ := p
      cases h <;> rfl
    | t₁ =>
      show Step.after .t₁ (Word.nums (Ops.word w)) = _
      generalize Word.nums (Ops.word w) = p
      obtain ⟨m, h⟩ := p
      match h with
      | 0 => rfl
      | 1 => rfl
      | h + 2 => rfl
    | s =>
      show Step.after .t₁ (Word.nums (Ops.word w)) = _
      generalize Word.nums (Ops.word w) = p
      obtain ⟨m, h⟩ := p
      match h with
      | 0 => rfl
      | 1 => rfl
      | h + 2 => rfl
    | t₀ =>
      show Step.after .t₀ (Word.nums (Ops.word w)) = _
      generalize Word.nums (Ops.word w) = p
      obtain ⟨m, h⟩ := p
      cases h <;> rfl
    | t => rfl
    | iota => rfl
/-- **For the types the new signs add nothing**: a row can be read at a kind just when the word with t for ι, t₁ for s
    and t't₀ for Cl can. -/
theorem reads_ops_word (w : Ops) {x : Sign} {k : Arg} :
    Nonempty (Reads Γ (w.on x) k) ↔ Nonempty (Reads Γ (w.word.on x) k) :=
  (reads_ops w).trans (by
    have e : w.word.need = w.need ∧ w.word.depth = w.depth := ⟨congrArg Prod.fst (nums_word w), congrArg Prod.snd
      (nums_word w)⟩
    rw [← e.1, ← e.2]; exact (reads_word w.word).symm)
theorem shift_word : (w : Ops) → w.word.shift = w.shift
  | [] => rfl
  | o :: w => by
    show Word.shift (o.steps ++ Ops.word w) = o.index + Ops.shift w
    rw [shift_append, shift_word w]
    cases o <;> rfl
theorem ops_shift_nums (w : Ops) : w.shift = Int.subNatNat w.depth w.need := by
  rw [← shift_word, shift_nums]; show Int.subNatNat w.word.nums.2 w.word.nums.1 = _; rw [nums_word]; rfl
/-- **Indices are added.** -/
theorem ops_shift_append (v w : Ops) : Ops.shift (v ++ w) = v.shift + w.shift := by
  have e : (v : Ops) → Ops.word (v ++ w) = v.word ++ w.word := fun v => by
    induction v with
    | nil => rfl
    | cons o v ih =>
      show o.steps ++ Ops.word (v ++ w) = (o.steps ++ Ops.word v) ++ w.word
      rw [ih]; cases o <;> rfl
  rw [← shift_word, e, shift_append, shift_word, shift_word]

/-! ## Types compared -/

theorem compat_eq_word {v w : Ops} {x y : Sign} : Compat Γ (.eq (v.on x) (w.on y)) ↔
    Compat Γ (.eq (v.word.on x) (w.word.on y)) :=
  compat_eq.trans ((exists_congr fun _ => and_congr (reads_ops_word v) (reads_ops_word w)).trans compat_eq.symm)
/-- **When two rows can be compared.** v'x = w'y can be read just when v'x can, w'y can, and x is of the type
    s(w) − s(v) steps above that of y (`compat_words`). -/
theorem compat_ops {v w : Ops} {x y : Sign} : Compat Γ (.eq (v.on x) (w.on y)) ↔ Above Γ (w.shift - v.shift) x y ∧
    (∃ k, Nonempty (Reads Γ (v.on x) k)) ∧ ∃ k, Nonempty (Reads Γ (w.on y) k) := by
  rw [← shift_word, ← shift_word]
  exact compat_eq_word.trans (compat_words.trans (and_congr Iff.rfl
    (and_congr (exists_congr fun _ => (reads_ops_word v).symm) (exists_congr fun _ => (reads_ops_word w).symm))))
/-- **One sign.** v'x = w'x can be read just when v and w have one shift and x is a class to the depth that the needier
    of the two asks for (`compat_one_sign`). Unlike a comparison of words of t, t₀ and t₁, it may then be false. -/
theorem compat_one_ops {v w : Ops} {x : Sign} : Compat Γ (.eq (v.on x) (w.on x)) ↔
    v.shift = w.shift ∧ ∃ j, Nonempty (Reads Γ x (clsN (max v.need w.need) j)) := by
  have e : (w : Ops) → w.word.need = w.need := fun w => congrArg Prod.fst (nums_word w)
  refine compat_eq_word.trans (compat_one_sign.trans ?_)
  rw [shift_word, shift_word, e, e]
/-- With the same shift and no greater need, w'x can be read wherever v'x can, at the same kind (`reads_of_need`). -/
theorem ops_reads_of_need {v w : Ops} (h : v.shift = w.shift) (h' : w.need ≤ v.need) {x : Sign} {k : Arg}
    (r : Nonempty (Reads Γ (v.on x) k)) : Nonempty (Reads Γ (w.on x) k) :=
  have e : (w : Ops) → w.word.need = w.need := fun w => congrArg Prod.fst (nums_word w)
  (reads_ops_word w).2 (reads_of_need (by rw [shift_word, shift_word]; exact h) (by rw [e, e]; exact h')
    ((reads_ops_word v).1 r))
/-- A row with at least one sign gives a class. -/
theorem ops_depth_pos {w : Ops} (h : w ≠ []) : ∃ d, w.depth = d + 1 := by
  have n : w.word ≠ [] := by
    cases w with
    | nil => exact absurd rfl h
    | cons o w => cases o <;> exact fun h => nomatch h
  obtain ⟨d, e⟩ := depth_pos n
  exact ⟨d, (congrArg Prod.snd (nums_word w)).symm.trans e⟩

/-! ## How far a reading is settled -/

/-- **Under one assignment of kinds a row can be read in one way at most, at one kind.** None of the six signs has an
    ambiguity of its own: it is all in x. -/
theorem ops_unique (w : Ops) (x : Sign) {k l : Arg} (a : Reads Γ (w.on x) k) (b : Reads Γ (w.on x) l) :
    ∃ e : k = l, e ▸ a = b := by cases a.unique b; exact ⟨rfl, a.eq_of b⟩
/-- **What stays open**, for a letter x: the kind j from which the kinds of x and of w'x are both made. Every j occurs,
    and by it the two kinds are settled. So two readings of w'x at one kind give x one kind, too. -/
theorem ops_letter (w : Ops) (n : Nat) :
    (∀ Γ k, Nonempty (Reads Γ (w.on (.letter n)) k) ↔ ∃ j, Γ.letter n = clsN w.need j ∧ k = clsN w.depth j) ∧
      (∀ j, ∃ Γ, Γ.letter n = clsN w.need j ∧ Nonempty (Reads Γ (w.on (.letter n)) (clsN w.depth j))) ∧
      ∀ Γ Γ' k, Nonempty (Reads Γ (w.on (.letter n)) k) → Nonempty (Reads Γ' (w.on (.letter n)) k) →
        Γ.letter n = Γ'.letter n := by
  have h : ∀ Γ k, Nonempty (Reads Γ (w.on (.letter n)) k) ↔ ∃ j, Γ.letter n = clsN w.need j ∧ k = clsN w.depth j :=
    fun Γ k => (reads_ops w).trans (exists_congr fun j =>
      and_congr ⟨fun ⟨r⟩ => r.kd_eq, fun e => ⟨.letter n e⟩⟩ Iff.rfl)
  refine ⟨h, fun j => ⟨⟨fun _ => clsN w.need j, fun _ => .ind .ind⟩, rfl, (h _ _).2 ⟨j, rfl, rfl⟩⟩,
    fun Γ Γ' k a b => ?_⟩
  obtain ⟨j, a, e⟩ := (h _ _).1 a
  obtain ⟨j', b, e'⟩ := (h _ _).1 b
  have : j = j' := by
    have c : clsN w.depth j = clsN w.depth j' := e.symm.trans e'
    refine (clsN_eq _ _ c).elim (fun ⟨i, e1, e2⟩ => ?_) fun ⟨i, e1, e2⟩ => ?_
    · cases add_cancel (b := 0) w.depth e1; exact e2
    · cases add_cancel (b := 0) w.depth e1; exact e2.symm
  rw [a, b, this]

/-! ## ∃! and E! -/

set_option genInjectivity false in
/-- The eight signs: the six, ∃! (✱24·03) and E! (✱14·02). -/
inductive Mark where
  /-- one of the six -/
  | op (o : Op)
  /-- ∃! -/
  | ex
  /-- E! -/
  | e
/-- **How a row of the eight signs can be read**, before x. The last member says what comes out: something of a kind, or
    (`none`) a proposition. ∃!α = (∃x) . x ∈ α (✱24·03) asks for a class. E! is defined before a description only:
    E!(ιx)(φx) . = : (∃b) : φx . ≡ₓ . x = b (✱14·02). So it asks that a descriptive function stand after it, as in E!ι'x
    (✱51·12) and E!Cl'α (✱60·14). For s'κ, defined without its relation, PM takes the relation to be "tacitly assumed to
    be also defined" (p. 318), and writes E!p'κ. Neither ∃! nor E! gives a thing of any kind, and each sign asks for
    one. -/
inductive Says (Γ : Kinds) (x : Sign) : List Mark → Option Arg → Prop where
  | nil {k : Arg} (r : Nonempty (Reads Γ x k)) : Says Γ x [] (some k)
  | op {m : List Mark} {o : Op} {k l : Arg} (h : Says Γ x m (some k)) (r : o.Rule k l) : Says Γ x (.op o :: m) (some l)
  | ex {m : List Mark} {k : Arg} (h : Says Γ x m (some (.cls k))) : Says Γ x (.ex :: m) none
  | e {m : List Mark} {o : Op} {k : Arg} (h : Says Γ x (.op o :: m) (some k)) : Says Γ x (.e :: .op o :: m) none
/-- a row of the six, among the eight -/
def Ops.marks (w : Ops) : List Mark := w.map .op
/-- A row of the six is read as before. -/
theorem says_ops : (w : Ops) → {x : Sign} → {k : Arg} → (Says Γ x w.marks (some k) ↔ Nonempty (Reads Γ (w.on x) k))
  | [], _, _ => ⟨fun h => match h with | .nil r => r, .nil⟩
  | o :: w, _, _ => ⟨fun h => match h with | .op h r => (reads_op o).2 ⟨_, (says_ops w).1 h, r⟩,
      fun h => ((reads_op o).1 h).elim fun _ ⟨a, r⟩ => .op ((says_ops w).2 a) r⟩
/-- Only such rows give something of a kind. -/
theorem says_some {x : Sign} : {m : List Mark} → {k : Arg} → Says Γ x m (some k) → ∃ w : Ops, m = w.marks
  | _, _, .nil _ => ⟨[], rfl⟩
  | _, _, .op (o := o) h _ => (says_some h).elim fun w e => ⟨o :: w, congrArg (Mark.op o :: ·) e⟩
/-- ∃!w'x is the formula ∃!α of PM/Types/Significance.lean, with w'x for α. -/
theorem says_ex (w : Ops) {x : Sign} : Says Γ x (.ex :: w.marks) none ↔ Compat Γ (.ex (w.on x)) :=
  ⟨fun h => match h with | .ex h => ((says_ops w).1 h).elim fun r => ⟨.ex r⟩,
    fun ⟨r⟩ => match r with | .ex a => .ex ((says_ops w).2 ⟨a⟩)⟩
/-- ∃!w'x can be read just when t₀'w'x can: ∃! asks for what t₀ asks for. Only for the empty row, ∃!x, is this more than
    w'x asks for. -/
theorem says_ex_iff (w : Ops) {x : Sign} : Says Γ x (.ex :: w.marks) none ↔
    ∃ j, Nonempty (Reads Γ x (clsN (Ops.need (.t₀ :: w)) j)) :=
  Iff.trans ⟨fun h => match h with | .ex h => ⟨_, (reads_op .t₀).2 ⟨_, (says_ops w).1 h, .t₀ _⟩⟩,
    fun ⟨_, h⟩ => ((reads_op .t₀).1 h).elim fun _ ⟨a, r⟩ => match r with | .t₀ _ => .ex ((says_ops w).2 a)⟩
    (deep_ops (.t₀ :: w) x)
theorem need_ex {w : Ops} (h : w ≠ []) : Ops.need (.t₀ :: w) = w.need := by
  obtain ⟨d, e⟩ := ops_depth_pos h
  show (Op.after .t₀ (w.need, w.depth)).1 = _
  rw [e]; rfl
/-- E!w'x can be read just when w has a sign and w'x can be read. -/
theorem says_e_iff (w : Ops) {x : Sign} : Says Γ x (.e :: w.marks) none ↔
    w ≠ [] ∧ ∃ j, Nonempty (Reads Γ x (clsN w.need j)) := by
  cases w with
  | nil => exact ⟨fun h => (nomatch h), fun h => absurd rfl h.1⟩
  | cons o w => exact ⟨fun h => ⟨fun h => (nomatch h), match h with
      | .e h => (deep_ops (o :: w) x).1 ⟨_, (says_ops (o :: w)).1 h⟩⟩,
      fun h => ((deep_ops (o :: w) x).2 h.2).elim fun _ a => .e ((says_ops (o :: w)).2 a)⟩
/-- **The exact condition for a row of the eight signs.** It can be read before x just when it is a row w of the six,
    and x is a class to the depth need w; or ∃! before such a row, and x is a class to the depth that t₀'w asks for,
    which is need w, or 1 if w is empty; or E! before such a row that is not empty, and x is a class to the depth need
    w. So ∃! and E! stand in the first place or nowhere. -/
theorem says_iff (m : List Mark) (x : Sign) : (∃ q, Says Γ x m q) ↔
    (∃ w : Ops, m = w.marks ∧ ∃ j, Nonempty (Reads Γ x (clsN w.need j))) ∨
    (∃ w : Ops, m = .ex :: w.marks ∧ ∃ j, Nonempty (Reads Γ x (clsN (Ops.need (.t₀ :: w)) j))) ∨
    ∃ w : Ops, m = .e :: w.marks ∧ w ≠ [] ∧ ∃ j, Nonempty (Reads Γ x (clsN w.need j)) := by
  constructor
  · intro ⟨q, h⟩
    cases q with
    | some k =>
      obtain ⟨w, e⟩ := says_some h
      subst e
      exact .inl ⟨w, rfl, (deep_ops w x).1 ⟨_, (says_ops w).1 h⟩⟩
    | none => cases h with
      | ex h =>
        obtain ⟨w, e⟩ := says_some h
        subst e
        exact .inr (.inl ⟨w, rfl, (says_ex_iff w).1 (.ex h)⟩)
      | e h =>
        obtain ⟨w, e⟩ := says_some h
        rw [e] at h ⊢
        cases w with
        | nil => exact nomatch e
        | cons o w => exact .inr (.inr ⟨o :: w, rfl, (says_e_iff (o :: w)).1 (.e h)⟩)
  · intro h
    match h with
    | .inl ⟨w, e, h⟩ => exact e ▸ ((deep_ops w x).2 h).elim fun _ a => ⟨_, (says_ops w).2 a⟩
    | .inr (.inl ⟨w, e, h⟩) => exact e ▸ ⟨_, (says_ex_iff w).2 h⟩
    | .inr (.inr ⟨w, e, h⟩) => exact e ▸ ⟨_, (says_e_iff w).2 h⟩
/-- Nothing can stand before ∃! or E!. -/
theorem says_nothing_before (a : Mark) (m : List Mark) (x : Sign) (q : Option Arg) :
    ¬ Says Γ x (a :: .ex :: m) q ∧ ¬ Says Γ x (a :: .e :: m) q :=
  ⟨fun h => match h with | .op h _ => (nomatch h) | .ex h => (nomatch h),
    fun h => match h with | .op h _ => (nomatch h) | .ex h => (nomatch h)⟩
/-- What comes out is settled, too: one kind, or a proposition. -/
theorem says_unique {m : List Mark} {x : Sign} {q q' : Option Arg} (h : Says Γ x m q) (h' : Says Γ x m q') :
    q = q' := by
  cases q with
  | some k =>
    obtain ⟨w, e⟩ := says_some h
    subst e
    cases q' with
    | some l => exact ((says_ops w).1 h).elim fun a => ((says_ops w).1 h').elim fun b => congrArg some (a.unique b)
    | none => cases w with
      | nil => exact nomatch h'
      | cons o w => exact nomatch h'
  | none =>
    cases q' with
    | none => rfl
    | some l =>
      obtain ⟨w, e⟩ := says_some h'
      subst e
      cases w with
      | nil => exact nomatch h
      | cons o w => exact nomatch h
/-- **E!w'x is true wherever it can be read**, for all admissible values of the letters, in every system with ✱12·1 and
    ✱12·11: (∃b) : u = w'x . ≡ᵤ . u = b. The condition u = w'x is that of the description R'x, for the relation R =
    ûx̂(u = w'x) that PM assumes to be defined with such a function (p. 318). PM has it by ✱14·21, as for E!p'κ, E!ι'x
    and E!Cl'α. -/
theorem exists_true [Reducibility S] (w : Ops) (x : Sign) {k : Arg} (r : Reads Γ (w.on x) k) {ρ : Env V Γ}
    (hρ : ∀ n, QThm S (symGiven (ρ n))) : QThm S (symE fun u => u =ₖ r.den ρ) :=
  QThm.mp (r.given hρ) (qiffMpr (qsymE_iff _))
/-- With PM's own relations ι and Cl: E!ι'w'x (✱51·12) and E!Cl'w'x (✱60·14). -/
theorem exists_true_own [Reducibility S] (w : Ops) (x : Sign) {ρ : Env V Γ} (hρ : ∀ n, QThm S (symGiven (ρ n))) :
    (∀ {k} (r : Reads Γ (w.on x) k), QThm S (symE (ιₖ ʻₖ r.den ρ))) ∧
      ∀ {k} (r : Reads Γ (w.on x) (.cls k)), QThm S (symE (𝐂𝐥ₖ ʻₖ r.den ρ)) :=
  ⟨fun r => q51_12 (r.given hρ), fun r => q60_14 (r.given hρ)⟩
end Signif
end PM

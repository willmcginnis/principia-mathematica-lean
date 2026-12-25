import PM.Types.RowsOfSigns
/-!
  When a row of t, t₀, t₁, ι, s and Cl stands for a type, and when it does not.

  PM/Types/RowsOfSigns.lean says where such a row can be read. For the types ι counts as t, s as t₁, and Cl as t't₀.
  This file is about what the rows stand for, and there the new signs differ: t'x is everything of the type of x, ι'x
  has x alone for a member.

  - `Ops.isType`: the sign that comes first after any s and Cl is t, t₀ or t₁, as in Cl't₁'κ. `ops_index`: such a row
    stands for the single index of PM that is its sum, wherever it can be read. This is PM's law of p. 421 with s and Cl
    added, and it has ✱63·101, ·31, ·32, ·34, ·61, ·65, ·66, ·661, ·67 and ·68 as cases (`laws63_ops`).
  - `Ops.red`: the row with each s'ι and each s'Cl left out (✱53·02, ✱60·5). `red_same`: it stands for the same,
    wherever the first can be read, in every formula.
  - `covered_iff`: **which rows are covered by PM's indices**. A row, before a letter, stands for some word of t, t₀ and
    t₁ if and only if its reduced form passes `isType`.
  - `iota_new`, `sum_new`, `cl_new`: so ι'x, s'κ and Cl'α, rows of one sign, are not covered. There are no shorter ones.

  When two rows that are not types stand for the same is not settled here: `red_same` gives cases, and nothing is proved
  about their being all.

  Every declaration here uses no axiom.
-/
namespace PM
open QF
open Arg (Sym)
namespace Signif
variable {V : Ty → Type} {S : Sys V} {Γ Γ' : Kinds}

/-! ## Rows that stand for a type -/

/-- After any s and Cl comes t, t₀ or t₁. -/
def Ops.isType : Ops → Bool
  | [] => false
  | .t :: _ => true
  | .t₀ :: _ => true
  | .t₁ :: _ => true
  | .iota :: _ => false
  | .s :: w => Ops.isType w
  | .cl :: w => Ops.isType w
/-- Such a row stands for the class of everything of its kind (`full_total`). -/
theorem full_ops : {w : Ops} → w.isType = true → (x : Sign) → (w.on x).full = true
  | [], h, _ => nomatch h
  | .t :: _, _, _ => full_t0 _
  | .t₀ :: _, _, _ => full_t0 _
  | .t₁ :: _, _, _ => full_t0 _
  | .iota :: _, h, _ => nomatch h
  | .s :: w, h, x => full_ops (w := w) h x
  | .cl :: w, h, x => full_ops (w := w) h x
theorem isType_ne {w : Ops} (h : w.isType = true) : w ≠ [] := fun e => by rw [e] at h; exact nomatch h
/-- Two such rows are identical wherever this can be read. -/
theorem everywhere_ops {v w : Ops} (hv : v.isType = true) (hw : w.isType = true) (x y : Sign) :
    Everywhere (.eq (v.on x) (w.on y)) := everywhere_of_sure (or_left (by rw [full_ops hv, full_ops hw]; rfl))
/-- a word of t, t₀ and t₁ as a row of the six signs -/
def Word.ops : Word → Ops
  | [] => []
  | .t :: w => .t :: Word.ops w
  | .t₀ :: w => .t₀ :: Word.ops w
  | .t₁ :: w => .t₁ :: Word.ops w
theorem ops_on : (w : Word) → (x : Sign) → w.ops.on x = w.on x
  | [], _ => rfl
  | .t :: w, x => congrArg Sign.t (ops_on w x)
  | .t₀ :: w, x => congrArg Sign.t0 (ops_on w x)
  | .t₁ :: w, x => congrArg Print.t₁ (ops_on w x)
theorem word_ne {w : Ops} (h : w ≠ []) : w.word ≠ [] := by
  cases w with
  | nil => exact absurd rfl h
  | cons o w => cases o <;> exact fun h => nomatch h
/-- w'x = index a'x, for the shift a of w, can be read just when w'x can. -/
theorem compat_index {w : Ops} (h : w ≠ []) (x : Sign) :
    Compat Γ (.eq (w.on x) ((index w.shift).on x)) ↔ ∃ k, Nonempty (Reads Γ (w.on x) k) := by
  have e := (word_index (word_ne h) x).2 Γ
  rw [shift_word] at e
  exact (compat_eq.trans ((exists_congr fun _ => and_congr (reads_ops_word w) Iff.rfl).trans compat_eq.symm)).trans
    (e.trans (exists_congr fun _ => (reads_ops_word w).symm))
/-- **PM's law of indices, with s and Cl added.** Let w be a row that passes `isType`, and let its indices add up to a,
    s counting −1 and Cl 1. Then w'x = index a'x is true wherever it can be read, and it can be read just when w'x can.
    -/
theorem ops_index {w : Ops} (h : w.isType = true) (x : Sign) :
    Everywhere (.eq (w.on x) ((index w.shift).on x)) ∧
      ∀ Γ, Compat Γ (.eq (w.on x) ((index w.shift).on x)) ↔ ∃ k, Nonempty (Reads Γ (w.on x) k) :=
  ⟨everywhere_of_sure (or_left (by rw [full_ops h, full_word (index_ne _)]; rfl)), fun _ =>
    compat_index (isType_ne h) x⟩

/-- The propositions of ✱63 that are such laws, with the rows of their members: a = b, or a = b . b = c. -/
def oplaws63 : List (String × List Ops) :=
  [("63·101", [[.t], [.t₀, .iota], [.t]]), ("63·31", [[.s, .t₀], [.t₀, .s]]), ("63·32", [[.t₁], [.s, .t₀]]),
    ("63·34", [[.t₁, .t], [.t₀], [.s, .t]]), ("63·61", [[.t, .t], [.t, .iota]]), ("63·65", [[.cl, .t₀], [.t]]),
    ("63·66", [[.cl, .t], [.t, .t]]), ("63·661", [[.t, .cl], [.t, .t]]), ("63·67", [[.cl, .t₁], [.t₀]]),
    ("63·68", [[.cl, .t₁, .t₁], [.t₁]])]
/-- p is the formula, for the letter n -/
def isRowForm (n : Nat) (p : Form) : List Ops → Bool
  | [] => false
  | [_] => false
  | [a, b] => decide (.eq (a.on (.letter n)) (b.on (.letter n)) = p)
  | [a, b, c] =>
    decide (.and (.eq (a.on (.letter n)) (b.on (.letter n))) (.eq (b.on (.letter n)) (c.on (.letter n))) = p)
  | _ :: _ :: _ :: _ :: _ => false
/-- They are PM's propositions, rows of `table63` that `rest63` lists as not treated in PM/Types/IndexArithmetic.lean.
    All members pass `isType`, and in each proposition the members have one shift. -/
theorem laws63_ops : (oplaws63.all fun c => (rest63.any fun s => s == c.1) &&
    ((table63.any fun r => r.number == c.1 && [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].any fun n =>
        isRowForm n r.form c.2) &&
      (c.2.all fun w => w.isType && c.2.all fun v => decide (v.shift = w.shift)))) = true := by decide +kernel

/-! ## s'ι and s'Cl left out -/

/-- If u' stands for u and u'' for u', then u'' stands for u. -/
theorem Stands.trans {u u' u'' : Sign} (h : Stands Γ u u') (h' : Stands Γ u' u'') : Stands Γ u u'' := fun _ r => by
  obtain ⟨r', e⟩ := h r
  obtain ⟨r'', e'⟩ := h' r'
  exact ⟨r'', fun _ S _ ρ hρ => qsymEqTrans (e S ρ hρ) (e' S ρ hρ)⟩
/-- s'ι'α = α (✱53·02): α stands for s'ι'α. -/
theorem stands_sum_unit (u : Sign) : Stands Γ (.sum (.unit u)) u := fun _ r => match r with
  | .sum (.unit a) => ⟨a, fun _ _ _ _ hρ => qsumUnit (a.given hρ)⟩
/-- s'Cl'α = α (✱60·5): α stands for s'Cl'α. -/
theorem stands_sum_cl (u : Sign) : Stands Γ (.sum (.cl u)) u := fun _ r => match r with
  | .sum (.cl a) => ⟨a, fun _ _ _ _ hρ => qclSum (a.given hρ)⟩
/-- What stands for u does so under one of the six signs, too. -/
theorem Stands.op {u u' : Sign} (h : Stands Γ u u') (o : Op) : Stands Γ (o.on u) (o.on u') := by
  have g := h.sign 0 (o.on (.letter 0))
  have e : ∀ v, (o.on (.letter 0)).at 0 v = o.on v := fun v => by cases o <;> rfl
  rw [e, e] at g; exact g
/-- s before a row, left out together with an ι or a Cl next to it -/
def Ops.sJoin : Ops → Ops
  | [] => [.s]
  | .iota :: w => w
  | .cl :: w => w
  | .t :: w => .s :: .t :: w
  | .t₀ :: w => .s :: .t₀ :: w
  | .t₁ :: w => .s :: .t₁ :: w
  | .s :: w => .s :: .s :: w
/-- the sign o before a row, for s as in `Ops.sJoin` -/
def Op.join : Op → Ops → Ops
  | .s, w => w.sJoin
  | .t, w => .t :: w
  | .t₀, w => .t₀ :: w
  | .t₁, w => .t₁ :: w
  | .iota, w => .iota :: w
  | .cl, w => .cl :: w
/-- **The reduced row**: each s'ι and s'Cl is left out, from the inside outwards. -/
def Ops.red : Ops → Ops
  | [] => []
  | o :: w => o.join (Ops.red w)
theorem stands_join (o : Op) (w : Ops) (x : Sign) : Stands Γ (o.on (w.on x)) ((o.join w).on x) := by
  cases o with
  | s => cases w with
    | nil => exact .refl _
    | cons p w => cases p with
      | iota => exact stands_sum_unit _
      | cl => exact stands_sum_cl _
      | t => exact .refl _
      | t₀ => exact .refl _
      | t₁ => exact .refl _
      | s => exact .refl _
  | t => exact .refl _
  | t₀ => exact .refl _
  | t₁ => exact .refl _
  | iota => exact .refl _
  | cl => exact .refl _
/-- The reduced row stands for the row: wherever w'x can be read, so can red w'x, and the two are identical. -/
theorem stands_red : (w : Ops) → (x : Sign) → Stands Γ (w.on x) (w.red.on x)
  | [], _ => .refl _
  | o :: w, x => ((stands_red w x).op o).trans (stands_join o (Ops.red w) x)
/-- **Leaving out s'ι and s'Cl.** w'x = red w'x is true wherever it can be read, and it can be read just when w'x can.
    If a formula can be read with w'x, it can be read with red w'x, and the two are equivalent (`Stands.form`). -/
theorem red_same (w : Ops) (x : Sign) :
    Everywhere (.eq (w.on x) (w.red.on x)) ∧
      (∀ Γ, Compat Γ (.eq (w.on x) (w.red.on x)) ↔ ∃ k, Nonempty (Reads Γ (w.on x) k)) ∧
      ∀ (Γ : Kinds) (p : Form) (z : Nat) (r : PReads Γ (p.at z (w.on x))), ∃ r' : PReads Γ (p.at z (w.red.on x)),
        ∀ ⦃V : Ty → Type⦄ (S : Sys V) [Reducibility S] (ρ : Env V Γ), (∀ n, QThm S (symGiven (ρ n))) →
          QThm S (iff (r.den ρ) (r'.den ρ)) := by
  refine ⟨fun V S _ Γ r ρ hρ => ?_, fun Γ => ⟨fun c => (compat_eq.1 c).elim fun k h => ⟨k, h.1⟩, fun ⟨k, ⟨a⟩⟩ => ?_⟩,
    fun Γ p z r => (stands_red w x).form z p r⟩
  · match r with
    | .eq a b =>
      obtain ⟨b', h⟩ := stands_red w x a
      cases b'.eq_of b
      exact h S ρ hρ
  · obtain ⟨b, _⟩ := stands_red (Γ := Γ) w x a
    exact compat_eq.2 ⟨k, ⟨a⟩, ⟨b⟩⟩
/-- What is lost is a condition: s'ι'x and s'Cl'x can be read just when x is a class, and x always. -/
theorem check_red_need : Ops.need [.s, .iota] = 1 ∧ Ops.need [.s, .cl] = 1 ∧ Ops.red [.s, .iota] = [] ∧
    Ops.red [.s, .cl] = [] ∧ Ops.need [] = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Rows that do not stand for a type -/

/-- The row does not begin with ι or Cl. -/
def Ops.StartOk : Ops → Prop
  | [] => True
  | .iota :: _ => False
  | .cl :: _ => False
  | .t :: _ => True
  | .t₀ :: _ => True
  | .t₁ :: _ => True
  | .s :: _ => True
/-- o may stand before the row: o is not s, or the row does not begin with ι or Cl. -/
def Op.Fits : Op → Ops → Prop
  | .s, w => w.StartOk
  | .t, _ => True
  | .t₀, _ => True
  | .t₁, _ => True
  | .iota, _ => True
  | .cl, _ => True
/-- a row with no s next before an ι or a Cl -/
def Ops.Reduced : Ops → Prop
  | [] => True
  | o :: w => o.Fits w ∧ Ops.Reduced w
theorem reduced_join {o : Op} {w : Ops} (h : w.Reduced) : (o.join w).Reduced := by
  cases o with
  | s => cases w with
    | nil => exact ⟨trivial, h⟩
    | cons p w => cases p with
      | iota => exact h.2
      | cl => exact h.2
      | t => exact ⟨trivial, h⟩
      | t₀ => exact ⟨trivial, h⟩
      | t₁ => exact ⟨trivial, h⟩
      | s => exact ⟨trivial, h⟩
  | t => exact ⟨trivial, h⟩
  | t₀ => exact ⟨trivial, h⟩
  | t₁ => exact ⟨trivial, h⟩
  | iota => exact ⟨trivial, h⟩
  | cl => exact ⟨trivial, h⟩
theorem reduced_red : (w : Ops) → w.red.Reduced
  | [] => trivial
  | _ :: w => reduced_join (reduced_red w)

section
variable [Reducibility S]
/-- α = V is refuted, if α = Λ and there is something of the kind of the members (✱24·1). -/
theorem null_not_univ {k : Arg} (y : V k.ty) {α : Sym V (.cls k)} (h : QThm S (α =ₖ Λₖ)) :
    QThm S (.neg (α =ₖ 𝐕ₖ)) :=
  QThm.mp (qsym24_1 y) (QThm.mp (QThm.mp h (qsyl ((Arg.isKind _).congrL α Λₖ 𝐕ₖ) (QL.t3_26 _ _))) (QL.t2_16 _ _))
/-- ι'α = V is refuted for a class α of a kind of which there is something: both Λ and V would be α. -/
theorem unit_not_univ {k : Arg} (y : V k.ty) (α : Sym V (.cls k)) : QThm S (.neg (symUnit α =ₖ 𝐕ₖ)) := by
  have g : ∀ {X : Sym V (.cls k)}, QThm S (symGiven X) → QThm S (imp (symUnit α =ₖ 𝐕ₖ) (X =ₖ α)) := fun {X} hX =>
    qsyl (qsyl (qextMemCls X (symUnit α) 𝐕ₖ) (qsyl (QL.t3_27 _ _) (QThm.mp (qsym24_104 hX) (QL.t2_27 _ _))))
      (qiffMp (qmemUnit X α))
  exact QThm.mp (qsym24_1 y) (QThm.mp (qsyl (qcomp (g qgivenNull) (qsyl (g qgivenUniv) ((Arg.isKind _).symm _ _)))
    ((Arg.isKind _).trans _ _ _)) (QL.t2_16 _ _))
/-- Cl'α = V only if α = V: V is then a sub-class of α. -/
theorem cl_univ {k : Arg} {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (imp (symParts (fun β α => symSub β α) α =ₖ 𝐕ₖ) (α =ₖ 𝐕ₖ)) := by
  have m : QThm S (iff (𝐕ₖ ∈ₖ symParts (fun β α => symSub β α) α) (𝐕ₖ ⊂ₖ α)) := qsym20_3 (qextSubL α) qgivenUniv
  have g : QThm S (imp (symParts (fun β α => symSub β α) α =ₖ 𝐕ₖ) (𝐕ₖ ⊂ₖ α)) :=
    qsyl (qsyl (qextMemCls 𝐕ₖ _ 𝐕ₖ) (qsyl (QL.t3_27 _ _) (QThm.mp (qsym24_104 qgivenUniv) (QL.t2_27 _ _)))) (qiffMp m)
  exact qsyl g (qsyl (q10_11_21 fun φ => qsyl (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ 𝐕ₖ) (Arg.app k φ ∈ₖ α)) φ)
    (QThm.mp (qsym24_104 ((Arg.isKind k).red_p φ)) (QL.t2_27 _ _))) (qiffMp (qsym24_14 hα)))
end

/-- Every letter is a class of things of the kind j. -/
def deepKinds (j : Arg) : Kinds := ⟨fun _ => .cls j, fun _ => .ind .ind⟩
/-- the letters all being Λ -/
def nullEnv (V : Ty → Type) (j : Arg) : Env V (deepKinds j) := fun _ => (symNull : Sym V (.cls j))
/-- A row before a class gives a class. -/
theorem reads_deep_cls {j : Arg} (n : Nat) : (w : Ops) → {k : Arg} → Reads (deepKinds j) (w.on (.letter n)) k →
    ∃ i, k = .cls i
  | [], _, .letter _ h => ⟨j, h.symm⟩
  | o :: w, _, r => ((reads_op o (x := Ops.on w (.letter n))).1 ⟨r⟩).elim fun _ ⟨_, h⟩ => match h with
    | .t _ => ⟨_, rfl⟩
    | .t₀ _ => ⟨_, rfl⟩
    | .t₁ _ => ⟨_, rfl⟩
    | .iota _ => ⟨_, rfl⟩
    | .s _ => ⟨_, rfl⟩
    | .cl _ => ⟨_, rfl⟩
/-- **A reduced row that does not pass `isType` is not a type.** Let the letter be Λ, and let there be something of
    every type. Then w'Λ = V is refuted, wherever w'Λ can be read. And s's'…'Λ = Λ (✱40·21). -/
theorem not_univ [Reducibility S] (hV : ∀ a, Nonempty (V a)) {j : Arg} (n : Nat) : (w : Ops) → w.Reduced →
    w.isType = false → {k : Arg} → (r : Reads (deepKinds j) (w.on (.letter n)) (.cls k)) →
    QThm S (.neg (r.den (nullEnv V j) =ₖ 𝐕ₖ)) ∧
      ((∀ o v, w = o :: v → o = .s) → QThm S (r.den (nullEnv V j) =ₖ Λₖ))
  | [], _, _, k, .letter _ h => by
    cases h
    have e : QThm S ((Λₖ : Sym V (.cls j)) =ₖ Λₖ) := (Arg.isKind _).reflX qgivenNull
    exact ⟨(hV j.ty).elim fun y => null_not_univ y e, fun _ => e⟩
  | .iota :: w, _, _, k, .unit a => by
    obtain ⟨i, e⟩ := reads_deep_cls n w a
    subst e
    exact ⟨(hV i.ty).elim fun y => unit_not_univ y _, fun h => nomatch h _ _ rfl⟩
  | .cl :: w, h, h', _, .cl a =>
    ⟨QThm.mp (not_univ hV n w h.2 h' a).1 (QThm.mp (cl_univ (a.given fun _ => qgivenNull)) (QL.t2_16 _ _)),
      fun h => nomatch h _ _ rfl⟩
  | .s :: w, h, h', k, .sum a => by
    have hs : ∀ o v, w = o :: v → o = .s := fun o v e => by
      subst e
      cases o with
      | s => rfl
      | iota => exact h.1.elim
      | cl => exact h.1.elim
      | t => exact nomatch h'
      | t₀ => exact nomatch h'
      | t₁ => exact nomatch h'
    have e := QThm.mp ((not_univ hV n w h.2 h' a).2 hs) (q40_21 _)
    exact ⟨(hV k.ty).elim fun y => null_not_univ y e, fun _ => e⟩
/-- No system on the variables of a structure proves both p and ∼p. -/
theorem not_both (M : QModel) {S : Sys M.den} {p : QF M.den} (h : QThm S p) (h' : QThm S (.neg p)) : False := by
  have a := qsound M h
  have b : (!p.eval M) = true := qsound M h'
  rw [a] at b; exact nomatch b

/-- **Which rows are covered by PM's indices.** Let w be a row of the six signs and x a letter. If red w passes
    `isType`, the word that is the single index of the shift of w stands for w'x: the identity can be read somewhere,
    and it is true wherever it can be read. If not, no word v with at least one step does: if w'x = v'x can be read
    somewhere, it is not true wherever it can be read, even in the systems with something of every type, as PM takes for
    granted (p. 239). -/
theorem covered_iff (w : Ops) (n : Nat) :
    (w.red.isType = true → (∃ Γ, Compat Γ (.eq (w.on (.letter n)) ((index w.shift).on (.letter n)))) ∧
      Everywhere (.eq (w.on (.letter n)) ((index w.shift).on (.letter n)))) ∧
    ((∃ v : Word, v ≠ [] ∧ (∃ Γ, Compat Γ (.eq (w.on (.letter n)) (v.on (.letter n)))) ∧
      EverywhereIfSomething (.eq (w.on (.letter n)) (v.on (.letter n)))) → w.red.isType = true) := by
  refine ⟨fun h => ?_, fun ⟨v, hv, ⟨Γ₀, c₀⟩, e⟩ => ?_⟩
  · have hw : w ≠ [] := fun e => by rw [e] at h; exact nomatch h
    refine ⟨((ops_letter w n).2.1 (.ind .ind)).elim fun Γ h => ⟨Γ, (compat_index hw _).2 ⟨_, h.2⟩⟩,
      fun V S _ Γ r ρ hρ => ?_⟩
    match r with
    | .eq a b =>
      obtain ⟨a', ha⟩ := stands_red w (.letter n) a
      have i := everywhere_of_sure (p := .eq (w.red.on (.letter n)) ((index w.shift).on (.letter n)))
        (or_left (by rw [full_ops h, full_word (index_ne _)]; rfl)) S Γ (.eq a' b) ρ hρ
      exact qsymEqTrans (ha S ρ hρ) i
  · cases t : w.red.isType with
    | true => rfl
    | false =>
      exfalso
      -- the letter is Λ, a class to a depth at which both sides can be read
      let j := clsN (w.need + v.ops.need) (.ind .ind)
      have s : w.shift = v.ops.shift := by
        rw [← ops_on] at c₀; exact (compat_one_ops.1 c₀).1
      have d : ∀ {i m : Nat}, i + m = w.need + v.ops.need →
          ∃ l, Nonempty (Reads (deepKinds j) (.letter n) (clsN i l)) := fun {i m} h =>
        ⟨clsN (m + 1) (.ind .ind), ⟨.letter n (by
          show Arg.cls (clsN (w.need + v.ops.need) (.ind .ind)) = _
          rw [← clsN_add, ← Nat.add_assoc, h]; rfl)⟩⟩
      have c : Compat (deepKinds j) (.eq (w.on (.letter n)) (v.ops.on (.letter n))) := compat_one_ops.2 ⟨s,
        (max_cases w.need v.ops.need).elim (fun ⟨_, _, e⟩ => by rw [e]; exact d (Nat.add_comm _ _))
          fun ⟨_, _, e⟩ => by rw [e]; exact d rfl⟩
      rw [ops_on] at c
      obtain ⟨k, ⟨a⟩, ⟨b⟩⟩ := compat_eq.1 c
      obtain ⟨i, hi⟩ := reads_deep_cls n w a
      subst hi
      let S := redOnly oneModel.den
      let ρ := nullEnv oneModel.den j
      have hρ : ∀ n, QThm S (symGiven (ρ n)) := fun _ => qgivenNull
      obtain ⟨a', ha⟩ := stands_red w (.letter n) a
      have h1 : QThm S (a.den ρ =ₖ b.den ρ) := e S something_oneModel _ (.eq a b) ρ hρ
      have h2 : QThm S (b.den ρ =ₖ 𝐕ₖ) := total_eq (b.given hρ) qgivenUniv (full_total b (full_word hv _))
        fun _ hX => qsym24_104 hX
      exact not_both oneModel (qsymEqTrans (qsymEqSymm (ha S ρ hρ)) (qsymEqTrans h1 h2))
        (not_univ (S := S) something_oneModel n w.red (reduced_red w) t a').1

/-! ## The smallest rows -/

/-- What it is for a row to be covered by no word of t, t₀ and t₁, the empty one included: if w'x = v'x can be read
    somewhere, it is not true wherever it can be read, even if there is something of every type. -/
def Ops.New (w : Ops) : Prop := ∀ (v : Word) (n : Nat), (∃ Γ, Compat Γ (.eq (w.on (.letter n)) (v.on (.letter n)))) →
  ¬ EverywhereIfSomething (.eq (w.on (.letter n)) (v.on (.letter n)))
/-- A row with a shift that is not 0, and whose reduced form does not pass `isType`, is new. -/
theorem new_of {w : Ops} (s : w.shift ≠ 0) (h : w.red.isType = false) : w.New := fun v n c e => by
  cases v with
  | nil => exact c.elim fun Γ c => s (compat_one_ops (w := []).1 c).1
  | cons a v =>
    have := (covered_iff w n).2 ⟨a :: v, fun h => (nomatch h), c, e⟩
    rw [h] at this; exact nomatch this
/-- **ι'x is not covered**: t'x is of its type, but has everything of the type of x for a member. -/
theorem iota_new : Ops.New [.iota] := new_of (by decide) rfl
/-- **s'κ is not covered**: t₁'κ is of its type, but s'Λ = Λ. -/
theorem sum_new : Ops.New [.s] := new_of (by decide) rfl
/-- **Cl'α is not covered**: t'α is of its type, but Cl'Λ = ι'Λ (✱60·32). -/
theorem cl_new : Ops.New [.cl] := new_of (by decide) rfl
/-- As to where they can be read, ι'x and t'x are alike, and s'κ and t₁'κ. Cl'α asks for a class, as t't₀'α does; t'α
    does not. -/
theorem check_smallest : Ops.nums [.iota] = Ops.nums [.t] ∧ Ops.nums [.s] = Ops.nums [.t₁] ∧
    Ops.nums [.cl] = Ops.nums [.t, .t₀] ∧ Ops.nums [.cl] ≠ Ops.nums [.t] := ⟨rfl, rfl, rfl, by decide⟩
/-- The smallest row with ∃! is ∃!x, and the smallest with E! has two signs, as E!ι'x: E!x cannot be read (✱14·02). What
    they give is a proposition, and no row of the six gives one. -/
theorem check_smallest_marks (x : Sign) : ¬ (∃ q, Says Γ x [.e] q) ∧
    (Says Γ x [.ex] none ↔ ∃ j, Nonempty (Reads Γ x (.cls j))) ∧
    (Says Γ x [.e, .op .iota] none ↔ ∃ j, Nonempty (Reads Γ x j)) ∧ ∀ w : Ops, ¬ Says Γ x w.marks none :=
  ⟨fun ⟨_, h⟩ => (nomatch h), says_ex_iff [],
    (says_e_iff [.iota]).trans ⟨fun h => h.2, fun h => ⟨fun h => (nomatch h), h⟩⟩,
    fun w h => by cases w <;> exact nomatch h⟩
end Signif
end PM

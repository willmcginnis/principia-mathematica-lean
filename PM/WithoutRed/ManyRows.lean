/-!
  Individuals in many rows, and marks on them (docs/SCHROEDER_BERNSTEIN.md). Nothing here speaks of formulas or of PM. PM/WithoutRed/SchroederBernsteinSecondOrder.lean makes a structure of it, in which ✱73·88 fails for correlations of the second order.

  An individual is a row and a number. A mark is had by some individuals and not by others (`mark`). The classes of the first order will be those that finitely many marks decide. Two things are true of marks.
  Any two individuals differ in some mark (`agree_eq`). And marks are free: whatever is laid down, for finitely many marks and for the numbers up to some l, about which of the individuals 0, 1, … of a row are to have which, there is a row in which it is so, and a new one,
  not among finitely many given (`mark_new`, `newRow_new`). So no class decided by finitely many marks says anything of how the individuals of a row follow one another.

  The names of rows and of marks are of one kind, finite trees (`Q`). A row is a pair of lists: marks that are settled, and which individuals of the row have them. Of the marks not settled by its row an individual has one only, its own name, and a name is greater than what it names is made of.

  A position (`Pos n M J`) is a finite number of pairs M, of an individual on the left and one on the right, with the same numbers, which are alike as far as the distance n in their rows, "alike" being given by a relation J that finitely many marks decide; and two
  that are near one another are in one row on the left if they are on the right, and conversely. To a further individual on the left there is one on the right, if the distance is divided by three (`move`). To further marks on the left there are
  marks on the right, and the distance stays (`move_marks`).
-/
namespace PM
namespace WithoutRed
namespace ManyRows

/-! ## Trees, as names for rows and for marks -/
set_option genInjectivity false in
inductive Q where
  | nil
  | cons (a b : Q)
  deriving DecidableEq
theorem cons_left {a b c d : Q} (h : Q.cons a b = Q.cons c d) : a = c := by cases h; rfl
theorem cons_right {a b c d : Q} (h : Q.cons a b = Q.cons c d) : b = d := by cases h; rfl
def size : Q → Nat
  | .nil => 0
  | .cons a b => size a + size b + 1
theorem size_left (a b : Q) : size a < size (.cons a b) := Nat.lt_succ_of_le (Nat.le_add_right _ _)
theorem size_right (a b : Q) : size b < size (.cons a b) := Nat.lt_succ_of_le (Nat.le_add_left _ _)
/-- q is one of the members of the list that r is. -/
def isIn (q : Q) : Q → Bool
  | .nil => false
  | .cons a b => match decEq q a with
    | .isTrue _ => true
    | .isFalse _ => isIn q b
def ofList : List Q → Q
  | [] => .nil
  | q :: l => .cons q (ofList l)
theorem isIn_cons {q a b : Q} : isIn q (.cons a b) = true ↔ q = a ∨ isIn q b = true := by
  show (match decEq q a with | .isTrue _ => true | .isFalse _ => isIn q b) = true ↔ _
  cases decEq q a with
  | isTrue h => exact ⟨fun _ => .inl h, fun _ => rfl⟩
  | isFalse h => exact ⟨.inr, fun k => k.elim (fun k => (h k).elim) id⟩
theorem isIn_ofList {q : Q} : {l : List Q} → (isIn q (ofList l) = true ↔ q ∈ l)
  | [] => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | _ :: _ => isIn_cons.trans ⟨fun h => h.elim (fun h => h ▸ .head _) fun h => .tail _ (isIn_ofList.mp h), fun h => match h with
    | .head _ => .inl rfl
    | .tail _ h => .inr (isIn_ofList.mpr h)⟩
theorem size_isIn {q : Q} : {r : Q} → isIn q r = true → size q < size r
  | .nil, h => nomatch h
  | .cons a b, h => (isIn_cons.mp h).elim (fun h => h ▸ size_left a b) fun h => Nat.lt_trans (size_isIn h) (size_right a b)
theorem size_mem {q : Q} {l : List Q} (h : q ∈ l) : size q < size (ofList l) := size_isIn (isIn_ofList.mpr h)
def num : Nat → Q
  | 0 => .nil
  | n + 1 => .cons .nil (num n)
def val : Q → Nat
  | .nil => 0
  | .cons _ b => val b + 1
theorem val_num : ∀ n, val (num n) = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (val_num n)
theorem num_inj {m n : Nat} (h : num m = num n) : m = n := (val_num m).symm.trans ((congrArg val h).trans (val_num n))

/-! ## Lists -/
theorem mem_app {α : Type} {a : α} : {l m : List α} → a ∈ l ++ m → a ∈ l ∨ a ∈ m
  | [], _, h => .inr h
  | _ :: _, _, .head _ => .inl (.head _)
  | _ :: _, _, .tail _ h => (mem_app h).imp (.tail _) id
theorem app_left {α : Type} {a : α} {l : List α} (m : List α) (h : a ∈ l) : a ∈ l ++ m := List.mem_append_left _ h
theorem app_right {α : Type} {a : α} : (l : List α) → {m : List α} → a ∈ m → a ∈ l ++ m
  | [], _, h => h
  | _ :: l, _, h => .tail _ (app_right l h)
theorem of_map {α β : Type} {f : α → β} {b : β} : {l : List α} → b ∈ l.map f → ∃ a, a ∈ l ∧ b = f a
  | a :: _, .head _ => ⟨a, .head _, rfl⟩
  | _ :: _, .tail _ h => have ⟨a, h, e⟩ := of_map h; ⟨a, .tail _ h, e⟩
theorem to_map {α β : Type} (f : α → β) {a : α} : {l : List α} → a ∈ l → f a ∈ l.map f
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (to_map f h)
/-- the lists f a, for a in the list, one after the other -/
def gather {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | a :: l => f a ++ gather f l
theorem of_gather {α β : Type} {f : α → List β} {b : β} : {l : List α} → b ∈ gather f l → ∃ a, a ∈ l ∧ b ∈ f a
  | a :: _, h => (mem_app h).elim (fun h => ⟨a, .head _, h⟩) fun h => have ⟨a, h, k⟩ := of_gather h; ⟨a, .tail _ h, k⟩
theorem to_gather {α β : Type} {f : α → List β} {a : α} {b : β} (k : b ∈ f a) : {l : List α} → a ∈ l → b ∈ gather f l
  | _ :: _, .head _ => app_left _ k
  | _ :: _, .tail _ h => app_right _ (to_gather k h)
theorem look {α : Type} {p : α → Prop} (d : ∀ a, Decidable (p a)) : (l : List α) → (∃ a, a ∈ l ∧ p a) ∨ ∀ a, a ∈ l → ¬ p a
  | [] => .inr fun _ h => nomatch h
  | a :: l => match d a with
    | .isTrue h => .inl ⟨a, .head _, h⟩
    | .isFalse h => (look d l).imp (fun ⟨b, m, k⟩ => ⟨b, .tail _ m, k⟩) fun k b m => by
      cases m with
      | head => exact h
      | tail _ m => exact k b m
/-- the first member of the list of which p is true -/
def first {α : Type} (p : α → Bool) : List α → Option α
  | [] => none
  | a :: l => match p a with
    | true => some a
    | false => first p l
theorem first_some {α : Type} {p : α → Bool} {a : α} : {l : List α} → first p l = some a → a ∈ l ∧ p a = true
  | b :: l, h => by
    unfold first at h
    cases hb : p b with
    | true => rw [hb] at h; cases h; exact ⟨.head _, hb⟩
    | false => rw [hb] at h; exact ⟨.tail _ (first_some h).1, (first_some h).2⟩
theorem first_none {α : Type} {p : α → Bool} : {l : List α} → first p l = none → ∀ a, a ∈ l → p a = false
  | b :: l, h, a, m => by
    unfold first at h
    cases hb : p b with
    | true => rw [hb] at h; cases h
    | false => rw [hb] at h; exact match m with
      | .head _ => hb
      | .tail _ m => first_none h a m
theorem first_congr {α : Type} {p q : α → Bool} : {l : List α} → (∀ a, a ∈ l → p a = q a) → first p l = first q l
  | [], _ => rfl
  | a :: l, h => by
    unfold first
    rw [h a (.head _), first_congr fun a m => h a (.tail _ m)]

/-! ## Individuals and their marks -/
/-- a row and a number -/
abbrev Pt : Type := Q × Nat
def code (x : Pt) : Q := .cons x.1 (num x.2)
def uncode : Q → Pt
  | .nil => (.nil, 0)
  | .cons s n => (s, val n)
theorem uncode_code (x : Pt) : uncode (code x) = x := congrArg (Prod.mk x.1) (val_num x.2)
theorem code_inj {x y : Pt} (h : code x = code y) : x = y := (uncode_code x).symm.trans ((congrArg uncode h).trans (uncode_code y))
/-- A row that is not empty is a pair: a list of marks, and a list that says which individuals of the row have them. -/
def dom : Q → Q
  | .nil => .nil
  | .cons d _ => d
def tab : Q → Q
  | .nil => .nil
  | .cons _ t => t
theorem dom_lt : (r n : Q) → size (dom r) < size (.cons r n)
  | .nil, n => size_left .nil n
  | .cons d t, n => Nat.lt_trans (size_left d t) (size_left _ n)
/-- Has x the mark q? For q in the first list of its row the second says it; of the others x has one, its own name. -/
def mark (x : Pt) (q : Q) : Bool := match isIn q (dom x.1) with
  | true => isIn (.cons (num x.2) q) (tab x.1)
  | false => decide (q = code x)
theorem mark_in {x : Pt} {q : Q} (h : isIn q (dom x.1) = true) : mark x q = isIn (.cons (num x.2) q) (tab x.1) := by
  unfold mark
  rw [h]
theorem mark_out {x : Pt} {q : Q} (h : isIn q (dom x.1) = false) : mark x q = decide (q = code x) := by
  unfold mark
  rw [h]
theorem mark_size {x : Pt} {q : Q} (h : mark x q = true) : size q < size (code x) ∨ q = code x := by
  cases hq : isIn q (dom x.1) with
  | true => exact .inl (Nat.lt_trans (size_isIn hq) (dom_lt _ _))
  | false => rw [mark_out hq] at h; exact .inr (of_decide_eq_true h)
theorem mark_code (x : Pt) : mark x (code x) = true := by
  cases hq : isIn (code x) (dom x.1) with
  | true => exact (Nat.lt_irrefl _ (Nat.lt_trans (size_isIn hq) (dom_lt _ _))).elim
  | false => rw [mark_out hq]; exact decide_eq_true rfl
/-- x and y have the same of these marks. -/
def Agree (L : List Q) (x y : Pt) : Prop := ∀ q, q ∈ L → mark x q = mark y q
theorem Agree.refl (L : List Q) (x : Pt) : Agree L x x := fun _ _ => rfl
theorem Agree.symm {L : List Q} {x y : Pt} (h : Agree L x y) : Agree L y x := fun q m => (h q m).symm
theorem Agree.trans {L : List Q} {x y z : Pt} (h : Agree L x y) (k : Agree L y z) : Agree L x z := fun q m => (h q m).trans (k q m)
theorem Agree.less {L L' : List Q} {x y : Pt} (hL : ∀ q, q ∈ L → q ∈ L') (h : Agree L' x y) : Agree L x y := fun q m => h q (hL q m)
/-- Two individuals differ in one of the marks that are their names. -/
theorem agree_eq {L : List Q} {x y : Pt} (hx : code x ∈ L) (hy : code y ∈ L) (h : Agree L x y) : x = y :=
  (mark_size ((h _ hx).symm.trans (mark_code x))).elim (fun h1 => (mark_size ((h _ hy).trans (mark_code y))).elim (fun h2 => (Nat.lt_irrefl _ (Nat.lt_trans h1 h2)).elim) fun h2 => (code_inj h2).symm) code_inj
def agree : List Q → Pt → Pt → Bool
  | [], _, _ => true
  | q :: L, x, y => match decEq (mark x q) (mark y q) with
    | .isTrue _ => agree L x y
    | .isFalse _ => false
theorem agree_iff : {L : List Q} → {x y : Pt} → (agree L x y = true ↔ Agree L x y)
  | [], _, _ => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | q :: L, x, y => by
    unfold agree
    cases decEq (mark x q) (mark y q) with
    | isTrue h => exact ⟨fun k r m => match m with
      | .head _ => h
      | .tail _ m => agree_iff.mp k r m, fun k => agree_iff.mpr fun r m => k r (.tail _ m)⟩
    | isFalse h => exact ⟨fun k => (nomatch k), fun k => (h (k q (.head _))).elim⟩

/-! ## A new row, with given marks as far as one likes -/
def tabAt (W : Nat → Q → Bool) (m : Nat) : List Q → Q → Q
  | [], r => r
  | q :: L, r => match W m q with
    | true => .cons (.cons (num m) q) (tabAt W m L r)
    | false => tabAt W m L r
def tabTo (W : Nat → Q → Bool) (L : List Q) : Nat → Q
  | 0 => .nil
  | m + 1 => tabAt W m L (tabTo W L m)
theorem isIn_tabAt {W : Nat → Q → Bool} {m k : Nat} {q r : Q} : {L : List Q} → (isIn (.cons (num k) q) (tabAt W m L r) = true ↔ (k = m ∧ q ∈ L ∧ W m q = true) ∨ isIn (.cons (num k) q) r = true)
  | [] => ⟨.inr, fun h => h.elim (fun h => nomatch h.2.1) id⟩
  | p :: L => by
    unfold tabAt
    cases hp : W m p with
    | true => exact isIn_cons.trans ⟨fun h => h.elim (fun h => .inl ⟨num_inj (cons_left h), cons_right h ▸ .head _, cons_right h ▸ hp⟩) fun h => (isIn_tabAt.mp h).imp (fun h => ⟨h.1, .tail _ h.2.1, h.2.2⟩) id,
        fun h => h.elim (fun ⟨h1, h2, h3⟩ => match h2 with
          | .head _ => .inl (h1 ▸ rfl)
          | .tail _ h2 => .inr (isIn_tabAt.mpr (.inl ⟨h1, h2, h3⟩))) fun h => .inr (isIn_tabAt.mpr (.inr h))⟩
    | false => exact isIn_tabAt.trans ⟨Or.imp (fun h => ⟨h.1, .tail _ h.2.1, h.2.2⟩) id, Or.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, match h2 with
          | .head _ => Bool.noConfusion (hp.symm.trans h3)
          | .tail _ h2 => h2, h3⟩) id⟩
theorem isIn_tabTo {W : Nat → Q → Bool} {L : List Q} {k : Nat} {q : Q} : {l : Nat} → (isIn (.cons (num k) q) (tabTo W L l) = true ↔ k < l ∧ q ∈ L ∧ W k q = true)
  | 0 => ⟨fun h => (nomatch h), fun h => (Nat.not_lt_zero _ h.1).elim⟩
  | _ + 1 => isIn_tabAt.trans ⟨fun h => h.elim (fun ⟨h1, h2, h3⟩ => ⟨h1 ▸ Nat.lt_succ_self _, h2, h1 ▸ h3⟩) fun h => have h := isIn_tabTo.mp h; ⟨Nat.lt_succ_of_lt h.1, h.2⟩,
      fun ⟨h1, h2, h3⟩ => match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with
        | .inl h => .inr (isIn_tabTo.mpr ⟨h, h2, h3⟩)
        | .inr h => .inl ⟨h, h2, h ▸ h3⟩⟩
/-- The row in which the individual m, for m < l, has of the marks of L those that W says. It is none of the rows of ex, and t can be read off from it. -/
def newRow (L : List Q) (W : Nat → Q → Bool) (l : Nat) (ex : List Q) (t : Q) : Q := .cons (ofList L) (.cons (.cons .nil (.cons t (ofList (L ++ ex)))) (tabTo W L l))
def readOff (r : Q) : Q := dom (tab (dom (tab r)))
theorem readOff_new {L : List Q} {W : Nat → Q → Bool} {l : Nat} {ex : List Q} {t : Q} : readOff (newRow L W l ex t) = t := rfl
theorem newRow_new {L : List Q} {W : Nat → Q → Bool} {l : Nat} {ex : List Q} {t : Q} : ¬ newRow L W l ex t ∈ ex := fun h =>
  Nat.lt_irrefl _ (Nat.lt_trans (size_mem (app_right L h)) (Nat.lt_trans (size_right t _) (Nat.lt_trans (size_right .nil _) (Nat.lt_trans (size_left _ _) (size_right _ _)))))
theorem mark_new {L : List Q} {W : Nat → Q → Bool} {l : Nat} {ex : List Q} {t : Q} {m : Nat} (hm : m < l) {q : Q} (hq : q ∈ L) : mark (newRow L W l ex t, m) q = W m q := by
  have e : mark (newRow L W l ex t, m) q = isIn (.cons (num m) q) (.cons (.cons .nil (.cons t (ofList (L ++ ex)))) (tabTo W L l)) := by
    exact mark_in (x := (newRow L W l ex t, m)) (isIn_ofList.mpr hq)
  rw [e]
  have k : isIn (.cons (num m) q) (.cons (.cons .nil (.cons t (ofList (L ++ ex)))) (tabTo W L l)) = true ↔ W m q = true := isIn_cons.trans
    ⟨fun h => h.elim (fun h => (Nat.lt_irrefl _ (Nat.lt_trans (size_mem (app_left ex hq)) (Nat.lt_of_lt_of_eq (size_right t _) (congrArg size (cons_right h)).symm))).elim) fun h => (isIn_tabTo.mp h).2.2,
      fun h => .inr (isIn_tabTo.mpr ⟨hm, hq, h⟩)⟩
  cases hw : W m q with
  | true => exact k.mpr hw
  | false => cases hi : isIn (.cons (num m) q) (.cons (.cons .nil (.cons t (ofList (L ++ ex)))) (tabTo W L l)) with
    | false => rfl
    | true => exact (nomatch hw.symm.trans (k.mp hi))
/-- An individual with given marks -/
def withMarks (L : List Q) (W : Q → Bool) : Pt := (newRow L (fun _ => W) 1 [] .nil, 0)
theorem mark_with {L : List Q} {W : Q → Bool} {q : Q} (hq : q ∈ L) : mark (withMarks L W) q = W q := mark_new (Nat.lt_succ_self 0) hq

/-! ## Likeness of marks -/
/-- J says which individuals on the left are like which on the right, by what some finite number of marks says of them. -/
structure Good (J : Pt → Pt → Bool) : Prop where
  left : ∀ x, ∃ y, J x y = true
  right : ∀ y, ∃ x, J x y = true
  dep : ∃ L, ∀ x x' y y', Agree L x x' → Agree L y y' → J x y = true → J x' y' = true
theorem Good.symm {J : Pt → Pt → Bool} (g : Good J) : Good fun x y => J y x := ⟨g.right, g.left, have ⟨L, h⟩ := g.dep; ⟨L, fun x x' y y' k k' => h y y' x x' k' k⟩⟩
theorem good_agree (L : List Q) : Good (agree L) := ⟨fun x => ⟨x, agree_iff.mpr (.refl L x)⟩, fun x => ⟨x, agree_iff.mpr (.refl L x)⟩,
  ⟨L, fun _ _ _ _ h k j => agree_iff.mpr (h.symm.trans ((agree_iff.mp j).trans k))⟩⟩
def upd (W : Q → Bool) (q : Q) (v : Bool) (p : Q) : Bool := match decEq p q with
  | .isTrue _ => v
  | .isFalse _ => W p
theorem upd_same (W : Q → Bool) (q : Q) (v : Bool) : upd W q v q = v := by
  unfold upd
  cases decEq q q with
  | isTrue _ => rfl
  | isFalse h => exact (h rfl).elim
theorem upd_other {W : Q → Bool} {q p : Q} {v : Bool} (h : p ≠ q) : upd W q v p = W p := by
  unfold upd
  cases decEq p q with
  | isTrue k => exact (h k).elim
  | isFalse _ => rfl
/-- every way of giving or refusing the marks of the list -/
def ways : List Q → List (Q → Bool)
  | [] => [fun _ => false]
  | q :: L => gather (fun W => [upd W q true, upd W q false]) (ways L)
theorem ways_all (f : Q → Bool) : (L : List Q) → ∃ W, W ∈ ways L ∧ ∀ q, q ∈ L → W q = f q
  | [] => ⟨_, .head _, fun _ h => (nomatch h)⟩
  | q :: L => by
    have ⟨W, hW, h⟩ := ways_all f L
    refine ⟨upd W q (f q), to_gather (a := W) ?_ hW, fun p m => ?_⟩
    · cases f q with
      | true => exact .head _
      | false => exact .tail _ (.head _)
    · cases decEq p q with
      | isTrue e => exact e ▸ upd_same W q (f q)
      | isFalse e => exact (upd_other e).trans (match m with
        | .head _ => (e rfl).elim
        | .tail _ m => h p m)
/-- finitely many individuals, with every combination of these marks -/
def samples (L : List Q) : List Pt := (ways L).map (withMarks L)
theorem samples_all (L : List Q) (x : Pt) : ∃ r, r ∈ samples L ∧ Agree L x r :=
  have ⟨_, hW, h⟩ := ways_all (mark x) L
  ⟨_, to_map _ hW, fun q m => ((mark_with m).trans (h q m)).symm⟩
/-- a mark by which a sample r is asked for, and one by which z is avoided; both are none of L -/
def ask (L : List Q) (r : Pt) : Q := .cons (.cons .nil (ofList L)) (code r)
def avoid (L : List Q) (z : Pt) : Q := .cons (.cons (.cons .nil .nil) (ofList L)) (code z)
def pick (a b : Q) (s t : Bool) : Bool := match decEq a b with
  | .isTrue _ => s
  | .isFalse _ => t
theorem pick_same (a : Q) (s t : Bool) : pick a a s t = s := by
  unfold pick
  cases decEq a a with
  | isTrue _ => rfl
  | isFalse h => exact (h rfl).elim
theorem pick_other {a b : Q} (h : a ≠ b) (s t : Bool) : pick a b s t = t := by
  unfold pick
  cases decEq a b with
  | isTrue k => exact (h k).elim
  | isFalse _ => rfl
/-- the marks of y0, and besides those by which r is asked for and everything is avoided -/
def request (L : List Q) (y0 r : Pt) : Q → Bool
  | .nil => mark y0 .nil
  | .cons b c => pick b (.cons .nil (ofList L)) (decide (c = code r)) (pick b (.cons (.cons .nil .nil) (ofList L)) (!(mark (uncode c) (.cons b c))) (mark y0 (.cons b c)))
theorem request_ask {L : List Q} {y0 r r' : Pt} : request L y0 r (ask L r') = decide (code r' = code r) := pick_same _ _ _
theorem request_avoid {L : List Q} {y0 r z : Pt} : request L y0 r (avoid L z) = !(mark z (avoid L z)) :=
  (pick_other (a := .cons (.cons .nil .nil) (ofList L)) (b := .cons .nil (ofList L)) (fun h => Q.noConfusion (cons_left h : Q.cons .nil .nil = .nil)) (decide (code z = code r)) _).trans ((pick_same _ _ _).trans (congrArg (fun x => !(mark x (avoid L z))) (uncode_code z)))
theorem request_old {L : List Q} {y0 r : Pt} {q : Q} (hq : q ∈ L) : request L y0 r q = mark y0 q := by
  cases q with
  | nil => rfl
  | cons b c =>
    have big (d : Q) (h : b = .cons d (ofList L)) : False := Nat.lt_irrefl _ (Nat.lt_trans (size_mem hq) (Nat.lt_trans (size_right d _) (h ▸ size_left b c)))
    exact (pick_other (fun h => big _ h) _ _).trans (pick_other (fun h => big _ h) _ _)
/-- What is on the right can be given, by finitely many further marks, any new marks that there are on the left, so that likeness goes on: h y is what y is like. For finitely many pairs it can be laid down. -/
theorem refine {J : Pt → Pt → Bool} (g : Good J) (L1 : List Q) (Z : List (Pt × Pt)) (hZ : ∀ z, z ∈ Z → J z.1 z.2 = true) (one : ∀ z w, z ∈ Z → w ∈ Z → z.2 = w.2 → z.1 = w.1) :
    ∃ h : Pt → Pt, (∀ y, J (h y) y = true) ∧ (∀ z, z ∈ Z → h z.2 = z.1) ∧ (∃ L, ∀ y y', Agree L y y' → h y = h y') ∧ ∀ x, ∃ y, J x y = true ∧ Agree L1 x (h y) := by
  have ⟨L, dep⟩ := g.dep
  let X := samples (L ++ L1)
  let S := L ++ (Z.map (fun z => code z.2) ++ Z.map fun z => avoid L z.2)
  let A := S ++ X.map (ask L)
  let h (y : Pt) : Pt := match first (fun z => agree S y z.2) Z with
    | some z => z.1
    | none => match first (fun r => mark y (ask L r) && J r y) X with
      | some r => r
      | none => match first (fun r => J r y) X with
        | some r => r
        | none => y
  have hS {q : Q} (m : q ∈ L) : q ∈ S := app_left _ m
  have cS {z : Pt × Pt} (m : z ∈ Z) : code z.2 ∈ S := app_right _ (app_left _ (to_map (fun z : Pt × Pt => code z.2) m))
  have aS {z : Pt × Pt} (m : z ∈ Z) : avoid L z.2 ∈ S := app_right _ (app_right _ (to_map (fun z : Pt × Pt => avoid L z.2) m))
  have and_t {p q : Bool} (h : (p && q) = true) : p = true ∧ q = true := by
    cases p with
    | true => exact ⟨rfl, h⟩
    | false => cases h
  have sample (x : Pt) : ∃ r, r ∈ X ∧ Agree (L ++ L1) x r := samples_all _ x
  refine ⟨h, fun y => ?_, fun z m => ?_, ⟨A, fun y y' k => ?_⟩, fun x => ?_⟩
  · show J (match first (fun z => agree S y z.2) Z with
      | some z => z.1
      | none => _) y = true
    cases e : first (fun z => agree S y z.2) Z with
    | some z => exact dep _ _ _ _ (.refl L _) ((agree_iff.mp (first_some e).2).less fun _ => hS).symm (hZ z (first_some e).1)
    | none =>
      show J (match first (fun r => mark y (ask L r) && J r y) X with
        | some r => r
        | none => _) y = true
      cases e' : first (fun r => mark y (ask L r) && J r y) X with
      | some r => exact (and_t (first_some e').2).2
      | none =>
        show J (match first (fun r => J r y) X with
          | some r => r
          | none => _) y = true
        cases e'' : first (fun r => J r y) X with
        | some r => exact (first_some (p := fun r => J r y) e'').2
        | none =>
          have ⟨x, hx⟩ := g.right y
          have ⟨r, hr, k⟩ := sample x
          exact (nomatch (first_none e'' r hr).symm.trans (dep _ _ _ _ (k.less fun _ => app_left _) (.refl L y) hx))
  · show (match first (fun w => agree S z.2 w.2) Z with
      | some z => z.1
      | none => _) = z.1
    cases e : first (fun w => agree S z.2 w.2) Z with
    | some w => exact one w z (first_some e).1 m (agree_eq (cS m) (cS (first_some e).1) (agree_iff.mp (first_some e).2)).symm
    | none => exact (nomatch (first_none e z m).symm.trans (agree_iff.mpr (.refl S _)))
  · have kS : Agree S y y' := k.less fun _ => app_left _
    have kL : Agree L y y' := kS.less fun _ => hS
    have bool {p q : Bool} (h : p = true ↔ q = true) : p = q := by
      cases p with
      | true => exact (h.mp rfl).symm
      | false => cases q with
        | true => exact h.mpr rfl
        | false => rfl
    have eJ (r : Pt) : J r y = J r y' := bool ⟨dep _ _ _ _ (.refl L r) kL, dep _ _ _ _ (.refl L r) kL.symm⟩
    have e1 : first (fun z : Pt × Pt => agree S y z.2) Z = first (fun z => agree S y' z.2) Z :=
      first_congr fun z _ => bool ⟨fun h => agree_iff.mpr (kS.symm.trans (agree_iff.mp h)), fun h => agree_iff.mpr (kS.trans (agree_iff.mp h))⟩
    have e2 : first (fun r => mark y (ask L r) && J r y) X = first (fun r => mark y' (ask L r) && J r y') X :=
      first_congr fun r m => (congrArg (· && J r y) (k _ (app_right _ (to_map (ask L) m)))).trans (congrArg (mark y' (ask L r) && ·) (eJ r))
    have e3 : first (fun r => J r y) X = first (fun r => J r y') X := first_congr fun r _ => eJ r
    show (match first (fun z => agree S y z.2) Z with
      | some z => z.1
      | none => match first (fun r => mark y (ask L r) && J r y) X with
        | some r => r
        | none => match first (fun r => J r y) X with
          | some r => r
          | none => y) = (match first (fun z => agree S y' z.2) Z with
      | some z => z.1
      | none => match first (fun r => mark y' (ask L r) && J r y') X with
        | some r => r
        | none => match first (fun r => J r y') X with
          | some r => r
          | none => y')
    rw [e1, e2, e3]
    cases first (fun z : Pt × Pt => agree S y' z.2) Z with
    | some z => rfl
    | none => cases first (fun r => mark y' (ask L r) && J r y') X with
      | some r => rfl
      | none => cases e'' : first (fun r => J r y') X with
        | some r => rfl
        | none =>
          have ⟨x, hx⟩ := g.right y'
          have ⟨r, hr, k⟩ := sample x
          exact (nomatch (first_none e'' r hr).symm.trans (dep _ _ _ _ (k.less fun _ => app_left _) (.refl L y') hx))
  · have ⟨r, hr, k⟩ := sample x
    have ⟨y0, hy0⟩ := g.left x
    let y := withMarks A (request L y0 r)
    have old : Agree L y0 y := fun q m => ((mark_with (app_left _ (hS m))).trans (request_old m)).symm
    have jr : J r y = true := dep _ _ _ _ (k.less fun _ => app_left _) old hy0
    refine ⟨y, dep _ _ _ _ (.refl L x) old hy0, ?_⟩
    have e : h y = r := by
      show (match first (fun z => agree S y z.2) Z with
        | some z => z.1
        | none => _) = r
      cases e : first (fun z => agree S y z.2) Z with
      | some z =>
        have a := agree_iff.mp (first_some e).2 _ (aS (first_some e).1)
        have b : mark y (avoid L z.2) = !(mark z.2 (avoid L z.2)) := (mark_with (app_left _ (aS (first_some e).1))).trans request_avoid
        have c := a.symm.trans b
        cases hm : mark z.2 (avoid L z.2) with
        | true => rw [hm] at c; cases c
        | false => rw [hm] at c; cases c
      | none =>
        show (match first (fun r => mark y (ask L r) && J r y) X with
          | some r => r
          | none => _) = r
        have m (r') (hr' : r' ∈ X) : mark y (ask L r') = decide (code r' = code r) := (mark_with (app_right _ (to_map (ask L) hr'))).trans request_ask
        cases e' : first (fun r => mark y (ask L r) && J r y) X with
        | some r' =>
          have ⟨h1, h2⟩ := first_some e'
          exact code_inj (of_decide_eq_true ((m r' h1).symm.trans (and_t h2).1))
        | none =>
          have t : (mark y (ask L r) && J r y) = true := by
            rw [m r hr, jr, decide_eq_true rfl]
            rfl
          exact (nomatch (first_none e' r hr).symm.trans t)
    exact e ▸ k.less fun _ => app_right _

/-! ## Positions -/
/-- a and b differ by n at most. -/
def near (n a b : Nat) : Prop := a ≤ b + n ∧ b ≤ a + n
instance nearDec (n a b : Nat) : Decidable (near n a b) := inferInstanceAs (Decidable (_ ∧ _))
theorem near_refl (n a : Nat) : near n a a := ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
theorem near.symm {n a b : Nat} (h : near n a b) : near n b a := ⟨h.2, h.1⟩
theorem near.trans {m n a b c : Nat} (h : near m a b) (k : near n b c) : near (m + n) a c :=
  ⟨Nat.le_trans h.1 (Nat.le_trans (Nat.add_le_add_right k.1 m) (Nat.le_of_eq ((Nat.add_assoc c n m).trans (congrArg (c + ·) (Nat.add_comm n m))))),
   Nat.le_trans k.2 (Nat.le_trans (Nat.add_le_add_right h.2 n) (Nat.le_of_eq (Nat.add_assoc a m n)))⟩
theorem near.more {m n a b : Nat} (hm : m ≤ n) (h : near m a b) : near n a b := ⟨Nat.le_trans h.1 (Nat.add_le_add_left hm _), Nat.le_trans h.2 (Nat.add_le_add_left hm _)⟩
/-- Finitely many individuals on the left and as many on the right: the same numbers; up to a distance of n in the row, on both sides, individuals that are alike by J; and two of them that are not further than n + n from one another are in one row on the left if and only if they are on the right. -/
structure Pos (n : Nat) (M : List (Pt × Pt)) (J : Pt → Pt → Bool) : Prop where
  ht : ∀ z, z ∈ M → z.1.2 = z.2.2
  col : ∀ z, z ∈ M → ∀ m, near n m z.1.2 → J (z.1.1, m) (z.2.1, m) = true
  row : ∀ z w, z ∈ M → w ∈ M → near (n + n) z.1.2 w.1.2 → (z.1.1 = w.1.1 ↔ z.2.1 = w.2.1)
section
variable {n : Nat} {M : List (Pt × Pt)} {J : Pt → Pt → Bool}
theorem Pos.at (h : Pos n M J) {z : Pt × Pt} (m : z ∈ M) : J z.1 z.2 = true := by
  have k := h.col z m z.1.2 (near_refl _ _)
  have e : (z.2.1, z.1.2) = z.2 := congrArg (Prod.mk z.2.1) (h.ht z m)
  exact e ▸ k
theorem Pos.less {m : Nat} (hm : m ≤ n) (h : Pos n M J) : Pos m M J :=
  ⟨h.ht, fun z k i hi => h.col z k i (hi.more hm), fun z w k k' i => h.row z w k k' (i.more (Nat.add_le_add hm hm))⟩
theorem Pos.symm (h : Pos n M J) : Pos n (M.map fun z => (z.2, z.1)) fun x y => J y x where
  ht z m := have ⟨w, m, e⟩ := of_map m; e ▸ (h.ht w m).symm
  col z m i hi := by
    have ⟨w, k, e⟩ := of_map m
    subst e
    have hi : near n i w.2.2 := hi
    exact h.col w k i ((h.ht w k).symm ▸ hi)
  row z w m m' i := by
    have ⟨z', k, e⟩ := of_map m
    have ⟨w', k', e'⟩ := of_map m'
    subst e
    subst e'
    have i : near (n + n) z'.2.2 w'.2.2 := i
    rw [← h.ht z' k, ← h.ht w' k'] at i
    exact (h.row z' w' k k' i).symm
theorem Pos.cons (h : Pos n M J) (z : Pt × Pt) (ht : z.1.2 = z.2.2) (col : ∀ m, near n m z.1.2 → J (z.1.1, m) (z.2.1, m) = true)
    (row : ∀ w, w ∈ M → near (n + n) z.1.2 w.1.2 → (z.1.1 = w.1.1 ↔ z.2.1 = w.2.1)) : Pos n (z :: M) J where
  ht w m := by
    cases m with
    | head => exact ht
    | tail _ m => exact h.ht w m
  col w m := by
    cases m with
    | head => exact col
    | tail _ m => exact h.col w m
  row w w' m m' := by
    cases m with
    | head => cases m' with
      | head => exact fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
      | tail _ m' => exact row w' m'
    | tail _ m => cases m' with
      | head => exact fun i => have k := row w m i.symm; ⟨fun e => (k.mp e.symm).symm, fun e => (k.mpr e.symm).symm⟩
      | tail _ m' => exact h.row w w' m m'
def updAt (W : Nat → Q → Bool) (l : Nat) (v : Q → Bool) (m : Nat) : Q → Bool := match Nat.decEq m l with
  | .isTrue _ => v
  | .isFalse _ => W m
theorem updAt_same (W : Nat → Q → Bool) (l : Nat) (v : Q → Bool) : updAt W l v l = v := by
  unfold updAt
  cases Nat.decEq l l with
  | isTrue _ => rfl
  | isFalse h => exact (h rfl).elim
theorem updAt_other {W : Nat → Q → Bool} {l m : Nat} {v : Q → Bool} (h : m ≠ l) : updAt W l v m = W m := by
  unfold updAt
  cases Nat.decEq m l with
  | isTrue k => exact (h k).elim
  | isFalse _ => rfl
theorem partners (g : Good J) (s : Q) : ∀ l, ∃ W : Nat → Q → Bool, ∀ m, m < l → ∃ y, J (s, m) y = true ∧ ∀ q, W m q = mark y q
  | 0 => ⟨fun _ _ => false, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | l + 1 => by
    have ⟨W, h⟩ := partners g s l
    have ⟨y, hy⟩ := g.left (s, l)
    refine ⟨updAt W l (mark y), fun m hm => ?_⟩
    cases Nat.decEq m l with
    | isTrue k =>
      subst k
      exact ⟨y, hy, fun q => congrArg (· q) (updAt_same W m (mark y))⟩
    | isFalse k =>
      have ⟨y', h1, h2⟩ := h m (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) k)
      exact ⟨y', h1, fun q => (congrArg (· q) (updAt_other k)).trans (h2 q)⟩
/-- To a further individual on the left there is one on the right, if the distance is divided by three. -/
theorem move (g : Good J) (h : Pos (n + n + n) M J) (x : Pt) : ∃ y, Pos n ((x, y) :: M) J := by
  have three : n ≤ n + n + n := Nat.le_add_left _ _
  have four : (n + n) + (n + n) ≤ (n + n + n) + (n + n + n) := Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  cases look (p := fun z : Pt × Pt => z.1.1 = x.1 ∧ near (n + n) x.2 z.1.2) (fun _ => inferInstance) M with
  | inl k =>
    have ⟨z, m, e, k⟩ := k
    refine ⟨(z.2.1, x.2), (h.less three).cons (x, (z.2.1, x.2)) rfl (fun i hi => ?_) fun w hw kw => ?_⟩
    · exact e ▸ h.col z m i ((hi.trans k).more (Nat.le_of_eq (Nat.add_assoc n n n).symm))
    · exact e ▸ h.row z w m hw ((k.symm.trans kw).more four)
  | inr k =>
    have ⟨W, hW⟩ := partners g x.1 (x.2 + n + 1)
    have ⟨L, dep⟩ := g.dep
    let r := newRow L W (x.2 + n + 1) (M.map fun z => z.2.1) .nil
    refine ⟨(r, x.2), (h.less three).cons (x, (r, x.2)) rfl (fun i hi => ?_) fun w hw kw => ?_⟩
    · have ⟨y, hy, e⟩ := hW i (Nat.lt_succ_of_le hi.1)
      exact dep _ _ _ _ (.refl L _) (fun q hq => (e q).symm.trans (mark_new (Nat.lt_succ_of_le hi.1) hq).symm) hy
    · exact ⟨fun e => (k w hw ⟨e.symm, kw⟩).elim, fun e => (newRow_new (e ▸ to_map (fun z : Pt × Pt => z.2.1) hw)).elim⟩

def upto {β : Type} (f : Nat → List β) : Nat → List β
  | 0 => []
  | k + 1 => f k ++ upto f k
theorem to_upto {β : Type} {f : Nat → List β} {b : β} {m : Nat} (h : b ∈ f m) : {k : Nat} → m < k → b ∈ upto f k
  | 0, l => (Nat.not_lt_zero _ l).elim
  | _ + 1, l => match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with
    | .inl l => app_right _ (to_upto h l)
    | .inr e => app_left _ (e ▸ h)
theorem of_upto {β : Type} {f : Nat → List β} {b : β} : {k : Nat} → b ∈ upto f k → ∃ m, m < k ∧ b ∈ f m
  | _ + 1, h => (mem_app h).elim (fun h => ⟨_, Nat.lt_succ_self _, h⟩) fun h => have ⟨m, l, h⟩ := of_upto h; ⟨m, Nat.lt_succ_of_lt l, h⟩
/-- b alone, if P -/
def only {P : Prop} {β : Type} (d : Decidable P) (b : β) : List β := match d with
  | .isTrue _ => [b]
  | .isFalse _ => []
theorem to_only {P : Prop} {β : Type} (h : P) (b : β) : (d : Decidable P) → b ∈ only d b
  | .isTrue _ => .head _
  | .isFalse k => (k h).elim
theorem of_only {P : Prop} {β : Type} {b c : β} {d : Decidable P} (h : c ∈ only d b) : P ∧ c = b := by
  cases d with
  | isTrue k => cases h with
    | head => exact ⟨k, rfl⟩
    | tail _ h => cases h
  | isFalse _ => cases h
/-- the pairs at a distance of n at most from z -/
def window (n : Nat) (z : Pt × Pt) : List (Pt × Pt) := upto (fun m => only (nearDec n m z.1.2) ((z.1.1, m), (z.2.1, m))) (z.1.2 + n + 1)
theorem to_window {z : Pt × Pt} {m : Nat} (h : near n m z.1.2) : ((z.1.1, m), (z.2.1, m)) ∈ window n z :=
  to_upto (f := fun m => only (nearDec n m z.1.2) ((z.1.1, m), (z.2.1, m))) (m := m) (to_only h _ _) (Nat.lt_succ_of_le h.1)
theorem of_window {z w : Pt × Pt} (h : w ∈ window n z) : ∃ m, near n m z.1.2 ∧ w = ((z.1.1, m), (z.2.1, m)) := have ⟨m, _, h⟩ := of_upto h; ⟨m, of_only h⟩
/-- To further marks on the left there are marks on the right, and the distance stays. -/
theorem move_marks (g : Good J) (h : Pos n M J) (L1 : List Q) : ∃ (J' : Pt → Pt → Bool) (f : Pt → Pt), Good J' ∧ Pos n M J' ∧ (∀ x y, J' x y = true → J x y = true) ∧
    (∀ x y, J' x y = true → Agree L1 x (f y)) ∧ ∃ L, ∀ y y', Agree L y y' → f y = f y' := by
  have ⟨f, h1, h2, ⟨L, h3⟩, h4⟩ := refine g L1 (gather (window n) M) (fun w hw => by
      have ⟨z, hz, hw⟩ := of_gather hw
      have ⟨m, hm, e⟩ := of_window hw
      subst e
      exact h.col z hz m hm) (fun w w' hw hw' e => by
      have ⟨z, hz, hw⟩ := of_gather hw
      have ⟨m, hm, e1⟩ := of_window hw
      have ⟨z', hz', hw'⟩ := of_gather hw'
      have ⟨m', hm', e2⟩ := of_window hw'
      subst e1
      subst e2
      have e : ((z.2.1, m) : Pt) = (z'.2.1, m') := e
      have em := congrArg (fun p : Pt => p.2) e
      have er := congrArg (fun p : Pt => p.1) e
      have em : m = m' := em
      subst em
      exact congrArg (fun r => (r, m)) ((h.row z z' hz hz' (hm.symm.trans hm')).mpr er))
  have ⟨L0, dep⟩ := g.dep
  have and_t {p q : Bool} (h : (p && q) = true) : p = true ∧ q = true := by
    cases p with
    | true => exact ⟨rfl, h⟩
    | false => cases h
  have t_and {p q : Bool} (h : p = true) (k : q = true) : (p && q) = true := by
    rw [h, k]
    rfl
  refine ⟨fun x y => J x y && agree L1 x (f y), f, ⟨fun x => ?_, fun y => ⟨f y, t_and (h1 y) (agree_iff.mpr (.refl L1 _))⟩, L0 ++ (L1 ++ L), fun x x' y y' k k' j => ?_⟩, ⟨h.ht, fun z hz m hm => ?_, h.row⟩,
    fun x y j => (and_t j).1, fun x y j => agree_iff.mp (and_t j).2, L, h3⟩
  · have ⟨y, j, k⟩ := h4 x
    exact ⟨y, t_and j (agree_iff.mpr k)⟩
  · refine t_and (dep _ _ _ _ (k.less fun _ => app_left _) (k'.less fun _ => app_left _) (and_t j).1) (agree_iff.mpr ?_)
    rw [← h3 y y' (k'.less fun _ m => app_right _ (app_right _ m))]
    exact (k.less fun _ m => app_right _ (app_left _ m)).symm.trans (agree_iff.mp (and_t j).2)
  · refine t_and (h.col z hz m hm) (agree_iff.mpr ?_)
    have e : f (z.2.1, m) = (z.1.1, m) := h2 _ (to_gather (to_window hm) hz)
    rw [e]
    exact .refl L1 _
end
end ManyRows
end WithoutRed
end PM

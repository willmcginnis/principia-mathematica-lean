import PM.WithoutRed.ManyRowsCount
import PM.WithoutRed.CorrelationsOfEachOrder
/-!
  The individuals in many rows of PM/WithoutRed/ManyRows.lean, with three permanent classes: b0 alone, the first individuals of all the other rows, and all that are not the first of their row (docs/SCHROEDER_BERNSTEIN.md). Nothing here speaks of formulas or of PM.
  PM/WithoutRed/SchroederBernsteinPredicativeClasses.lean makes a structure of it, in which these three classes are predicative, and ✱73·88 still fails for correlations of the second order.

  Likeness now includes that the two are of the same of the three classes (`Same`). So nothing is like b0 but b0. What is proved in PM/WithoutRed/ManyRows.lean of new marks and new individuals holds again: new marks are given within each of the two classes that are not of one individual (`refine`, `move_marks`); and a new individual
  is given in a new row (`move`), if b0 stands for itself in the position, since then only an individual near to b0 in its row need be in the same row again. And so does the count (`no_bijection`): the second row that is given to the row of b0 differs from it only at its beginning.
-/
namespace PM
namespace WithoutRed
namespace ManyRows
namespace Coloured
/-- 0 for b0, 1 for the first individual of any other row, 2 for the rest -/
def col : Pt → Nat
  | (.nil, 0) => 0
  | (.cons _ _, 0) => 1
  | (_, _ + 1) => 2
theorem col_b0 : {x : Pt} → col x = 0 → x = b0
  | (.nil, 0), _ => rfl
  | (.cons _ _, 0), h => nomatch (show 1 = 0 from h)
  | (.nil, _ + 1), h => nomatch (show 2 = 0 from h)
  | (.cons _ _, _ + 1), h => nomatch (show 2 = 0 from h)
theorem col_succ : (s r : Q) → (m : Nat) → col (s, m + 1) = col (r, m + 1)
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _, _ => rfl
  | .cons _ _, .nil, _ => rfl
  | .cons _ _, .cons _ _, _ => rfl
theorem col_same {s r : Q} {m : Nat} (hr : r ≠ .nil) (hs : m = 0 → s ≠ .nil) : col (s, m) = col (r, m) := match m, s, r, hr, hs with
  | _ + 1, s, r, _, _ => col_succ s r _
  | 0, .cons _ _, .cons _ _, _, _ => rfl
  | 0, .nil, _, _, hs => (hs rfl rfl).elim
  | 0, _, .nil, hr, _ => (hr rfl).elim
/-- The class of an individual other than b0 is that of the first or that of the second individual of any new row. -/
theorem col_of : {x : Pt} → col x ≠ 0 → ∃ m, m < 2 ∧ ∀ r : Q, r ≠ .nil → col x = col (r, m)
  | (.nil, 0), h => (h rfl).elim
  | (.cons a b, 0), _ => ⟨0, by decide, fun r hr => col_same hr fun _ e => nomatch e⟩
  | (s, _ + 1), _ => ⟨1, by decide, fun r _ => match s, r with
    | .nil, .nil => rfl
    | .nil, .cons _ _ => rfl
    | .cons _ _, .nil => rfl
    | .cons _ _, .cons _ _ => rfl⟩
/-- x and y are of the same of the three classes, and have the same of these marks. -/
def Same (L : List Q) (x y : Pt) : Prop := col x = col y ∧ Agree L x y
theorem Same.refl (L : List Q) (x : Pt) : Same L x x := ⟨rfl, .refl L x⟩
theorem Same.symm {L : List Q} {x y : Pt} (h : Same L x y) : Same L y x := ⟨h.1.symm, h.2.symm⟩
theorem Same.trans {L : List Q} {x y z : Pt} (h : Same L x y) (k : Same L y z) : Same L x z := ⟨h.1.trans k.1, h.2.trans k.2⟩
theorem Same.less {L L' : List Q} {x y : Pt} (hL : ∀ q, q ∈ L → q ∈ L') (h : Same L' x y) : Same L x y := ⟨h.1, h.2.less hL⟩
def same (L : List Q) (x y : Pt) : Bool := match Nat.decEq (col x) (col y) with
  | .isTrue _ => agree L x y
  | .isFalse _ => false
theorem same_iff {L : List Q} {x y : Pt} : same L x y = true ↔ Same L x y := by
  unfold same
  cases Nat.decEq (col x) (col y) with
  | isTrue h => exact ⟨fun k => ⟨h, agree_iff.mp k⟩, fun k => agree_iff.mpr k.2⟩
  | isFalse h => exact ⟨fun k => (nomatch k), fun k => (h k.1).elim⟩

/-! ## Likeness -/
/-- J says which individuals on the left are like which on the right, by the three classes and by what some finite number of marks says of them. -/
structure Good (J : Pt → Pt → Bool) : Prop where
  left : ∀ x, ∃ y, J x y = true
  right : ∀ y, ∃ x, J x y = true
  col : ∀ x y, J x y = true → col x = col y
  dep : ∃ L, ∀ x x' y y', Same L x x' → Same L y y' → J x y = true → J x' y' = true
theorem Good.symm {J : Pt → Pt → Bool} (g : Good J) : Good fun x y => J y x := ⟨g.right, g.left, fun x y j => (g.col y x j).symm, have ⟨L, h⟩ := g.dep; ⟨L, fun x x' y y' k k' => h y y' x x' k' k⟩⟩
theorem good_same (L : List Q) : Good (same L) := ⟨fun x => ⟨x, same_iff.mpr (.refl L x)⟩, fun x => ⟨x, same_iff.mpr (.refl L x)⟩, fun _ _ j => (same_iff.mp j).1,
  ⟨L, fun _ _ _ _ h k j => same_iff.mpr (h.symm.trans ((same_iff.mp j).trans k))⟩⟩
/-- b0, and for every combination of these marks an individual of each of the two other classes -/
def samples (L : List Q) : List Pt := b0 :: ((ways L).map (fun W => (newRow L (fun _ => W) 2 [] .nil, 0)) ++ (ways L).map fun W => (newRow L (fun _ => W) 2 [] .nil, 1))
theorem samples_all (L : List Q) (x : Pt) : ∃ r, r ∈ samples L ∧ Same L x r := match Nat.decEq (col x) 0 with
  | .isTrue h => ⟨b0, .head _, col_b0 h ▸ .refl L _⟩
  | .isFalse h => by
    have ⟨m, hm, cm⟩ := col_of h
    have ⟨W, hW, k⟩ := ways_all (mark x) L
    refine ⟨(newRow L (fun _ => W) 2 [] .nil, m), .tail _ ?_, cm _ (fun e => nomatch e), fun q hq => ((mark_new hm hq).trans (k q hq)).symm⟩
    match m, hm with
    | 0, _ => exact app_left _ (to_map (fun W : Q → Bool => ((newRow L (fun _ => W) 2 [] .nil, 0) : Pt)) hW)
    | 1, _ => exact app_right _ (to_map (fun W : Q → Bool => ((newRow L (fun _ => W) 2 [] .nil, 1) : Pt)) hW)
    | m + 2, hm => exact (Nat.not_lt_zero m (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm))).elim
/-- What is on the right can be given, by finitely many further marks, any new marks that there are on the left, so that likeness goes on: h y is what y is like. For finitely many pairs it can be laid down. -/
theorem refine {J : Pt → Pt → Bool} (g : Good J) (L1 : List Q) (Z : List (Pt × Pt)) (hZ : ∀ z, z ∈ Z → J z.1 z.2 = true) (one : ∀ z w, z ∈ Z → w ∈ Z → z.2 = w.2 → z.1 = w.1) :
    ∃ h : Pt → Pt, (∀ y, J (h y) y = true) ∧ (∀ z, z ∈ Z → h z.2 = z.1) ∧ (∃ L, ∀ y y', Same L y y' → h y = h y') ∧ ∀ x, ∃ y, J x y = true ∧ Same L1 x (h y) := by
  have ⟨L, dep⟩ := g.dep
  let X := samples (L ++ L1)
  let S := L ++ (Z.map (fun z => code z.2) ++ Z.map fun z => avoid L z.2)
  let A := S ++ X.map (ask L)
  let h (y : Pt) : Pt := match first (fun z => same S y z.2) Z with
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
  have sample (x : Pt) : ∃ r, r ∈ X ∧ Same (L ++ L1) x r := samples_all _ x
  have nearly (y : Pt) : J (h y) y = true := by
    show J (match first (fun z => same S y z.2) Z with
      | some z => z.1
      | none => _) y = true
    cases e : first (fun z => same S y z.2) Z with
    | some z => exact dep _ _ _ _ (.refl L _) ((same_iff.mp (first_some e).2).less fun _ => hS).symm (hZ z (first_some e).1)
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
  refine ⟨h, nearly, fun z m => ?_, ⟨A, fun y y' k => ?_⟩, fun x => ?_⟩
  · show (match first (fun w => same S z.2 w.2) Z with
      | some z => z.1
      | none => _) = z.1
    cases e : first (fun w => same S z.2 w.2) Z with
    | some w => exact one w z (first_some e).1 m (agree_eq (cS m) (cS (first_some e).1) (same_iff.mp (first_some e).2).2).symm
    | none => exact (nomatch (first_none e z m).symm.trans (same_iff.mpr (.refl S _)))
  · have kS : Same S y y' := k.less fun _ => app_left _
    have kL : Same L y y' := kS.less fun _ => hS
    have bool {p q : Bool} (h : p = true ↔ q = true) : p = q := by
      cases p with
      | true => exact (h.mp rfl).symm
      | false => cases q with
        | true => exact h.mpr rfl
        | false => rfl
    have eJ (r : Pt) : J r y = J r y' := bool ⟨dep _ _ _ _ (.refl L r) kL, dep _ _ _ _ (.refl L r) kL.symm⟩
    have e1 : first (fun z : Pt × Pt => same S y z.2) Z = first (fun z => same S y' z.2) Z :=
      first_congr fun z _ => bool ⟨fun h => same_iff.mpr (kS.symm.trans (same_iff.mp h)), fun h => same_iff.mpr (kS.trans (same_iff.mp h))⟩
    have e2 : first (fun r => mark y (ask L r) && J r y) X = first (fun r => mark y' (ask L r) && J r y') X :=
      first_congr fun r m => (congrArg (· && J r y) (k.2 _ (app_right _ (to_map (ask L) m)))).trans (congrArg (mark y' (ask L r) && ·) (eJ r))
    have e3 : first (fun r => J r y) X = first (fun r => J r y') X := first_congr fun r _ => eJ r
    show (match first (fun z => same S y z.2) Z with
      | some z => z.1
      | none => match first (fun r => mark y (ask L r) && J r y) X with
        | some r => r
        | none => match first (fun r => J r y) X with
          | some r => r
          | none => y) = (match first (fun z => same S y' z.2) Z with
      | some z => z.1
      | none => match first (fun r => mark y' (ask L r) && J r y') X with
        | some r => r
        | none => match first (fun r => J r y') X with
          | some r => r
          | none => y')
    rw [e1, e2, e3]
    cases first (fun z : Pt × Pt => same S y' z.2) Z with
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
    -- b0 is like nothing but itself
    cases Nat.decEq (col x) 0 with
    | isTrue hx =>
      have ey : y0 = b0 := col_b0 ((g.col x y0 hy0).symm.trans hx)
      have j0 : J x b0 = true := ey ▸ hy0
      refine ⟨b0, j0, ?_⟩
      have e : h b0 = b0 := col_b0 (g.col _ _ (nearly b0))
      rw [e, col_b0 hx]
      exact .refl L1 b0
    | isFalse hx =>
    have ⟨m, hm, cm⟩ := col_of hx
    let y : Pt := (newRow A (fun _ => request L y0 r) 2 [] .nil, m)
    have mark_y {q : Q} (hq : q ∈ A) : mark y q = request L y0 r q := mark_new hm hq
    have old : Same L y0 y := ⟨(g.col x y0 hy0).symm.trans (cm _ (fun e => nomatch e)), fun q m => ((mark_y (app_left _ (hS m))).trans (request_old m)).symm⟩
    have jr : J r y = true := dep _ _ _ _ (k.less fun _ => app_left _) old hy0
    refine ⟨y, dep _ _ _ _ (.refl L x) old hy0, ?_⟩
    have e : h y = r := by
      show (match first (fun z => same S y z.2) Z with
        | some z => z.1
        | none => _) = r
      cases e : first (fun z => same S y z.2) Z with
      | some z =>
        have a := (same_iff.mp (first_some e).2).2 _ (aS (first_some e).1)
        have b : mark y (avoid L z.2) = !(mark z.2 (avoid L z.2)) := (mark_y (app_left _ (aS (first_some e).1))).trans request_avoid
        have c := a.symm.trans b
        cases hm : mark z.2 (avoid L z.2) with
        | true => rw [hm] at c; cases c
        | false => rw [hm] at c; cases c
      | none =>
        show (match first (fun r => mark y (ask L r) && J r y) X with
          | some r => r
          | none => _) = r
        have m (r') (hr' : r' ∈ X) : mark y (ask L r') = decide (code r' = code r) := (mark_y (app_right _ (to_map (ask L) hr'))).trans request_ask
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

/-! ## Positions, as in PM/WithoutRed/ManyRows.lean -/
section
variable {n : Nat} {M : List (Pt × Pt)} {J : Pt → Pt → Bool}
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
theorem move (g : Good J) (h : Pos (n + n + n) M J) (own : (b0, b0) ∈ M) (x : Pt) : ∃ y, Pos n ((x, y) :: M) J := by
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
      have ci : col (x.1, i) = col (r, i) := col_same (fun e => nomatch e) fun e0 e1 => k _ own ⟨e1.symm, ⟨Nat.le_trans (e0 ▸ hi.2) (Nat.le_trans (Nat.le_of_eq (Nat.zero_add n)) (Nat.le_trans (Nat.le_add_right n n) (Nat.le_add_left _ _))), Nat.zero_le _⟩⟩
      exact dep _ _ _ _ (.refl L _) ⟨(g.col _ _ hy).symm.trans ci, fun q hq => (e q).symm.trans (mark_new (Nat.lt_succ_of_le hi.1) hq).symm⟩ hy
    · exact ⟨fun e => (k w hw ⟨e.symm, kw⟩).elim, fun e => (newRow_new (e ▸ to_map (fun z : Pt × Pt => z.2.1) hw)).elim⟩

/-- To further marks on the left there are marks on the right, and the distance stays. -/
theorem move_marks (g : Good J) (h : Pos n M J) (L1 : List Q) : ∃ (J' : Pt → Pt → Bool) (f : Pt → Pt), Good J' ∧ Pos n M J' ∧ (∀ x y, J' x y = true → J x y = true) ∧
    (∀ x y, J' x y = true → Same L1 x (f y)) ∧ ∃ L, ∀ y y', Same L y y' → f y = f y' := by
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
  refine ⟨fun x y => J x y && same L1 x (f y), f, ⟨fun x => ?_, fun y => ⟨f y, t_and (h1 y) (same_iff.mpr (.refl L1 _))⟩, fun x y j => g.col x y (and_t j).1, L0 ++ (L1 ++ L), fun x x' y y' k k' j => ?_⟩, ⟨h.ht, fun z hz m hm => ?_, h.row⟩,
    fun x y j => (and_t j).1, fun x y j => same_iff.mp (and_t j).2, L, h3⟩
  · have ⟨y, j, k⟩ := h4 x
    exact ⟨y, t_and j (same_iff.mpr k)⟩
  · refine t_and (dep _ _ _ _ (k.less fun _ => app_left _) (k'.less fun _ => app_left _) (and_t j).1) (same_iff.mpr ?_)
    rw [← h3 y y' (k'.less fun _ m => app_right _ (app_right _ m))]
    exact (k.less fun _ m => app_right _ (app_left _ m)).symm.trans (same_iff.mp (and_t j).2)
  · refine t_and (h.col z hz m hm) (same_iff.mpr ?_)
    have e : f (z.2.1, m) = (z.1.1, m) := h2 _ (to_gather (to_window hm) hz)
    rw [e]
    exact .refl L1 _
end

/-! ## No relation of this kind correlates all individuals with all but b0 -/
/-- T is fixed by a finite distance n, finitely many individuals c and finitely many marks L: it does not tell apart two pairs that are in a like position with regard to b0 and to c, if likeness includes agreement in L. -/
def Firm2 (T : Pt → Pt → Prop) : Prop := ∃ (n : Nat) (c : List Pt) (L : List Q), ∀ M J, Good J → Pos n M J → (b0, b0) ∈ M → (∀ p, p ∈ c → (p, p) ∈ M) → (∀ x x', J x x' = true → Same L x x') →
  ∀ x x' y y', (x, x') ∈ M → (y, y') ∈ M → (T x y ↔ T x' y')
theorem pos_diag (n : Nat) (c : List Pt) (L : List Q) : Pos n (diag c) (same L) where
  ht z m := by
    have ⟨p, _, e⟩ := of_map m
    subst e
    rfl
  col z m i _ := by
    have ⟨p, _, e⟩ := of_map m
    subst e
    exact same_iff.mpr (.refl L _)
  row z w m m' _ := by
    have ⟨p, _, e⟩ := of_map m
    have ⟨q, _, e'⟩ := of_map m'
    subst e
    subst e'
    exact Iff.rfl
/-- If not, there is another individual that is in the same position. -/
theorem elsewhere (n : Nat) (c : List Pt) (L : List Q) (hc : b0 ∈ c) (x y : Pt) : By n c x y ∨ ∃ y', y' ≠ y ∧ Pos n ((y, y') :: diag (x :: c)) (same L) := by
  cases look (p := fun p : Pt => y.1 = p.1 ∧ near (n + n) y.2 p.2) (fun _ => inferInstance) (x :: c) with
  | inl h =>
    have ⟨p, m, h⟩ := h
    cases m with
    | head => exact .inl (.inl h)
    | tail _ m => exact .inl (.inr ⟨p, m, h⟩)
  | inr h =>
    let r := newRow L (fun m => mark (y.1, m)) (y.2 + n + 1) (y.1 :: (x :: c).map fun p => p.1) .nil
    have new : ¬ r ∈ y.1 :: (x :: c).map fun p => p.1 := newRow_new
    refine .inr ⟨(r, y.2), fun e => new ((congrArg (fun p : Pt => p.1) e : r = y.1) ▸ .head _), (pos_diag n (x :: c) L).cons (y, (r, y.2)) rfl (fun m hm => ?_) fun w hw kw => ?_⟩
    · exact same_iff.mpr ⟨col_same (fun e => nomatch e) fun e0 e1 => h b0 (.tail _ hc) ⟨e1, ⟨Nat.le_trans (e0 ▸ hm.2) (Nat.le_trans (Nat.le_of_eq (Nat.zero_add n)) (Nat.le_trans (Nat.le_add_right n n) (Nat.le_add_left _ _))), Nat.zero_le _⟩⟩,
        fun q hq => (mark_new (W := fun m => mark (y.1, m)) (Nat.lt_succ_of_le hm.1) hq).symm⟩
    · have ⟨p, m, e⟩ := of_map hw
      subst e
      exact ⟨fun e => (h p m ⟨e, kw⟩).elim, fun e => have e : r = p.1 := e; (new (.tail _ (e ▸ to_map (fun p : Pt => p.1) m))).elim⟩
theorem no_bijection {T : Pt → Pt → Prop} (firm : ¬¬ Firm2 T) (one : ∀ {x x' y}, T x y → T x' y → x = x') (fn : ∀ {x y y'}, T x y → T x y' → y = y')
    (all : ∀ x, ¬¬ ∃ y, T x y) (onto : ∀ y, y ≠ b0 → ¬¬ ∃ x, T x y) (but : ∀ x, ¬ T x b0) : False := firm fun ⟨n, c0, L, firm⟩ => by
  let c := b0 :: c0
  have firm := fun M J g P (o : ∀ p, p ∈ c → (p, p) ∈ M) m => firm M J g P (o b0 (.head _)) (fun p h => o p (.tail _ h)) m
  -- where T goes, and where it comes from
  have in_c (x p : Pt) (h : p ∈ c) : (p, p) ∈ diag (x :: c) := to_map (fun p => (p, p)) (.tail _ h)
  have self (x : Pt) : (x, x) ∈ diag (x :: c) := to_map (fun p => (p, p)) (.head c)
  have to_ {x y : Pt} (t : T x y) : By n c x y := (elsewhere n c L (.head _) x y).elim id fun ⟨y', ne, P⟩ =>
    (ne (fn ((firm _ _ (good_same L) P (fun p h => .tail _ (in_c x p h)) (fun _ _ => same_iff.mp) x x y y' (.tail _ (self x)) (.head _)).mp t) t)).elim
  have from_ {x y : Pt} (t : T x y) : By n c y x := (elsewhere n c L (.head _) y x).elim id fun ⟨x', ne, P⟩ =>
    (ne (one ((firm _ _ (good_same L) P (fun p h => .tail _ (in_c y p h)) (fun _ _ => same_iff.mp) x x' y y (.head _) (.tail _ (self y))).mp t) t)).elim
  have ⟨B, hB⟩ := bound c
  let d := n + n
  let K := B + d
  let H := K + d + d
  -- the rows of c and that of b0, and for each of them a second row that is like it up to H and further
  let S := once (Q.nil :: c.map fun p => p.1)
  have hS := once_ok (Q.nil :: c.map fun p => p.1)
  let tw (s : Q) : Q := newRow L (fun m => mark (s, m)) (H + d + n + 1) S s
  have tw_new (s : Q) : ¬ tw s ∈ S := newRow_new
  have tw_off (s : Q) : readOff (tw s) = s := rfl
  let ot (r : Q) : Q := match first (fun s => decide (s = r)) S with
    | some _ => tw r
    | none => readOff r
  have ot_in {r : Q} (h : r ∈ S) : ot r = tw r := by
    show (match first (fun s => decide (s = r)) S with
      | some _ => tw r
      | none => readOff r) = tw r
    cases e : first (fun s => decide (s = r)) S with
    | some _ => rfl
    | none => exact (nomatch (first_none e r h).symm.trans (decide_eq_true rfl))
  have ot_out {r : Q} (h : ¬ r ∈ S) : ot r = readOff r := by
    show (match first (fun s => decide (s = r)) S with
      | some _ => tw r
      | none => readOff r) = readOff r
    cases e : first (fun s => decide (s = r)) S with
    | some s => exact (h (of_decide_eq_true (first_some e).2 ▸ (first_some e).1)).elim
    | none => rfl
  have ot_tw (s : Q) : ot (tw s) = s := ot_out (tw_new s)
  have cS {p : Pt} (h : p ∈ c) : p.1 ∈ S := hS.2 _ (.tail _ (to_map (fun p : Pt => p.1) h))
  let R := S ++ S.map tw
  let L0 := block (H + 1) R
  let σ (x : Pt) : Pt := (ot x.1, x.2)
  have ot_R {r : Q} (h : r ∈ R) : ot r ∈ R ∧ ot (ot r) = r ∧ ot r ≠ r := (mem_app h).elim
    (fun h => by
      rw [ot_in h]
      exact ⟨app_right _ (to_map tw h), ot_tw r, fun e => tw_new r (e.symm ▸ h)⟩)
    fun h => by
      have ⟨s, hs, e⟩ := of_map h
      subst e
      rw [ot_tw s]
      exact ⟨app_left _ hs, ot_in hs, fun e => tw_new s (e ▸ hs)⟩
  -- further out than K, T does not tell a row from the second row
  have far {s : Q} (hs : s ∈ S) {i j : Nat} (hi : K < i) (hj : K < j) (hi' : i ≤ H + d) (hj' : j ≤ H + d) : T (s, i) (s, j) ↔ T (tw s, i) (tw s, j) := by
    have col {k : Nat} (hK : K < k) (hk : k ≤ H + d) (m : Nat) (hm : near n m k) : same L (s, m) (tw s, m) = true :=
      same_iff.mpr ⟨col_same (fun e => nomatch e) fun e0 _ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hK (Nat.le_trans (e0 ▸ hm.2) (Nat.le_trans (Nat.le_of_eq (Nat.zero_add n)) (Nat.le_trans (Nat.le_add_right n n) (Nat.le_add_left _ _))))),
        fun q hq => (mark_new (W := fun m => mark (s, m)) (Nat.lt_succ_of_le (Nat.le_trans hm.1 (Nat.add_le_add_right hk n))) hq).symm⟩
    have away {k : Nat} (hk : K < k) {w : Pt × Pt} (hw : w ∈ diag c) (kw : near (n + n) k w.1.2) : False := by
      have ⟨p, m, e⟩ := of_map hw
      subst e
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hk (Nat.le_trans kw.1 (Nat.add_le_add_right (hB p m) d)))
    have P := ((pos_diag n c L).cons ((s, j), (tw s, j)) rfl (col hj hj') fun w hw kw => (away hj hw kw).elim).cons ((s, i), (tw s, i)) rfl (col hi hi') fun w hw kw => by
      cases hw with
      | head => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | tail _ hw => exact (away hi hw kw).elim
    exact firm _ _ (good_same L) P (fun p h => .tail _ (.tail _ (to_map (fun p => (p, p)) h))) (fun _ _ => same_iff.mp) _ _ _ _ (.head _) (.tail _ (.head _))
  have far_ot {r : Q} (hr : r ∈ R) {i j : Nat} (hi : K < i) (hj : K < j) (hi' : i ≤ H + d) (hj' : j ≤ H + d) (t : T (r, i) (r, j)) : T (ot r, i) (ot r, j) := (mem_app hr).elim
    (fun h => by
      rw [ot_in h]
      exact (far h hi hj hi' hj').mp t)
    fun h => by
      have ⟨s, hs, e⟩ := of_map h
      subst e
      rw [ot_tw s]
      exact (far hs hi hj hi' hj').mpr t
  have KH : K ≤ H := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have inL {y : Pt} (hr : y.1 ∈ R) (h : y.2 ≤ H) (ne : y ≠ b0) : y ∈ del b0 L0 := mem_del ne (to_block hr (Nat.lt_succ_of_le h))
  have paired : Paired T σ (fun x => x.1 ∈ R) (del b0 L0) := by
    refine ⟨fun y h => onto y fun e => ?_, fun x y h t => ?_⟩
    · exact (dist_block (H + 1) (hS.1.app (hS.1.map (g := readOff) tw_off) fun a h k => have ⟨s, _, e⟩ := of_map k; tw_new s (e ▸ h))).not_mem_del (e ▸ h)
    · have hy := of_block (mem_of_del h)
      have hx : x.1 ∈ R := (from_ t).elim (fun h => h.1.symm ▸ hy.1) fun ⟨p, m, h⟩ => h.1.symm ▸ app_left _ (cS m)
      refine ⟨hx, fun k => ?_⟩
      -- not far out: what T takes the other one to is still in the block
      have low (hl : x.2 ≤ K + d) : False := all (σ x) fun ⟨y', t'⟩ => k ⟨y', inL ((to_ t').elim (fun h => h.1.symm ▸ (ot_R hx).1) fun ⟨p, m, h⟩ => h.1.symm ▸ app_left _ (cS m))
        ((to_ t').elim (fun h => Nat.le_trans h.2.1 (Nat.add_le_add_right hl d)) fun ⟨p, m, h⟩ => Nat.le_trans h.2.1 (Nat.le_trans (Nat.add_le_add_right (hB p m) d) KH)) fun e => but _ (e ▸ t'), t'⟩
      cases Nat.lt_or_ge K x.2 with
      | inr h => exact low (Nat.le_trans h (Nat.le_add_right _ _))
      | inl h1 =>
        exact (from_ t).elim (fun h => match Nat.lt_or_ge K y.2 with
          | .inr h2 => low (Nat.le_trans h.2.1 (Nat.add_le_add_right h2 d))
          | .inl h2 => by
            have hH : y.2 ≤ H := Nat.le_of_lt_succ hy.2
            have t : T (x.1, x.2) (x.1, y.2) := (congrArg (fun r => (r, y.2)) h.1.symm : (y.1, y.2) = (x.1, y.2)) ▸ t
            exact k ⟨(ot x.1, y.2), inL (ot_R hx).1 hH fun e => Nat.not_lt_zero _ ((congrArg (fun p : Pt => p.2) e : y.2 = 0) ▸ h2),
              far_ot hx h1 h2 (Nat.le_trans h.2.1 (Nat.add_le_add_right hH d)) (Nat.le_trans hH (Nat.le_add_right _ _)) t⟩)
          fun ⟨p, m, h⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 (Nat.le_trans h.2.1 (Nat.add_le_add_right (hB p m) d)))
  have nil_S : Q.nil ∈ S := hS.2 _ (.head _)
  have len : (del b0 L0).length + 1 = (block (H + 1) S).length + (block (H + 1) S).length := by
    refine (length_del (to_block (x := b0) (app_left _ nil_S) (Nat.succ_pos _))).trans ?_
    show (gather (below (H + 1)) (S ++ S.map tw)).length = _
    rw [gather_app, length_app]
    exact congrArg (_ + ·) (length_block (H + 1) tw S)
  have dist : Dist L0 := dist_block (H + 1) (hS.1.app (hS.1.map (g := readOff) tw_off) fun a h k => have ⟨s, _, e⟩ := of_map k; tw_new s (e ▸ h))
  have ne : b0 ∈ block (H + 1) S := to_block (x := b0) nil_S (Nat.succ_pos _)
  cases e : block (H + 1) S with
  | nil => rw [e] at ne; cases ne
  | cons a l =>
    rw [e] at len
    exact not_odd (T := T) (σ := σ) (D := fun x => x.1 ∈ R) (fun x hx => ⟨congrArg (fun r => (r, x.2)) (ot_R hx).2.1, fun h => (ot_R hx).2.2 (congrArg (fun p : Pt => p.1) h)⟩) @one @fn l.length _
      (Nat.succ.inj (len.trans (Nat.add_succ _ _) |>.trans (congrArg Nat.succ (Nat.succ_add _ _)))) dist.del paired
end Coloured
end ManyRows
end WithoutRed
end PM

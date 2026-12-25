import PM.WithoutRed.ManyRows
/-!
  A relation between the individuals of PM/WithoutRed/ManyRows.lean that does not tell apart what is in a like position (`Firm2`) does not correlate all the individuals one to one with all but one (`no_bijection`). Nothing here speaks of formulas or of PM.

  The reason is a count, as in PM/WithoutRed/TwoRows.lean. Such a relation T depends on a distance n, on finitely many individuals and on finitely many marks. If T takes x to y, then y is near x in its row, or near one of those individuals, and the same of x
  and y the other way about (`By`): otherwise y could be exchanged for another individual, and T would not be one-one. Give to each of the finitely many rows of those individuals, and to the row of the one left out, b0, a second row that has the same marks up to a great number. Further
  out than those individuals T does not tell a row from its second. So, if L is all that is in these rows up to a great number, but without b0, then the individuals that T takes to members of L come in pairs, and L would be even in number. It is odd.
-/
namespace PM
namespace WithoutRed
namespace ManyRows
/-! ## A count, in pairs -/
section
variable {α : Type} [DecidableEq α]
/-- no two members of the list are the same -/
def Dist : List α → Prop
  | [] => True
  | z :: L => ¬ z ∈ L ∧ Dist L
/-- L without the first y in it -/
def del (y : α) : List α → List α
  | [] => []
  | z :: L => match decEq z y with
    | .isTrue _ => L
    | .isFalse _ => z :: del y L
theorem length_del {y : α} : {L : List α} → y ∈ L → (del y L).length + 1 = L.length
  | z :: L, h => by
    unfold del
    cases decEq z y with
    | isTrue _ => rfl
    | isFalse k => cases h with
      | head => exact (k rfl).elim
      | tail _ h => exact congrArg (· + 1) (length_del h)
theorem mem_of_del {y x : α} : {L : List α} → x ∈ del y L → x ∈ L
  | z :: L, h => by
    unfold del at h
    revert h
    cases decEq z y with
    | isTrue _ => exact fun h => .tail _ h
    | isFalse k =>
      intro h
      cases (h : x ∈ z :: del y L) with
      | head => exact .head _
      | tail _ h => exact .tail _ (mem_of_del h)
theorem mem_del {y x : α} (n : x ≠ y) : {L : List α} → x ∈ L → x ∈ del y L
  | z :: L, h => by
    unfold del
    cases decEq z y with
    | isTrue k => cases h with
      | head => exact (n k).elim
      | tail _ h => exact h
    | isFalse k => cases h with
      | head => exact .head _
      | tail _ h => exact .tail _ (mem_del n h)
theorem Dist.del {y : α} : {L : List α} → Dist L → Dist (del y L)
  | [], _ => trivial
  | z :: L, h => by
    unfold ManyRows.del
    cases decEq z y with
    | isTrue _ => exact h.2
    | isFalse _ => exact ⟨fun k => h.1 (mem_of_del k), h.2.del⟩
theorem Dist.not_mem_del {y : α} : {L : List α} → Dist L → ¬ y ∈ ManyRows.del y L
  | [], _ => fun h => (nomatch h)
  | z :: L, h => by
    unfold ManyRows.del
    cases decEq z y with
    | isTrue k => exact k ▸ h.1
    | isFalse k =>
      intro m
      cases (m : y ∈ z :: ManyRows.del y L) with
      | head => exact k rfl
      | tail _ m => exact h.2.not_mem_del m
variable {T : α → α → Prop} {σ : α → α} {D : α → Prop}
/-- T takes something to each member of the list; and if x to a member, then x is one of D, and σx is taken to a member too. -/
def Paired (T : α → α → Prop) (σ : α → α) (D : α → Prop) (L : List α) : Prop := (∀ y, y ∈ L → ¬¬ ∃ x, T x y) ∧ ∀ x y, y ∈ L → T x y → D x ∧ ¬¬ ∃ y', y' ∈ L ∧ T (σ x) y'
section
variable (hσ : ∀ x, D x → σ (σ x) = x ∧ σ x ≠ x) (one : ∀ {x x' y}, T x y → T x' y → x = x') (fn : ∀ {x y y'}, T x y → T x y' → y = y')
include hσ one fn
/-- Then its members can be taken away two at a time, if T is one-one and σ puts all of D in pairs. -/
theorem Paired.two_less {y : α} {L : List α} (nd : Dist (y :: L)) (h : Paired T σ D (y :: L)) : ¬¬ ∃ y', y' ∈ L ∧ Paired T σ D (del y' L) := fun c => h.1 y (.head _) fun ⟨x, t⟩ => (h.2 x y (.head _) t).2 fun ⟨y', m, t'⟩ => by
  have dx := (h.2 x y (.head _) t).1
  have ne : y' ≠ y := fun e => (hσ x dx).2 (one t' (e ▸ t))
  have m : y' ∈ L := by
    cases m with
    | head => exact (ne rfl).elim
    | tail _ m => exact m
  refine c ⟨y', m, fun z k => h.1 z (.tail _ (mem_of_del k)), fun u z k t₁ => ⟨(h.2 u z (.tail _ (mem_of_del k)) t₁).1, fun c => ?_⟩⟩
  have du := (h.2 u z (.tail _ (mem_of_del k)) t₁).1
  refine (h.2 u z (.tail _ (mem_of_del k)) t₁).2 fun ⟨z', k', t₂⟩ => c ⟨z', mem_del ?_ ?_, t₂⟩
  · intro e
    have e₁ : u = x := (hσ u du).1.symm.trans ((congrArg σ (one t₂ (e ▸ t'))).trans (hσ x dx).1)
    have e₂ : z = y := fn t₁ (e₁ ▸ t)
    exact nd.1 (e₂ ▸ mem_of_del k)
  · cases k' with
    | head =>
      have e₁ : u = σ x := (hσ u du).1.symm.trans (congrArg σ (one t₂ t))
      have e₂ : z = y' := fn t₁ (e₁ ▸ t')
      exact (nd.2.not_mem_del (e₂ ▸ k)).elim
    | tail _ k' => exact k'
/-- So they are not odd in number. -/
theorem not_odd : ∀ (j : Nat) (L : List α), L.length = j + j + 1 → Dist L → Paired T σ D L → False
  | _, [], h, _, _ => nomatch h
  | 0, _ :: [], _, nd, k => Paired.two_less hσ @one @fn nd k fun ⟨_, m, _⟩ => nomatch m
  | 0, _ :: _ :: _, h, _, _ => nomatch Nat.succ.inj h
  | j + 1, _ :: L, h, nd, k => Paired.two_less hσ @one @fn nd k fun ⟨y', m, k⟩ =>
    have h : L.length = j + j + 1 + 1 := (Nat.succ.inj h).trans (congrArg Nat.succ (Nat.succ_add j j))
    not_odd j (del y' L) (Nat.succ.inj ((length_del m).trans h)) nd.2.del k
end
/-! Lists without repetitions -/
omit [DecidableEq α] in
theorem Dist.app : {l m : List α} → Dist l → Dist m → (∀ a, a ∈ l → ¬ a ∈ m) → Dist (l ++ m)
  | [], _, _, h, _ => h
  | a :: _, _, h, k, d => ⟨fun i => (mem_app i).elim h.1 (d a (.head _)), Dist.app h.2 k fun b i => d b (.tail _ i)⟩
omit [DecidableEq α] in
theorem Dist.map {β : Type} {f : α → β} {g : β → α} (e : ∀ a, g (f a) = a) : {l : List α} → Dist l → Dist (l.map f)
  | [], _ => trivial
  | a :: _, h => ⟨fun i => have ⟨b, m, k⟩ := of_map i; h.1 (((e a).symm.trans ((congrArg g k).trans (e b))) ▸ m), Dist.map e h.2⟩
def once : List α → List α
  | [] => []
  | a :: l => match first (fun b => decide (b = a)) (once l) with
    | some _ => once l
    | none => a :: once l
theorem once_ok : (l : List α) → Dist (once l) ∧ ∀ a, a ∈ l → a ∈ once l
  | [] => ⟨trivial, fun _ h => (nomatch h)⟩
  | a :: l => by
    have ⟨h, k⟩ := once_ok l
    show Dist (match first (fun b => decide (b = a)) (once l) with
      | some _ => once l
      | none => a :: once l) ∧ ∀ b, b ∈ a :: l → b ∈ (match first (fun b => decide (b = a)) (once l) with
      | some _ => once l
      | none => a :: once l)
    cases e : first (fun b => decide (b = a)) (once l) with
    | some c => exact ⟨h, fun b m => by
        cases m with
        | head => exact of_decide_eq_true (first_some e).2 ▸ (first_some e).1
        | tail _ m => exact k b m⟩
    | none => exact ⟨⟨fun m => (nomatch (first_none e a m).symm.trans (decide_eq_true rfl)), h⟩, fun b m => by
        cases m with
        | head => exact .head _
        | tail _ m => exact .tail _ (k b m)⟩
omit [DecidableEq α] in
theorem length_app : (l m : List α) → (l ++ m).length = l.length + m.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: l, m => (congrArg Nat.succ (length_app l m)).trans (Nat.succ_add _ _).symm
end
theorem gather_app {α β : Type} (f : α → List β) : (l m : List α) → gather f (l ++ m) = gather f l ++ gather f m
  | [], _ => rfl
  | a :: l, m => (congrArg (f a ++ ·) (gather_app f l m)).trans (app_assoc _ _ _).symm
where app_assoc : (l m k : List β) → (l ++ m) ++ k = l ++ (m ++ k)
  | [], _, _ => rfl
  | b :: l, m, k => congrArg (b :: ·) (app_assoc l m k)

/-! ## The individuals of finitely many rows up to a number -/
def below (l : Nat) (s : Q) : List Pt := upto (fun m => [(s, m)]) l
theorem to_below {l m : Nat} {s : Q} (h : m < l) : (s, m) ∈ below l s := to_upto (f := fun m => [(s, m)]) (.head _) h
theorem of_below {l : Nat} {s : Q} {x : Pt} (h : x ∈ below l s) : x.1 = s ∧ x.2 < l := by
  have ⟨m, k, h⟩ := of_upto h
  cases h with
  | head => exact ⟨rfl, k⟩
  | tail _ h => cases h
theorem dist_below (s : Q) : (l : Nat) → Dist (below l s)
  | 0 => trivial
  | l + 1 => ⟨fun h => Nat.lt_irrefl _ (of_below (x := (s, l)) h).2, dist_below s l⟩
theorem length_below (s s' : Q) : (l : Nat) → (below l s).length = (below l s').length
  | 0 => rfl
  | l + 1 => congrArg Nat.succ (length_below s s' l)
def block (l : Nat) (R : List Q) : List Pt := gather (below l) R
theorem to_block {l : Nat} {R : List Q} {x : Pt} (h : x.1 ∈ R) (k : x.2 < l) : x ∈ block l R := to_gather (a := x.1) (to_below k) h
theorem of_block {l : Nat} {R : List Q} {x : Pt} (h : x ∈ block l R) : x.1 ∈ R ∧ x.2 < l := have ⟨_, m, h⟩ := of_gather h; ⟨(of_below h).1 ▸ m, (of_below h).2⟩
theorem dist_block (l : Nat) : {R : List Q} → Dist R → Dist (block l R)
  | [], _ => trivial
  | s :: _, h => (dist_below s l).app (dist_block l h.2) fun _ i k => h.1 ((of_below i).1 ▸ (of_block k).1)
theorem length_block (l : Nat) (f : Q → Q) : (R : List Q) → (block l (R.map f)).length = (block l R).length
  | [] => rfl
  | s :: R => (length_app _ _).trans ((congrArg (· + _) (length_below (f s) s l)).trans ((congrArg (_ + ·) (length_block l f R)).trans (length_app _ _).symm))

/-! ## No relation of this kind correlates all individuals with all but one -/
/-- the individual that is left out: the first of the row `nil` -/
def b0 : Pt := (.nil, 0)
/-- T is fixed by a finite distance n, finitely many individuals c and finitely many marks L: it does not tell apart two pairs that are in a like position with regard to c, if likeness includes agreement in L. -/
def Firm2 (T : Pt → Pt → Prop) : Prop := ∃ (n : Nat) (c : List Pt) (L : List Q), ∀ M J, Good J → Pos n M J → (∀ p, p ∈ c → (p, p) ∈ M) → (∀ x x', J x x' = true → Agree L x x') →
  ∀ x x' y y', (x, x') ∈ M → (y, y') ∈ M → (T x y ↔ T x' y')
/-- the pairs (p, p) -/
def diag (c : List Pt) : List (Pt × Pt) := c.map fun p => (p, p)
theorem pos_diag (n : Nat) (c : List Pt) (L : List Q) : Pos n (diag c) (agree L) where
  ht z m := by
    have ⟨p, _, e⟩ := of_map m
    subst e
    rfl
  col z m i _ := by
    have ⟨p, _, e⟩ := of_map m
    subst e
    exact agree_iff.mpr (.refl L _)
  row z w m m' _ := by
    have ⟨p, _, e⟩ := of_map m
    have ⟨q, _, e'⟩ := of_map m'
    subst e
    subst e'
    exact Iff.rfl
/-- y is in the row of x and near to it, or in the row of one of c and near to that. -/
def By (n : Nat) (c : List Pt) (x y : Pt) : Prop := (y.1 = x.1 ∧ near (n + n) y.2 x.2) ∨ ∃ p, p ∈ c ∧ y.1 = p.1 ∧ near (n + n) y.2 p.2
/-- If not, there is another individual that is in the same position. -/
theorem elsewhere (n : Nat) (c : List Pt) (L : List Q) (x y : Pt) : By n c x y ∨ ∃ y', y' ≠ y ∧ Pos n ((y, y') :: diag (x :: c)) (agree L) := by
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
    · exact agree_iff.mpr fun q hq => (mark_new (W := fun m => mark (y.1, m)) (Nat.lt_succ_of_le hm.1) hq).symm
    · have ⟨p, m, e⟩ := of_map hw
      subst e
      exact ⟨fun e => (h p m ⟨e, kw⟩).elim, fun e => have e : r = p.1 := e; (new (.tail _ (e ▸ to_map (fun p : Pt => p.1) m))).elim⟩
theorem bound : ∀ c : List Pt, ∃ B, ∀ p, p ∈ c → p.2 ≤ B
  | [] => ⟨0, fun _ h => (nomatch h)⟩
  | a :: c => have ⟨B, h⟩ := bound c; ⟨a.2 + B, fun p m => by
    cases m with
    | head => exact Nat.le_add_right _ _
    | tail _ m => exact Nat.le_trans (h p m) (Nat.le_add_left _ _)⟩
theorem no_bijection {T : Pt → Pt → Prop} (firm : ¬¬ Firm2 T) (one : ∀ {x x' y}, T x y → T x' y → x = x') (fn : ∀ {x y y'}, T x y → T x y' → y = y')
    (all : ∀ x, ¬¬ ∃ y, T x y) (onto : ∀ y, y ≠ b0 → ¬¬ ∃ x, T x y) (but : ∀ x, ¬ T x b0) : False := firm fun ⟨n, c, L, firm⟩ => by
  -- where T goes, and where it comes from
  have in_c (x p : Pt) (h : p ∈ c) : (p, p) ∈ diag (x :: c) := to_map (fun p => (p, p)) (.tail _ h)
  have self (x : Pt) : (x, x) ∈ diag (x :: c) := to_map (fun p => (p, p)) (.head c)
  have to_ {x y : Pt} (t : T x y) : By n c x y := (elsewhere n c L x y).elim id fun ⟨y', ne, P⟩ =>
    (ne (fn ((firm _ _ (good_agree L) P (fun p h => .tail _ (in_c x p h)) (fun _ _ => agree_iff.mp) x x y y' (.tail _ (self x)) (.head _)).mp t) t)).elim
  have from_ {x y : Pt} (t : T x y) : By n c y x := (elsewhere n c L y x).elim id fun ⟨x', ne, P⟩ =>
    (ne (one ((firm _ _ (good_agree L) P (fun p h => .tail _ (in_c y p h)) (fun _ _ => agree_iff.mp) x x' y y (.head _) (.tail _ (self y))).mp t) t)).elim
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
    have col {k : Nat} (hk : k ≤ H + d) (m : Nat) (hm : near n m k) : agree L (s, m) (tw s, m) = true :=
      agree_iff.mpr fun q hq => (mark_new (W := fun m => mark (s, m)) (Nat.lt_succ_of_le (Nat.le_trans hm.1 (Nat.add_le_add_right hk n))) hq).symm
    have away {k : Nat} (hk : K < k) {w : Pt × Pt} (hw : w ∈ diag c) (kw : near (n + n) k w.1.2) : False := by
      have ⟨p, m, e⟩ := of_map hw
      subst e
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hk (Nat.le_trans kw.1 (Nat.add_le_add_right (hB p m) d)))
    have P := ((pos_diag n c L).cons ((s, j), (tw s, j)) rfl (col hj') fun w hw kw => (away hj hw kw).elim).cons ((s, i), (tw s, i)) rfl (col hi') fun w hw kw => by
      cases hw with
      | head => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | tail _ hw => exact (away hi hw kw).elim
    exact firm _ _ (good_agree L) P (fun p h => .tail _ (.tail _ (to_map (fun p => (p, p)) h))) (fun _ _ => agree_iff.mp) _ _ _ _ (.head _) (.tail _ (.head _))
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
end ManyRows
end WithoutRed
end PM

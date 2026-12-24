import PM.WithoutRed.FirstOrderStruct
/-!
  ✱37·5 and ✱37·352 where classes and relations of individuals may stand for arguments (docs/REDUCIBILITY_MAP_RELATIONS.md).

  In the structure of PM/WithoutRed/FirstOrderStruct.lean let P be the relation of the members of one pair to each other and to themselves, and κ the class of the classes β that have at
  most one member of each pair. P_∈ and κ are given there, but P‘‘‘κ is not. For a first-order formula has the same value for the class of all individuals in certain pairs, finite in
  number but enough of them, and for a class that lacks only finitely many pairs. The first is P‘‘β for a β that has one member of each of these pairs. The second is not: a β
  that a first-order formula defines has both members or neither of all but finitely many pairs. So the hypotheses of the two propositions can be true, while P‘‘‘κ, of which their
  conclusions speak, is not given.
-/
namespace PM
namespace WithoutRed
open QF
namespace FirstOrder
open Far (Eqv)
theorem lt_eq {n m k : Nat} (e : n = m) (h : m < k) : n < k := e ▸ h
/-! ## Lists of numbers -/
def In : Nat → List Nat → Prop
  | _, [] => False
  | m, k :: K => m = k ∨ In m K
theorem in_or (m : Nat) : (K : List Nat) → In m K ∨ ¬ In m K
  | [] => .inr id
  | k :: K => match Nat.decEq m k, in_or m K with
    | .isTrue e, _ => .inl (.inl e)
    | .isFalse _, .inl h => .inl (.inr h)
    | .isFalse n, .inr h => .inr fun | .inl e => n e | .inr k => h k
def rem (x : Nat) : List Nat → List Nat
  | [] => []
  | k :: K => match Nat.decEq x k with
    | .isTrue _ => K
    | .isFalse _ => k :: rem x K
theorem rem_length (x : Nat) : (K : List Nat) → In x K → (rem x K).length + 1 = K.length
  | k :: K, h => by
    unfold rem
    cases Nat.decEq x k with
    | isTrue _ => rfl
    | isFalse n => exact congrArg (· + 1) (rem_length x K (h.resolve_left n))
theorem in_rem {x y : Nat} (n : y ≠ x) : (K : List Nat) → In y K → In y (rem x K)
  | k :: K, h => by
    unfold rem
    cases Nat.decEq x k with
    | isTrue e => exact h.resolve_left fun e' => n (e'.trans e.symm)
    | isFalse _ => exact h.imp id (in_rem n K)
/-- Among N numbers from b on there is one that is not in a list of fewer. -/
theorem pigeon (b : Nat) : (N : Nat) → (K : List Nat) → K.length < N → ∃ m, b ≤ m ∧ m < b + N ∧ ¬ In m K
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | N + 1, K, h => (in_or (b + N) K).elim (fun k =>
      have ⟨m, h1, h2, h3⟩ := pigeon b N (rem (b + N) K) (Nat.lt_of_succ_lt_succ (lt_eq (rem_length _ K k) h))
      ⟨m, h1, Nat.lt_succ_of_lt h2, fun k => h3 (in_rem (fun e => Nat.lt_irrefl m (Nat.lt_of_lt_of_eq h2 e.symm)) K k)⟩)
    fun k => ⟨b + N, Nat.le_add_right b N, Nat.lt_succ_self _, k⟩

/-! ## Correspondences of the individuals that keep the pairs -/
set_option genInjectivity false in
/-- a correspondence of the individuals with themselves that takes pairs into pairs, and its converse -/
structure Auto where
  f : I → I
  g : I → I
  gf : ∀ z, g (f z) = z
  fg : ∀ z, f (g z) = z
  sim : ∀ z w, z.1 = w.1 → (f z).1 = (f w).1
  sim' : ∀ z w, z.1 = w.1 → (g z).1 = (g w).1
def Auto.inv (π : Auto) : Auto := ⟨π.g, π.f, π.fg, π.gf, π.sim', π.sim⟩
def Auto.at_ (π : Auto) (m : Nat) : Nat := (π.f (m, false)).1
theorem Auto.at_eq (π : Auto) (z : I) : (π.f z).1 = π.at_ z.1 := π.sim z (z.1, false) rfl
theorem Auto.inv_at (π : Auto) (m : Nat) : π.inv.at_ (π.at_ m) = m := (π.inv.at_eq (π.f (m, false))).symm.trans (congrArg Prod.fst (π.gf (m, false)))
theorem Auto.at_inj (π : Auto) {m n : Nat} (h : π.at_ m = π.at_ n) : m = n := (π.inv_at m).symm.trans ((congrArg π.inv.at_ h).trans (π.inv_at n))
def Auto.one : Auto := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ h => h, fun _ _ h => h⟩
/-- a and b exchanged -/
def sn (a b m : Nat) : Nat := match Nat.decEq m a, Nat.decEq m b with
  | .isTrue _, _ => b
  | .isFalse _, .isTrue _ => a
  | .isFalse _, .isFalse _ => m
theorem sn_a (a b : Nat) : sn a b a = b := by
  unfold sn
  cases Nat.decEq a a with
  | isTrue _ => rfl
  | isFalse n => exact (n rfl).elim
theorem sn_b (a b : Nat) : sn a b b = a := by
  unfold sn
  cases Nat.decEq b a with
  | isTrue e => exact e
  | isFalse _ => cases Nat.decEq b b with
    | isTrue _ => rfl
    | isFalse n => exact (n rfl).elim
theorem sn_ne {a b m : Nat} (h : m ≠ a) (k : m ≠ b) : sn a b m = m := by
  unfold sn
  cases Nat.decEq m a with
  | isTrue e => exact (h e).elim
  | isFalse _ => cases Nat.decEq m b with
    | isTrue e => exact (k e).elim
    | isFalse _ => rfl
theorem sn_sn (a b m : Nat) : sn a b (sn a b m) = m := match Nat.decEq m a, Nat.decEq m b with
  | .isTrue e, _ => e ▸ (congrArg (sn a b) (sn_a a b)).trans (sn_b a b)
  | .isFalse _, .isTrue e => e ▸ (congrArg (sn a b) (sn_b a b)).trans (sn_a a b)
  | .isFalse h, .isFalse k => (congrArg (sn a b) (sn_ne h k)).trans (sn_ne h k)
def sw (a b : Nat) (z : I) : I := (sn a b z.1, z.2)
theorem sw_sw (a b : Nat) (z : I) : sw a b (sw a b z) = z := congrArg (fun m => (m, z.2)) (sn_sn a b z.1)
theorem sw_ne {a b : Nat} {z : I} (h : z.1 ≠ a) (k : z.1 ≠ b) : sw a b z = z := congrArg (fun m => (m, z.2)) (sn_ne h k)
def Auto.swap (π : Auto) (a b : Nat) : Auto := ⟨fun z => sw a b (π.f z), fun z => π.g (sw a b z), fun z => (congrArg π.g (sw_sw a b _)).trans (π.gf z),
  fun z => (congrArg (sw a b) (π.fg _)).trans (sw_sw a b z), fun z w h => congrArg (sn a b) (π.sim z w h), fun _ _ h => π.sim' _ _ (congrArg (sn a b) h)⟩
/-- the two members of the pair m exchanged -/
def fl (m : Nat) (z : I) : I := match Nat.decEq z.1 m with
  | .isTrue _ => (z.1, !z.2)
  | .isFalse _ => z
theorem fl_fst (m : Nat) (z : I) : (fl m z).1 = z.1 := by
  unfold fl
  cases Nat.decEq z.1 m <;> rfl
theorem fl_at {m : Nat} {z : I} (h : z.1 = m) : fl m z = (z.1, !z.2) := by
  unfold fl
  cases Nat.decEq z.1 m with
  | isTrue _ => rfl
  | isFalse n => exact (n h).elim
theorem fl_ne {m : Nat} {z : I} (h : z.1 ≠ m) : fl m z = z := by
  unfold fl
  cases Nat.decEq z.1 m with
  | isTrue e => exact (h e).elim
  | isFalse _ => rfl
theorem fl_fl (m : Nat) (z : I) : fl m (fl m z) = z := match Nat.decEq z.1 m with
  | .isTrue e => (fl_at ((fl_fst m z).trans e)).trans ((congrArg (fun w : I => (w.1, !w.2)) (fl_at e)).trans (match z with | (_, true) => rfl | (_, false) => rfl))
  | .isFalse n => (congrArg (fl m) (fl_ne n)).trans (fl_ne n)
def Auto.flip (m : Nat) : Auto := ⟨fl m, fl m, fl_fl m, fl_fl m, fun z w h => (fl_fst m z).trans (h.trans (fl_fst m w).symm), fun z w h => (fl_fst m z).trans (h.trans (fl_fst m w).symm)⟩

/-! ## What a first-order formula does not tell apart -/
/-- From b on there are pairs in A, and pairs outside of it, that are not in a list of fewer than N. -/
def Room (b N : Nat) (A : Nat → Prop) : Prop := ∀ K : List Nat, K.length < N → (∃ m, b ≤ m ∧ A m ∧ ¬ In m K) ∧ ∃ m, b ≤ m ∧ ¬ A m ∧ ¬ In m K
/-- π leaves the pairs before b alone, and takes those of L that are in A to pairs in A'. -/
structure Rel (b N : Nat) (A A' : Nat → Prop) (L : List Nat) (π : Auto) : Prop where
  low : ∀ z : I, z.1 < b → π.f z = z
  out : ∀ m, m < b → ¬ A m ∧ ¬ A' m
  on : ∀ m, In m L → Eqv (A m) (A' (π.at_ m))
  room : Room b N A
  room' : Room b N A'
/-- ρ' comes from ρ by π; an individual is in one of the pairs of L, or before b; and a class has no members, or it consists of the pairs in A, and of those in A' in ρ'. -/
def Link (b : Nat) (A A' : Nat → Prop) (L : List Nat) (π : Auto) (ρ ρ' : Rv) : Prop := ρ'.p = π.f ρ.p ∧ (In ρ.p.1 L ∨ ρ.p.1 < b) ∧
  (((∀ z, ¬ ρ.u z) ∧ ∀ z, ¬ ρ'.u z) ∨ (∀ z, Eqv (ρ.u z) (A z.1)) ∧ ∀ z, Eqv (ρ'.u z) (A' z.1)) ∧ (∀ z w, ¬ ρ.w z w) ∧ ∀ z w, ¬ ρ'.w z w
theorem in_eq {m k : Nat} {L : List Nat} (e : m = k) (h : In m L) : In k L := e ▸ h
theorem on_eq {P : Prop} {B : Nat → Prop} {x y : Nat} (e : x = y) (h : Eqv P (B y)) : Eqv P (B x) := e ▸ h
theorem in_map {f : Nat → Nat} {m : Nat} : (L : List Nat) → In m L → In (f m) (L.map f)
  | _ :: L, h => h.imp (congrArg f) (in_map L)
theorem of_in_map {f : Nat → Nat} {m : Nat} : (L : List Nat) → In m (L.map f) → ∃ k, In k L ∧ m = f k
  | k :: L, h => h.elim (fun e => ⟨k, .inl rfl, e⟩) fun h => have ⟨k, h1, h2⟩ := of_in_map L h; ⟨k, .inr h1, h2⟩
theorem map_len (f : Nat → Nat) : (L : List Nat) → (L.map f).length = L.length
  | [] => rfl
  | _ :: L => congrArg (· + 1) (map_len f L)
section
variable {b N : Nat} {A A' : Nat → Prop} {L : List Nat} {π : Auto}
theorem Rel.inv (h : Rel b N A A' L π) : Rel b N A' A (L.map π.at_) π.inv :=
  ⟨fun z k => (congrArg π.g (h.low z k)).symm.trans (π.gf z), fun m k => (h.out m k).symm, fun _ k => have ⟨x, hx, e⟩ := of_in_map L k
    e ▸ (π.inv_at x).symm ▸ (h.on x hx).symm, h.room', h.room⟩
theorem Link.inv (h : Rel b N A A' L π) {ρ ρ' : Rv} (k : Link b A A' L π ρ ρ') : Link b A' A (L.map π.at_) π.inv ρ' ρ :=
  ⟨(π.gf ρ.p).symm.trans (congrArg π.g k.1.symm), k.2.1.imp (fun i => (congrArg Prod.fst k.1).trans (π.at_eq ρ.p) ▸ in_map L i) fun i => (k.1.trans (h.low _ i)).symm ▸ i,
    k.2.2.1.imp And.symm And.symm, k.2.2.2.symm⟩
theorem Rel.high (h : Rel b N A A' L π) {m : Nat} (k : b ≤ m) : b ≤ π.at_ m := Nat.not_lt.mp fun l =>
  have e : (π.f (π.at_ m, false)).1 = (π.at_ m, false).1 := congrArg Prod.fst (h.low (π.at_ m, false) l)
  Nat.not_lt.mpr k (lt_eq (π.at_inj e).symm l)
theorem Rel.more (h : Rel b N A A' L π) {m m' : Nat} (k : b ≤ m) (k' : b ≤ m') (n : ¬ In m L) (n' : ¬ In m' (L.map π.at_)) (e : Eqv (A m) (A' m')) :
    Rel b N A A' (m :: L) (π.swap (π.at_ m) m') :=
  ⟨fun z l => (congrArg (sw (π.at_ m) m') (h.low z l)).trans (sw_ne (fun e => Nat.not_lt.mpr (h.high k) (lt_eq e.symm l)) fun e => Nat.not_lt.mpr k' (lt_eq e.symm l)), h.out,
    fun x hx => hx.elim (fun ex => by subst ex; exact on_eq (sn_a (π.at_ x) m') e)
      fun hx => on_eq (sn_ne (fun e : π.at_ x = π.at_ m => n (in_eq (π.at_inj e) hx)) fun e : π.at_ x = m' => n' (in_eq e (in_map (f := π.at_) L hx))) (h.on x hx), h.room, h.room'⟩
theorem Link.more (h : Rel b N A A' L π) {m m' : Nat} (k : b ≤ m) (k' : b ≤ m') (n : ¬ In m L) (n' : ¬ In m' (L.map π.at_)) {ρ ρ' : Rv} (l : Link b A A' L π ρ ρ') :
    Link b A A' (m :: L) (π.swap (π.at_ m) m') ρ ρ' :=
  ⟨l.1.trans (sw_ne (fun e => l.2.1.elim (fun i => n (in_eq (π.at_inj ((π.at_eq ρ.p).symm.trans e)) i))
        fun i => Nat.not_lt.mpr (h.high k) (lt_eq (e.symm.trans (congrArg Prod.fst (h.low _ i))) i))
      fun e => l.2.1.elim (fun i => n' (in_eq ((π.at_eq ρ.p).symm.trans e) (in_map (f := π.at_) L i))) fun i => Nat.not_lt.mpr k' (lt_eq (e.symm.trans (congrArg Prod.fst (h.low _ i))) i)).symm,
    l.2.1.imp .inr id, l.2.2⟩
/-- Another individual on the one side has its like on the other. -/
theorem step {J : Type} {φ : (Option J → Rv) → Prop} {n : Nat} (ih : ∀ L π, Rel b N A A' L π → L.length + n ≤ N → ∀ r r' : Option J → Rv, (∀ j, Link b A A' L π (r j) (r' j)) → Eqv (φ r) (φ r'))
    (h : Rel b N A A' L π) (hn : L.length + (n + 1) ≤ N) {r r' : J → Rv} (hr : ∀ j, Link b A A' L π (r j) (r' j)) (c : ¬ ∃ z, φ (cons z r')) : ¬ ∃ z, φ (cons z r) := fun ⟨z, hz⟩ =>
  have none_ {L π} (i : In z.1 L ∨ z.1 < b) : Link b A A' L π (pt z) (pt (π.f z)) := ⟨rfl, i, .inl ⟨fun _ => id, fun _ => id⟩, fun _ _ => id, fun _ _ => id⟩
  have new : ¬ (In z.1 L ∨ z.1 < b) := fun i =>
    (ih L π h (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ n) _) hn) (cons z r) (cons (π.f z) r') fun | none => none_ i | some j => hr j).mpr (fun p => c ⟨_, p⟩) hz
  have hb : b ≤ z.1 := Nat.not_lt.mp fun l => new (.inr l)
  have hl : ¬ In z.1 L := fun l => new (.inl l)
  have len : (L.map π.at_).length < N := (map_len π.at_ L).symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos n)) hn
  have at_ (m' : Nat) (k' : b ≤ m') (n' : ¬ In m' (L.map π.at_)) (e : Eqv (A z.1) (A' m')) : False :=
    (ih (z.1 :: L) _ (h.more hb k' hl n' e) (Nat.le_trans (Nat.le_of_eq ((Nat.add_right_comm _ 1 n).trans rfl)) hn) (cons z r) (cons _ r')
      fun | none => none_ (.inl (.inl rfl)) | some j => (hr j).more h hb k' hl n').mpr (fun p => c ⟨_, p⟩) hz
  have no : ¬ A z.1 := fun hA => have ⟨m', h1, h2, h3⟩ := (h.room' _ len).1; at_ m' h1 h3 ⟨fun c => (c hA).elim, fun c => (c h2).elim⟩
  have ⟨m', h1, h2, h3⟩ := (h.room' _ len).2
  at_ m' h1 h3 ⟨fun _ => h2, fun _ => no⟩
end
/-- a number beyond the fixed individual in t -/
def Tm.top {J : Type} : Tm J → Nat
  | .const c => c.1 + 1
  | .var _ => 0
/-- A first-order formula has the same value on both sides, if there is room enough. -/
theorem main {J : Type} {φ : (J → Rv) → Prop} (h : Fo J φ) : ∃ n b₀, ∀ b, b₀ ≤ b → ∀ N A A' L π, Rel b N A A' L π → L.length + n ≤ N → ∀ r r' : J → Rv, (∀ j, Link b A A' L π (r j) (r' j)) →
    Eqv (φ r) (φ r') := by
  have tm {J : Type} (t : Tm J) {b N A A' L π} (hb : t.top ≤ b) (R : Rel b N A A' L π) {r r' : J → Rv} (hr : ∀ j, Link b A A' L π (r j) (r' j)) :
      t.val r' = π.f (t.val r) ∧ (In (t.val r).1 L ∨ (t.val r).1 < b) := match t, hb with
    | .const c, hb => ⟨(R.low c hb).symm, .inr hb⟩
    | .var j, _ => ⟨(hr j).1, (hr j).2.1⟩
  induction h with
  | const P => exact ⟨0, 0, fun _ _ _ _ _ _ _ _ _ _ _ _ => Eqv.refl _⟩
  | eq s t => exact ⟨0, s.top + t.top, fun b hb N A A' L π R _ r r' hr =>
      have hs := (tm s (Nat.le_trans (Nat.le_add_right _ _) hb) R hr).1
      have ht := (tm t (Nat.le_trans (Nat.le_add_left _ _) hb) R hr).1
      .of ⟨fun e => hs.trans ((congrArg π.f e).trans ht.symm), fun e => (π.gf _).symm.trans ((congrArg π.g (hs.symm.trans (e.trans ht))).trans (π.gf _))⟩⟩
  | sim s t => exact ⟨0, s.top + t.top, fun b hb N A A' L π R _ r r' hr =>
      have hs := congrArg Prod.fst (tm s (Nat.le_trans (Nat.le_add_right _ _) hb) R hr).1
      have ht := congrArg Prod.fst (tm t (Nat.le_trans (Nat.le_add_left _ _) hb) R hr).1
      .of ⟨fun e => hs.trans ((π.sim _ _ e).trans ht.symm), fun e => (congrArg Prod.fst (π.gf _)).symm.trans ((π.sim' _ _ (hs.symm.trans (e.trans ht))).trans (congrArg Prod.fst (π.gf _)))⟩⟩
  | un j t => exact ⟨0, t.top, fun b hb N A A' L π R _ r r' hr =>
      have ⟨h1, h2⟩ := tm t hb R hr
      (hr j).2.2.1.elim (fun ⟨n, n'⟩ => ⟨fun _ => n' _, fun _ => n _⟩) fun ⟨e, e'⟩ => (e _).trans ((h2.elim
        (fun i => on_eq ((congrArg Prod.fst h1).trans (π.at_eq _)) (R.on _ i))
        fun i => on_eq (congrArg Prod.fst (h1.trans (R.low _ i))) ⟨fun _ => (R.out _ i).2, fun _ => (R.out _ i).1⟩).trans (e' _).symm)⟩
  | bin j s t => exact ⟨0, 0, fun b hb N A A' L π R _ r r' hr => ⟨fun _ => (hr j).2.2.2.2 _ _, fun _ => (hr j).2.2.2.1 _ _⟩⟩
  | neg _ ih => exact have ⟨n, b₀, ih⟩ := ih; ⟨n, b₀, fun b hb N A A' L π R hn r r' hr => (ih b hb N A A' L π R hn r r' hr).neg⟩
  | and _ _ ih1 ih2 => exact have ⟨n1, b1, ih1⟩ := ih1; have ⟨n2, b2, ih2⟩ := ih2
                       ⟨n1 + n2, b1 + b2, fun b hb N A A' L π R hn r r' hr =>
                         (ih1 b (Nat.le_trans (Nat.le_add_right _ _) hb) N A A' L π R (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hn) r r' hr).and
                           (ih2 b (Nat.le_trans (Nat.le_add_left _ _) hb) N A A' L π R (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _) hn) r r' hr)⟩
  | ex _ ih => exact have ⟨n, b₀, ih⟩ := ih; ⟨n + 1, b₀, fun b hb N A A' L π R hn r r' hr =>
                 ⟨step (fun L π => ih b hb N A' A L π) R.inv ((map_len π.at_ L).symm ▸ hn) fun j => (hr j).inv R, step (fun L π => ih b hb N A A' L π) R hn hr⟩⟩
  | congr e _ ih => exact have ⟨n, b₀, ih⟩ := ih; ⟨n, b₀, fun b hb N A A' L π R hn r r' hr => (e r).symm.trans ((ih b hb N A A' L π R hn r r' hr).trans (e r'))⟩

/-! ## A class of classes whose images are not given -/
/-- the pairs from b on and before b + N -/
def few (b N m : Nat) : Prop := ¬ m < b ∧ m < b + N
def most (b N m : Nat) : Prop := ¬ m < b + N
theorem room_few (b N : Nat) : Room b N (few b N) := fun K h =>
  have ⟨m, h1, h2, h3⟩ := pigeon b N K h
  have ⟨m', k1, _, k3⟩ := pigeon (b + N) N K h
  ⟨⟨m, h1, ⟨Nat.not_lt.mpr h1, h2⟩, h3⟩, m', Nat.le_trans (Nat.le_add_right _ _) k1, fun h => Nat.not_lt.mpr k1 h.2, k3⟩
theorem room_most (b N : Nat) : Room b N (most b N) := fun K h =>
  have ⟨m, h1, h2, h3⟩ := pigeon b N K h
  have ⟨m', k1, _, k3⟩ := pigeon (b + N) N K h
  ⟨⟨m', Nat.le_trans (Nat.le_add_right _ _) k1, Nat.not_lt.mpr k1, k3⟩, m, h1, fun h => h h2, h3⟩
end FirstOrder
namespace FirstOrder
open Far (Eqv)
theorem eqv_stable {P Q : Prop} (h : ¬¬ Eqv P Q) : Eqv P Q := ⟨fun c q => h fun h => h.mp c q, fun c p => h fun h => h.mpr c p⟩
theorem hand {p q : QF den} (h : holds p) (k : holds q) : holds (QF.and p q) := struct.holds_and.mpr ⟨h, k⟩
/-! ## Classes, relations and a class of classes of the structure -/
/-- a class with a first-order definition -/
def mk (χ : I → Prop) (h : Fo Unit fun r => χ (r ()).p) : den C := ⟨χ, fun _ => ⟨fun _ _ e => e ▸ Eqv.refl _, fun _ => ⟨_, h, fun _ _ => Eqv.refl _⟩⟩⟩
theorem below {K : Type} (t : Tm K) : (n : Nat) → Fo K fun r => (t.val r).1 < n
  | 0 => (Fo.const False).to fun _ => ⟨fun _ => Nat.not_lt_zero _, fun _ => id⟩
  | n + 1 => (Fo.neg (.and (.neg (below t n)) (.neg (.sim t (.const (n, false)))))).to fun _ =>
      ⟨fun c h => c fun ⟨a, b⟩ => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim a b, fun c h => h ⟨fun l => c (Nat.lt_succ_of_lt l), fun e => c (Nat.lt_succ_of_le (Nat.le_of_eq e))⟩⟩
/-- the first members of the pairs before n -/
def fal : Nat → I → Prop
  | 0, _ => False
  | n + 1, z => fal n z ∨ z = (n, false)
theorem fal_fo : (n : Nat) → Fo Unit fun r => fal n (r ()).p
  | 0 => .const False
  | n + 1 => (Fo.neg (.and (.neg (fal_fo n)) (.neg (.eq (.var ()) (.const (n, false)))))).to fun _ =>
      ⟨fun c h => c fun ⟨a, b⟩ => h.elim a b, fun c h => h ⟨fun l => c (.inl l), fun e => c (.inr e)⟩⟩
theorem fal_is : (n : Nat) → {z : I} → fal n z → z.1 < n ∧ z.2 = false
  | n + 1, _, h => h.elim (fun h => ⟨Nat.lt_succ_of_lt (fal_is n h).1, (fal_is n h).2⟩) fun e => ⟨lt_eq (congrArg Prod.fst e) (Nat.lt_succ_self n), congrArg Prod.snd e⟩
theorem of_fal : (n : Nat) → {m : Nat} → m < n → fal n (m, false)
  | n + 1, _, h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim (fun h => .inl (of_fal n h)) fun e => .inr (congrArg (fun k => (k, false)) e)
/-- the relation of the members of a pair to each other, and to themselves -/
def pairs : den L := ⟨fun x y => x.1 = y.1, fun _ => ⟨fun _ _ _ _ e k => e ▸ k ▸ Eqv.refl _, fun _ _ => ⟨_, .sim (.var true) (.var false), fun _ _ _ _ => Eqv.refl _⟩⟩⟩
/-- β has one member at most of each pair. -/
def kapF (r : Unit → Rv) : Prop := ¬ ∃ x, ∃ y, x.1 = y.1 ∧ ((r ()).u x ∧ (r ()).u y) ∧ ¬ x = y
theorem kap_fo : Fo Unit kapF := (Fo.neg (.ex (.ex (.and (.sim (.var (some none)) (.var none)) (.and (.and (.un (some (some ())) (.var (some none))) (.un (some (some ())) (.var none)))
  (.neg (.eq (.var (some none)) (.var none)))))))).to fun _ => Eqv.refl _
def kap : den (Ty.pred1 C) := ⟨fun β => kapF fun _ => (side C).raw β, fun _ => ⟨fun _ _ h => kap_fo.ext fun _ => ⟨rfl, h, fun _ _ => Eqv.refl _⟩, fun _ => ⟨_, kap_fo, fun _ _ => Eqv.refl _⟩⟩⟩
/-- P‘‘β, for the relation `pairs` -/
def im (β : den C) : den C := ⟨fun x => ∃ y : I, x.1 = y.1 ∧ β.1 y, fun _ => ⟨fun _ _ e => e ▸ Eqv.refl _, fun _ => have ⟨_, hψ, e⟩ := (β.2 rfl).2 dflt
  ⟨_, .ex (.and (.sim (.var (some ())) (.var none)) (hψ.map fun _ => none)), fun _ _ => Eqv.ex' fun y => (Eqv.refl _).and (e y trivial)⟩⟩⟩
theorem pair_eq : {x y : I} → x.1 = y.1 → x.2 = y.2 → x = y
  | (_, _), (_, _), h, k => (congrArg (fun m => (m, _)) h).trans (congrArg (fun c => (_, c)) k)
theorem not_flip : (y : I) → ¬ y = (y.1, !y.2)
  | (_, true), h => nomatch congrArg Prod.snd h
  | (_, false), h => nomatch congrArg Prod.snd h
/-- No function of classes is true of the classes P‘‘β with a β of this kind, and of these only. -/
theorem no_image (F : den (Ty.pred1 C)) (h : ∀ α : den C, Eqv (F.1 α) (∃ β : den C, kap.1 β ∧ ∀ x, Eqv (α.1 x) ((im β).1 x))) : False :=
  have ⟨_, hψ, e⟩ := (F.2 rfl).2 (mk (fun _ => False) (.const False))
  have ⟨n, b₀, M⟩ := main hψ
  let b := b₀ + 1
  let α₁ : den C := mk (fun z => few b n z.1) (.and (.neg (below (.var ()) b)) (below (.var ()) (b + n)))
  let α₂ : den C := mk (fun z => most b n z.1) (.neg (below (.var ()) (b + n)))
  have k := M b (Nat.le_succ _) n (few b n) (most b n) [] .one ⟨fun _ _ => rfl, fun _ hm => ⟨fun h => h.1 hm, fun h => h (Nat.lt_of_lt_of_le hm (Nat.le_add_right _ _))⟩, fun _ h => h.elim,
    room_few b n, room_most b n⟩ (Nat.le_of_eq (Nat.zero_add n)) (fun _ => (side C).raw α₁) (fun _ => (side C).raw α₂)
      fun _ => ⟨rfl, .inr (Nat.succ_pos b₀), .inr ⟨fun _ => Eqv.refl _, fun _ => Eqv.refl _⟩, fun _ _ => id, fun _ _ => id⟩
  have same : Eqv (F.1 α₁) (F.1 α₂) := (e α₁ trivial).trans (k.trans (e α₂ trivial).symm)
  have yes : ∃ β : den C, kap.1 β ∧ ∀ x, Eqv (α₁.1 x) ((im β).1 x) := ⟨mk (fun z => ¬ z.1 < b ∧ fal (b + n) z) (.and (.neg (below (.var ()) b)) (fal_fo (b + n))),
    fun ⟨_, _, e, ⟨hx, hy⟩, n⟩ => n (pair_eq e ((fal_is _ hx.2).2.trans (fal_is _ hy.2).2.symm)),
    fun x => .of ⟨fun hx => ⟨(x.1, false), rfl, hx.1, of_fal _ hx.2⟩, fun ⟨_, e, h1, h2⟩ => ⟨fun l => h1 (lt_eq e.symm l), lt_eq e (fal_is _ h2).1⟩⟩⟩
  have no : ¬ ∃ β : den C, kap.1 β ∧ ∀ x, Eqv (α₂.1 x) ((im β).1 x) := fun ⟨β, hκ, hβ⟩ =>
    have ⟨_, hψ', e'⟩ := (β.2 rfl).2 dflt
    have ⟨n', b', M'⟩ := main hψ'
    let m := (b + n) + b'
    have flip (y : I) (hy : y.1 = m) : Eqv (β.1 y) (β.1 (fl m y)) := (e' y trivial).trans ((M' b' (Nat.le_refl _) (n' + 1) (few b' (n' + 1)) (few b' (n' + 1)) [m] (.flip m)
      ⟨fun _ l => fl_ne fun e => Nat.not_lt.mpr (Nat.le_add_left b' (b + n)) (lt_eq e.symm l), fun _ hk => ⟨fun h => h.1 hk, fun h => h.1 hk⟩, fun k _ => on_eq (fl_fst m (k, false)) (Eqv.refl _),
        room_few _ _, room_few _ _⟩ (Nat.le_of_eq (Nat.add_comm 1 n')) (fun _ => pt y) (fun _ => pt (fl m y))
          fun _ => ⟨rfl, .inl (.inl hy), .inl ⟨fun _ => id, fun _ => id⟩, fun _ _ => id, fun _ _ => id⟩).trans (e' (fl m y) trivial).symm)
    (hβ (m, false)).mpr (fun ⟨y, e, hy⟩ => (flip y e.symm).mpr (fun hy' => hκ ⟨y, fl m y, (fl_fst m y).symm, ⟨hy, hy'⟩, fun h => not_flip y (h.trans (fl_at e.symm))⟩) hy)
      (Nat.not_lt.mpr (Nat.le_add_right _ _))
  (h α₁).mp (same.mpr ((h α₂).mpr no)) yes
/-! ## Values of the formulas of ✱37·5 and ✱37·352 -/
theorem iff_nn {p : QF den} {Q : Prop} (e : Eqv (holds p) Q) : holds p ↔ ¬¬ Q := ⟨fun h c => e.mpr c h, fun k => struct.stable p fun c => k (e.mp c)⟩
theorem nn (P : Prop) : Eqv (¬¬ P) P := ⟨fun c p => c fun n => n p, fun c n => n c⟩
theorem base : IndividualClasses (withClasses (sysBuilt (V := den) false)) := individualClasses matricesOnly_built individualsOnly_built
/-- X has the members of χ. -/
def Is (X : den .ind → QF den) (χ : den C) : Prop := ∀ z, holds (X z) ↔ ¬¬ χ.1 z
theorem is_pf (χ : den C) : Is (pf χ) χ := fun _ => Iff.rfl
theorem cls_is {X : den .ind → QF den} {χ : den C} (h : Is X χ) {G : den C → QF den} (hG : ∀ θ : den C, (∀ z, Eqv (χ.1 z) (θ.1 z)) → Eqv (holds (G χ)) (holds (G θ))) : Eqv (holds (cls X G)) (holds (G χ)) :=
  ⟨fun c p => c (struct.holds_ex.mpr fun k => k ⟨χ, hand (fun z => struct.holds_iff.mpr (h z).symm) p⟩), fun c h' => struct.holds_ex.mp h' fun ⟨θ, k⟩ =>
    have H (z) := struct.holds_iff.mp ((struct.holds_and.mp k).1 z)
    (hG θ fun z => Eqv.of_nn ((h z).symm.trans (H z).symm)).mp c (struct.holds_and.mp k).2⟩
/-- φ!(X, Y) -/
theorem ccApp (φ : den (Ty.pred2 C C)) {X Y : den .ind → QF den} {χ η : den C} (hX : Is X χ) (hY : Is Y η) : holds (relCCApp φ X Y) ↔ ¬¬ φ.1 χ η :=
  have at_ (χ' : den C) : Eqv (holds (cls Y fun θ => .app2 φ χ' θ)) (holds (.app2 φ χ' η)) := cls_is hY fun _ k => (ext2 φ (same_refl C χ') k).neg.neg
  iff_nn ((cls_is hX (G := fun χ' => cls Y fun θ => .app2 φ χ' θ) fun θ k => (at_ χ).trans ((ext2 φ k (same_refl C η)).neg.neg.trans (at_ θ).symm)).trans ((at_ χ).trans (nn _)))
/-- φ gives the relation Ψ between classes. -/
def Gives (Ψ : (den .ind → QF den) → (den .ind → QF den) → QF den) (φ : den (Ty.pred2 C C)) : Prop := ∀ α β : den C, holds (Ψ (pf α) (pf β)) ↔ ¬¬ φ.1 α β
theorem gives_letter (φ : den (Ty.pred2 C C)) : Gives (relCCApp φ) φ := fun α β => ccApp φ (is_pf α) (is_pf β)
theorem ccHolds {Ψ : (den .ind → QF den) → (den .ind → QF den) → QF den} {φ : den (Ty.pred2 C C)} (g : Gives Ψ φ) {X Y : den .ind → QF den} {χ η : den C} (hX : Is X χ) (hY : Is Y η) :
    holds (relCCHolds X Ψ Y) ↔ ¬¬ φ.1 χ η :=
  ⟨fun h c => struct.holds_ex.mp h fun ⟨φ', h⟩ => (g χ η).mp ((struct.holds_iff.mp ((struct.holds_and.mp h).1 χ η)).mpr ((gives_letter φ' χ η).mpr ((ccApp φ' hX hY).mp (struct.holds_and.mp h).2))) c,
   fun h => struct.holds_ex.mpr fun c => c ⟨φ, hand (fun α β => struct.holds_iff.mpr ((g α β).trans (gives_letter φ α β).symm)) ((ccApp φ hX hY).mpr h)⟩⟩
/-- Identical classes have the same members, and classes with the same members are identical. -/
theorem ident_iff (χ η : den C) : holds (ident χ η) ↔ ∀ z, Eqv (χ.1 z) (η.1 z) :=
  ⟨fun h z =>
    have h1 := struct.holds_imp.mp (h ⟨fun θ => θ.1 z, fun _ => ⟨fun _ _ k => k z, fun _ => ⟨_, .un () (.const z), fun _ _ => Eqv.refl _⟩⟩⟩)
    have h2 := struct.holds_imp.mp (h ⟨fun θ => ¬ θ.1 z, fun _ => ⟨fun _ _ k => (k z).neg, fun _ => ⟨_, .neg (.un () (.const z)), fun _ _ => Eqv.refl _⟩⟩⟩)
    ⟨fun c p => h2 (fun n => n c) fun n => n p, fun c p => h1 (fun n => n p) c⟩,
   fun k f => struct.holds_imp.mpr fun p => (ext1 f k).nn.mp p⟩
theorem clsEq_iff {X Y : den .ind → QF den} {χ η : den C} (hX : Is X χ) (hY : Is Y η) : holds (clsEq X Y) ↔ ∀ z, Eqv (χ.1 z) (η.1 z) :=
  have e {χ χ' η η' : den C} (h : ∀ z, Eqv (χ.1 z) (χ'.1 z)) (k : ∀ z, Eqv (η.1 z) (η'.1 z)) : Eqv (holds (ident χ η)) (holds (ident χ' η')) :=
    .of ((ident_iff χ η).trans (.trans ⟨fun l z => (h z).symm.trans ((l z).trans (k z)), fun l z => (h z).trans ((l z).trans (k z).symm)⟩ (ident_iff χ' η').symm))
  have at_ (χ' : den C) : Eqv (holds (cls Y fun θ => ident χ' θ)) (holds (ident χ' η)) := cls_is hY fun _ k => e (same_refl C χ') k
  have E : Eqv (holds (clsEq X Y)) (holds (ident χ η)) := (cls_is hX (G := fun χ' => cls Y fun θ => ident χ' θ) fun θ k => (at_ χ).trans ((e k (same_refl C η)).trans (at_ θ).symm)).trans (at_ χ)
  Iff.trans ⟨fun h => struct.stable _ fun c => E.mpr c h, fun h => struct.stable _ fun c => E.mp c h⟩ (ident_iff χ η)
/-- [(ια)(Φα)] . G(ια)(Φα), where Φα says that α has the members of χ -/
theorem desc_is {Φ G : (den .ind → QF den) → QF den} (χ : den C) (h : ∀ θ : den C, holds (Φ (pf θ)) ↔ ∀ z, Eqv (θ.1 z) (χ.1 z)) (hG : holds (G (pf χ))) : holds (descCls Φ G) :=
  struct.holds_ex.mpr fun c => c ⟨χ, hand (fun θ => struct.holds_iff.mpr ((h θ).trans (clsEq_iff (is_pf θ) (is_pf χ)).symm)) hG⟩
/-- P‘‘β -/
theorem image_is (β : den C) : Is (pf2 pairs ʻʻ pf β) (im β) := fun x =>
  (struct.holds_iff.mp (sound base (q10_11_281 fun y => qandIffCongr (spared_20_3 β y) (holds_letter pairs x y)))).trans (struct.holds_ex.trans
    ⟨fun h c => h fun ⟨y, k⟩ => (struct.holds_and.mp k).1 fun hy => (struct.holds_and.mp k).2 fun e => c ⟨y, e, hy⟩, fun h c => h fun ⟨y, e, hy⟩ => c ⟨y, hand (fun n => n hy) fun n => n e⟩⟩)
theorem Fo.eqv {J : Type} {φ χ : (J → Rv) → Prop} (h : Fo J φ) (k : Fo J χ) : Fo J fun r => Eqv (φ r) (χ r) :=
  (Fo.and (.neg (.and (.neg h) (.neg (.neg k)))) (.neg (.and (.neg k) (.neg (.neg h))))).to fun _ => .of
    ⟨fun ⟨a, b⟩ => ⟨fun np q => a ⟨np, fun nq => nq q⟩, fun nq p => b ⟨nq, fun np => np p⟩⟩, fun e => ⟨fun ⟨np, nnq⟩ => nnq (e.mp np), fun ⟨nq, nnp⟩ => nnp (e.mpr nq)⟩⟩
theorem Fo.all {J : Type} {φ χ : (Option J → Rv) → Prop} (h : Fo (Option J) φ) (k : Fo (Option J) χ) : Fo J fun r => ∀ z, Eqv (φ (cons z r)) (χ (cons z r)) :=
  (Fo.neg (.ex (.neg (h.eqv k)))).to fun _ => .of ⟨fun h z => eqv_stable fun n => h ⟨z, n⟩, fun h ⟨z, n⟩ => n (h z)⟩
/-- `α = P‘‘β` and `α = β`, as functions of α and β -/
def epsF : (Bool → Rv) → Prop := fun r => ∀ x, Eqv ((r true).u x) (∃ y : I, x.1 = y.1 ∧ (r false).u y)
theorem eps_fo : Fo Bool epsF := (Fo.all (.un (some true) (.var none)) (.ex (.and (.sim (.var (some none)) (.var none)) (.un (some (some false)) (.var none))))).to fun _ => Eqv.refl _
def eps : den (Ty.pred2 C C) := ⟨fun α β => ∀ x, Eqv (α.1 x) ((im β).1 x), fun _ => ⟨fun _ _ _ _ h k => .of
  ⟨fun l x => (h x).symm.trans ((l x).trans (Eqv.ex' fun y => (Eqv.refl _).and (k y))), fun l x => (h x).trans ((l x).trans (Eqv.ex' fun y => (Eqv.refl _).and (k y)).symm)⟩,
  fun _ _ => ⟨_, eps_fo, fun _ _ _ _ => Eqv.refl _⟩⟩⟩
def eqs : den (Ty.pred2 C C) := ⟨fun α β => ∀ x, Eqv (α.1 x) (β.1 x), fun _ => ⟨fun _ _ _ _ h k => .of
  ⟨fun l x => (h x).symm.trans ((l x).trans (k x)), fun l x => (h x).trans ((l x).trans (k x).symm)⟩,
  fun _ _ => ⟨_, .all (.un (some true) (.var none)) (.un (some false) (.var none)), fun _ _ _ _ => Eqv.refl _⟩⟩⟩
theorem all_stable {φ χ : I → Prop} : ¬¬ (∀ x, Eqv (φ x) (χ x)) ↔ ∀ x, Eqv (φ x) (χ x) := ⟨fun h x => eqv_stable fun c => h fun k => c (k x), fun h c => c h⟩
theorem gives_eps : Gives (pf2 pairs)₍∈₎ eps := fun α β => (clsEq_iff (is_pf α) (image_is β)).trans all_stable.symm
/-- P‘‘‘κ is no class of classes, if κ is that of the β with one member at most of each pair. -/
theorem no_images {Y : (den .ind → QF den) → QF den} (h : holds (clsClsEq (pf2 pairs ʻʻʻ fun α => clsApp kap α) Y)) : False :=
  struct.holds_ex.mp h fun ⟨F, h⟩ => no_image F fun α =>
    have k := struct.holds_iff.mp ((struct.holds_and.mp h).1 α)
    have app (F : den (Ty.pred1 C)) (α : den C) : holds (clsApp F (pf α)) ↔ ¬¬ F.1 α := iff_nn ((cls_is (is_pf α) (G := fun χ => .app1 F χ) fun _ k => (ext1 F k).neg.neg).trans (nn _))
    Eqv.of_nn ((app F α).symm.trans (k.symm.trans (struct.holds_ex.trans
      ⟨fun h c => h fun ⟨β, l⟩ => ((app kap β).mp ((struct.holds_iff.mp (sound base (memApp kap β))).mp (struct.holds_and.mp l).1)) fun hκ => (ccHolds gives_eps (is_pf α) (is_pf β)).mp (struct.holds_and.mp l).2 fun e => c ⟨β, hκ, e⟩,
       fun h c => h fun ⟨β, hκ, e⟩ => c ⟨β, hand ((struct.holds_iff.mp (sound base (memApp kap β))).mpr ((app kap β).mpr fun n => n hκ)) ((ccHolds gives_eps (is_pf α) (is_pf β)).mpr fun n => n e)⟩⟩)))
end FirstOrder
open FirstOrder
/-- ✱37·5 `(β) . P‘‘β = Q‘β . ⊃ . (κ) . P‘‘‘κ = Q‘‘κ` -/
theorem not_37_5_classes : notTheorem% q37_5 IndividualClasses := fun _ hS h =>
  no_images (struct.holds_imp.mp (FirstOrder.sound (hS _) (h den pairs eps)) (fun β => desc_is (im β)
    (fun θ => (ccHolds (gives_letter eps) (is_pf θ) (is_pf β)).trans all_stable) ((clsEq_iff (image_is β) (is_pf _)).mpr fun _ => Far.Eqv.refl _)) kap)
/-- ✱37·352 `(α) . R‘‘α = P‘Q‘‘α . ⊃ . (κ) . R‘‘‘κ = P‘‘Q‘‘‘κ` -/
theorem not_37_352_classes : notTheorem% q37_352 IndividualClasses := fun _ hS h =>
  no_images (struct.holds_imp.mp (FirstOrder.sound (hS _) (h den pairs eqs pairs)) (fun α => desc_is (im α)
    (fun θ => (ccHolds (gives_letter eqs) (is_pf θ) (image_is α)).trans all_stable) ((clsEq_iff (image_is α) (is_pf _)).mpr fun _ => Far.Eqv.refl _)) kap)
end WithoutRed
end PM

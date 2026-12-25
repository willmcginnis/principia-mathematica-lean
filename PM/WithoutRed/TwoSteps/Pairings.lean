import PM.WithoutRed.TwoSteps.Strength
import PM.WithoutRed.Settle
import PM.WithoutRed.Principles
/-!
  The sums of classes, and identity, do not give the sums of relations.

  The individuals are the numbers. Every class of them is given. A relation R between them is given if there are finitely many classes such that R is kept by every permutation that keeps each of these
  classes. All functions of anything else are given. What p. 57, or p. 56, grants for functions of individuals is so kept: a formula has finitely many letters, and its apparent variables, being
  individuals, are carried along by the permutation. So every class of classes has a sum, and identity is given. But let λ be the couples of 2n and 2n + 1, for the several n. Finitely many classes put
  some two even numbers into just the same ones of them; and the exchange of these two does not keep ṡ‘λ.
-/
namespace PM
namespace WithoutRed
open QF Periodic
namespace Pairings
/-- σ and τ undo each other, and σ keeps the classes L -/
def Keeps (L : List (Nat → Prop)) (σ τ : Nat → Nat) : Prop := (∀ x, σ (τ x) = x) ∧ (∀ x, τ (σ x) = x) ∧ ∀ p, p ∈ L → ∀ x, p (σ x) ↔ p x
theorem Keeps.left {L L' : List (Nat → Prop)} {σ τ : Nat → Nat} (h : Keeps (L ++ L') σ τ) : Keeps L σ τ := ⟨h.1, h.2.1, fun p m => h.2.2 p (List.mem_append_left _ m)⟩
theorem Keeps.right {L L' : List (Nat → Prop)} {σ τ : Nat → Nat} (h : Keeps (L ++ L') σ τ) : Keeps L' σ τ := ⟨h.1, h.2.1, fun p m => h.2.2 p (List.mem_append_right _ m)⟩
set_option genInjectivity false in
/-- a type of things, and what a permutation of the individuals does to them, if they are individuals -/
structure Dom where
  T : Type
  act : (Nat → Nat) → T → T
def dom : Ty → Dom
  | .ind => ⟨Nat, fun σ => σ⟩
  | .fn1 a _ => ⟨(dom a).T → Prop, fun _ x => x⟩
  | .fn2 a b k => ⟨{ f : (dom a).T → (dom b).T → Prop // k = 0 → isInd a = true → isInd b = true → ∃ L : List (Nat → Prop), ∀ σ τ, Keeps L σ τ → ∀ x y, f ((dom a).act σ x) ((dom b).act σ y) ↔ f x y }, fun _ x => x⟩
abbrev den (a : Ty) : Type := (dom a).T
def struct : PStruct where
  den := den
  ap1 {a _} (f : den a → Prop) x := f x
  ap2 {a b k} f x y := Subtype.val (p := fun f : den a → den b → Prop => k = 0 → isInd a = true → isInd b = true → ∃ L : List (Nat → Prop), ∀ σ τ, Keeps L σ τ → ∀ x y, f ((dom a).act σ x) ((dom b).act σ y) ↔ f x y) f x y
abbrev holds : QF den → Prop := struct.holds
theorem prop2 (f : den (Rl .ind)) : ∃ L : List (Nat → Prop), ∀ σ τ : Nat → Nat, Keeps L σ τ → ∀ x y : Nat, holds (.app2 f (σ x : Nat) (σ y : Nat)) ↔ holds (.app2 f (x : Nat) (y : Nat)) :=
  have ⟨L, h⟩ := Subtype.property (p := fun f : Nat → Nat → Prop => 0 = 0 → isInd .ind = true → isInd .ind = true → ∃ L : List (Nat → Prop), ∀ σ τ, Keeps L σ τ → ∀ x y, f (σ x) (σ y) ↔ f x y) f rfl rfl rfl
  ⟨L, fun σ τ k x y => not_congr (not_congr (h σ τ k x y))⟩
/-- the places, each carried along -/
def move (σ : Nat → Nat) : {k : Nat} → Vec den k → Vec den k
  | 0, v => v
  | _ + 1, v => (σ v.1, move σ v.2)
theorem get_move (σ : Nat → Nat) : {k : Nat} → (i : Pos k) → (v : Vec den k) → i.get (move σ v) = σ (i.get v)
  | _ + 1, none, _ => rfl
  | _ + 1, some i, v => get_move σ i v.2
theorem move_back {σ τ : Nat → Nat} (h : ∀ x, σ (τ x) = x) {m : Nat} (z : Nat) (v : Vec den m) : @move σ (m + 1) (τ z, v) = (show Vec den (m + 1) from (z, move σ v)) :=
  congrArg (fun a : Nat => (show Vec den (m + 1) from (a, move σ v))) (h z)
theorem keeps_z {z : Nat} {L : List (Nat → Prop)} {σ τ : Nat → Nat} (h : Keeps ((fun x => x = z) :: L) σ τ) : Keeps L σ τ ∧ σ z = z := ⟨⟨h.1, h.2.1, fun p m => h.2.2 p (List.mem_cons_of_mem _ m)⟩, (h.2.2 _ (List.mem_cons_self ..) z).mpr rfl⟩
/-- What the pages grant for functions of individuals is kept by the permutations that keep some finitely many classes. -/
theorem fi_kept {k : Nat} {φ : Vec den k → QF den} (h : Fi .second k φ) : ∃ L : List (Nat → Prop), ∀ σ τ : Nat → Nat, Keeps L σ τ → ∀ v, holds (φ (move σ v)) ↔ holds (φ v) := by
  induction h with
  | const _ => exact ⟨[], fun _ _ _ _ => Iff.rfl⟩
  | atom _ _ => exact ⟨[], fun _ _ _ _ => Iff.rfl⟩
  | app1 f i => exact ⟨[f], fun σ _ h v => by
      show ¬¬ f (i.get (move σ v)) ↔ ¬¬ f (i.get v)
      rw [get_move]
      exact not_congr (not_congr (h.2.2 _ (List.mem_cons_self ..) _))⟩
  | app2 f i j =>
      have ⟨L, h⟩ := prop2 f
      exact ⟨L, fun σ τ k v => by
        show holds (.app2 f (i.get (move σ v)) (j.get (move σ v))) ↔ holds (.app2 f (i.get v) (j.get v))
        rw [get_move, get_move]; exact h σ τ k _ _⟩
  | @left _ b f i z hb =>
      cases hb rfl
      have ⟨L, h⟩ := prop2 f
      exact ⟨(fun x => x = z) :: L, fun σ τ k v => by
        have ⟨k, e⟩ := keeps_z k
        show holds (.app2 f (i.get (move σ v)) z) ↔ holds (.app2 f (i.get v) z)
        rw [get_move]; have := h σ τ k (i.get v) z; rw [e] at this; exact this⟩
  | @right _ b f z i hb =>
      cases hb rfl
      have ⟨L, h⟩ := prop2 f
      exact ⟨(fun x => x = z) :: L, fun σ τ k v => by
        have ⟨k, e⟩ := keeps_z k
        show holds (.app2 f z (i.get (move σ v))) ↔ holds (.app2 f z (i.get v))
        rw [get_move]; have := h σ τ k z (i.get v); rw [e] at this; exact this⟩
  | neg _ ih => have ⟨L, h⟩ := ih; exact ⟨L, fun σ τ k v => not_congr (h σ τ k v)⟩
  | or _ _ ih1 ih2 =>
      have ⟨L1, h1⟩ := ih1; have ⟨L2, h2⟩ := ih2
      exact ⟨L1 ++ L2, fun σ τ k v => not_congr (and_congr (not_congr (h1 σ τ k.left v)) (not_congr (h2 σ τ k.right v)))⟩
  | @all m _ _ ih =>
      have ⟨L, h⟩ := ih
      exact ⟨L, fun σ τ k v => ⟨fun u z => (h σ τ k (z, v)).mp (u (σ z)), fun u z => by
        have := (h σ τ k ((τ z, v) : Vec den (m + 1))).mpr (u (τ z))
        have e := move_back k.1 z v
        rw [e] at this; exact this⟩⟩
theorem nn (q : QF den) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, struct.stable q⟩
theorem sound {S : Sys den} (hS : IndividualsOnly .second S) {p : QF den} (h : QThm S p) : holds p :=
  struct.sound hS.red (fun _ => fun ψ _ => ⟨fun x => holds (ψ x), fun x => nn (ψ x)⟩)
    (fun hc => fun {a b k} ψ hψ => ⟨⟨fun x y => holds (ψ x y), fun hk ha hb => match a, b, ψ, hψ, ha, hb with
      | .ind, .ind, ψ, hψ, _, _ => by
        subst hk
        have ⟨L, h⟩ := fi_kept (hS.two hc ψ hψ)
        exact ⟨L, fun σ τ k x y => h σ τ k (x, y, ())⟩⟩, fun x y => nn (ψ x y)⟩) h
theorem third {w : Apparent} {p : QF den} (h : QThm (sysWithin w) p) : holds p := sound (individualsOnly_within w) h
theorem holds_imp {p q : QF den} : holds (imp p q) ↔ (holds p → holds q) := struct.holds_imp
theorem holds_and {p q : QF den} : holds (QF.and p q) ↔ (holds p ∧ holds q) := struct.holds_and
theorem holds_iff {p q : QF den} : holds (iff p q) ↔ (holds p ↔ holds q) := struct.holds_iff
theorem holds_ex {τ : Ty} {φ : den τ → QF den} : holds (ex φ) ↔ ¬¬ ∃ d, holds (φ d) := struct.holds_ex
/-! ### Two individuals that finitely many classes do not tell apart -/
/-- each number greater than those after it -/
def Desc : List Nat → Prop
  | [] => True
  | x :: l => (∀ y, y ∈ l → y < x) ∧ Desc l
theorem part (p : Nat → Prop) : ∀ (l : List Nat) (m n : Nat), m + n ≤ l.length → Desc l →
    ¬¬ ∃ l', (Desc l' ∧ ∀ x, x ∈ l' → x ∈ l) ∧ ((m ≤ l'.length ∧ ∀ x, x ∈ l' → p x) ∨ (n ≤ l'.length ∧ ∀ x, x ∈ l' → ¬ p x))
  | _, 0, _, _, _ => fun c => c ⟨[], ⟨trivial, nofun⟩, .inl ⟨Nat.le_refl _, nofun⟩⟩
  | _, _, 0, _, _ => fun c => c ⟨[], ⟨trivial, nofun⟩, .inr ⟨Nat.le_refl _, nofun⟩⟩
  | [], _ + 1, _, h, _ => absurd (Nat.le_trans (Nat.le_add_right _ _) h) (Nat.not_succ_le_zero _)
  | x :: l, m + 1, n + 1, h, ⟨d, d'⟩ => fun c => by
    have sub {l' : List Nat} (s : ∀ y, y ∈ l' → y ∈ l) (y : Nat) (a : y ∈ l') : y ∈ x :: l := .tail _ (s y a)
    have key : ¬ p x := fun q => part p l m (n + 1) (Nat.le_of_succ_le_succ (by rw [Nat.succ_add] at h; exact h)) d' fun ⟨l', ⟨e, s⟩, a⟩ => a.elim
      (fun a => c ⟨x :: l', ⟨⟨fun y m => d y (s y m), e⟩, fun y m => by cases m with | head => exact .head _ | tail _ m => exact sub s y m⟩,
        .inl ⟨Nat.succ_le_succ a.1, fun y m => by cases m with | head => exact q | tail _ m => exact a.2 y m⟩⟩)
      fun a => c ⟨l', ⟨e, sub s⟩, .inr a⟩
    exact part p l (m + 1) n (Nat.le_of_succ_le_succ h) d' fun ⟨l', ⟨e, s⟩, a⟩ => a.elim (fun a => c ⟨l', ⟨e, sub s⟩, .inl a⟩)
      fun a => c ⟨x :: l', ⟨⟨fun y m => d y (s y m), e⟩, fun y m => by cases m with | head => exact .head _ | tail _ m => exact sub s y m⟩,
        .inr ⟨Nat.succ_le_succ a.1, fun y m => by cases m with | head => exact key | tail _ m => exact a.2 y m⟩⟩
def down : Nat → List Nat
  | 0 => []
  | n + 1 => n :: down n
theorem down_lt : ∀ (n y : Nat), y ∈ down n → y < n
  | n + 1, y, m => by cases m with | head => exact Nat.lt_succ_self _ | tail _ m => exact Nat.lt_succ_of_lt (down_lt n y m)
theorem down_desc : ∀ n, Desc (down n)
  | 0 => trivial
  | n + 1 => ⟨down_lt n, down_desc n⟩
theorem down_length : ∀ n, n ≤ (down n).length
  | 0 => Nat.le_refl _
  | n + 1 => Nat.succ_le_succ (down_length n)
theorem alike : ∀ (L : List (Nat → Prop)) (m : Nat), ¬¬ ∃ l, (Desc l ∧ m ≤ l.length) ∧ ∀ p, p ∈ L → ∀ x y, x ∈ l → y ∈ l → (p x ↔ p y)
  | [], m => fun c => c ⟨down m, ⟨down_desc m, down_length m⟩, nofun⟩
  | p :: L, m => fun c => alike L (m + m) fun ⟨l, ⟨d, e⟩, h⟩ => part p l m m e d fun ⟨l', ⟨d', s⟩, a⟩ => by
    refine c ⟨l', ⟨d', a.elim (·.1) (·.1)⟩, fun q i x y mx my => ?_⟩
    cases i with
    | head => exact a.elim (fun a => ⟨fun _ => a.2 y my, fun _ => a.2 x mx⟩) fun a => ⟨fun k => absurd k (a.2 x mx), fun k => absurd k (a.2 y my)⟩
    | tail _ i => exact h q i x y (s x mx) (s y my)
theorem two_alike (L : List (Nat → Prop)) : ¬¬ ∃ a b : Nat, b < a ∧ ∀ p, p ∈ L → (p a ↔ p b) := fun c => alike L 2 fun ⟨l, ⟨d, e⟩, h⟩ => match l, d, e, h with
  | [], _, e, _ => absurd e (Nat.not_succ_le_zero _)
  | [_], _, e, _ => absurd (Nat.le_of_succ_le_succ e) (Nat.not_succ_le_zero _)
  | a :: b :: _, d, _, h => c ⟨a, b, d.1 b (.head _), fun p m => h p m a b (.head _) (.tail _ (.head _))⟩
/-- a and b exchanged -/
def swap (a b x : Nat) : Nat := if x = a then b else if x = b then a else x
theorem swap_a (a b : Nat) : swap a b a = b := ite_eq_left rfl
theorem swap_b (a b : Nat) : swap a b b = a := by
  by_cases h : b = a
  · rw [h]; exact ite_eq_left rfl
  · exact (ite_eq_right h).trans (ite_eq_left rfl)
theorem swap_ne {a b x : Nat} (h : x ≠ a) (k : x ≠ b) : swap a b x = x := (ite_eq_right h).trans (ite_eq_right k)
theorem swap_swap (a b x : Nat) : swap a b (swap a b x) = x := by
  by_cases h : x = a
  · rw [h, swap_a, swap_b]
  · by_cases k : x = b
    · rw [k, swap_b, swap_a]
    · rw [swap_ne h k, swap_ne h k]
theorem swap_keeps {L : List (Nat → Prop)} {a b : Nat} (h : ∀ p, p ∈ L → (p a ↔ p b)) : Keeps L (swap a b) (swap a b) := ⟨swap_swap a b, swap_swap a b, fun p m x => by
  by_cases e : x = a
  · rw [e, swap_a]; exact (h p m).symm
  · by_cases k : x = b
    · rw [k, swap_b]; exact h p m
    · rw [swap_ne e k]⟩
/-! ### What holds, and what does not -/
/-- the couple of n and n + 1 -/
def couple (n : Nat) : den (Rl .ind) := ⟨fun x y => (show Nat from x) = n ∧ (show Nat from y) = n + 1, fun _ _ _ => ⟨[fun x => x = n, fun x => x = n + 1], fun _ _ h x y =>
  and_congr (h.2.2 _ (.head _) x) (h.2.2 _ (.tail _ (.head _)) y)⟩⟩
theorem ru_fails : ¬ holds (RU den) := fun h =>
  let l : den (Ty.pred1 (Rl .ind)) := fun M => ∃ n : Nat, ∀ x y : Nat, holds (.app2 (V := den) M (x : Nat) (y : Nat)) ↔ ¬¬ (x = n ∧ y = n + 1)
  holds_ex.mp (h l) fun ⟨z, hz⟩ => by
    have at_ (x y : Nat) : holds (.app2 (V := den) z (x : Nat) (y : Nat)) ↔ ¬¬ y = x + 1 := (holds_iff.mp (hz x y)).symm.trans
      ⟨fun k n => holds_ex.mp k fun ⟨M, k⟩ => (holds_and.mp k).1 fun ⟨i, hi⟩ => (hi x y).mp (holds_and.mp k).2 fun e => n (e.2.trans (congrArg (· + 1) e.1.symm)),
       fun k => holds_ex.mpr fun c => c ⟨couple x, holds_and.mpr ⟨fun c => c ⟨x, fun _ _ => Iff.rfl⟩, fun c => k fun e => c ⟨rfl, e⟩⟩⟩⟩
    have ⟨L, hL⟩ := prop2 z
    refine two_alike L fun ⟨a, b, lt, e⟩ => ?_
    have m := (hL _ _ (swap_keeps e) a (a + 1)).mpr ((at_ a (a + 1)).mpr fun c => c rfl)
    rw [swap_a, swap_ne (Nat.succ_ne_self a) (fun k => Nat.lt_irrefl a (Nat.lt_trans (Nat.lt_succ_self a) (k ▸ lt)))] at m
    exact (at_ b (a + 1)).mp m fun k => Nat.ne_of_gt lt (Nat.succ.inj k)
theorem hu_fails : ¬ holds (HU den) := fun h => ru_fails (holds_imp.mp (third (raw_of_hu (presupposes_within .presupposed))) h)
theorem sums_hold : holds (SumsGiven den) := fun κ => holds_ex.mpr fun c => c ⟨fun x => ∃ θ : den (Ty.pred1 .ind), holds (.app1 (V := den) κ θ) ∧ holds (.app1 θ x),
  fun _ => holds_iff.mpr (holds_ex.trans (not_congr (not_congr (exists_congr fun _ => holds_and)))).symm⟩
theorem identity_holds : holds (Identity den) := holds_ex.mpr fun c => c ⟨⟨fun x y => (show Nat from x) = y, fun _ _ _ => ⟨[], fun σ τ h x y =>
    ⟨fun e : σ x = σ y => (h.2.1 x).symm.trans ((congrArg τ e).trans (h.2.1 y)), fun e => congrArg σ e⟩⟩⟩,
  fun x y => holds_iff.mpr ⟨fun h _ => holds_imp.mpr fun k n => h fun e : (show Nat from x) = y => k fun k => n (e ▸ k), fun h => holds_imp.mp (h fun z => (show Nat from x) = z) fun c => c rfl⟩⟩
end Pairings
/-- Identity and the sums of all classes of classes supposed, ṡ‘λ is still not given for every class λ of relations: not on either page. -/
theorem sums_identity_not_hu (w : Apparent) : ¬ ∀ V, QThm (sysWithin (V := V) w) (imp (QF.and (SumsGiven V) (Identity V)) (HU V)) := fun h =>
  Pairings.hu_fails (Pairings.holds_imp.mp (Pairings.third (h _)) (Pairings.holds_and.mpr ⟨Pairings.sums_hold, Pairings.identity_holds⟩))
end WithoutRed
end PM

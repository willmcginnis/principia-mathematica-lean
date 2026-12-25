import PM.WithoutRed.Exchange
import PM.WithoutRed.Tagged
/-!
  A structure for the third reading of "predicative" in which a class or a relation of relations between individuals need not be given
  (docs/REDUCIBILITY_MAP_RELATIONS.md): for ✱41·32, ✱41·33 and ✱42·21 (PM/WithoutRed/FailsSupports.lean).

  Comprehension. `UpToOne S`: as predicative functions of arguments of order 1 at most, that is, of individuals and of predicative functions of individuals, the system S
  grants only formulas in which an apparent variable is of no higher order than an argument, and what is applied is of the order next above at most, and predicative if it
  is applied to an argument or to an apparent variable. What it grants as functions of other arguments is not limited. The system of the Introduction is within this bound.

  The structure. The individuals are the numbers. A permutation e of the numbers carries each predicative function of individuals to another. Such a function is
  given by finitely many numbers p₀, p₁, …, and by what it says of p₀, of p₁, …, and of all the rest alike (`One`; for two arguments `Two`, which also may tell equals from others). A
  predicative function of these functions does not change its value, from some n on, when the numbers from n on are permuted (`Inv1`, `Inv2`). All other
  functions are there. So the class of the relation of n to itself alone is given for each n, and the class of these for all n; but not that for every other n.
-/
namespace PM
namespace WithoutRed
open QF
/-- The bound: see the header. -/
structure UpToOne {V : Ty → Type} (S : Sys V) : Prop where
  red : S.red = false
  one : ∀ {a : Ty} (ψ : V a → QF V), S.style.adm1 0 ψ → a.ord ≤ 1 → Within .orders ψ
  two : ∀ {a b : Ty} (ψ : V a → V b → QF V), S.style.adm2 0 ψ → max a.ord b.ord ≤ 1 → Within2 .orders ψ
theorem upToOne_within {V : Ty → Type} (w : Apparent) : UpToOne (sysWithin (V := V) w) := ⟨rfl, fun _ h _ => h.2.wide, fun _ h _ => h.2.wide⟩
namespace Supports
open Exchange (Corr)
/-! ## Positions in a list -/
/-- the position of x in p, or the length of p -/
def pos (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: p => bif Nat.beq x y then 0 else pos x p + 1
theorem beq_self : (x : Nat) → Nat.beq x x = true
  | 0 => rfl
  | x + 1 => beq_self x
theorem beq_perm (e : Corr) (x y : Nat) : Nat.beq (e.to x) (e.to y) = Nat.beq x y := by
  cases h : Nat.beq x y with
  | true => rw [Nat.eq_of_beq_eq_true h]; exact beq_self _
  | false => cases h' : Nat.beq (e.to x) (e.to y) with
    | false => rfl
    | true =>
      have k : x = y := (e.of_to x).symm.trans ((congrArg e.of (Nat.eq_of_beq_eq_true h')).trans (e.of_to y))
      rw [k, beq_self] at h; exact Bool.noConfusion h
theorem pos_perm (e : Corr) (x : Nat) : ∀ p : List Nat, pos (e.to x) (p.map e.to) = pos x p
  | [] => rfl
  | y :: p => by show (bif Nat.beq (e.to x) (e.to y) then 0 else pos (e.to x) (p.map e.to) + 1) = _; rw [beq_perm, pos_perm e x p]; rfl
theorem map_of (e : Corr) : ∀ p : List Nat, (p.map e.of).map e.to = p
  | [] => rfl
  | y :: p => by show e.to (e.of y) :: (p.map e.of).map e.to = _; rw [e.to_of, map_of e p]
theorem map_inj (e : Corr) : ∀ p q : List Nat, p.map e.to = q.map e.to → p = q
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: p, y :: q, h => by
    have h1 : e.to x = e.to y := (List.cons.inj h).1
    have h2 : p.map e.to = q.map e.to := (List.cons.inj h).2
    rw [map_inj e p q h2, (e.of_to x).symm.trans ((congrArg e.of h1).trans (e.of_to y))]
/-- From some degree on a list is not moved. -/
theorem map_self : ∀ p : List Nat, ∃ n, ∀ e : Corr, n ≤ e.deg → p.map e.to = p
  | [] => ⟨0, fun _ _ => rfl⟩
  | x :: p => have ⟨n, h⟩ := map_self p
    ⟨n + (x + 1), fun e he => by
      show e.to x :: p.map e.to = _
      rw [h e (Nat.le_trans (Nat.le_add_right _ _) he), e.fixed x (Nat.le_trans (Nat.le_add_left _ _) he)]⟩

/-! ## The values of the types -/
set_option genInjectivity false in
/-- The values of a type; whether they are the individuals, and then their numbers; whether they are of order 1 at most; and which correspond under a permutation. -/
structure Dom where
  T : Type
  num : Option (T → Nat)
  low : Bool
  rel : Corr → T → T → Prop
  total : ∀ e x, ∃ y, rel e x y
  onto : ∀ e y, ∃ x, rel e x y
  self : ∀ x, ∃ n, ∀ e : Corr, n ≤ e.deg → rel e x x
  right : ∀ {e x y z}, rel e x y → rel e x z → y = z
  left : ∀ {e x y z}, rel e x z → rel e y z → x = y
def points : Dom where
  T := Nat
  num := some id
  low := true
  rel e x y := e.to x = y
  total e x := ⟨e.to x, rfl⟩
  onto e y := ⟨e.of y, e.to_of y⟩
  self x := ⟨x + 1, fun e h => e.fixed x h⟩
  right h k := h.symm.trans k
  left {e x y _} h k := (e.of_to x).symm.trans ((congrArg e.of (h.trans k.symm)).trans (e.of_to y))
def plain (T : Type) : Dom where
  T := T
  num := none
  low := false
  rel _ x y := x = y
  total _ x := ⟨x, rfl⟩
  onto _ y := ⟨y, rfl⟩
  self _ := ⟨0, fun _ _ => rfl⟩
  right h k := h.symm.trans k
  left h k := h.trans k.symm
/-- a list, and something that is not moved -/
def coded (B : Type) : Dom where
  T := List Nat × B
  num := none
  low := true
  rel e x y := x.1.map e.to = y.1 ∧ x.2 = y.2
  total e x := ⟨(x.1.map e.to, x.2), rfl, rfl⟩
  onto e y := ⟨(y.1.map e.of, y.2), map_of e y.1, rfl⟩
  self x := have ⟨n, h⟩ := map_self x.1; ⟨n, fun e he => ⟨h e he, rfl⟩⟩
  right h k := Tagged.pair_eq (h.1.symm.trans k.1) (h.2.symm.trans k.2)
  left {e _ _ _} h k := Tagged.pair_eq (map_inj e _ _ (h.1.trans k.1.symm)) (h.2.trans k.2.symm)
/-- What a function of one individual, or of two, given by such a code says -/
def ev1 (f : List Nat × (Nat → Prop)) (x : Nat) : Prop := f.2 (pos x f.1)
def ev2 (f : List Nat × (Nat → Nat → Bool → Prop)) (x y : Nat) : Prop := f.2 (pos x f.1) (pos y f.1) (Nat.beq x y)
theorem ev1_rel {e : Corr} {f g : List Nat × (Nat → Prop)} (h : f.1.map e.to = g.1 ∧ f.2 = g.2) {x y : Nat} (k : e.to x = y) : ev1 f x ↔ ev1 g y := by
  unfold ev1; rw [← h.1, ← h.2, ← k, pos_perm]
theorem ev2_rel {e : Corr} {f g : List Nat × (Nat → Nat → Bool → Prop)} (h : f.1.map e.to = g.1 ∧ f.2 = g.2) {x x' y y' : Nat} (k : e.to x = x') (k' : e.to y = y') : ev2 f x y ↔ ev2 g x' y' := by
  unfold ev2; rw [← h.1, ← h.2, ← k, ← k', pos_perm, pos_perm, beq_perm]
/-- From some degree on, f has the same value for things that correspond. -/
def Inv1 (A : Dom) (f : A.T → Prop) : Prop := ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ x y, A.rel e x y → (f x ↔ f y)
def Inv2 (A B : Dom) (f : A.T → B.T → Prop) : Prop := ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ x x' y y', A.rel e x x' → B.rel e y y' → (f x y ↔ f x' y')
set_option genInjectivity false in
/-- a type of functions, and what each says -/
structure Fun (P : Type) where
  D : Dom
  ap : D.T → P
/-- the functions of one argument of a type: with codes, if they are predicative and their argument an individual -/
def pick1 (A : Dom) : Option (A.T → Nat) → Nat → Fun (A.T → Prop)
  | some num, 0 => ⟨coded (Nat → Prop), fun f x => ev1 f (num x)⟩
  | some _, k + 1 => ⟨plain { f : A.T → Prop // k + 1 = 0 → A.low = true → Inv1 A f }, fun f => f.1⟩
  | none, k => ⟨plain { f : A.T → Prop // k = 0 → A.low = true → Inv1 A f }, fun f => f.1⟩
def pick2 (A B : Dom) : Option (A.T → Nat) → Option (B.T → Nat) → Nat → Fun (A.T → B.T → Prop)
  | some num, some num', 0 => ⟨coded (Nat → Nat → Bool → Prop), fun f x y => ev2 f (num x) (num' y)⟩
  | some _, some _, k + 1 => ⟨plain { f : A.T → B.T → Prop // k + 1 = 0 → A.low = true → B.low = true → Inv2 A B f }, fun f => f.1⟩
  | some _, none, k => ⟨plain { f : A.T → B.T → Prop // k = 0 → A.low = true → B.low = true → Inv2 A B f }, fun f => f.1⟩
  | none, _, k => ⟨plain { f : A.T → B.T → Prop // k = 0 → A.low = true → B.low = true → Inv2 A B f }, fun f => f.1⟩
def fun1 (A : Dom) (k : Nat) : Fun (A.T → Prop) := pick1 A A.num k
def fun2 (A B : Dom) (k : Nat) : Fun (A.T → B.T → Prop) := pick2 A B A.num B.num k
def dom : Ty → Dom
  | .ind => points
  | .fn1 a k => (fun1 (dom a) k).D
  | .fn2 a b k => (fun2 (dom a) (dom b) k).D
def struct : PStruct where
  den τ := (dom τ).T
  ap1 {a k} := (fun1 (dom a) k).ap
  ap2 {a b k} := (fun2 (dom a) (dom b) k).ap
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
/-! ## What the types have -/
/-- The numbers of individuals that correspond are carried by the permutation. -/
def Fits (A : Dom) (o : Option (A.T → Nat)) : Prop := ∀ num, o = some num → ∀ {e x y}, A.rel e x y → e.to (num x) = num y
theorem fits : (τ : Ty) → Fits (dom τ) (dom τ).num
  | .ind => fun _ h _ _ _ k => by cases h; exact k
  | .fn1 a k => fun _ h => (none_ _ _ _ h).elim
  | .fn2 a b k => fun _ h => (none2 _ _ _ _ _ h).elim
where
  none_ (A : Dom) (o : Option (A.T → Nat)) (k : Nat) {num} (h : (pick1 A o k).D.num = some num) : False := by
    cases o with
    | none => exact nomatch h
    | some _ => cases k <;> exact nomatch h
  none2 (A B : Dom) (o : Option (A.T → Nat)) (o' : Option (B.T → Nat)) (k : Nat) {num} (h : (pick2 A B o o' k).D.num = some num) : False := by
    cases o with
    | none => exact nomatch h
    | some _ => cases o' with
      | none => exact nomatch h
      | some _ => cases k <;> exact nomatch h
/-- a predicative function of what is of order 1 at most keeps its value -/
theorem inv1 {A : Dom} : (o : Option (A.T → Nat)) → Fits A o → (f : (pick1 A o 0).D.T) → A.low = true → Inv1 A ((pick1 A o 0).ap f)
  | none, _, f, h => f.2 rfl h
  | some num, hA, f, _ => have ⟨n, h⟩ := (coded _).self f; ⟨n, fun e he _ _ k => ev1_rel (h e he) (hA num rfl k)⟩
theorem inv2 {A B : Dom} : (o : Option (A.T → Nat)) → (o' : Option (B.T → Nat)) → Fits A o → Fits B o' → (f : (pick2 A B o o' 0).D.T) → A.low = true → B.low = true → Inv2 A B ((pick2 A B o o' 0).ap f)
  | none, _, _, _, f, h, h' => f.2 rfl h h'
  | some _, none, _, _, f, h, h' => f.2 rfl h h'
  | some num, some num', hA, hB, f, _, _ => have ⟨n, h⟩ := (coded _).self f; ⟨n, fun e he _ _ _ _ k k' => ev2_rel (h e he) (hA num rfl k) (hB num' rfl k')⟩
/-- functions of order 1 that correspond say the same of what corresponds -/
theorem app1 {A : Dom} : (o : Option (A.T → Nat)) → (k : Nat) → Fits A o → (pick1 A o k).D.low = true → ∀ {e f g x y}, (pick1 A o k).D.rel e f g → A.rel e x y → ((pick1 A o k).ap f x ↔ (pick1 A o k).ap g y)
  | none, _, _, h => nomatch h
  | some _, _ + 1, _, h => nomatch h
  | some num, 0, hA, _ => fun h k => ev1_rel h (hA num rfl k)
theorem app2 {A B : Dom} : (o : Option (A.T → Nat)) → (o' : Option (B.T → Nat)) → (k : Nat) → Fits A o → Fits B o' → (pick2 A B o o' k).D.low = true →
    ∀ {e f g x x' y y'}, (pick2 A B o o' k).D.rel e f g → A.rel e x x' → B.rel e y y' → ((pick2 A B o o' k).ap f x y ↔ (pick2 A B o o' k).ap g x' y')
  | none, _, _, _, _, h => nomatch h
  | some _, none, _, _, _, h => nomatch h
  | some _, some _, _ + 1, _, _, h => nomatch h
  | some num, some num', 0, hA, hB, _ => fun h k k' => ev2_rel h (hA num rfl k) (hB num' rfl k')
theorem prop1 {a : Ty} (f : den (Ty.pred1 a)) (h : (dom a).low = true) : Inv1 (dom a) (struct.ap1 f) := inv1 _ (fits a) f h
theorem prop2 {a b : Ty} (f : den (Ty.pred2 a b)) (h : (dom a).low = true) (h' : (dom b).low = true) : Inv2 (dom a) (dom b) (struct.ap2 f) := inv2 _ _ (fits a) (fits b) f h h'
/-- What is of order 1 at most is marked so, and nothing else. -/
theorem low_of : {τ : Ty} → τ.ord ≤ 1 → (dom τ).low = true
  | .ind, _ => rfl
  | .fn1 a k, h => by
    have hk := zero_of_ord h; subst hk
    have ha : a = .ind := ind_of_ord (Nat.le_of_succ_le_succ h); subst ha; rfl
  | .fn2 a b k, h => by
    have hk := zero_of_ord h; subst hk
    have ho : max a.ord b.ord ≤ 0 := Nat.le_of_succ_le_succ h
    have ha : a = .ind := ind_of_ord (Nat.le_trans (le_max_left' _ _) ho); have hb : b = .ind := ind_of_ord (Nat.le_trans (le_max_right' _ _) ho); subst ha; subst hb; rfl
theorem num_ind : {a : Ty} → (dom a).num ≠ none → a = .ind
  | .ind, _ => rfl
  | .fn1 a k, h => (h (by
    show (pick1 _ _ _).D.num = none
    cases (dom a).num with | none => rfl | some _ => cases k <;> rfl)).elim
  | .fn2 a b k, h => (h (by
    show (pick2 _ _ _ _ _).D.num = none
    cases (dom a).num with | none => rfl | some _ => cases (dom b).num with | none => rfl | some _ => cases k <;> rfl)).elim
theorem of_low : {τ : Ty} → (dom τ).low = true → τ.ord ≤ 1
  | .ind, _ => Nat.zero_le _
  | .fn1 a k, h => by
    have h : (pick1 (dom a) (dom a).num k).D.low = true := h
    have e : a = .ind := num_ind fun e => by rw [e] at h; exact nomatch h
    subst e
    cases k with | zero => exact Nat.le_refl _ | succ _ => exact nomatch h
  | .fn2 a b k, h => by
    have h : (pick2 (dom a) (dom b) (dom a).num (dom b).num k).D.low = true := h
    have e : a = .ind := num_ind fun e => by rw [e] at h; exact nomatch h
    subst e
    have e : b = .ind := num_ind fun e => by rw [e] at h; exact nomatch h
    subst e
    cases k with | zero => exact Nat.le_refl _ | succ _ => exact nomatch h
/-! ## Quantifiers over things of order 1 at most keep the property -/
def rels (e : Corr) : {Γ : List Ty} → Env den Γ → Env den Γ → Prop
  | [], _, _ => True
  | τ :: _, v, w => (dom τ).rel e v.1 w.1 ∧ rels e v.2 w.2
theorem rels_get {e : Corr} : {Γ : List Ty} → {a : Ty} → (i : Place Γ a) → {v w : Env den Γ} → rels e v w → (dom a).rel e (i.get v) (i.get w)
  | _, _, .z, _, _, h => h.1
  | _, _, .s i, _, _, h => rels_get i h.2
theorem term_rel {Γ : List Ty} {a : Ty} : (t : Term den Γ a) → ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ v w : Env den Γ, rels e v w → (dom a).rel e (t.get v) (t.get w)
  | .place i => ⟨0, fun _ _ _ _ h => rels_get i h⟩
  | .var x => have ⟨n, h⟩ := (dom a).self x; ⟨n, fun e he _ _ _ => h e he⟩
def Firm {Γ : List Ty} (A : Frm den Γ) : Prop := ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ v w, rels e v w → (holds (A.den v) ↔ holds (A.den w))
theorem nn {p q : Prop} (h : p ↔ q) : ¬¬ p ↔ ¬¬ q := not_congr (not_congr h)
theorem firm {P : Ty → Bool} {n : Nat} (hn : n ≤ 1) (hP : ∀ τ, P τ = true → τ.ord ≤ n) : {Γ : List Ty} → (A : Frm den Γ) → A.Ok P n → (∀ {a : Ty}, Place Γ a → a.ord ≤ n) → Firm A
  | _, .atom _ _, _, _ => ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | _, @Frm.app1 _ _ a k f x, h, hΓ => match f, x with
    | .var _, .var _ => ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
    | .var f, .place i => by
      have hk : k = 0 := h.2.resolve_left fun h => h trivial
      subst hk
      exact have ⟨m, hm⟩ := prop1 f (low_of (Nat.le_trans (hΓ i) hn)); ⟨m, fun e he v w hv => nn (hm e he _ _ (rels_get i hv))⟩
    | .place j, x => have ⟨m, hm⟩ := term_rel x
      ⟨m, fun e he v w hv => nn (app1 _ _ (fits a) (low_of (τ := .fn1 a k) (Nat.le_trans (hΓ j) hn)) (rels_get j hv) (hm e he v w hv))⟩
  | _, @Frm.app2 _ _ a b k f x y, h, hΓ => match f with
    | .var f => if hk : k = 0 then by
        subst hk
        have ho : max a.ord b.ord ≤ 1 := Nat.le_trans (Nat.le_of_succ_le_succ h.1) hn
        have ⟨m1, h1⟩ := term_rel x
        have ⟨m2, h2⟩ := term_rel y
        exact have ⟨m, hm⟩ := prop2 f (low_of (Nat.le_trans (le_max_left' _ _) ho)) (low_of (Nat.le_trans (le_max_right' _ _) ho)); ⟨m + (m1 + m2), fun e he v w hv =>
          have l : m ≤ e.deg := Nat.le_trans (Nat.le_add_right _ _) he
          have l' : m1 + m2 ≤ e.deg := Nat.le_trans (Nat.le_add_left _ _) he
          nn (hm e l _ _ _ _ (h1 e (Nat.le_trans (Nat.le_add_right _ _) l') v w hv) (h2 e (Nat.le_trans (Nat.le_add_left _ _) l') v w hv))⟩
      else match x, y, h.2.resolve_right hk with
        | .var _, .var _, _ => ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
        | .place _, _, h => (h.1 trivial).elim
        | .var _, .place _, h => (h.2 trivial).elim
    | .place j => have ⟨m1, h1⟩ := term_rel x
      have ⟨m2, h2⟩ := term_rel y
      ⟨m1 + m2, fun e he v w hv => nn (app2 _ _ _ (fits a) (fits b) (low_of (τ := .fn2 a b k) (Nat.le_trans (hΓ j) hn)) (rels_get j hv)
        (h1 e (Nat.le_trans (Nat.le_add_right _ _) he) v w hv) (h2 e (Nat.le_trans (Nat.le_add_left _ _) he) v w hv))⟩
  | _, .neg A, h, hΓ => have ⟨m, hm⟩ := firm hn hP A h hΓ; ⟨m, fun e he v w hv => not_congr (hm e he v w hv)⟩
  | _, .or A B, h, hΓ => have ⟨m, hm⟩ := firm hn hP A h.1 hΓ; have ⟨m', hm'⟩ := firm hn hP B h.2 hΓ; ⟨m + m', fun e he v w hv =>
      not_congr (and_congr (not_congr (hm e (Nat.le_trans (Nat.le_add_right _ _) he) v w hv)) (not_congr (hm' e (Nat.le_trans (Nat.le_add_left _ _) he) v w hv)))⟩
  | _, .all τ A, h, hΓ => have ⟨m, hm⟩ := firm hn hP A h.2 (fun
      | .z => hP τ h.1
      | .s i => hΓ i); ⟨m, fun e he v w hv =>
        ⟨fun k (z : den τ) => have ⟨y, hy⟩ := (dom τ).onto e z; (hm e he (y, v) (z, w) ⟨hy, hv⟩).mp (k y),
         fun k (z : den τ) => have ⟨y, hy⟩ := (dom τ).total e z; (hm e he (z, v) (y, w) ⟨hy, hv⟩).mpr (k y)⟩⟩
/-! ## A code for each function that keeps its value -/
/-- the numbers below n -/
def below : Nat → List Nat
  | 0 => []
  | n + 1 => n :: below n
/-- Two numbers with one position there are the same, or neither is below n. -/
theorem pos_eq {x z : Nat} : ∀ n, pos z (below n) = pos x (below n) → z = x ∨ (n ≤ z ∧ n ≤ x)
  | 0, _ => .inr ⟨Nat.zero_le _, Nat.zero_le _⟩
  | n + 1, h => by
    have h : (bif Nat.beq z n then 0 else pos z (below n) + 1) = (bif Nat.beq x n then 0 else pos x (below n) + 1) := h
    have ne (y : Nat) (k : Nat.beq y n = false) (l : n ≤ y) : n + 1 ≤ y := Nat.lt_of_le_of_ne l fun e => by rw [← e, beq_self] at k; exact Bool.noConfusion k
    cases hz : Nat.beq z n with
    | true => cases hx : Nat.beq x n with
      | true => exact .inl ((Nat.eq_of_beq_eq_true hz).trans (Nat.eq_of_beq_eq_true hx).symm)
      | false => rw [hz, hx] at h; exact nomatch h
    | false => cases hx : Nat.beq x n with
      | true => rw [hz, hx] at h; exact nomatch h
      | false => rw [hz, hx] at h; exact (pos_eq n (Nat.succ.inj h)).imp id fun k => ⟨ne z hz k.1, ne x hx k.2⟩
/-- a permutation that takes z to x, and moves nothing else but x -/
theorem move (n z x : Nat) (h : z = x ∨ (n ≤ z ∧ n ≤ x)) : ∃ e : Corr, n ≤ e.deg ∧ e.to z = x ∧ (∀ w, w ≠ z → w ≠ x → e.to w = w) ∧ (z ≠ x → e.to x = z) :=
  if k : z = x then ⟨.id n, Nat.le_refl n, k, fun _ _ _ => rfl, fun c => (c k).elim⟩ else
    have ⟨hz, hx⟩ := h.resolve_left k
    ⟨.swap n z x hz hx, Nat.le_refl n, ite_eq_left (c := z = z) rfl, fun w h1 h2 => (ite_eq_right (c := w = z) h1).trans (ite_eq_right (c := w = x) h2),
      fun _ => (ite_eq_right (c := x = z) fun e => k e.symm).trans (ite_eq_left (c := x = x) rfl)⟩
theorem code1 {φ : Nat → Prop} (h : Inv1 points φ) : ∃ f : List Nat × (Nat → Prop), ∀ x, ev1 f x ↔ φ x :=
  have ⟨n, h⟩ := h
  ⟨(below n, fun i => ∃ z, pos z (below n) = i ∧ φ z), fun x => ⟨fun ⟨z, e, k⟩ => have ⟨e, he, hz, _⟩ := move n z x (pos_eq n e); (h e he z x hz).mp k, fun k => ⟨x, rfl, k⟩⟩⟩
theorem code2 {φ : Nat → Nat → Prop} (h : Inv2 points points φ) : ∃ f : List Nat × (Nat → Nat → Bool → Prop), ∀ x y, ev2 f x y ↔ φ x y :=
  have ⟨n, h⟩ := h
  have go {z w x y : Nat} (hz : z = x ∨ (n ≤ z ∧ n ≤ x)) (hw : w = y ∨ (n ≤ w ∧ n ≤ y)) (b : Nat.beq z w = Nat.beq x y) (k : φ z w) : φ x y :=
    have ⟨e, he, e1, e2, e3⟩ := move n z x hz
    if c : z = w then
      have c' : x = y := by rw [c, beq_self] at b; exact Nat.eq_of_beq_eq_true b.symm
      (h e he z x w y e1 (by rw [← c, ← c']; exact e1)).mp k
    else
      have c' : x ≠ y := fun c' => c (by rw [c', beq_self] at b; exact Nat.eq_of_beq_eq_true b)
      have ⟨w', e4, hw', d⟩ : ∃ w', e.to w = w' ∧ (w' = y ∨ (n ≤ w' ∧ n ≤ y)) ∧ x ≠ w' :=
        if d : w = x then
          have c2 : z ≠ x := fun e => c (e.trans d.symm)
          ⟨z, d ▸ e3 c2, .inr ⟨(hz.resolve_left c2).1, (hw.resolve_left fun e => c' (d.symm.trans e)).2⟩, fun e => c2 e.symm⟩
        else ⟨w, e2 w (fun e => c e.symm) d, hw, fun e => d e.symm⟩
      have ⟨g, hg, g1, g2, _⟩ := move n w' y hw'
      (h g hg x x w' y (g2 x d c') g1).mp ((h e he z x w w' e1 e4).mp k)
  ⟨(below n, fun i j b => ∃ z w, pos z (below n) = i ∧ pos w (below n) = j ∧ Nat.beq z w = b ∧ φ z w), fun x y =>
    ⟨fun ⟨_, _, e, e', b, k⟩ => go (pos_eq n e) (pos_eq n e') b k, fun k => ⟨x, y, rfl, rfl, rfl, k⟩⟩⟩
/-- Every function that keeps its value, where that is asked, is there. -/
theorem make1 : (a : Ty) → (k : Nat) → (φ : den a → Prop) → (k = 0 → (dom a).low = true → Inv1 (dom a) φ) → ∃ f : den (.fn1 a k), ∀ x, struct.ap1 f x ↔ φ x
  | .ind, 0, _, h => code1 (h rfl rfl)
  | .ind, _ + 1, φ, h => ⟨⟨φ, h⟩, fun _ => Iff.rfl⟩
  | .fn1 a j, k, φ, h => none_ _ (fn_none a j) k φ h
  | .fn2 a b j, k, φ, h => none_ _ (fn_none2 a b j) k φ h
where
  fn_none (a : Ty) (j : Nat) : (dom (.fn1 a j)).num = none := by
    show (pick1 _ _ _).D.num = none
    cases (dom a).num with | none => rfl | some _ => cases j <;> rfl
  fn_none2 (a b : Ty) (j : Nat) : (dom (.fn2 a b j)).num = none := by
    show (pick2 _ _ _ _ _).D.num = none
    cases (dom a).num with | none => rfl | some _ => cases (dom b).num with | none => rfl | some _ => cases j <;> rfl
  none_ {A : Dom} (o : Option (A.T → Nat)) (e : o = none) (k : Nat) (φ : A.T → Prop) (h : k = 0 → A.low = true → Inv1 A φ) : ∃ f : (pick1 A o k).D.T, ∀ x, (pick1 A o k).ap f x ↔ φ x := by
    subst e; exact ⟨⟨φ, h⟩, fun _ => Iff.rfl⟩
theorem make2 (a b : Ty) (k : Nat) (φ : den a → den b → Prop) (h : k = 0 → (dom a).low = true → (dom b).low = true → Inv2 (dom a) (dom b) φ) : ∃ f : den (.fn2 a b k), ∀ x y, struct.ap2 f x y ↔ φ x y :=
  match a, b, k, φ, h with
  | .ind, .ind, 0, _, h => code2 (h rfl rfl rfl)
  | .ind, .ind, _ + 1, φ, h => ⟨⟨φ, h⟩, fun _ _ => Iff.rfl⟩
  | .ind, .fn1 b j, k, φ, h => right _ _ (make1.fn_none b j) k φ h
  | .ind, .fn2 b c j, k, φ, h => right _ _ (make1.fn_none2 b c j) k φ h
  | .fn1 a j, _, k, φ, h => left _ _ (make1.fn_none a j) k φ h
  | .fn2 a c j, _, k, φ, h => left _ _ (make1.fn_none2 a c j) k φ h
where
  left {A B : Dom} (o : Option (A.T → Nat)) (o' : Option (B.T → Nat)) (e : o = none) (k : Nat) (φ : A.T → B.T → Prop) (h : k = 0 → A.low = true → B.low = true → Inv2 A B φ) :
      ∃ f : (pick2 A B o o' k).D.T, ∀ x y, (pick2 A B o o' k).ap f x y ↔ φ x y := by
    subst e; exact ⟨⟨φ, h⟩, fun _ _ => Iff.rfl⟩
  right {A B : Dom} (o : Option (A.T → Nat)) (o' : Option (B.T → Nat)) (e : o' = none) (k : Nat) (φ : A.T → B.T → Prop) (h : k = 0 → A.low = true → B.low = true → Inv2 A B φ) :
      ∃ f : (pick2 A B o o' k).D.T, ∀ x y, (pick2 A B o o' k).ap f x y ↔ φ x y := by
    subst e; cases o <;> exact ⟨⟨φ, h⟩, fun _ _ => Iff.rfl⟩
/-! ## The theorems of the systems within the bound are true there, and identity is identity -/
theorem sound {S : Sys den} (hS : UpToOne S) {p : QF den} (h : QThm S p) : holds p :=
  have nn' (q : QF den) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, struct.stable q⟩
  struct.sound hS.red
    (fun _ => fun {a k} ψ hψ =>
      have ⟨f, hf⟩ := make1 a k (fun x => holds (ψ x)) fun hk ha => by
        subst hk
        have ⟨A, hA, e⟩ := hS.one ψ hψ (of_low ha)
        subst e
        exact have ⟨n, h⟩ := firm (of_low ha) (fun _ => Apparent.orders.ord) A hA (fun | .z => Nat.le_refl _); ⟨n, fun e he x y k => h e he (x, ()) (y, ()) ⟨k, trivial⟩⟩
      ⟨f, fun x => (nn' (ψ x)).trans (nn (hf x).symm)⟩)
    (fun _ => fun {a b k} ψ hψ =>
      have ⟨f, hf⟩ := make2 a b k (fun x y => holds (ψ x y)) fun hk ha hb => by
        subst hk
        have ho := max_le' (of_low ha) (of_low hb)
        have ⟨A, hA, e⟩ := hS.two ψ hψ ho
        subst e
        exact have ⟨n, h⟩ := firm ho (fun _ => Apparent.orders.ord2) A hA (fun | .z => le_max_left' _ _ | .s .z => le_max_right' _ _)
          ⟨n, fun e he x x' y y' k k' => h e he (x, y, ()) (x', y', ()) ⟨k, k', trivial⟩⟩
      ⟨f, fun x y => (nn' (ψ x y)).trans (nn (hf x y).symm)⟩) h
theorem inv_eq {τ : Ty} (x : den τ) : Inv1 (dom τ) fun z => x = z :=
  have ⟨n, h⟩ := (dom τ).self x
  ⟨n, fun e he _ _ k => ⟨fun r => (dom τ).right (h e he) (r ▸ k), fun r => ((dom τ).left (r ▸ k) (h e he)).symm⟩⟩
instance : struct.Leibniz where
  ident {τ x _} := ⟨fun h => have ⟨f, hf⟩ := make1 τ 0 (fun z => x = z) fun _ _ => inv_eq x
      fun c => struct.holds_imp.mp (h f) (fun k => k ((hf x).mpr rfl)) fun k => c ((hf _).mp k),
    fun h => struct.stable _ fun k => h fun h => k (h ▸ fun _ => struct.holds_imp.mpr id)⟩
end Supports
end WithoutRed
end PM

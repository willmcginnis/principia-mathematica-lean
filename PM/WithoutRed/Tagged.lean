import PM.WithoutRed.EveryReading
/-!
  ✱38·3 is not a theorem on the reading of the Introduction, where x and y are functions (docs/REDUCIBILITY_MAP_RELATIONS.md).

  ✱38·3 speaks of the relation α♀,, of a class γ to y, γ = α ♀,, y. The class α ♀,, y is û{(∃x) . x ∈ α . u(♀y)x} (✱38·03), and so the
  function that defines the relation has the apparent variable x. If x is of a higher order than γ and y, that is more than these
  presuppose, and it is more than what is "of the lowest order compatible with its having that argument" (p. 56). Here y is a predicative
  function of functions φ!ẑ, of order 2, x a predicative function of such a y, of order 3, and x ♀ y is û(x!y), which is V or Λ as x!y is
  true or false. That x ♀ y exists, and is the same for identical x and for identical y, is a theorem of every system that grants matrices
  (`double_op`).

  Comprehension. `UpToTwo S`: the system S grants matrices, and as predicative functions of arguments of order 2 at most only formulas
  whose apparent variables are of no higher order than an argument. What it grants of arguments of higher order is not limited. The
  systems of the third reading are such (`upToTwo_within`).

  The structure. There is one individual. A function of one argument has a number besides its values, so that there are many functions
  with the same values: ✱13·01 tells them apart, and ✱20·01 does not. A `Corr` (PM/WithoutRed/Exchange.lean) permutes the numbers of
  functions of order 2. A predicative function of arguments of order 2 at most keeps its value under every permutation that leaves the
  numbers below some n where they are (`Inv1`, `Inv2`). Every other function is there without limitation. Quantifiers over things of
  order 2 at most keep the property (`firm`), since every such thing corresponds to one, and one to it.

  Let α consist of the x that are true of just the y with one certain even number. If y has an even number, some x in α is true of it and
  some is not, so that α ♀,, y is the class whose members are V and Λ, the class of all classes. If its number is odd, no x in α is true of
  it, and V is no member of α ♀,, y (`even_`, `odd_`). So no predicative function gives α♀,, (`no_rel`).
-/
namespace PM
namespace WithoutRed
open QF
namespace Tagged
open Exchange (Corr)

/-! ## The structure -/
set_option genInjectivity false in
/-- The values of a type, and which correspond when numbers are permuted: each to one, and one to it, and from some degree on to itself. -/
structure Dom where
  T : Type
  rel : Corr → T → T → Prop
  total : ∀ e x, ∃ y, rel e x y
  onto : ∀ e y, ∃ x, rel e x y
  self : ∀ x, ∃ n, ∀ e : Corr, n ≤ e.deg → rel e x x
  right : ∀ {e x y z}, rel e x y → rel e x z → y = z
  left : ∀ {e x y z}, rel e x z → rel e y z → x = y
/-- Each value corresponds to itself only. -/
def plain (T : Type) : Dom where
  T := T
  rel _ x y := x = y
  total _ x := ⟨x, rfl⟩
  onto _ y := ⟨y, rfl⟩
  self _ := ⟨0, fun _ _ => rfl⟩
  right h k := h.symm.trans k
  left h k := h.trans k.symm
theorem pair_eq {A B : Type} : {x y : A × B} → x.1 = y.1 → x.2 = y.2 → x = y
  | (_, _), (_, _), h, k => by cases h; cases k; rfl
/-- values with a number, which is permuted if `move` -/
def tags (move : Bool) (T : Type) : Dom where
  T := Nat × T
  rel e x y := (bif move then e.to x.1 else x.1) = y.1 ∧ x.2 = y.2
  total e x := ⟨(bif move then e.to x.1 else x.1, x.2), rfl, rfl⟩
  onto e y := ⟨(bif move then e.of y.1 else y.1, y.2), by cases move; exact rfl; exact e.to_of _, rfl⟩
  self x := ⟨x.1 + 1, fun e h => ⟨by cases move; exact rfl; exact e.fixed _ h, rfl⟩⟩
  right h k := pair_eq (h.1.symm.trans k.1) (h.2.symm.trans k.2)
  left {e x y z} h k := pair_eq (by
    have h := h.1.trans k.1.symm
    cases move with
    | false => exact h
    | true => exact (e.of_to x.1).symm.trans ((congrArg e.of h).trans (e.of_to y.1))) (h.2.trans k.2.symm)
/-- From some degree on, f has the same value for x and y if they correspond. -/
def Inv1 (A : Dom) (f : A.T → Prop) : Prop :=
  ¬¬ ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ x y, A.rel e x y → (¬¬ f x ↔ ¬¬ f y)
def Inv2 (A B : Dom) (f : A.T → B.T → Prop) : Prop :=
  ¬¬ ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ x x' y y', A.rel e x x' → B.rel e y y' → (¬¬ f x y ↔ ¬¬ f x' y')
def dom : Ty → Dom
  | .ind => plain Unit
  | .fn1 a k => tags (Nat.beq (Ty.fn1 a k).ord 2) { f : (dom a).T → Prop // k = 0 → a.ord ≤ 2 → Inv1 (dom a) f }
  | .fn2 a b k => plain { f : (dom a).T → (dom b).T → Prop // k = 0 → max a.ord b.ord ≤ 2 → Inv2 (dom a) (dom b) f }
def struct : PStruct where
  den τ := (dom τ).T
  ap1 {a k} f x := (Prod.snd (α := Nat) (β := { f : (dom a).T → Prop // k = 0 → a.ord ≤ 2 → Inv1 (dom a) f }) f).1 x
  ap2 {a b k} f x y := Subtype.val (p := fun f : (dom a).T → (dom b).T → Prop => k = 0 → max a.ord b.ord ≤ 2 → Inv2 (dom a) (dom b) f) f x y
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
theorem prop1 {a : Ty} (f : den (Ty.pred1 a)) (h : a.ord ≤ 2) : Inv1 (dom a) (struct.ap1 f) :=
  (Prod.snd (α := Nat) (β := { f : (dom a).T → Prop // 0 = 0 → a.ord ≤ 2 → Inv1 (dom a) f }) f).2 rfl h
theorem prop2 {a b : Ty} (f : den (Ty.pred2 a b)) (h : max a.ord b.ord ≤ 2) : Inv2 (dom a) (dom b) (struct.ap2 f) :=
  Subtype.property (p := fun f : (dom a).T → (dom b).T → Prop => 0 = 0 → max a.ord b.ord ≤ 2 → Inv2 (dom a) (dom b) f) f rfl h

/-! ## Quantifiers over things of order 2 at most keep the property -/
/-- values that correspond, one by one, to others -/
def rels (e : Corr) : {Γ : List Ty} → Env den Γ → Env den Γ → Prop
  | [], _, _ => True
  | τ :: _, v, w => (dom τ).rel e v.1 w.1 ∧ rels e v.2 w.2
theorem rels_get {e : Corr} : {Γ : List Ty} → {a : Ty} → (i : Place Γ a) → {v w : Env den Γ} → rels e v w → (dom a).rel e (i.get v) (i.get w)
  | _, _, .z, _, _, h => h.1
  | _, _, .s i, _, _, h => rels_get i h.2
theorem term_rel {Γ : List Ty} {a : Ty} : (t : Term den Γ a) →
    ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ v w : Env den Γ, rels e v w → (dom a).rel e (t.get v) (t.get w)
  | .place i => ⟨0, fun _ _ _ _ h => rels_get i h⟩
  | .var x => have ⟨n, h⟩ := (dom a).self x; ⟨n, fun e he _ _ _ => h e he⟩
/-- What is of order 1 at most corresponds to itself only. -/
theorem flat {e : Corr} : {τ : Ty} → τ.ord ≤ 1 → {x y : den τ} → (dom τ).rel e x y → x = y
  | .ind, _, _, _, h => h
  | .fn2 _ _ _, _, _, _, h => h
  | .fn1 a k, ho, x, y, h => by
    have hb : Nat.beq (Ty.fn1 a k).ord 2 = false := by
      cases hb : Nat.beq (Ty.fn1 a k).ord 2 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb ▸ ho) (by decide)
    have h1 := h.1
    rw [hb] at h1
    exact pair_eq h1 h.2
/-- `Inv1` for a formula with places -/
def Firm {Γ : List Ty} (A : Frm den Γ) : Prop :=
  ¬¬ ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ v w, rels e v w → (holds (A.den v) ↔ holds (A.den w))
theorem firm {P : Ty → Bool} {n : Nat} (hn : n ≤ 2) (hP : ∀ τ, P τ = true → τ.ord ≤ n) : {Γ : List Ty} → (A : Frm den Γ) → A.Ok P n →
    (∀ {a : Ty}, Place Γ a → a.ord ≤ n) → Firm A
  | _, .atom _ _, _, _ => fun c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | _, @Frm.app1 _ _ a k f x, h, hΓ => match f, x with
    | .var _, .var _ => fun c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
    -- a predicative function of a place, which is of order 2 at most
    | .var f, .place i => by
      have hk : k = 0 := h.2.resolve_left fun h => h trivial
      subst hk
      exact fun c => prop1 f (Nat.le_trans (hΓ i) hn) fun ⟨m, hm⟩ => c ⟨m, fun e he v w hv => hm e he _ _ (rels_get i hv)⟩
    -- a place, which is of order 2 at most, applied to what is of order 1 at most: only the number of the function changes
    | .place j, x => fun c =>
      have ha : a.ord ≤ 1 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right (a.ord + 1) k) (Nat.le_trans (hΓ j) hn))
      have ⟨m, hm⟩ := term_rel x
      c ⟨m, fun e he v w hv => by
        have hx := flat ha (hm e he v w hv)
        have hf := (rels_get j hv).2
        show ¬¬ (Prod.snd (α := Nat) (β := { f : (dom a).T → Prop // k = 0 → a.ord ≤ 2 → Inv1 (dom a) f }) (j.get v)).1 (x.get v) ↔
          ¬¬ (Prod.snd (α := Nat) (β := { f : (dom a).T → Prop // k = 0 → a.ord ≤ 2 → Inv1 (dom a) f }) (j.get w)).1 (x.get w)
        rw [hx, hf]⟩
  | _, @Frm.app2 _ _ a b k f x y, h, hΓ => match f with
    | .var f => if hk : k = 0 then by
        subst hk
        have ho : max a.ord b.ord ≤ 2 := Nat.le_trans (Nat.le_of_succ_le_succ h.1) hn
        have ⟨m1, h1⟩ := term_rel x
        have ⟨m2, h2⟩ := term_rel y
        exact fun c => prop2 f ho fun ⟨m, hm⟩ => c ⟨m + (m1 + m2), fun e he v w hv =>
          have l : m ≤ e.deg := Nat.le_trans (Nat.le_add_right _ _) he
          have l' : m1 + m2 ≤ e.deg := Nat.le_trans (Nat.le_add_left _ _) he
          hm e l _ _ _ _ (h1 e (Nat.le_trans (Nat.le_add_right _ _) l') v w hv) (h2 e (Nat.le_trans (Nat.le_add_left _ _) l') v w hv)⟩
      else match x, y, h.2.resolve_right hk with
        | .var _, .var _, _ => fun c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
        | .place _, _, h => (h.1 trivial).elim
        | .var _, .place _, h => (h.2 trivial).elim
    | .place j => fun c =>
      have ho : max a.ord b.ord ≤ 1 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right (max a.ord b.ord + 1) k) (Nat.le_trans (hΓ j) hn))
      have ⟨m1, h1⟩ := term_rel x
      have ⟨m2, h2⟩ := term_rel y
      c ⟨m1 + m2, fun e he v w hv => by
        have hx := flat (Nat.le_trans (le_max_left' _ _) ho) (h1 e (Nat.le_trans (Nat.le_add_right _ _) he) v w hv)
        have hy := flat (Nat.le_trans (le_max_right' _ _) ho) (h2 e (Nat.le_trans (Nat.le_add_left _ _) he) v w hv)
        have hf : j.get v = j.get w := rels_get j hv
        show ¬¬ struct.ap2 (j.get v) (x.get v) (y.get v) ↔ ¬¬ struct.ap2 (j.get w) (x.get w) (y.get w)
        rw [hx, hy, hf]⟩
  | _, .neg A, h, hΓ => fun c => firm hn hP A h hΓ fun ⟨m, hm⟩ => c ⟨m, fun e he v w hv => not_congr (hm e he v w hv)⟩
  | _, .or A B, h, hΓ => fun c => firm hn hP A h.1 hΓ fun ⟨m, hm⟩ => firm hn hP B h.2 hΓ fun ⟨m', hm'⟩ => c ⟨m + m', fun e he v w hv =>
      not_congr (and_congr (not_congr (hm e (Nat.le_trans (Nat.le_add_right _ _) he) v w hv)) (not_congr (hm' e (Nat.le_trans (Nat.le_add_left _ _) he) v w hv)))⟩
  | _, .all τ A, h, hΓ => fun c => firm hn hP A h.2 (fun
      | .z => hP τ h.1
      | .s i => hΓ i) fun ⟨m, hm⟩ => c ⟨m, fun e he v w hv =>
        ⟨fun k (z : den τ) => have ⟨y, hy⟩ := (dom τ).onto e z; (hm e he (y, v) (z, w) ⟨hy, hv⟩).mp (k y),
         fun k (z : den τ) => have ⟨y, hy⟩ := (dom τ).total e z; (hm e he (z, v) (y, w) ⟨hy, hv⟩).mpr (k y)⟩⟩
end Tagged

/-! ## The bound, and soundness -/
/-- The system has comprehension at least for matrices, and neither ✱12·1 nor ✱12·11. Of arguments of order 2 at most it counts as predicative
    functions only formulas in which an apparent variable is of no higher order than an argument, and what is applied is of the order
    next above at most, and predicative if it is applied to an argument or to an apparent variable. What it counts as one of arguments
    of higher order is not limited. -/
structure UpToTwo {V : Ty → Type} (S : Sys V) : Prop where
  low : Low false S
  red : S.red = false
  one : ∀ {a : Ty} (ψ : V a → QF V), S.style.adm1 0 ψ → a.ord ≤ 2 → Within .orders ψ
  two : ∀ {a b : Ty} (ψ : V a → V b → QF V), S.style.adm2 0 ψ → max a.ord b.ord ≤ 2 → Within2 .orders ψ
theorem upToTwo_within {V : Ty → Type} (w : Apparent) : UpToTwo (sysWithin (V := V) w) :=
  ⟨(presupposes_within w).low, rfl, fun _ h _ => h.2.wide, fun _ h _ => h.2.wide⟩
namespace Tagged
theorem sound {S : Sys den} (hS : UpToTwo S) {p : QF den} (h : QThm S p) : holds p :=
  have nn (q : QF den) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, struct.stable q⟩
  struct.sound hS.red
    (fun _ => fun {a k} ψ hψ => ⟨(0, ⟨fun x => holds (ψ x), fun hk ha => by
      subst hk
      have ⟨A, hA, e⟩ := hS.one ψ hψ ha
      subst e
      exact fun c => firm ha (fun _ => Apparent.orders.ord) A hA (fun | .z => Nat.le_refl _) fun ⟨n, h⟩ => c ⟨n, fun e he x y k =>
        not_congr (not_congr (h e he (x, ()) (y, ()) ⟨k, trivial⟩))⟩⟩), fun x => nn (ψ x)⟩)
    (fun _ => fun {a b k} ψ hψ => ⟨⟨fun x y => holds (ψ x y), fun hk ha => by
      subst hk
      have ⟨A, hA, e⟩ := hS.two ψ hψ ha
      subst e
      exact fun c => firm ha (fun _ => Apparent.orders.ord2) A hA (fun | .z => le_max_left' _ _ | .s .z => le_max_right' _ _) fun ⟨n, h⟩ =>
        c ⟨n, fun e he x x' y y' k k' => not_congr (not_congr (h e he (x, y, ()) (x', y', ()) ⟨k, k', trivial⟩))⟩⟩, fun x y => nn (ψ x y)⟩) h

/-! ## Identity is identity -/
theorem holds_imp {p q : QF den} : holds (imp p q) ↔ (holds p → holds q) := struct.holds_imp
theorem holds_and {p q : QF den} : holds (QF.and p q) ↔ (holds p ∧ holds q) := struct.holds_and
theorem holds_ex {τ : Ty} {φ : den τ → QF den} : holds (ex φ) ↔ ¬¬ ∃ d, holds (φ d) := struct.holds_ex
/-- For each x some predicative function is true of x alone. -/
theorem inv_eq {τ : Ty} (x : den τ) : Inv1 (dom τ) fun z => x = z := fun c =>
  have ⟨n, h⟩ := (dom τ).self x
  c ⟨n, fun e he _ _ k => not_congr (not_congr ⟨fun r => (dom τ).right (h e he) (r ▸ k), fun r => ((dom τ).left (r ▸ k) (h e he)).symm⟩)⟩
instance : struct.Leibniz where
  ident {_ x _} := ⟨fun h => holds_imp.mp (h (0, ⟨fun z => x = z, fun _ _ => inv_eq x⟩)) fun c => c rfl,
    fun h => struct.stable _ fun k => h fun h => k (h ▸ fun _ => holds_imp.mpr id)⟩
open Arg (Sym)
open PStruct (Given given_app holds_el holds_eq holds_rel given_rel mem_of_given rel_of_given)

/-! ## The operation -/
section
variable {V : Ty → Type} {S : Sys V}
/-- the type of y: predicative functions of functions φ!ẑ, of order 2 -/
abbrev Y : Ty := Ty.pred1 (Ty.pred1 .ind)
/-- the type of x: predicative functions of such a y, of order 3 -/
abbrev X : Ty := Ty.pred1 Y
/-- the kind of x ♀ y: classes of individuals -/
abbrev K : Arg := .cls (.ind .ind)
/-- x ♀ y = û(x!y) -/
abbrev op : Sym V (.ind X) → Sym V (.ind Y) → Sym V K := fun x y _ => .app1 x y
/-- û(p) is given, whatever the proposition p is: it is V or Λ. -/
theorem rep_const (hS : Low false S) (p : QF V) : Rep1 S fun _ : V .ind => p :=
  let t : QF V := .or (.atom "p" []) (.neg (.atom "p" []))
  have h1 : QThm S (ex fun φ : V (Ty.pred1 .ind) => .all fun x => iff t (.app1 φ x)) :=
    .compr1 hS.compr _ (hS.b1 _ (.or (.atom "p" []) (.neg (.atom "p" []))))
  have h2 : QThm S (ex fun φ : V (Ty.pred1 .ind) => .all fun x => iff (.neg t) (.app1 φ x)) :=
    .compr1 hS.compr _ (hS.b1 _ (.neg (.or (.atom "p" []) (.neg (.atom "p" [])))))
  have l : QThm S (imp (ex fun φ : V (Ty.pred1 .ind) => .all fun x => iff t (.app1 φ x))
      (imp (ex fun φ : V (Ty.pred1 .ind) => .all fun x => iff (.neg t) (.app1 φ x)) (ex fun φ : V (Ty.pred1 .ind) => .all fun x => iff p (.app1 φ x)))) :=
    byLogic% 10000
  QThm.mp h2 (QThm.mp h1 l)
/-- The condition that the library sets for ♀, that x ♀ y exists and is the same for identical x and for identical y, is a theorem of every
    system that grants matrices. -/
theorem double_op (hS : Low false S) : Double S (op (V := V)) := by
  have rp (x : V X) (y : V Y) : Rep1 S (op x y) := rep_const hS _
  have own (χ : V (Ty.pred1 .ind)) : Rep1 S (pf χ) := .compr1 hS.compr _ (hS.b1 _ (.app1 χ))
  have both {E p q : QF V} (h : QThm S (imp E (imp p q))) (k : QThm S (imp E (imp q p))) : QThm S (imp E (.all fun _ : V .ind => iff p q)) :=
    have l : QThm S (imp (imp E (imp p q)) (imp (imp E (imp q p)) (imp E (.all fun _ : V .ind => iff p q)))) := byLogic% 1000
    QThm.mp k (QThm.mp h l)
  refine ⟨fun x y => ?_, fun x x' y => ?_, fun x y y' => ?_⟩
  · have e (θ χ : V (Ty.pred1 .ind)) := qiffIffCongr (clsEq_rep hS (pf χ) (op x y) (own χ)) (clsEq_rep hS (pf χ) (pf θ) (own χ))
    have l : QThm S (imp (ex fun φ : V (Ty.pred1 .ind) => .all fun u => iff (.app1 x y) (.app1 φ u))
        (ex fun θ : V (Ty.pred1 .ind) => .all fun χ : V (Ty.pred1 .ind) =>
          iff (.all fun u => iff (.app1 χ u) (.app1 x y)) (.all fun u => iff (.app1 χ u) (.app1 θ u)))) := byLogic% 10000
    exact QThm.mp (QThm.mp (rp x y) l) (qiffMpr (q10_11_281 fun θ => iff_all' _ _ fun χ => e θ χ))
  · exact qsyl (both (mono_rep (fun z : V X => .app1 z y) (.compr1 hS.compr _ (hS.b1 _ (.arg1 y))) x x')
      (mono_rep_neg (fun z : V X => .app1 z y) (.compr1 hS.compr _ (hS.b1 _ (.neg (.arg1 y)))) x x')) (qiffMpr (clsEq_rep hS (op x y) (op x' y) (rp x y)))
  · exact qsyl (both (mono_rep (fun z : V Y => .app1 x z) (.compr1 hS.compr _ (hS.b1 _ (.app1 x))) y y')
      (mono_rep_neg (fun z : V Y => .app1 x z) (.compr1 hS.compr _ (hS.b1 _ (.neg (.app1 x)))) y y')) (qiffMpr (clsEq_rep hS (op x y) (op x y') (rp x y)))
end

/-! ## In the structure -/
theorem le_two (n : Nat) : n ≤ 2 * n := Nat.le_trans (Nat.le_add_right n n) (Nat.le_of_eq (Nat.two_mul n).symm)
/-- the number of a y -/
def num (y : den Y) : Nat :=
  Prod.fst (α := Nat) (β := { f : (dom (Ty.pred1 .ind)).T → Prop // 0 = 0 → (Ty.pred1 .ind).ord ≤ 2 → Inv1 (dom (Ty.pred1 .ind)) f }) y
/-- the function that is true of every value of a type -/
def univ (τ : Ty) : den (Ty.pred1 τ) := (0, ⟨fun _ => True, fun _ _ c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩⟩)
/-- the class of all classes of individuals -/
abbrev U : den (Ty.pred1 (Ty.pred1 .ind)) := univ (Ty.pred1 .ind)
/-- the y with the number n that is true of every function φ!ẑ -/
def yOf (n : Nat) : den Y := (n, (univ (Ty.pred1 .ind)).2)
/-- the x that is true of the y with the number n -/
def one (n : Nat) : den X := (0, ⟨fun y : den Y => num y = n, fun _ _ c => c ⟨n + 1, fun e he y y' h =>
  have h1 : e.to (num y) = num y' := h.1
  not_congr (not_congr ⟨fun r => h1.symm.trans ((congrArg e.to r).trans (e.fixed n he)),
    fun r => (e.of_to _).symm.trans ((congrArg e.of (h1.trans (r.trans (e.fixed n he).symm))).trans (e.of_to n))⟩)⟩⟩)
/-- α: the x that are true of the y with a certain even number -/
def al : den (Ty.pred1 X) := (0, ⟨fun x => ∃ n, ∀ y : den Y, ¬¬ struct.ap1 x y ↔ ¬¬ num y = 2 * n, fun _ h => absurd h (by decide)⟩)
abbrev A : Sym den (.cls (.ind X)) := Arg.app (.cls (.ind X)) al
/-- `u = x ♀ y` is given as a function of u and x, for each y: x is of order 3, so nothing is asked of it. -/
theorem given_op (y : den Y) : ∃ ρ, Given (.rel K (.ind X)) (opRight (k := .ind X) (l := .ind Y) (m := K) op y) ρ :=
  ⟨⟨fun χ x => holds (symEq (k := K) (Arg.app K χ) (op x y)), fun _ h => absurd h (by decide)⟩,
   given_rel (k := K) (l := .ind X) fun θ χ η ζ h k => by
    have k : (η : den X) = ζ := k
    subst k
    refine Iff.trans ?_ (show holds (symEq (k := K) (Arg.app K χ) (op η y)) ↔ ¬¬ holds (symEq (k := K) (Arg.app K χ) (op η y)) from ⟨fun h k => k h, struct.stable _⟩)
    exact holds_eq.trans (Iff.trans (not_congr (not_congr (exists_congr fun φ => and_congr ⟨fun k => h.both k, fun k => h.trans k⟩ Iff.rfl))) holds_eq.symm)⟩
theorem holds_opEq (u : den (Ty.pred1 .ind)) (x : den X) (y : den Y) :
    holds (symEq (k := K) (Arg.app K u) (op x y)) ↔ ∀ i : den .ind, (¬¬ struct.ap1 u i ↔ ¬¬ struct.ap1 x y) :=
  holds_eq.trans ⟨fun h i => ⟨fun a b => h fun ⟨_, h1, h2⟩ => ((h2 i).mpr ((h1 i).mp a)) b, fun a b => h fun ⟨_, h1, h2⟩ => ((h1 i).mpr ((h2 i).mp a)) b⟩,
    fun h c => c ⟨u, given_app K u, fun i => (h i).symm⟩⟩
/-- The class u is a member of α ♀,, y if it is û(x!y) for some x in α. -/
theorem mem_img (u : den (Ty.pred1 .ind)) (y : den Y) :
    holds (opImg (k := .ind X) (l := .ind Y) (m := K) op A y (Arg.app K u)) ↔
      ¬¬ ∃ x : den X, ¬¬ struct.ap1 al x ∧ ∀ i : den .ind, (¬¬ struct.ap1 u i ↔ ¬¬ struct.ap1 x y) :=
  have ⟨_, hρ⟩ := given_op y
  holds_ex.trans (not_congr (not_congr (exists_congr fun x => holds_and.trans (and_congr
    (mem_of_given (k := .ind X) (given_app (.cls (.ind X)) al) (given_app (.ind X) x))
    ((rel_of_given (k := K) (l := .ind X) hρ (given_app K u) (given_app (.ind X) x)).trans (holds_opEq u x y))))))
theorem holds_U (θ : den (Ty.pred1 .ind)) : holds (Arg.app (.cls K) U (Arg.app K θ)) :=
  (holds_el K _ _).mpr fun c => c ⟨θ, given_app K θ, fun c => c trivial⟩
/-- For a y with an even number α ♀,, y is the class of all classes; -/
theorem even_ {n : Nat} {y : den Y} (hy : num y = 2 * n) : holds (symEq (k := .cls K) (Arg.app (.cls K) U) (opImg (k := .ind X) (l := .ind Y) (m := K) op A y)) :=
  holds_eq.mpr fun c => c ⟨U, given_app (.cls K) U, fun θ => ⟨fun _ => holds_U θ, fun _ => (mem_img θ y).mpr fun c =>
    -- θ is V, if it is true of the one individual, and Λ if not
    have no : ¬ struct.ap1 θ (show den .ind from ()) := fun t =>
      c ⟨one (2 * n), fun c => c ⟨n, fun _ => Iff.rfl⟩, fun i => by cases i; exact ⟨fun _ c => c hy, fun _ c => c t⟩⟩
    c ⟨one (2 * (n + 1)), fun c => c ⟨n + 1, fun _ => Iff.rfl⟩, fun i => by cases i; exact ⟨fun t => (t no).elim, fun t => (t fun t =>
      Nat.lt_irrefl (2 * n) (Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) (t.symm.trans hy))).elim⟩⟩⟩⟩
/-- for one with an odd number it is not. -/
theorem odd_ {n : Nat} {y : den Y} (hy : num y = 2 * n + 1) :
    ¬ holds (symEq (k := .cls K) (Arg.app (.cls K) U) (opImg (k := .ind X) (l := .ind Y) (m := K) op A y)) :=
  fun h => holds_eq.mp h fun ⟨_, h1, h2⟩ =>
    (mem_img (univ .ind) y).mp ((h2 (univ .ind)).mpr ((h1 (univ .ind)).mp (holds_U _))) fun ⟨_, hx, hi⟩ => hx fun ⟨m, hm⟩ =>
      (hm y).mp ((hi (show den .ind from ())).mp fun c => c trivial) fun e => Exchange.even_ne_odd m n (e.symm.trans hy)
/-- So nothing gives α♀,,, the relation of α ♀,, y to y. -/
theorem no_rel (ρ : den (Ty.pred2 (Ty.pred1 (Ty.pred1 .ind)) Y))
    (h : Given (.rel (.cls K) (.ind Y)) (opLeft (k := .cls (.ind X)) (l := .ind Y) (m := .cls K) (opImg op) A) ρ) : False :=
  prop2 ρ (by decide) fun ⟨n, hn⟩ =>
    let e := Exchange.Corr.swap n (2 * n) (2 * n + 1) (le_two n) (Nat.le_succ_of_le (le_two n))
    have r : (dom Y).rel e (yOf (2 * n)) (yOf (2 * n + 1)) := ⟨ite_eq_left (c := 2 * n = 2 * n) rfl, rfl⟩
    (holds_el (.cls K) _ _).mp ((h U (yOf (2 * n))).mp (even_ rfl)) fun ⟨χ, hχ, t⟩ =>
      have ⟨χ', hr⟩ := (dom (Ty.pred1 (Ty.pred1 .ind))).total e χ
      have s : ¬¬ struct.ap2 ρ χ' (yOf (2 * n + 1)) := (hn e (Nat.le_refl _) χ χ' _ _ hr r).mp t
      -- χ' has the values of χ, and so gives the same class
      have hχ' : Given (.cls K) (Arg.app (.cls K) U) χ' := fun θ => (hχ θ).trans (by
        have same : struct.ap1 χ = struct.ap1 χ' := congrArg Subtype.val hr.2
        refine (holds_el K _ _).trans (Iff.trans ?_ (holds_el K _ _).symm)
        refine not_congr (not_congr (exists_congr fun φ => and_congr Iff.rfl ?_))
        show ¬¬ struct.ap1 χ φ ↔ ¬¬ struct.ap1 χ' φ
        rw [same])
      odd_ rfl ((h U (yOf (2 * n + 1))).mpr ((holds_el (.cls K) _ _).mpr fun c => c ⟨χ', hχ', s⟩))
end Tagged

open Tagged (X Y K A al op yOf den struct holds_ex holds_and double_op univ even_ no_rel)
open Arg (Sym)
open PStruct (given_app holds_eq holds_rel mem_of_given)
/-- ✱38·3 `α♀,,‘‘β = γ̂{(∃y) . y ∈ β . γ = α ♀,, y} = γ̂{(∃y) . y ∈ β . γ = ♀y‘‘α}` fails where x and y are functions, x of a higher order than y and
    than γ. The class of all classes is α ♀,, y for some y, and it is no member of α♀,,‘‘β, since α♀,, is not given. -/
theorem fails_38_3_functions (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, UpToTwo (Sf V)) :
    ¬ ∀ (V : Ty → Type) (op : Sym V (.ind X) → Sym V (.ind Y) → Sym V K), Double (Sf V) op → ∀ (α : V (Ty.pred1 X)) (β : V (Ty.pred1 Y)),
      QThm (Sf V) (QF.and
        (symEq (symImg (opLeft (opImg op) (Arg.app (.cls (.ind X)) α)) (Arg.app (.cls (.ind Y)) β)) fun γ =>
          symEx fun y => QF.and (symMem y (Arg.app (.cls (.ind Y)) β)) (symEq γ (opImg op (Arg.app (.cls (.ind X)) α) y)))
        (symEq (k := .cls (.cls K)) (fun γ => symEx fun y => QF.and (symMem y (Arg.app (.cls (.ind Y)) β)) (symEq γ (opImg op (Arg.app (.cls (.ind X)) α) y)))
          fun γ => symEx fun y => QF.and (symMem y (Arg.app (.cls (.ind Y)) β)) (symEq γ (symImg (opRight op y) (Arg.app (.cls (.ind X)) α))))) := fun h =>
  holds_eq.mp (holds_and.mp (Tagged.sound (hS den) (h den op (double_op (hS den).low) al (univ Y)))).1 fun ⟨_, h1, h2⟩ =>
    have r := holds_ex.mpr fun c => c ⟨yOf 0, holds_and.mpr ⟨(mem_of_given (k := .ind Y) (given_app (.cls (.ind Y)) (univ Y)) (given_app (.ind Y) (yOf 0))).mpr
      fun c => c trivial, even_ (n := 0) rfl⟩⟩
    holds_ex.mp ((h1 Tagged.U).mpr ((h2 Tagged.U).mp r)) fun ⟨_, hy⟩ => holds_rel.mp (holds_and.mp hy).2 fun ⟨ρ, _, _, hρ, _⟩ => no_rel ρ hρ
end WithoutRed
end PM

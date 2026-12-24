import PM.WithoutRed.Periodic
import PM.WithoutRed.Limit
import PM.WithoutRed.Symbols
/-!
  A structure for the systems in which a predicative function of individuals has apparent variables for individuals at most
  (docs/REDUCIBILITY_MAP_RELATIONS.md). PM/WithoutRed/EveryReading.lean shows with it that some propositions of ✱37 and ✱38 fail on
  each of the three readings of "predicative" that the page compares.

  Comprehension. `IndividualsOnly r S` (PM/WithoutRed/Periodic.lean): the system S has neither ✱12·1 nor ✱12·11, and counts as
  predicative, among the functions of individuals, only formulas built by ∼, ∨ and quantifiers over individuals from predicative
  function variables. On the first reading of F! a function of an individual and a function is limited in the same way for each value
  of the function; on the second it is not limited. What S admits as a function of functions only is not limited on either.

  The structure. The individuals are those of PM/WithoutRed/Limit.lean: c, a₀, a₁, a₂, … and b₀, b₁, b₂, …. A `Corr` is a
  correspondence between individuals: c and the aₙ correspond to themselves, and from some n on to one another; the bₙ correspond
  to one another as a permutation of the numbers has it, which leaves the numbers below n where they are. A predicative function
  of one or of two individuals has the same value for individuals that correspond, from some degree n on (`Inv1`, `Inv2`). So the class
  of one aₙ or of one bₙ is given, and that of all the bₙ, and the identity of one b with another; but not the class of c alone, nor
  that of all the aₙ, nor that of every other bₙ. Functions with this property are closed under ∼, ∨ and quantifiers over individuals
  (`fi_firm`), since every individual corresponds to one, and one to it. Every type of functions of functions has every function.

  A second structure has only those correspondences in which each bₙ corresponds to itself (s = false; the first has s = true). There a class of bₙ is always
  given, and more besides: a statement F{x̂φ(x, y)} about a class, as a function of y, has the property if φ has it, whatever F is (`Firm.ctx`). For then the
  classes x̂φ(x, y) and x̂φ(x, y') are the same if y and y' correspond, as x corresponds to itself; in the first structure they would only correspond, and F may
  tell them apart. So what fails in the second fails also in systems that grant such statements (`FirstOrderOnly`, `sound_contexts`).

  Identity is identity (`holds_ident`). So PM/WithoutRed/Symbols.lean says what the symbols for classes and relations come to there.
-/
namespace PM
namespace WithoutRed
open QF

namespace Exchange
open Limit (Pt)
/-! ## Correspondences between individuals -/
-- No injectivity lemmas are generated for the types here: none is used.
set_option genInjectivity false in
/-- A permutation of the numbers, with its inverse, that leaves those below `deg` where they are. -/
structure Corr where
  deg : Nat
  to : Nat → Nat
  of : Nat → Nat
  to_of : ∀ n, to (of n) = n
  of_to : ∀ n, of (to n) = n
  fixed : ∀ n, n < deg → to n = n
/-- x corresponds to y: a bₙ to the b that the permutation gives, and c and the aₙ from `deg` on to one another. -/
def Corr.rel (e : Corr) : Pt → Pt → Prop
  | .c, .c => True
  | .c, .a n => e.deg ≤ n
  | .c, .b _ => False
  | .a m, .c => e.deg ≤ m
  | .a m, .a n => m = n ∨ (e.deg ≤ m ∧ e.deg ≤ n)
  | .a _, .b _ => False
  | .b _, .c => False
  | .b _, .a _ => False
  | .b m, .b n => e.to m = n
theorem Corr.total (e : Corr) : ∀ x, ∃ y, e.rel x y
  | .c => ⟨.c, trivial⟩
  | .a n => ⟨.a n, .inl rfl⟩
  | .b n => ⟨.b (e.to n), rfl⟩
theorem Corr.onto (e : Corr) : ∀ y, ∃ x, e.rel x y
  | .c => ⟨.c, trivial⟩
  | .a n => ⟨.a n, .inl rfl⟩
  | .b n => ⟨.b (e.of n), e.to_of n⟩
/-- the number of a bₙ, and 0 for the others -/
def num : Pt → Nat
  | .c => 0
  | .a _ => 0
  | .b n => n
/-- From the degree after its number on, an individual corresponds to itself. -/
theorem Corr.self (e : Corr) : ∀ x, num x < e.deg → e.rel x x
  | .c, _ => trivial
  | .a _, _ => .inl rfl
  | .b n, h => e.fixed n h
/-- the b's to themselves, and c to the aₙ from n on -/
def Corr.id (n : Nat) : Corr := ⟨n, fun k => k, fun k => k, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
/-- the correspondence itself, or without its permutation -/
def Corr.at (e : Corr) : Bool → Corr
  | true => e
  | false => .id e.deg
theorem Corr.at_le (e : Corr) {n : Nat} : {s : Bool} → n ≤ e.deg → n ≤ (e.at s).deg
  | true, h => h
  | false, h => h
/-- Without the permutation everything corresponds to itself. -/
theorem Corr.id_self (n : Nat) : ∀ x, (Corr.id n).rel x x
  | .c => trivial
  | .a _ => .inl rfl
  | .b _ => rfl
/-- c corresponds to aₙ from the degree n on. -/
theorem Corr.id_c (n : Nat) : {s : Bool} → ((Corr.id n).at s).rel .c (.a n)
  | true => Nat.le_refl n
  | false => Nat.le_refl n
/-- the one that exchanges p and q, numbers from n on -/
def Corr.swap (n p q : Nat) (hp : n ≤ p) (hq : n ≤ q) : Corr :=
  let f (k : Nat) : Nat := if k = p then q else if k = q then p else k
  have h1 : f p = q := ite_eq_left rfl
  have h2 : f q = p := if h : q = p then (ite_eq_left h).trans h else (ite_eq_right h).trans (ite_eq_left rfl)
  have h3 (k : Nat) (h : k ≠ p) (h' : k ≠ q) : f k = k := (ite_eq_right h).trans (ite_eq_right h')
  have inv (k : Nat) : f (f k) = k :=
    if h : k = p then h ▸ (congrArg f h1).trans h2 else if h' : k = q then h' ▸ (congrArg f h2).trans h1 else (congrArg f (h3 k h h')).trans (h3 k h h')
  ⟨n, f, f, inv, inv, fun k hk => h3 k (fun h => Nat.not_lt_of_le hp (h ▸ hk)) fun h => Nat.not_lt_of_le hq (h ▸ hk)⟩

/-! ## The structure -/
set_option genInjectivity false in
/-- The values of a type; whether they are the individuals; and which correspond, a function to itself only. -/
structure Dom where
  T : Type
  pt : Bool
  rel : Corr → T → T → Prop
/-- From some degree on, f has the same value for x and y if they correspond. -/
def Inv1 (A : Dom) (f : A.T → Prop) : Prop :=
  ¬¬ ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ x y, A.rel e x y → (¬¬ f x ↔ ¬¬ f y)
/-- The same for two arguments, with one correspondence for both. -/
def Inv2 (A B : Dom) (f : A.T → B.T → Prop) : Prop :=
  ¬¬ ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ x x' y y', A.rel e x x' → B.rel e y y' → (¬¬ f x y ↔ ¬¬ f x' y')
/-- What a predicative function of two arguments satisfies: of two individuals `Inv2`; of an individual and a function, on the first
    reading, `Inv1` for each value of the function; and otherwise nothing. -/
def Ok2 (r : Reading) (A B : Dom) (f : A.T → B.T → Prop) : Prop := match A.pt, B.pt with
  | true, true => Inv2 A B f
  | true, false => r = .first → ∀ y, Inv1 A fun x => f x y
  | false, true => r = .first → ∀ x, Inv1 B (f x)
  | false, false => True
def dom (s : Bool) (r : Reading) : Ty → Dom
  | .ind => ⟨Pt, true, fun e => (e.at s).rel⟩
  | .fn1 a k => ⟨{ f : (dom s r a).T → Prop // k = 0 → Inv1 (dom s r a) f }, false, fun _ x y => x = y⟩
  | .fn2 a b k => ⟨{ f : (dom s r a).T → (dom s r b).T → Prop // k = 0 → Ok2 r (dom s r a) (dom s r b) f }, false, fun _ x y => x = y⟩
def struct (s : Bool) (r : Reading) : PStruct where
  den τ := (dom s r τ).T
  ap1 {a k} f x := Subtype.val (p := fun f : (dom s r a).T → Prop => k = 0 → Inv1 (dom s r a) f) f x
  ap2 {a b k} f x y := Subtype.val (p := fun f : (dom s r a).T → (dom s r b).T → Prop => k = 0 → Ok2 r (dom s r a) (dom s r b) f) f x y
abbrev den (s : Bool) (r : Reading) : Ty → Type := (struct s r).den
abbrev holds {s : Bool} {r : Reading} : QF (den s r) → Prop := (struct s r).holds
variable {s : Bool} {r : Reading}
theorem prop1 {a : Ty} (f : den s r (Ty.pred1 a)) : Inv1 (dom s r a) ((struct s r).ap1 f) :=
  Subtype.property (p := fun f : (dom s r a).T → Prop => 0 = 0 → Inv1 (dom s r a) f) f rfl
theorem prop2 {a b : Ty} (f : den s r (Ty.pred2 a b)) : Ok2 r (dom s r a) (dom s r b) ((struct s r).ap2 f) :=
  Subtype.property (p := fun f : (dom s r a).T → (dom s r b).T → Prop => 0 = 0 → Ok2 r (dom s r a) (dom s r b) f) f rfl

/-! ## Quantifiers over individuals keep the property -/
/-- k individuals that correspond to k others -/
def rels (e : Corr) : {k : Nat} → Vec (den s r) k → Vec (den s r) k → Prop
  | 0, _, _ => True
  | _ + 1, v, w => (e.at s).rel v.1 w.1 ∧ rels e v.2 w.2
theorem rels_get {e : Corr} : {k : Nat} → (i : Pos k) → {v w : Vec (den s r) k} → rels e v w → (e.at s).rel (i.get v) (i.get w)
  | _ + 1, none, _, _, h => h.1
  | _ + 1, some i, _, _, h => rels_get i h.2
/-- `Inv1` for a formula with k places -/
def Firm {k : Nat} (φ : Vec (den s r) k → QF (den s r)) : Prop :=
  ¬¬ ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ v w, rels e v w → (holds (φ v) ↔ holds (φ w))
section
variable {k : Nat}
theorem firm_at {f : Pt → Prop} (h : Inv1 (dom s r .ind) f) (i : Pos k) :
    ¬¬ ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ v w : Vec (den s r) k, rels e v w → (¬¬ f (i.get v) ↔ ¬¬ f (i.get w)) :=
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun e he _ _ hv => h e he _ _ (rels_get i hv)⟩
theorem firm_const (p : QF (den s r)) : Firm fun _ : Vec (den s r) k => p := fun c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
theorem firm_app2 (f : den s r (Ty.pred2 .ind .ind)) (i j : Pos k) : Firm fun v => .app2 f (i.get v) (j.get v) :=
  fun c => prop2 f fun ⟨n, h⟩ => c ⟨n, fun e he _ _ hv => h e he _ _ _ _ (rels_get i hv) (rels_get j hv)⟩
theorem firm_left {b : Ty} (f : den s r (Ty.pred2 .ind b)) (i : Pos k) (z : den s r b) (hb : r = .second → b = .ind) : Firm fun v => .app2 f (i.get v) z :=
  match b, f, z, hb with
    | .ind, f, z, _ => fun c => prop2 f fun ⟨n, h⟩ => c ⟨n + (num z + 1), fun e he _ _ hv =>
        h e (Nat.le_trans (Nat.le_add_right _ _) he) _ _ _ _ (rels_get i hv) ((e.at s).self z (e.at_le (Nat.le_trans (Nat.le_add_left _ _) he)))⟩
    | .fn1 _ _, f, z, hb => match r, f, z, hb with
      | .first, f, z, _ => firm_at (prop2 f rfl z) i
      | .second, _, _, hb => nomatch hb rfl
    | .fn2 _ _ _, f, z, hb => match r, f, z, hb with
      | .first, f, z, _ => firm_at (prop2 f rfl z) i
      | .second, _, _, hb => nomatch hb rfl
theorem firm_right {b : Ty} (f : den s r (Ty.pred2 b .ind)) (z : den s r b) (i : Pos k) (hb : r = .second → b = .ind) : Firm fun v => .app2 f z (i.get v) :=
  match b, f, z, hb with
    | .ind, f, z, _ => fun c => prop2 f fun ⟨n, h⟩ => c ⟨n + (num z + 1), fun e he _ _ hv =>
        h e (Nat.le_trans (Nat.le_add_right _ _) he) _ _ _ _ ((e.at s).self z (e.at_le (Nat.le_trans (Nat.le_add_left _ _) he))) (rels_get i hv)⟩
    | .fn1 _ _, f, z, hb => match r, f, z, hb with
      | .first, f, z, _ => firm_at (prop2 f rfl z) i
      | .second, _, _, hb => nomatch hb rfl
    | .fn2 _ _ _, f, z, hb => match r, f, z, hb with
      | .first, f, z, _ => firm_at (prop2 f rfl z) i
      | .second, _, _, hb => nomatch hb rfl
theorem Firm.neg {φ : Vec (den s r) k → QF (den s r)} (h : Firm φ) : Firm fun v => .neg (φ v) :=
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun e he v w hv => not_congr (h e he v w hv)⟩
theorem Firm.or {φ χ : Vec (den s r) k → QF (den s r)} (h : Firm φ) (h' : Firm χ) : Firm fun v => .or (φ v) (χ v) :=
  fun c => h fun ⟨n, h⟩ => h' fun ⟨m, k⟩ => c ⟨n + m, fun e he v w hv => not_congr (and_congr
    (not_congr (h e (Nat.le_trans (Nat.le_add_right _ _) he) v w hv)) (not_congr (k e (Nat.le_trans (Nat.le_add_left _ _) he) v w hv)))⟩
theorem Firm.all {φ : Vec (den s r) (k + 1) → QF (den s r)} (h : Firm φ) : Firm fun v => .all fun z : den s r .ind => φ (z, v) :=
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun e he v w hv =>
    ⟨fun k (z : Pt) => have ⟨y, hy⟩ := (e.at s).onto z; (h e he (y, v) (z, w) ⟨hy, hv⟩).mp (k y),
     fun k (z : Pt) => have ⟨y, hy⟩ := (e.at s).total z; (h e he (z, v) (y, w) ⟨hy, hv⟩).mpr (k y)⟩⟩
/-- A statement about the class of the z for which φ(z, v), as a function of v: that the b's are not exchanged is used here, since z has to correspond to
    itself. -/
theorem Firm.ctx {φ : Vec (den false r) (k + 1) → QF (den false r)} (g : den false r (Ty.pred1 .ind) → QF (den false r)) (h : Firm φ) :
    Firm fun v => cls (fun z : den false r .ind => φ (z, v)) g :=
  have is (θ : den false r (Ty.pred1 .ind)) (v : Vec (den false r) k) := (struct false r).holds_and (p := fiff (pf θ) fun z => φ (z, v)) (q := g θ)
  have go {v w : Vec (den false r) k} (at_ : ∀ z : Pt, holds (φ (z, v)) ↔ holds (φ (z, w))) (k : holds (cls (fun z : den false r .ind => φ (z, v)) g)) :
      holds (cls (fun z : den false r .ind => φ (z, w)) g) := (struct false r).holds_ex.mpr fun c => (struct false r).holds_ex.mp k fun ⟨θ, k⟩ =>
    have ⟨k, k'⟩ := (is θ v).mp k
    c ⟨θ, (is θ w).mpr ⟨fun z => (struct false r).holds_iff.mpr (((struct false r).holds_iff.mp (k z)).trans (at_ z)), k'⟩⟩
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun e he v w hv =>
    have at_ (z : Pt) : holds (φ (z, v)) ↔ holds (φ (z, w)) := h e he (z, v) (z, w) ⟨Corr.id_self _ z, hv⟩
    ⟨go at_, go fun z => (at_ z).symm⟩⟩
end
theorem fi_firm {k : Nat} {φ : Vec (den s r) k → QF (den s r)} (h : Fi r k φ) : Firm φ := by
  induction h with
  | const p => exact firm_const p
  | atom _ _ => exact fun c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | app1 f i => exact firm_at (prop1 f) i
  | app2 f i j => exact firm_app2 f i j
  | left f i z hb => exact firm_left f i z hb
  | right f z i hb => exact firm_right f z i hb
  | neg _ ih => exact ih.neg
  | or _ _ ih1 ih2 => exact ih1.or ih2
  | all _ ih => exact ih.all
/-- Where the b's are not exchanged, the same holds with class contexts. -/
theorem fo_firm {k : Nat} {φ : Vec (den false r) k → QF (den false r)} (h : Fo r k φ) : Firm φ := by
  induction h with
  | const p => exact firm_const p
  | atom _ _ => exact fun c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | app1 f i => exact firm_at (prop1 f) i
  | app2 f i j => exact firm_app2 f i j
  | left f i z hb => exact firm_left f i z hb
  | right f z i hb => exact firm_right f z i hb
  | neg _ ih => exact ih.neg
  | or _ _ ih1 ih2 => exact ih1.or ih2
  | all _ ih => exact ih.all
  | ctx g _ ih => exact ih.ctx g

/-! ## The theorems of the systems within the bounds are true there -/
theorem inv_fn {T : Type} (f : T → Prop) : Inv1 ⟨T, false, fun _ x y => x = y⟩ f := fun c => c ⟨0, fun _ _ _ _ h => h ▸ Iff.rfl⟩
/-- if what the system admits as a function of individuals has the property -/
theorem sound_of {S : Sys (den s r)} (red : S.red = false)
    (h1 : S.compr = true → ∀ ψ : den s r .ind → QF (den s r), S.style.adm1 0 ψ → Firm fun v : Vec (den s r) 1 => ψ v.1)
    (h2 : S.compr = true → ∀ ψ : den s r .ind → den s r .ind → QF (den s r), S.style.adm2 0 ψ → Firm fun v : Vec (den s r) 2 => ψ v.1 v.2.1)
    (hl : S.compr = true → r = .first → ∀ {b : Ty}, b ≠ .ind → ∀ ψ : den s r .ind → den s r b → QF (den s r), S.style.adm2 0 ψ →
      ∀ y, Firm fun v : Vec (den s r) 1 => ψ v.1 y)
    (hr : S.compr = true → r = .first → ∀ {a : Ty}, a ≠ .ind → ∀ ψ : den s r a → den s r .ind → QF (den s r), S.style.adm2 0 ψ →
      ∀ x, Firm fun v : Vec (den s r) 1 => ψ x v.1) {p : QF (den s r)} (h : QThm S p) : holds p :=
  have nn (q : QF (den s r)) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, (struct s r).stable q⟩
  have one {ψ : den s r .ind → QF (den s r)} (h : Firm fun v : Vec (den s r) 1 => ψ v.1) : Inv1 (dom s r .ind) fun x => holds (ψ x) :=
    fun c => h fun ⟨n, h⟩ => c ⟨n, fun e he x y k => not_congr (not_congr (h e he (x, ()) (y, ()) ⟨k, trivial⟩))⟩
  (struct s r).sound red
    (fun hc => fun {a k} ψ hψ => ⟨⟨fun x => holds (ψ x), fun hk => match a, ψ, hψ with
      | .ind, ψ, hψ => by subst hk; exact one (h1 hc ψ hψ)
      | .fn1 _ _, _, _ => inv_fn _
      | .fn2 _ _ _, _, _ => inv_fn _⟩, fun x => nn (ψ x)⟩)
    (fun hc => fun {a b k} ψ hψ => ⟨⟨fun x y => holds (ψ x y), fun hk => match a, b, ψ, hψ with
      | .ind, .ind, ψ, hψ => by
        subst hk
        exact fun c => h2 hc ψ hψ fun ⟨n, h⟩ => c ⟨n, fun e he x x' y y' k k' =>
          not_congr (not_congr (h e he (x, y, ()) (x', y', ()) ⟨k, k', trivial⟩))⟩
      | .ind, .fn1 b l, ψ, hψ => by subst hk; exact fun e y => one (hl (b := .fn1 b l) hc e (fun h => nomatch h) ψ hψ y)
      | .ind, .fn2 b c l, ψ, hψ => by subst hk; exact fun e y => one (hl (b := .fn2 b c l) hc e (fun h => nomatch h) ψ hψ y)
      | .fn1 b l, .ind, ψ, hψ => by subst hk; exact fun e x => one (hr (a := .fn1 b l) hc e (fun h => nomatch h) ψ hψ x)
      | .fn2 b c l, .ind, ψ, hψ => by subst hk; exact fun e x => one (hr (a := .fn2 b c l) hc e (fun h => nomatch h) ψ hψ x)
      | .fn1 _ _, .fn1 _ _, _, _ => trivial
      | .fn1 _ _, .fn2 _ _ _, _, _ => trivial
      | .fn2 _ _ _, .fn1 _ _, _, _ => trivial
      | .fn2 _ _ _, .fn2 _ _ _, _, _ => trivial⟩, fun x y => nn (ψ x y)⟩) h
theorem sound {S : Sys (den s r)} (hS : IndividualsOnly r S) {p : QF (den s r)} (h : QThm S p) : holds p :=
  sound_of hS.red (fun hc ψ h => fi_firm (hS.one hc ψ h)) (fun hc ψ h => fi_firm (hS.two hc ψ h)) (fun hc e _ hb ψ h y => fi_firm (hS.left hc e hb ψ h y))
    (fun hc e _ ha ψ h x => fi_firm (hS.right hc e ha ψ h x)) h
/-- Where the b's are not exchanged, the theorems of a system that grants class contexts besides are true. -/
theorem sound_contexts {S : Sys (den false r)} (hS : FirstOrderOnly r S) {p : QF (den false r)} (h : QThm S p) : holds p :=
  sound_of hS.red (fun hc ψ h => fo_firm (hS.one hc ψ h)) (fun hc ψ h => fo_firm (hS.two hc ψ h)) (fun hc e _ hb ψ h y => fo_firm (hS.left hc e hb ψ h y))
    (fun hc e _ ha ψ h x => fo_firm (hS.right hc e ha ψ h x)) h

/-! ## Identity -/
theorem holds_imp {p q : QF (den s r)} : holds (imp p q) ↔ (holds p → holds q) := (struct s r).holds_imp
theorem holds_and {p q : QF (den s r)} : holds (QF.and p q) ↔ (holds p ∧ holds q) := (struct s r).holds_and
theorem holds_iff {p q : QF (den s r)} : holds (iff p q) ↔ (holds p ↔ holds q) := (struct s r).holds_iff
theorem holds_ex {τ : Ty} {φ : den s r τ → QF (den s r)} : holds (ex φ) ↔ ¬¬ ∃ d, holds (φ d) := (struct s r).holds_ex
theorem a_inj {m n : Nat} (h : Pt.a m = Pt.a n) : m = n := by cases h; rfl
theorem b_inj {m n : Nat} (h : Pt.b m = Pt.b n) : m = n := by cases h; rfl
theorem pt_stable : ∀ {x y : Pt}, ¬¬ x = y → x = y
  | .c, .c, _ => rfl
  | .a m, .a n, h => match Nat.decEq m n with
    | .isTrue k => congrArg _ k
    | .isFalse k => (h fun h => k (a_inj h)).elim
  | .b m, .b n, h => match Nat.decEq m n with
    | .isTrue k => congrArg _ k
    | .isFalse k => (h fun h => k (b_inj h)).elim
  | .c, .a _, h => (h fun h => nomatch h).elim
  | .c, .b _, h => (h fun h => nomatch h).elim
  | .a _, .c, h => (h fun h => nomatch h).elim
  | .a _, .b _, h => (h fun h => nomatch h).elim
  | .b _, .c, h => (h fun h => nomatch h).elim
  | .b _, .a _, h => (h fun h => nomatch h).elim
/-- the number of an aₙ or a bₙ -/
def idx : Pt → Nat
  | .c => 0
  | .a n => n
  | .b n => n
/-- `x = d`, for a d other than c, has the property from the degree after the number of d on. -/
theorem rel_eq {d : Pt} (hd : d ≠ .c) {e : Corr} (he : idx d + 1 ≤ e.deg) : ∀ {x y : Pt}, e.rel x y → (x = d ↔ y = d)
  | .c, .c, _ => Iff.rfl
  | .c, .a n, h => ⟨fun k => (hd k.symm).elim, fun k => by subst k; exact (Nat.not_succ_le_self _ (Nat.le_trans he h)).elim⟩
  | .a m, .c, h => ⟨fun k => by subst k; exact (Nat.not_succ_le_self _ (Nat.le_trans he h)).elim, fun k => (hd k.symm).elim⟩
  | .a m, .a n, h => match h with
    | .inl h => h ▸ Iff.rfl
    | .inr h => ⟨fun k => by subst k; exact (Nat.not_succ_le_self _ (Nat.le_trans he h.1)).elim,
        fun k => by subst k; exact (Nat.not_succ_le_self _ (Nat.le_trans he h.2)).elim⟩
  | .b m, .b n, (h : e.to m = n) => ⟨fun k => by subst k; exact congrArg Pt.b (h.symm.trans (e.fixed m he)),
      fun k => by
        subst k
        have h1 : e.to n = n := e.fixed n he
        exact congrArg Pt.b ((e.of_to m).symm.trans ((congrArg e.of (h.trans h1.symm)).trans (e.of_to n)))⟩
theorem inv_eq {d : Pt} (hd : d ≠ .c) : Inv1 (dom s r .ind) fun x : Pt => x = d :=
  fun c => c ⟨idx d + 1, fun e he _ _ h => not_congr (not_congr (rel_eq hd (e.at_le he) h))⟩
theorem Inv1.not {A : Dom} {f : A.T → Prop} (h : Inv1 A f) : Inv1 A fun x => ¬ f x :=
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun e he x y k => not_congr (h e he x y k)⟩
/-- `(φ) : φ!x . ⊃ . φ!y` (✱13·01) is true when x is y, and then only: for every type of x and y, the individuals included, there are
    enough predicative functions to tell any two apart. -/
theorem holds_ident : {τ : Ty} → {x y : den s r τ} → (holds (ident x y) ↔ ¬¬ x = y)
  | .ind, x, y => ⟨fun h k => match x, y, h, k with
      | .c, .c, _, k => k rfl
      | _, .a n, h, k => holds_imp.mp (h ⟨fun z => ¬ z = .a n, fun _ => (inv_eq (d := .a n) nofun).not⟩) (fun c => c k) fun c => c rfl
      | _, .b n, h, k => holds_imp.mp (h ⟨fun z => ¬ z = .b n, fun _ => (inv_eq (d := .b n) nofun).not⟩) (fun c => c k) fun c => c rfl
      | .a n, .c, h, k => holds_imp.mp (h ⟨fun z => z = .a n, fun _ => inv_eq (d := .a n) nofun⟩) (fun c => c rfl) fun c => k c.symm
      | .b n, .c, h, k => holds_imp.mp (h ⟨fun z => z = .b n, fun _ => inv_eq (d := .b n) nofun⟩) (fun c => c rfl) fun c => k c.symm,
    fun h => (struct s r).stable _ fun k => h fun h => k (h ▸ fun _ => holds_imp.mpr id)⟩
  | .fn1 _ _, x, _ => ⟨fun h => holds_imp.mp (h ⟨fun z => x = z, fun _ => inv_fn _⟩) fun c => c rfl,
    fun h => (struct s r).stable _ fun k => h fun h => k (h ▸ fun _ => holds_imp.mpr id)⟩
  | .fn2 _ _ _, x, _ => ⟨fun h => holds_imp.mp (h ⟨fun z => x = z, fun _ => inv_fn _⟩) fun c => c rfl,
    fun h => (struct s r).stable _ fun k => h fun h => k (h ▸ fun _ => holds_imp.mpr id)⟩

/-! ## The symbols for classes and relations: PM/WithoutRed/Symbols.lean -/
instance : (struct s r).Leibniz := ⟨holds_ident⟩
open Arg (Sym)
open PStruct (Given given_app holds_el holds_mem holds_rel given_cls given_rel mem_of_given rel_of_given)
variable {k l m : Arg}
/-- the function that is true of every value of a type, and what it gives: the universal class of its things -/
def univ (s : Bool) (r : Reading) (τ : Ty) : den s r (Ty.pred1 τ) := ⟨fun _ => True, fun _ c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩⟩
theorem holds_univ (θ : den s r k.ty) : holds (Arg.app (.cls k) (univ s r k.ty) (Arg.app k θ)) :=
  (holds_el _ _ _).mpr fun c => c ⟨θ, given_app _ _, fun c => c trivial⟩
theorem mem_univ (θ : den s r k.ty) : holds (symMem (Arg.app k θ) (Arg.app (.cls k) (univ s r k.ty))) :=
  (mem_of_given (given_app (.cls k) _) (given_app k θ)).mpr (holds_univ θ)
/-- R‘‘β is given, if its members are classes. -/
theorem given_img (R : Sym (den s r) (.rel (.cls k) l)) (β : Sym (den s r) (.cls l)) :
    ∃ φ, Given (.cls (.cls k)) (symImg R β) φ :=
  ⟨⟨fun θ => holds (symImg R β (Arg.app (.cls k) θ)), fun _ => inv_fn _⟩, given_cls fun θ χ h => by
    refine Iff.trans ?_ (show holds (symImg R β (Arg.app (.cls k) χ)) ↔ ¬¬ holds (symImg R β (Arg.app (.cls k) χ)) from ⟨fun h k => k h, (struct s r).stable _⟩)
    refine holds_ex.trans (Iff.trans (not_congr (not_congr (exists_congr fun y => ?_))) holds_ex.symm)
    refine holds_and.trans (Iff.trans (and_congr Iff.rfl ?_) holds_and.symm)
    exact holds_rel.trans (Iff.trans (not_congr (not_congr (exists_congr fun ρ => exists_congr fun φ => exists_congr fun η =>
      and_congr Iff.rfl (and_congr ⟨fun k => h.both k, fun k => h.trans k⟩ Iff.rfl)))) holds_rel.symm)⟩
end Exchange
end WithoutRed
end PM

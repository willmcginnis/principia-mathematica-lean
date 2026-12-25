import PM.WithoutRed.Periodic
import PM.WithoutRed.Similar
import PM.WithoutRed.TwoRows
/-!
  A structure for the systems within the bound `IndividualsOnly r` (docs/SCHROEDER_BERNSTEIN.md). PM/WithoutRed/SchroederBernstein.lean shows with it that ✱73·88 fails in each of them.

  Comprehension is as in PM/WithoutRed/Exchange.lean: `IndividualsOnly r S` (PM/WithoutRed/Periodic.lean) limits what may be granted as a predicative
  function of one or two individuals to the formulas of `Fi r`. In these an apparent variable that has such an individual in its scope is itself an individual, and a function letter applied to the one or the
  other is predicative; a part of the formula that is independent of these individuals may be anything. On the first reading of F! the functions of an individual and a function are limited in the same way for each
  value of the function; on the second F!(φ!ẑ, x), with φ given, is not granted as a function of x. What takes only functions is not limited.

  The structure. The individuals are those of PM/WithoutRed/TwoRows.lean: a₀, a₁, a₂, … and b₀, b₁, b₂, …. A predicative function of one or of two individuals keeps
  its value, if p is great enough, when the two rows are exchanged from the number p on, provided that none of the individuals has a number from p to p + n − 1, for
  some n that depends on the function alone (`Inv1`, `Inv2`). The relation of each individual to the next one in its row has this property with n = 1, and
  identity with n = 0. Functions with the property are closed under ∼, ∨ and quantifiers over individuals (`fi_firm`). For a quantifier the gap is
  doubled: whatever individual z is, one half of the gap does not contain its number, and the exchange may begin at that half. Every type of functions
  of functions has every function.

  Identity is identity (`holds_ident`), and so PM/WithoutRed/Similar.lean says what α sm β comes to there (`sim`).
-/
namespace PM
namespace WithoutRed
open QF
namespace Rows
/-! ## The structure -/
set_option genInjectivity false in
/-- The values of a type; whether they are the individuals; and which of them correspond for the gap of n numbers from p on, a function to itself only. -/
structure Dom where
  T : Type
  pt : Bool
  rel : Nat → Nat → T → T → Prop
/-- For some n, and every p from n on, f has the same value for x and y if they correspond. -/
def Inv1 (A : Dom) (f : A.T → Prop) : Prop := ¬¬ ∃ n, ∀ p, n ≤ p → ∀ x y, A.rel n p x y → (¬¬ f x ↔ ¬¬ f y)
/-- The same for two arguments. -/
def Inv2 (A B : Dom) (f : A.T → B.T → Prop) : Prop := ¬¬ ∃ n, ∀ p, n ≤ p → ∀ x x' y y', A.rel n p x x' → B.rel n p y y' → (¬¬ f x y ↔ ¬¬ f x' y')
/-- What a predicative function of two arguments satisfies: of two individuals `Inv2`; of an individual and a function, on the first
    reading, `Inv1` for each value of the function; and otherwise nothing. -/
def Ok2 (r : Reading) (A B : Dom) (f : A.T → B.T → Prop) : Prop := match A.pt, B.pt with
  | true, true => Inv2 A B f
  | true, false => r = .first → ∀ y, Inv1 A fun x => f x y
  | false, true => r = .first → ∀ x, Inv1 B (f x)
  | false, false => True
/-- y is x, with the rows exchanged from the number p on, and x is clear of the gap. -/
def Moved (n p : Nat) (x y : Pt) : Prop := Clear n p x ∧ y = cut p x
def dom (r : Reading) : Ty → Dom
  | .ind => ⟨Pt, true, Moved⟩
  | .fn1 a k => ⟨{ f : (dom r a).T → Prop // k = 0 → Inv1 (dom r a) f }, false, fun _ _ x y => x = y⟩
  | .fn2 a b k => ⟨{ f : (dom r a).T → (dom r b).T → Prop // k = 0 → Ok2 r (dom r a) (dom r b) f }, false, fun _ _ x y => x = y⟩
def struct (r : Reading) : PStruct where
  den τ := (dom r τ).T
  ap1 {a k} f x := Subtype.val (p := fun f : (dom r a).T → Prop => k = 0 → Inv1 (dom r a) f) f x
  ap2 {a b k} f x y := Subtype.val (p := fun f : (dom r a).T → (dom r b).T → Prop => k = 0 → Ok2 r (dom r a) (dom r b) f) f x y
abbrev den (r : Reading) : Ty → Type := (struct r).den
abbrev holds {r : Reading} : QF (den r) → Prop := (struct r).holds
variable {r : Reading}
theorem prop1 {a : Ty} (f : den r (Ty.pred1 a)) : Inv1 (dom r a) ((struct r).ap1 f) :=
  Subtype.property (p := fun f : (dom r a).T → Prop => 0 = 0 → Inv1 (dom r a) f) f rfl
theorem prop2 {a b : Ty} (f : den r (Ty.pred2 a b)) : Ok2 r (dom r a) (dom r b) ((struct r).ap2 f) :=
  Subtype.property (p := fun f : (dom r a).T → (dom r b).T → Prop => 0 = 0 → Ok2 r (dom r a) (dom r b) f) f rfl

/-! ## Quantifiers over individuals keep the property -/
theorem Moved.less {m n p : Nat} {x y : Pt} (hm : m ≤ n) (h : Moved n p x y) : Moved m p x y := ⟨h.1.less hm, h.2⟩
/-- An individual with a number below p stays where it is. -/
theorem Moved.self {n p : Nat} {x : Pt} (h : ht x < p) : Moved n p x x := ⟨.inl h, (cut_lt h).symm⟩
/-- k individuals and what they become -/
def rels (n p : Nat) : {k : Nat} → Vec (den r) k → Vec (den r) k → Prop
  | 0, _, _ => True
  | _ + 1, v, w => Moved n p v.1 w.1 ∧ rels n p v.2 w.2
theorem rels_get {n p : Nat} : {k : Nat} → (i : Pos k) → {v w : Vec (den r) k} → rels n p v w → Moved n p (i.get v) (i.get w)
  | _ + 1, none, _, _, h => h.1
  | _ + 1, some i, _, _, h => rels_get i h.2
theorem rels_less {m n p : Nat} (hm : m ≤ n) : {k : Nat} → {v w : Vec (den r) k} → rels n p v w → rels m p v w
  | 0, _, _, _ => trivial
  | _ + 1, _, _, h => ⟨h.1.less hm, rels_less hm h.2⟩
/-- the other half of the gap -/
theorem rels_high {n p : Nat} : {k : Nat} → {v w : Vec (den r) k} → rels (n + n) p v w → rels n (p + n) v w
  | 0, _, _, _ => trivial
  | _ + 1, _, _, h => ⟨⟨h.1.1.high, h.1.2.trans h.1.1.cut_high.symm⟩, rels_high h.2⟩
/-- `Inv1` for a formula with k places -/
def Firm {k : Nat} (φ : Vec (den r) k → QF (den r)) : Prop := ¬¬ ∃ n, ∀ p, n ≤ p → ∀ v w, rels n p v w → (holds (φ v) ↔ holds (φ w))
section
variable {k : Nat}
theorem firm_at {f : Pt → Prop} (h : Inv1 (dom r .ind) f) (i : Pos k) :
    ¬¬ ∃ n, ∀ p, n ≤ p → ∀ v w : Vec (den r) k, rels n p v w → (¬¬ f (i.get v) ↔ ¬¬ f (i.get w)) :=
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun p hp _ _ hv => h p hp _ _ (rels_get i hv)⟩
theorem firm_left {b : Ty} (f : den r (Ty.pred2 .ind b)) (i : Pos k) (z : den r b) (hb : r = .second → b = .ind) : Firm fun v => .app2 f (i.get v) z :=
  match b, f, z, hb with
    | .ind, f, z, _ => fun c => prop2 f fun ⟨n, h⟩ => c ⟨n + (ht z + 1), fun p hp _ _ hv => h p (Nat.le_trans (Nat.le_add_right _ _) hp) _ _ _ _
        ((rels_get i hv).less (Nat.le_add_right _ _)) (.self (Nat.le_trans (Nat.le_add_left _ _) hp))⟩
    | .fn1 _ _, f, z, hb => match r, f, z, hb with
      | .first, f, z, _ => firm_at (prop2 f rfl z) i
      | .second, _, _, hb => nomatch hb rfl
    | .fn2 _ _ _, f, z, hb => match r, f, z, hb with
      | .first, f, z, _ => firm_at (prop2 f rfl z) i
      | .second, _, _, hb => nomatch hb rfl
theorem firm_right {b : Ty} (f : den r (Ty.pred2 b .ind)) (z : den r b) (i : Pos k) (hb : r = .second → b = .ind) : Firm fun v => .app2 f z (i.get v) :=
  match b, f, z, hb with
    | .ind, f, z, _ => fun c => prop2 f fun ⟨n, h⟩ => c ⟨n + (ht z + 1), fun p hp _ _ hv => h p (Nat.le_trans (Nat.le_add_right _ _) hp) _ _ _ _
        (.self (Nat.le_trans (Nat.le_add_left _ _) hp)) ((rels_get i hv).less (Nat.le_add_right _ _))⟩
    | .fn1 _ _, f, z, hb => match r, f, z, hb with
      | .first, f, z, _ => firm_at (prop2 f rfl z) i
      | .second, _, _, hb => nomatch hb rfl
    | .fn2 _ _ _, f, z, hb => match r, f, z, hb with
      | .first, f, z, _ => firm_at (prop2 f rfl z) i
      | .second, _, _, hb => nomatch hb rfl
theorem Firm.or {φ χ : Vec (den r) k → QF (den r)} (h : Firm φ) (h' : Firm χ) : Firm fun v => .or (φ v) (χ v) :=
  fun c => h fun ⟨n, h⟩ => h' fun ⟨m, k⟩ => c ⟨n + m, fun p hp v w hv => not_congr (and_congr
    (not_congr (h p (Nat.le_trans (Nat.le_add_right _ _) hp) v w (rels_less (Nat.le_add_right _ _) hv)))
    (not_congr (k p (Nat.le_trans (Nat.le_add_left _ _) hp) v w (rels_less (Nat.le_add_left _ _) hv))))⟩
/-- The number of z is below p + n, and then the exchange may begin there; or it is not below p, + n, and then z may be exchanged with the others. -/
theorem Firm.all {φ : Vec (den r) (k + 1) → QF (den r)} (h : Firm φ) : Firm fun v => .all fun z : den r .ind => φ (z, v) :=
  fun c => h fun ⟨n, h⟩ => c ⟨n + n, fun p hp v w hv =>
    have hp : n ≤ p := Nat.le_trans (Nat.le_add_right _ _) hp
    have hq : n ≤ p + n := Nat.le_trans hp (Nat.le_add_right _ _)
    have low := rels_less (Nat.le_add_right n n) hv
    have high := rels_high hv
    ⟨fun k (z : Pt) => match Nat.lt_or_ge (ht z) (p + n) with
      | .inl i => (h (p + n) hq (z, v) (z, w) ⟨.self i, high⟩).mp (k z)
      | .inr i => (h p hp (cut p z, v) (z, w) ⟨⟨Clear.cut (.inr i), (cut_cut p z).symm⟩, low⟩).mp (k (cut p z)),
     fun k (z : Pt) => match Nat.lt_or_ge (ht z) (p + n) with
      | .inl i => (h (p + n) hq (z, v) (z, w) ⟨.self i, high⟩).mpr (k z)
      | .inr i => (h p hp (z, v) (cut p z, w) ⟨⟨.inr i, rfl⟩, low⟩).mpr (k (cut p z))⟩⟩
end
theorem fi_firm {k : Nat} {φ : Vec (den r) k → QF (den r)} (h : Fi r k φ) : Firm φ := by
  induction h with
  | const p => exact fun c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | atom _ _ => exact fun c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | app1 f i => exact firm_at (prop1 f) i
  | app2 f i j => exact fun c => prop2 f fun ⟨n, h⟩ => c ⟨n, fun p hp _ _ hv => h p hp _ _ _ _ (rels_get i hv) (rels_get j hv)⟩
  | left f i z hb => exact firm_left f i z hb
  | right f z i hb => exact firm_right f z i hb
  | neg _ ih => exact fun c => ih fun ⟨n, h⟩ => c ⟨n, fun p hp v w hv => not_congr (h p hp v w hv)⟩
  | or _ _ ih1 ih2 => exact ih1.or ih2
  | all _ ih => exact ih.all

/-! ## The theorems of the systems within the bound are true there -/
theorem inv_fn {T : Type} (f : T → Prop) : Inv1 ⟨T, false, fun _ _ x y => x = y⟩ f := fun c => c ⟨0, fun _ _ _ _ h => h ▸ Iff.rfl⟩
theorem inv_one {ψ : den r .ind → QF (den r)} (h : Firm fun v : Vec (den r) 1 => ψ v.1) : Inv1 (dom r .ind) fun x => holds (ψ x) :=
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun p hp x y k => not_congr (not_congr (h p hp (x, ()) (y, ()) ⟨k, trivial⟩))⟩
theorem inv_two {ψ : den r .ind → den r .ind → QF (den r)} (h : Firm fun v : Vec (den r) 2 => ψ v.1 v.2.1) : Inv2 (dom r .ind) (dom r .ind) fun x y => holds (ψ x y) :=
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun p hp x x' y y' k k' => not_congr (not_congr (h p hp (x, y, ()) (x', y', ()) ⟨k, k', trivial⟩))⟩
theorem sound {S : Sys (den r)} (hS : IndividualsOnly r S) {p : QF (den r)} (h : QThm S p) : holds p :=
  have nn (q : QF (den r)) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, (struct r).stable q⟩
  (struct r).sound hS.red
    (fun hc => fun {a k} ψ hψ => ⟨⟨fun x => holds (ψ x), fun hk => match a, ψ, hψ with
      | .ind, ψ, hψ => by subst hk; exact inv_one (fi_firm (hS.one hc ψ hψ))
      | .fn1 _ _, _, _ => inv_fn _
      | .fn2 _ _ _, _, _ => inv_fn _⟩, fun x => nn (ψ x)⟩)
    (fun hc => fun {a b k} ψ hψ => ⟨⟨fun x y => holds (ψ x y), fun hk => match a, b, ψ, hψ with
      | .ind, .ind, ψ, hψ => by subst hk; exact inv_two (fi_firm (hS.two hc ψ hψ))
      | .ind, .fn1 b l, ψ, hψ => by subst hk; exact fun e y => inv_one (fi_firm (hS.left (b := .fn1 b l) hc e (fun h => nomatch h) ψ hψ y))
      | .ind, .fn2 b c l, ψ, hψ => by subst hk; exact fun e y => inv_one (fi_firm (hS.left (b := .fn2 b c l) hc e (fun h => nomatch h) ψ hψ y))
      | .fn1 b l, .ind, ψ, hψ => by subst hk; exact fun e x => inv_one (fi_firm (hS.right (a := .fn1 b l) hc e (fun h => nomatch h) ψ hψ x))
      | .fn2 b c l, .ind, ψ, hψ => by subst hk; exact fun e x => inv_one (fi_firm (hS.right (a := .fn2 b c l) hc e (fun h => nomatch h) ψ hψ x))
      | .fn1 _ _, .fn1 _ _, _, _ => trivial
      | .fn1 _ _, .fn2 _ _ _, _, _ => trivial
      | .fn2 _ _ _, .fn1 _ _, _, _ => trivial
      | .fn2 _ _ _, .fn2 _ _ _, _, _ => trivial⟩, fun x y => nn (ψ x y)⟩) h

/-! ## Identity -/
theorem moved_eq {d : Pt} {n p : Nat} (hd : ht d < p) {x y : Pt} (h : Moved n p x y) : x = d ↔ y = d := by
  rw [h.2]
  exact eq_even hd x
/-- `x = d` has the property. -/
theorem inv_eq (d : Pt) : Inv1 (dom r .ind) fun x : Pt => x = d := fun c => c ⟨ht d + 1, fun _ hp _ _ h => not_congr (not_congr (moved_eq hp h))⟩
/-- `(φ) : φ!x . ⊃ . φ!y` (✱13·01) is true when x is y, and then only. -/
theorem holds_ident : {τ : Ty} → {x y : den r τ} → (holds (ident x y) ↔ ¬¬ x = y)
  | .ind, x, _ => ⟨fun h c => (struct r).holds_imp.mp (h ⟨fun z : Pt => z = x, fun _ => inv_eq x⟩) (fun c => c rfl) fun e => c e.symm,
    fun h => (struct r).stable _ fun k => h fun h => k (h ▸ fun _ => (struct r).holds_imp.mpr id)⟩
  | .fn1 _ _, x, _ => ⟨fun h => (struct r).holds_imp.mp (h ⟨fun z => x = z, fun _ => inv_fn _⟩) fun c => c rfl,
    fun h => (struct r).stable _ fun k => h fun h => k (h ▸ fun _ => (struct r).holds_imp.mpr id)⟩
  | .fn2 _ _ _, x, _ => ⟨fun h => (struct r).holds_imp.mp (h ⟨fun z => x = z, fun _ => inv_fn _⟩) fun c => c rfl,
    fun h => (struct r).stable _ fun k => h fun h => k (h ▸ fun _ => (struct r).holds_imp.mpr id)⟩
instance : (struct r).Leibniz := ⟨holds_ident⟩

/-! ## The signs of ✱73 are given -/
open Arg (Sym)
open PStruct (Given Plain Like like_cls like_app eq_like holds_likeL holds_likeR mem_like given_app given_cls given_rel eq_app Mem Rel I K L SimSigns SimClasses)
/-- A class of functions is given. -/
theorem free_cls {k : Arg} (p : Plain k) (X : Sym (den r) (.cls k)) (h : ∀ θ χ, Given k (Arg.app k θ) χ → (holds (X (Arg.app k θ)) ↔ holds (X (Arg.app k χ)))) :
    ∃ φ, Given (M := struct r) (.cls k) X φ :=
  ⟨⟨fun θ => holds (X (Arg.app k θ)), fun _ => match k, p with
    | .cls _, _ => inv_fn _
    | .rel _ _, _ => inv_fn _⟩, given_cls fun θ χ i => (h θ χ i).trans ⟨fun h k => k h, (struct r).stable _⟩⟩
/-- So is a relation between functions, -/
theorem free_rel {k l : Arg} (p : Plain k) (q : Plain l) (X : Sym (den r) (.rel k l))
    (h : ∀ θ χ η ζ, Given k (Arg.app k θ) χ → Given l (Arg.app l η) ζ → (holds (X (Arg.app k θ) (Arg.app l η)) ↔ holds (X (Arg.app k χ) (Arg.app l ζ)))) :
    ∃ φ, Given (M := struct r) (.rel k l) X φ :=
  ⟨⟨fun θ η => holds (X (Arg.app k θ) (Arg.app l η)), fun _ => match k, p, l, q with
    | .cls _, _, .cls _, _ => trivial
    | .cls _, _, .rel _ _, _ => trivial
    | .rel _ _, _, .cls _, _ => trivial
    | .rel _ _, _, .rel _ _, _ => trivial⟩, given_rel fun θ χ η ζ i j => (h θ χ η ζ i j).trans ⟨fun h k => k h, (struct r).stable _⟩⟩
/-- and one of classes of individuals to individuals, if it has the property in the second for each value of the first. -/
theorem half_rel (X : Sym (den r) (.rel K I)) (e : ∀ θ, Inv1 (dom r .ind) fun y : Pt => holds (X (Arg.app K θ) y))
    (h : ∀ θ χ (y : Pt), Given K (Arg.app K θ) χ → (holds (X (Arg.app K θ) y) ↔ holds (X (Arg.app K χ) y))) : ∃ φ, Given (M := struct r) (.rel K I) X φ :=
  ⟨⟨fun θ (y : Pt) => holds (X (Arg.app K θ) y), fun _ _ => e⟩, given_rel fun θ χ (y : Pt) ζ i (j : y = ζ) => j ▸ (h θ χ y i).trans ⟨fun h k => k h, (struct r).stable _⟩⟩
/-- identity, as a predicative relation -/
def same : den r (Ty.pred2 .ind .ind) := ⟨fun x y => (x : Pt) = y, fun _ => fun c => c ⟨0, fun p _ x x' y y' h h' => not_congr (not_congr (by
  rw [h.2, h'.2]
  exact cut_eq))⟩⟩
theorem inv_congr {A : Dom} {f g : A.T → Prop} (h : ∀ x, f x ↔ g x) (k : Inv1 A f) : Inv1 A g :=
  fun c => k fun ⟨n, k⟩ => c ⟨n, fun p hp x y i => (not_congr (not_congr (h x))).symm.trans ((k p hp x y i).trans (not_congr (not_congr (h y))))⟩
/-- θ is x̂(xRy), as a function of y; -/
theorem inv_at (ρ : den r (Ty.pred2 .ind .ind)) (θ : den r (Ty.pred1 .ind)) : Inv1 (dom r .ind) fun y : Pt => ∀ x : Pt, Mem (M := struct r) θ x ↔ Rel (M := struct r) ρ x y :=
  inv_congr (fun _ => forall_congr' fun _ => (struct r).holds_iff) (inv_one (ψ := fun y => .all fun x : den r .ind => iff (.app1 θ x) (.app2 ρ x y))
    (fi_firm (.all (.neg (.or (.neg (.or (.neg (.app1 θ .z)) (.app2 ρ .z (.s .z)))) (.neg (.or (.neg (.app2 ρ .z (.s .z))) (.app1 θ .z))))))))
/-- θ is ŷ(xRy), as a function of x. -/
theorem inv_from (ρ : den r (Ty.pred2 .ind .ind)) (θ : den r (Ty.pred1 .ind)) : Inv1 (dom r .ind) fun x : Pt => ∀ y : Pt, Mem (M := struct r) θ y ↔ Rel (M := struct r) ρ x y :=
  inv_congr (fun _ => forall_congr' fun _ => (struct r).holds_iff) (inv_one (ψ := fun x => .all fun y : den r .ind => iff (.app1 θ y) (.app2 ρ x y))
    (fi_firm (.all (.neg (.or (.neg (.or (.neg (.app1 θ .z)) (.app2 ρ (.s .z) .z))) (.neg (.or (.neg (.app2 ρ (.s .z) .z)) (.app1 θ .z))))))))
theorem given_same : Given (M := struct r) (.rel I I) 𝐈ₖ same := given_rel fun (x : Pt) x' (y : Pt) y' (h : x = x') (h' : y = y') => h ▸ h' ▸ holds_ident
theorem signs : SimSigns (struct r) :=
  have domL {ρ σ : den r (Ty.pred2 .ind .ind)} (h : Given (M := struct r) L (Arg.app L ρ) σ) : Like (M := struct r) (symDomCls (Arg.app L ρ)) (symDomCls (Arg.app L σ)) :=
    like_cls fun _ => (struct r).holds_ex.trans ((not_congr (not_congr (exists_congr fun _ => PStruct.holds_likeRel (like_app h) _ _))).trans (struct r).holds_ex.symm)
  have cdomL {ρ σ : den r (Ty.pred2 .ind .ind)} (h : Given (M := struct r) L (Arg.app L ρ) σ) : Like (M := struct r) (symCdomCls (Arg.app L ρ)) (symCdomCls (Arg.app L σ)) :=
    like_cls fun _ => (struct r).holds_ex.trans ((not_congr (not_congr (exists_congr fun _ => PStruct.holds_likeRel (like_app h) _ _))).trans (struct r).holds_ex.symm)
  have rl (A : Sym (den r) (.rel K L)) : ∃ φ, Given (M := struct r) (.rel (.cls L) K) (symRelata A) φ :=
    free_rel .cls .cls _ fun _ _ _ _ h h' => eq_like .cls (like_app h) (like_cls fun _ => holds_likeL (like_app h') _ _)
  have wd (A : Sym (den r) (.rel K L)) (α) : ∃ φ, Given (M := struct r) (.cls L) (symRelCls A (Arg.app K α)) φ :=
    free_cls .rel _ fun _ _ h => holds_likeR (like_app h) _ _
  have hr (R : Sym (den r) (.rel I I)) (σ : den r (Ty.pred2 .ind .ind)) (e : ∀ x y : Pt, holds (symHolds (k := I) (l := I) x R y) ↔ Rel (M := struct r) σ x y) :
      ∃ φ, Given (M := struct r) (.rel K I) (symReferents R) φ :=
    half_rel _ (fun θ => inv_congr (fun y => ((eq_app (M := struct r) (X := symRefCls (k := I) (l := I) R y)).trans (PStruct.given_iff (fun x => e x y) θ)).symm) (inv_at σ θ))
      fun _ _ _ h => eq_like .cls (like_app h) (.refl _)
  { ident := holds_ident
    same := ⟨same, given_same⟩
    dom := free_rel .cls .rel _ fun _ _ _ _ h h' => eq_like .cls (like_app h) (domL h')
    cdom := free_rel .cls .rel _ fun _ _ _ _ h h' => eq_like .cls (like_app h) (cdomL h')
    ofDom := rl _
    ofCdom := rl _
    withDom := wd _
    withCdom := wd _
    iota := hr _ same fun x y => PStruct.rel_of_given (k := I) (l := I) (χ := x) (η := y) given_same rfl rfl |>.trans holds_ident
    one := free_cls .cls _ fun _ _ h => (struct r).holds_ex.trans ((not_congr (not_congr (exists_congr fun _ => (struct r).holds_ex.trans
      ((not_congr (not_congr (exists_congr fun _ => (struct r).holds_and.trans ((and_congr Iff.rfl (eq_like .cls (like_app h) (.refl _))).trans (struct r).holds_and.symm)))).trans
        (struct r).holds_ex.symm)))).trans (struct r).holds_ex.symm)
    ref := fun ρ => hr _ ρ fun x y => PStruct.rel_app ρ x y
    rela := fun ρ => half_rel _ (fun θ => inv_congr (fun x => ((eq_app (M := struct r) (X := symRelCls (k := I) (l := I) (Arg.app L ρ) x)).trans
      (PStruct.given_iff (fun y => PStruct.rel_app ρ x y) θ)).symm) (inv_from ρ θ)) fun _ _ _ h => eq_like .cls (like_app h) (.refl _)
    refs := fun _ _ => free_cls .cls _ fun _ _ h => (struct r).holds_ex.trans ((not_congr (not_congr (exists_congr fun _ => (struct r).holds_and.trans
      ((and_congr Iff.rfl (holds_likeL (like_app h) _ _)).trans (struct r).holds_and.symm)))).trans (struct r).holds_ex.symm)
    relas := fun _ _ => free_cls .cls _ fun _ _ h => (struct r).holds_ex.trans ((not_congr (not_congr (exists_congr fun _ => (struct r).holds_and.trans
      ((and_congr Iff.rfl (holds_likeL (like_app h) _ _)).trans (struct r).holds_and.symm)))).trans (struct r).holds_ex.symm)
    at_ := fun ρ (y : Pt) => ⟨⟨fun x : Pt => holds (.app2 ρ x y), fun _ => inv_one (ψ := fun x => .app2 ρ x y) (fi_firm (.left ρ .z y fun _ => rfl))⟩, fun _ =>
      ⟨fun h => (struct r).stable _ h, fun h c => c h⟩⟩
    from_ := fun ρ (x : Pt) => ⟨⟨fun y : Pt => holds (.app2 ρ x y), fun _ => inv_one (ψ := fun y => .app2 ρ x y) (fi_firm (.right ρ x .z fun _ => rfl))⟩, fun _ =>
      ⟨fun h => (struct r).stable _ h, fun h c => c h⟩⟩ }
theorem rel_iff {ρ σ : den r (Ty.pred2 .ind .ind)} (h : Given (M := struct r) L (Arg.app L ρ) σ) (x y : Pt) : Rel (M := struct r) ρ x y ↔ Rel (M := struct r) σ x y :=
  h x y
theorem classes : SimClasses (struct r) :=
  have ofL (A : Sym (den r) (.rel K L)) (α : den r (Ty.pred1 .ind)) {ρ σ : den r (Ty.pred2 .ind .ind)} (h : Given (M := struct r) L (Arg.app L ρ) σ) :
      holds (symDesc (symFn (symRelata A) (Arg.app K α)) fun μ => symMem (Arg.app L ρ) μ) ↔ holds (symDesc (symFn (symRelata A) (Arg.app K α)) fun μ => symMem (Arg.app L σ) μ) :=
    (struct r).holds_ex.trans ((not_congr (not_congr (exists_congr fun _ => (struct r).holds_and.trans ((and_congr Iff.rfl (mem_like (like_app h) _)).trans
      (struct r).holds_and.symm)))).trans (struct r).holds_ex.symm)
  have inter (X Y : Sym (den r) (.cls L)) : ∃ φ, Given (M := struct r) (.cls L) (symInter X Y) φ := free_cls .rel _ fun _ _ h =>
    (struct r).holds_and.trans ((and_congr (mem_like (like_app h) _) (mem_like (like_app h) _)).trans (struct r).holds_and.symm)
  { oneOne := free_cls .rel _ fun ρ σ h => (signs.holds_oneOne ρ).trans (Iff.trans
      (and_congr (and_congr (not_congr (not_congr (exists_congr fun _ => forall_congr' fun y => PStruct.iff_both Iff.rfl (not_congr (not_congr (exists_congr fun x => rel_iff h x y))))))
          (forall_congr' fun x => forall_congr' fun x' => forall_congr' fun y => imp_congr (rel_iff h x y) (imp_congr (rel_iff h x' y) Iff.rfl)))
        (and_congr (not_congr (not_congr (exists_congr fun _ => forall_congr' fun x => PStruct.iff_both Iff.rfl (not_congr (not_congr (exists_congr fun y => rel_iff h x y))))))
          (forall_congr' fun x => forall_congr' fun y => forall_congr' fun y' => imp_congr (rel_iff h x y) (imp_congr (rel_iff h x y') Iff.rfl))))
      (signs.holds_oneOne σ).symm)
    left := fun α => free_cls .rel _ fun _ _ h => ofL 𝐃ₖ α h
    right := fun β => free_cls .rel _ fun _ _ h => ofL ᗡₖ β h
    both := fun _ => inter _ _
    corr := fun _ _ => inter _ _ }
theorem given_sim : ∃ φ, Given (M := struct r) (.rel K K) 𝐬𝐦ₖ φ := free_rel .cls .cls _ fun α α' β β' h h' => (struct r).holds_ex.trans
  ((not_congr (not_congr (exists_congr fun ρ => (PStruct.mem_corr signs classes α β ρ).trans (Iff.trans
    ⟨.of h h', .of (fun x => (h x).symm) fun x => (h' x).symm⟩ (PStruct.mem_corr signs classes α' β' ρ).symm)))).trans (struct r).holds_ex.symm)
/-- α sm β: some predicative relation is one-one and has α for its domain and β for its converse domain. -/
theorem sim (α β : den r (Ty.pred1 .ind)) : holds (symHolds (Arg.app K α) 𝐬𝐦ₖ (Arg.app K β)) ↔ ¬¬ ∃ ρ, PStruct.Corr (M := struct r) ρ α β :=
  PStruct.holds_sim signs classes given_sim α β
end Rows
end WithoutRed
end PM

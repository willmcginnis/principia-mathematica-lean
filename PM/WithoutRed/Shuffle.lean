import PM.WithoutRed.InExchange
/-!
  A second structure for the systems in which a predicative function of individuals has apparent variables for individuals at most. The structure of PM/WithoutRed/Exchange.lean shows what cannot be
  proved because identity between individuals is not predicative there. In this one identity between individuals is predicative, and a class of classes, each of one individual, has no given sum: it shows
  what cannot be proved even if that much is granted.

  The individuals are the numbers. A predicative function of one or of two individuals has the same value when the individuals are exchanged by a permutation of the numbers that leaves the numbers below n
  where they are, for some n (`Inv1`, `Inv2` of PM/WithoutRed/Exchange.lean). So a class of one number is given, and its complement, and identity; the class of the even numbers is not. Functions with this
  property are closed under ∼, ∨ and quantifiers over individuals (`fi_firm`). Every type of functions of functions has every function: so there is the class of all the classes of one even number (`sums`),
  and its sum would be the class of the even numbers.
-/
namespace PM
namespace WithoutRed
open QF
/-- Some classes of classes and of relations have no given sum or product, though identity between individuals is predicative: a class of classes, each of one individual, whose sum is not given; one whose
    product is not given; a class of relations, each of one couple, whose sum is not given; and one whose product is not given. -/
@[reducible] def SumsNotGiven (V : Ty → Type) : QF V := QF.and (Identity V) (QF.and
  (QF.ex fun κ : V (Ty.pred1 (Ty.pred1 .ind)) => QF.and (.all fun θ => .all fun χ => imp (.app1 κ θ) (imp (.all fun u => iff (.app1 θ u) (.app1 χ u)) (.app1 κ χ)))
    (QF.and (.all fun θ => imp (.app1 κ θ) (QF.ex fun x : V .ind => .all fun u => iff (.app1 θ u) (ident u x)))
      (.all fun z : V (Ty.pred1 .ind) => .neg (.all fun u => iff (.app1 z u) (QF.ex fun θ => QF.and (.app1 κ θ) (.app1 θ u))))))
  (QF.and (QF.ex fun κ : V (Ty.pred1 (Ty.pred1 .ind)) => QF.and (.all fun θ => .all fun χ => imp (.app1 κ θ) (imp (.all fun u => iff (.app1 θ u) (.app1 χ u)) (.app1 κ χ)))
      (.all fun z : V (Ty.pred1 .ind) => .neg (.all fun u => iff (.app1 z u) (.all fun θ => imp (.app1 κ θ) (.app1 θ u)))))
  (QF.and (QF.ex fun κ : V (Ty.pred1 (Ty.pred2 .ind .ind)) => QF.and (.all fun θ => .all fun χ => imp (.app1 κ θ) (imp (.all fun u => .all fun v => iff (.app2 θ u v) (.app2 χ u v)) (.app1 κ χ)))
      (QF.and (.all fun θ => imp (.app1 κ θ) (QF.ex fun x : V .ind => QF.ex fun y : V .ind => .all fun u => .all fun v => iff (.app2 θ u v) (QF.and (ident u x) (ident v y))))
        (.all fun z : V (Ty.pred2 .ind .ind) => .neg (.all fun u => .all fun v => iff (.app2 z u v) (QF.ex fun θ => QF.and (.app1 κ θ) (.app2 θ u v))))))
    (QF.ex fun κ : V (Ty.pred1 (Ty.pred2 .ind .ind)) => QF.and (.all fun θ => .all fun χ => imp (.app1 κ θ) (imp (.all fun u => .all fun v => iff (.app2 θ u v) (.app2 χ u v)) (.app1 κ χ)))
      (.all fun z : V (Ty.pred2 .ind .ind) => .neg (.all fun u => .all fun v => iff (.app2 z u v) (.all fun θ => imp (.app1 κ θ) (.app2 θ u v))))))))
namespace Shuffle
open Exchange (Corr Inv1 Inv2 Ok2 inv_fn)
/-! ## The structure -/
def dom (r : Reading) : Ty → Exchange.Dom
  | .ind => ⟨Nat, true, fun e x y => e.to x = y⟩
  | .fn1 a k => ⟨{ f : (dom r a).T → Prop // k = 0 → Inv1 (dom r a) f }, false, fun _ x y => x = y⟩
  | .fn2 a b k => ⟨{ f : (dom r a).T → (dom r b).T → Prop // k = 0 → Ok2 r (dom r a) (dom r b) f }, false, fun _ x y => x = y⟩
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
/-- k individuals that correspond to k others -/
def rels (e : Corr) : {k : Nat} → Vec (den r) k → Vec (den r) k → Prop
  | 0, _, _ => True
  | _ + 1, v, w => e.to v.1 = w.1 ∧ rels e v.2 w.2
theorem rels_get {e : Corr} : {k : Nat} → (i : Pos k) → {v w : Vec (den r) k} → rels e v w → e.to (i.get v) = i.get w
  | _ + 1, none, _, _, h => h.1
  | _ + 1, some i, _, _, h => rels_get i h.2
/-- `Inv1` for a formula with k places -/
def Firm {k : Nat} (φ : Vec (den r) k → QF (den r)) : Prop :=
  ¬¬ ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ v w, rels e v w → (holds (φ v) ↔ holds (φ w))
section
variable {k : Nat}
theorem firm_at {f : Nat → Prop} (h : Inv1 (dom r .ind) f) (i : Pos k) :
    ¬¬ ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ v w : Vec (den r) k, rels e v w → (¬¬ f (i.get v) ↔ ¬¬ f (i.get w)) :=
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun e he _ _ hv => h e he _ _ (rels_get i hv)⟩
theorem firm_const (p : QF (den r)) : Firm fun _ : Vec (den r) k => p := fun c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
theorem firm_app2 (f : den r (Ty.pred2 .ind .ind)) (i j : Pos k) : Firm fun v => .app2 f (i.get v) (j.get v) :=
  fun c => prop2 f fun ⟨n, h⟩ => c ⟨n, fun e he _ _ hv => h e he _ _ _ _ (rels_get i hv) (rels_get j hv)⟩
theorem firm_left {b : Ty} (f : den r (Ty.pred2 .ind b)) (i : Pos k) (z : den r b) (hb : r = .second → b = .ind) : Firm fun v => .app2 f (i.get v) z :=
  match b, f, z, hb with
    | .ind, f, z, _ => fun c => prop2 f fun ⟨n, h⟩ => c ⟨n + Nat.succ z, fun e he _ _ hv =>
        h e (Nat.le_trans (Nat.le_add_right _ _) he) _ _ _ _ (rels_get i hv) (e.fixed z (Nat.le_trans (Nat.le_add_left _ _) he))⟩
    | .fn1 _ _, f, z, hb => match r, f, z, hb with
      | .first, f, z, _ => firm_at (prop2 f rfl z) i
      | .second, _, _, hb => nomatch hb rfl
    | .fn2 _ _ _, f, z, hb => match r, f, z, hb with
      | .first, f, z, _ => firm_at (prop2 f rfl z) i
      | .second, _, _, hb => nomatch hb rfl
theorem firm_right {b : Ty} (f : den r (Ty.pred2 b .ind)) (z : den r b) (i : Pos k) (hb : r = .second → b = .ind) : Firm fun v => .app2 f z (i.get v) :=
  match b, f, z, hb with
    | .ind, f, z, _ => fun c => prop2 f fun ⟨n, h⟩ => c ⟨n + Nat.succ z, fun e he _ _ hv =>
        h e (Nat.le_trans (Nat.le_add_right _ _) he) _ _ _ _ (e.fixed z (Nat.le_trans (Nat.le_add_left _ _) he)) (rels_get i hv)⟩
    | .fn1 _ _, f, z, hb => match r, f, z, hb with
      | .first, f, z, _ => firm_at (prop2 f rfl z) i
      | .second, _, _, hb => nomatch hb rfl
    | .fn2 _ _ _, f, z, hb => match r, f, z, hb with
      | .first, f, z, _ => firm_at (prop2 f rfl z) i
      | .second, _, _, hb => nomatch hb rfl
theorem Firm.neg {φ : Vec (den r) k → QF (den r)} (h : Firm φ) : Firm fun v => .neg (φ v) :=
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun e he v w hv => not_congr (h e he v w hv)⟩
theorem Firm.or {φ χ : Vec (den r) k → QF (den r)} (h : Firm φ) (h' : Firm χ) : Firm fun v => .or (φ v) (χ v) :=
  fun c => h fun ⟨n, h⟩ => h' fun ⟨m, k⟩ => c ⟨n + m, fun e he v w hv => not_congr (and_congr
    (not_congr (h e (Nat.le_trans (Nat.le_add_right _ _) he) v w hv)) (not_congr (k e (Nat.le_trans (Nat.le_add_left _ _) he) v w hv)))⟩
theorem Firm.all {φ : Vec (den r) (k + 1) → QF (den r)} (h : Firm φ) : Firm fun v => .all fun z : den r .ind => φ (z, v) :=
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun e he v w hv =>
    ⟨fun k (z : Nat) => have ⟨y, hy⟩ : ∃ y, e.to y = z := ⟨e.of z, e.to_of z⟩; (h e he (y, v) (z, w) ⟨hy, hv⟩).mp (k y),
     fun k (z : Nat) => have ⟨y, hy⟩ : ∃ y, e.to z = y := ⟨e.to z, rfl⟩; (h e he (z, v) (y, w) ⟨hy, hv⟩).mpr (k y)⟩⟩
end
theorem fi_firm {k : Nat} {φ : Vec (den r) k → QF (den r)} (h : Fi r k φ) : Firm φ := by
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
/-! ## The theorems of the systems within the bounds are true there -/
/-- if what the system admits as a function of individuals has the property -/
theorem sound_of {S : Sys (den r)} (red : S.red = false)
    (h1 : S.compr = true → ∀ ψ : den r .ind → QF (den r), S.style.adm1 0 ψ → Firm fun v : Vec (den r) 1 => ψ v.1)
    (h2 : S.compr = true → ∀ ψ : den r .ind → den r .ind → QF (den r), S.style.adm2 0 ψ → Firm fun v : Vec (den r) 2 => ψ v.1 v.2.1)
    (hl : S.compr = true → r = .first → ∀ {b : Ty}, b ≠ .ind → ∀ ψ : den r .ind → den r b → QF (den r), S.style.adm2 0 ψ →
      ∀ y, Firm fun v : Vec (den r) 1 => ψ v.1 y)
    (hr : S.compr = true → r = .first → ∀ {a : Ty}, a ≠ .ind → ∀ ψ : den r a → den r .ind → QF (den r), S.style.adm2 0 ψ →
      ∀ x, Firm fun v : Vec (den r) 1 => ψ x v.1) {p : QF (den r)} (h : QThm S p) : holds p :=
  have nn (q : QF (den r)) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, (struct r).stable q⟩
  have one {ψ : den r .ind → QF (den r)} (h : Firm fun v : Vec (den r) 1 => ψ v.1) : Inv1 (dom r .ind) fun x => holds (ψ x) :=
    fun c => h fun ⟨n, h⟩ => c ⟨n, fun e he x y k => not_congr (not_congr (h e he (x, ()) (y, ()) ⟨k, trivial⟩))⟩
  (struct r).sound red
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
theorem sound {S : Sys (den r)} (hS : IndividualsOnly r S) {p : QF (den r)} (h : QThm S p) : holds p :=
  sound_of hS.red (fun hc ψ h => fi_firm (hS.one hc ψ h)) (fun hc ψ h => fi_firm (hS.two hc ψ h)) (fun hc e _ hb ψ h y => fi_firm (hS.left hc e hb ψ h y))
    (fun hc e _ ha ψ h x => fi_firm (hS.right hc e ha ψ h x)) h
theorem holds_imp {p q : QF (den r)} : holds (imp p q) ↔ (holds p → holds q) := (struct r).holds_imp
theorem holds_and {p q : QF (den r)} : holds (QF.and p q) ↔ (holds p ∧ holds q) := (struct r).holds_and
theorem holds_iff {p q : QF (den r)} : holds (iff p q) ↔ (holds p ↔ holds q) := (struct r).holds_iff
theorem holds_ex {τ : Ty} {φ : den r τ → QF (den r)} : holds (ex φ) ↔ ¬¬ ∃ d, holds (φ d) := (struct r).holds_ex

/-! ## Identity is predicative, and some sums and products are not given -/
theorem to_inj (e : Corr) {x y : Nat} (h : e.to x = e.to y) : x = y := (e.of_to x).symm.trans ((congrArg e.of h).trans (e.of_to y))
theorem inv_eq (d : Nat) : Inv1 (dom r .ind) fun x : Nat => x = d :=
  fun c => c ⟨d + 1, fun e he x y (h : e.to x = y) => not_congr (not_congr ⟨fun k => (h.symm.trans (congrArg e.to k)).trans (e.fixed d he),
    fun k => to_inj e ((h.trans k).trans (e.fixed d he).symm)⟩)⟩
theorem Inv1.not {A : Exchange.Dom} {f : A.T → Prop} (h : Inv1 A f) : Inv1 A fun x => ¬ f x :=
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun e he x y k => not_congr (h e he x y k)⟩
theorem stable {x y : Nat} (h : ¬¬ x = y) : x = y := match Nat.decEq x y with
  | .isTrue k => k
  | .isFalse k => (h k).elim
theorem holds_ident {x y : den r .ind} : holds (ident x y) ↔ (x : Nat) = y :=
  ⟨fun h => stable fun k => holds_imp.mp (h ⟨fun z : Nat => ¬ z = y, fun _ => (inv_eq y).not⟩) (fun c => c k) fun c => c rfl,
   fun h => by cases h; exact fun _ => holds_imp.mpr id⟩
/-- the class of one number -/
def unit (r : Reading) (d : Nat) : den r (Ty.pred1 .ind) := ⟨fun x : Nat => x = d, fun _ => inv_eq d⟩
/-- the relation of one number to itself only -/
def pair (r : Reading) (d : Nat) : den r (Ty.pred2 .ind .ind) := ⟨fun x y : Nat => x = d ∧ y = d, fun _ => fun c => c ⟨d + 1, fun e he x x' y y' (h : e.to x = x') (k : e.to y = y') =>
  have at_ {x x' : Nat} (h : e.to x = x') : x = d ↔ x' = d := ⟨fun k => (h.symm.trans (congrArg e.to k)).trans (e.fixed d he), fun k => to_inj e ((h.trans k).trans (e.fixed d he).symm)⟩
  not_congr (not_congr (and_congr (at_ h) (at_ k)))⟩⟩
def ev : Nat → Bool
  | 0 => true
  | n + 1 => !ev n
theorem ev_dec {n : Nat} (h : ¬¬ ev n = true) : ev n = true := match h' : ev n with
  | true => rfl
  | false => (h fun k => nomatch h'.symm.trans k).elim
/-- Beyond every number there are an even and an odd one, and the permutation that exchanges them. -/
theorem parity (n : Nat) : ∃ p q, ∃ (hp : n ≤ p) (hq : n ≤ q), ev p = true ∧ ev q = false ∧ (Corr.swap n p q hp hq).to p = q :=
  have sw {p q : Nat} (hp : n ≤ p) (hq : n ≤ q) : (Corr.swap n p q hp hq).to p = q := ite_eq_left rfl
  match h : ev n with
  | true => ⟨n, n + 1, Nat.le_refl n, Nat.le_succ n, h, congrArg (!·) h, sw _ _⟩
  | false => ⟨n + 1, n, Nat.le_succ n, Nat.le_refl n, congrArg (!·) h, h, sw _ _⟩
theorem not_even {z : den r (Ty.pred1 .ind)} (h : ∀ u : Nat, holds (.app1 z (u : den r .ind)) ↔ ev u = true) : False :=
  prop1 z fun ⟨n, k⟩ => have ⟨p, q, hp, hq, h1, h2, h3⟩ := parity n
    have m := (h q).mp ((k (.swap n p q hp hq) (Nat.le_refl n) p q h3).mp ((h p).mpr h1))
    nomatch h2.symm.trans m
theorem not_even2 {z : den r (Ty.pred2 .ind .ind)} (h : ∀ u : Nat, holds (.app2 z (u : den r .ind) (u : den r .ind)) ↔ ev u = true) : False :=
  prop2 z fun ⟨n, k⟩ => have ⟨p, q, hp, hq, h1, h2, h3⟩ := parity n
    have m := (h q).mp ((k (.swap n p q hp hq) (Nat.le_refl n) p q p q h3 h3).mp ((h p).mpr h1))
    nomatch h2.symm.trans m
def neg1 (z : den r (Ty.pred1 .ind)) : den r (Ty.pred1 .ind) := ⟨fun x => ¬ (struct r).ap1 z x, fun _ => (prop1 z).not⟩
def neg2 (z : den r (Ty.pred2 .ind .ind)) : den r (Ty.pred2 .ind .ind) := ⟨fun x y => ¬ (struct r).ap2 z x y, fun _ => fun c => prop2 z fun ⟨n, h⟩ =>
  c ⟨n, fun e he x x' y y' k k' => not_congr (h e he x x' y y' k k')⟩⟩
/-- the classes of one even number; their complements; and the same for relations of an even number to itself only -/
def units (r : Reading) : den r (Ty.pred1 (Ty.pred1 .ind)) := ⟨fun θ => ∃ d, ev d = true ∧ ∀ u : Nat, holds (.app1 θ (u : den r .ind)) ↔ u = d, fun _ => inv_fn _⟩
def counits (r : Reading) : den r (Ty.pred1 (Ty.pred1 .ind)) := ⟨fun θ => ∃ d, ev d = true ∧ ∀ u : Nat, holds (.app1 θ (u : den r .ind)) ↔ ¬ u = d, fun _ => inv_fn _⟩
def pairs (r : Reading) : den r (Ty.pred1 (Ty.pred2 .ind .ind)) := ⟨fun θ => ∃ d, ev d = true ∧ ∀ u v : Nat, holds (.app2 θ (u : den r .ind) (v : den r .ind)) ↔ (u = d ∧ v = d), fun _ => inv_fn _⟩
def copairs (r : Reading) : den r (Ty.pred1 (Ty.pred2 .ind .ind)) := ⟨fun θ => ∃ d, ev d = true ∧ ∀ u v : Nat, holds (.app2 θ (u : den r .ind) (v : den r .ind)) ↔ ¬ (u = d ∧ v = d), fun _ => inv_fn _⟩
theorem dn_iff {p q : Prop} (h : p ↔ q) (s : ¬¬ q → q) : ¬¬ p ↔ q := ⟨fun k => s fun n => k fun x => n (h.mp x), fun k n => n (h.mpr k)⟩
theorem st_and {x y d : Nat} (h : ¬¬ (x = d ∧ y = d)) : x = d ∧ y = d := ⟨stable fun k => h fun m => k m.1, stable fun k => h fun m => k m.2⟩
theorem sums (r : Reading) : holds (SumsNotGiven (den r)) := by
  have st {p : QF (den r)} (h : ¬¬ holds p) : holds p := (struct r).stable p h
  refine holds_and.mpr ⟨?_, holds_and.mpr ⟨?_, holds_and.mpr ⟨?_, holds_and.mpr ⟨?_, ?_⟩⟩⟩⟩
  · exact holds_ex.mpr fun c => c ⟨⟨fun x y : Nat => x = y, fun _ => fun c => c ⟨0, fun e _ x x' y y' (h : e.to x = x') (k : e.to y = y') =>
      not_congr (not_congr ⟨fun m => h.symm.trans ((congrArg e.to m).trans k), fun m => to_inj e ((h.trans m).trans k.symm)⟩)⟩⟩,
      fun x y => holds_iff.mpr ((dn_iff Iff.rfl stable).trans holds_ident.symm)⟩
  · refine holds_ex.mpr fun c => c ⟨units r, holds_and.mpr ⟨?_, holds_and.mpr ⟨?_, ?_⟩⟩⟩
    · exact fun θ χ => holds_imp.mpr fun h => holds_imp.mpr fun k c => h fun ⟨d, m, l⟩ => c ⟨d, m, fun u => (holds_iff.mp (k u)).symm.trans (l u)⟩
    · exact fun θ => holds_imp.mpr fun h => holds_ex.mpr fun c => h fun ⟨d, _, l⟩ => c ⟨d, fun u => holds_iff.mpr ((l u).trans holds_ident.symm)⟩
    · exact fun z h => not_even fun u => (holds_iff.mp (h u)).trans ⟨fun k => ev_dec fun n => holds_ex.mp k fun ⟨θ, k⟩ => (holds_and.mp k).1 fun ⟨d, m, l⟩ => n ((l u).mp (holds_and.mp k).2 ▸ m),
        fun k => holds_ex.mpr fun c => c ⟨unit r u, holds_and.mpr ⟨fun c => c ⟨u, k, fun _ => dn_iff Iff.rfl stable⟩, fun c => c rfl⟩⟩⟩
  · refine holds_ex.mpr fun c => c ⟨counits r, holds_and.mpr ⟨?_, ?_⟩⟩
    · exact fun θ χ => holds_imp.mpr fun h => holds_imp.mpr fun k c => h fun ⟨d, m, l⟩ => c ⟨d, m, fun u => (holds_iff.mp (k u)).symm.trans (l u)⟩
    · exact fun z h => not_even (z := neg1 z) fun u => ⟨fun k => ev_dec fun n => k ((holds_iff.mp (h u)).mpr (fun θ => holds_imp.mpr fun m => st fun c => m fun ⟨d, m, l⟩ => c ((l u).mpr fun e => n (e ▸ m)))),
        fun k c => c fun a => holds_imp.mp ((holds_iff.mp (h u)).mp (fun b => b a) (neg1 (unit r u))) (fun c => c ⟨u, k, fun _ => ⟨fun a b => a fun a => a b, fun a b => b a⟩⟩) fun a => a rfl⟩
  · refine holds_ex.mpr fun c => c ⟨pairs r, holds_and.mpr ⟨?_, holds_and.mpr ⟨?_, ?_⟩⟩⟩
    · exact fun θ χ => holds_imp.mpr fun h => holds_imp.mpr fun k c => h fun ⟨d, m, l⟩ => c ⟨d, m, fun u v => (holds_iff.mp (k u v)).symm.trans (l u v)⟩
    · exact fun θ => holds_imp.mpr fun h => holds_ex.mpr fun c => h fun ⟨d, _, l⟩ => c ⟨d, holds_ex.mpr fun c => c ⟨d, fun u v => holds_iff.mpr ((l u v).trans ((and_congr holds_ident holds_ident).symm.trans holds_and.symm))⟩⟩
    · exact fun z h => not_even2 fun u => (holds_iff.mp (h u u)).trans ⟨fun k => ev_dec fun n => holds_ex.mp k fun ⟨θ, k⟩ => (holds_and.mp k).1 fun ⟨d, m, l⟩ => n (((l u u).mp (holds_and.mp k).2).1 ▸ m),
        fun k => holds_ex.mpr fun c => c ⟨pair r u, holds_and.mpr ⟨fun c => c ⟨u, k, fun _ _ => dn_iff Iff.rfl st_and⟩, fun c => c ⟨rfl, rfl⟩⟩⟩⟩
  · refine holds_ex.mpr fun c => c ⟨copairs r, holds_and.mpr ⟨?_, ?_⟩⟩
    · exact fun θ χ => holds_imp.mpr fun h => holds_imp.mpr fun k c => h fun ⟨d, m, l⟩ => c ⟨d, m, fun u v => (holds_iff.mp (k u v)).symm.trans (l u v)⟩
    · exact fun z h => not_even2 (z := neg2 z) fun u => ⟨fun k => ev_dec fun n => k ((holds_iff.mp (h u u)).mpr (fun θ => holds_imp.mpr fun m => st fun c => m fun ⟨d, m, l⟩ => c ((l u u).mpr fun e => n (e.1 ▸ m)))),
        fun k c => c fun a => holds_imp.mp ((holds_iff.mp (h u u)).mp (fun b => b a) (neg2 (pair r u))) (fun c => c ⟨u, k, fun _ _ => ⟨fun a b => a fun a => a b, fun a b => b a⟩⟩) fun a => a ⟨rfl, rfl⟩⟩
end Shuffle
namespace Shuffle
theorem identity (r : Reading) : holds (Identity (den r)) := (holds_and.mp (sums r)).1
/-- a theorem of a system within the bounds, with the premiss that identity between individuals is predicative, is true in the structure without it -/
theorem sound_identity {r : Reading} {S : Sys (den r)} (hS : IndividualsOnly r S) {p : QF (den r)} (h : QThm S (imp (Identity (den r)) p)) : holds p := holds_imp.mp (sound hS h) (identity r)
end Shuffle
/-- If, by what the third reading grants, Q excludes `SumsNotGiven`, then Q is false in this structure. -/
theorem false_by_sums {Q : (V : Ty → Type) → QF V} (n : ∀ {V : Ty → Type} {S : Sys V}, Presupposes .presupposed S → QThm S (imp (Q V) (.neg (SumsNotGiven V)))) :
    ¬ Shuffle.holds (Q (Shuffle.den .second)) := fun h =>
  Shuffle.holds_imp.mp (Shuffle.sound (individualsOnly_within .presupposed) (n (presupposes_within .presupposed))) h (Shuffle.sums .second)
end WithoutRed
end PM

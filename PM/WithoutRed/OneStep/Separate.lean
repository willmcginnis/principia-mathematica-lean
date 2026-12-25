import PM.WithoutRed.OneStep.Powers
import PM.WithoutRed.EveryReading
/-!
  `LU` is more than R∗, R_st, R_ts, Pot‘R, Potid‘R and R_po need (PM/WithoutRed/OneStep/Powers.lean).

  `Hats` says that identity of individuals, R∗ and R_po are given for every predicative relation R between individuals, and that `LB` holds,
  from which R_st, R_ts and Pot‘R are given, and with identity Potid‘R (`ts_given`, `st_given`, `pot_given`, `potid_of`). `LU` does not follow
  from it on the third reading, nor if one goes by orders (`hats_not_lu`): a function of individuals binds individuals only on both.

  The structure. The individuals are the numbers. A predicative function of one or of two individuals has the same value for x and for what a
  permutation puts for x, if the permutation leaves the numbers below some n where they are (`Exchange.Corr`, `Exchange.Inv1`, `Exchange.Inv2`). Every
  type of functions with a function among its arguments has every function. Quantifiers over individuals keep the property, so what the third
  reading grants is there (`sound`). Identity has it; and if R has it, so have R∗ and R_po, since a permutation that leaves R as it is leaves
  "y is reached from x by some steps of R" as it is (`walk_inv`). But P!(x, S) may be "x is even", for every S. The product of this P with
  the Q that always holds is "x is even", which has not the property: for each n a permutation exchanges n and n + 1.
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type}
/-- What is given if R∗, R_po, identity and `LB` are supposed, for relations of individuals -/
abbrev Hats : QF V := QF.and (QF.and (red2At (a := .ind) ident) LB)
  (QF.and (.all (τ := Rl .ind) fun R => red2At (anc 0 R)) (.all (τ := Rl .ind) fun R => red2At (po R)))
end

namespace Permute
open Exchange (Corr Inv1 Inv2 Ok2)
/-! ## The structure -/
def dom : Ty → Exchange.Dom
  | .ind => ⟨Nat, true, fun e x y => e.to x = y⟩
  | .fn1 a k => ⟨{ f : (dom a).T → Prop // k = 0 → Inv1 (dom a) f }, false, fun _ x y => x = y⟩
  | .fn2 a b k => ⟨{ f : (dom a).T → (dom b).T → Prop // k = 0 → Ok2 .second (dom a) (dom b) f }, false, fun _ x y => x = y⟩
def struct : PStruct where
  den τ := (dom τ).T
  ap1 {a k} f x := Subtype.val (p := fun f : (dom a).T → Prop => k = 0 → Inv1 (dom a) f) f x
  ap2 {a b k} f x y := Subtype.val (p := fun f : (dom a).T → (dom b).T → Prop => k = 0 → Ok2 .second (dom a) (dom b) f) f x y
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
theorem prop1 {a : Ty} (f : den (Ty.pred1 a)) : Inv1 (dom a) (struct.ap1 f) :=
  Subtype.property (p := fun f : (dom a).T → Prop => 0 = 0 → Inv1 (dom a) f) f rfl
theorem prop2 (f : den (Rl .ind)) : Inv2 (dom .ind) (dom .ind) (struct.ap2 f) :=
  Subtype.property (p := fun f : (dom .ind).T → (dom .ind).T → Prop => 0 = 0 → Ok2 .second (dom .ind) (dom .ind) f) f rfl

/-! ## Quantifiers over individuals keep the property -/
def rels (e : Corr) : {k : Nat} → Vec den k → Vec den k → Prop
  | 0, _, _ => True
  | _ + 1, v, w => (dom .ind).rel e v.1 w.1 ∧ rels e v.2 w.2
theorem rels_get {e : Corr} : {k : Nat} → (i : Pos k) → {v w : Vec den k} → rels e v w → (dom .ind).rel e (i.get v) (i.get w)
  | _ + 1, none, _, _, h => h.1
  | _ + 1, some i, _, _, h => rels_get i h.2
def Firm {k : Nat} (φ : Vec den k → QF den) : Prop := ¬¬ ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ v w, rels e v w → (holds (φ v) ↔ holds (φ w))
theorem self_ {e : Corr} {z n : Nat} (h : n + (z + 1) ≤ e.deg) : e.to z = z := e.fixed z (Nat.le_trans (Nat.le_add_left _ _) h)
theorem fi_firm {k : Nat} {φ : Vec den k → QF den} (h : Fi .second k φ) : Firm φ := by
  induction h with
  | const _ => exact fun c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | atom _ _ => exact fun c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | app1 f i => exact fun c => prop1 f fun ⟨n, h⟩ => c ⟨n, fun e he _ _ hv => h e he _ _ (rels_get i hv)⟩
  | app2 f i j => exact fun c => prop2 f fun ⟨n, h⟩ => c ⟨n, fun e he _ _ hv => h e he _ _ _ _ (rels_get i hv) (rels_get j hv)⟩
  | @left _ b f i z hb => cases hb rfl; exact fun c => prop2 f fun ⟨n, h⟩ => c ⟨n + ((show Nat from z) + 1), fun e he _ _ hv =>
      h e (Nat.le_trans (Nat.le_add_right _ _) he) _ _ _ _ (rels_get i hv) (self_ he)⟩
  | @right _ b f z i hb => cases hb rfl; exact fun c => prop2 f fun ⟨n, h⟩ => c ⟨n + ((show Nat from z) + 1), fun e he _ _ hv =>
      h e (Nat.le_trans (Nat.le_add_right _ _) he) _ _ _ _ (self_ he) (rels_get i hv)⟩
  | neg _ ih => exact fun c => ih fun ⟨n, h⟩ => c ⟨n, fun e he v w hv => not_congr (h e he v w hv)⟩
  | or _ _ ih1 ih2 => exact fun c => ih1 fun ⟨n, h⟩ => ih2 fun ⟨m, k⟩ => c ⟨n + m, fun e he v w hv => not_congr (and_congr
      (not_congr (h e (Nat.le_trans (Nat.le_add_right _ _) he) v w hv)) (not_congr (k e (Nat.le_trans (Nat.le_add_left _ _) he) v w hv)))⟩
  | all _ ih => exact fun c => ih fun ⟨n, h⟩ => c ⟨n, fun e he v w hv =>
      ⟨fun k (z : Nat) => (h e he (e.of z, v) (z, w) ⟨e.to_of z, hv⟩).mp (k (e.of z)),
       fun k (z : Nat) => (h e he (z, v) (e.to z, w) ⟨rfl, hv⟩).mpr (k (e.to z))⟩⟩

/-! ## What the third reading grants is there -/
theorem nn (q : QF den) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, struct.stable q⟩
theorem inv_fn {T : Type} (f : T → Prop) : Inv1 ⟨T, false, fun _ x y => x = y⟩ f := fun c => c ⟨0, fun _ _ _ _ h => h ▸ Iff.rfl⟩
theorem sound {S : Sys den} (hS : IndividualsOnly .second S) {p : QF den} (h : QThm S p) : holds p :=
  struct.sound hS.red
    (fun hc => fun {a k} ψ hψ => ⟨⟨fun x => holds (ψ x), fun hk => match a, ψ, hψ with
      | .ind, ψ, hψ => by
        subst hk
        exact fun c => fi_firm (hS.one hc ψ hψ) fun ⟨n, h⟩ => c ⟨n, fun e he x y k => not_congr (not_congr (h e he (x, ()) (y, ()) ⟨k, trivial⟩))⟩
      | .fn1 _ _, _, _ => inv_fn _
      | .fn2 _ _ _, _, _ => inv_fn _⟩, fun x => nn (ψ x)⟩)
    (fun hc => fun {a b k} ψ hψ => ⟨⟨fun x y => holds (ψ x y), fun hk => match a, b, ψ, hψ with
      | .ind, .ind, ψ, hψ => by
        subst hk
        exact fun c => fi_firm (hS.two hc ψ hψ) fun ⟨n, h⟩ => c ⟨n, fun e he x x' y y' k k' =>
          not_congr (not_congr (h e he (x, y, ()) (x', y', ()) ⟨k, k', trivial⟩))⟩
      | .ind, .fn1 _ _, _, _ => nofun
      | .ind, .fn2 _ _ _, _, _ => nofun
      | .fn1 _ _, .ind, _, _ => nofun
      | .fn2 _ _ _, .ind, _, _ => nofun
      | .fn1 _ _, .fn1 _ _, _, _ => trivial
      | .fn1 _ _, .fn2 _ _ _, _, _ => trivial
      | .fn2 _ _ _, .fn1 _ _, _, _ => trivial
      | .fn2 _ _ _, .fn2 _ _ _, _, _ => trivial⟩, fun x y => nn (ψ x y)⟩) h
theorem third {w : Apparent} {p : QF den} (h : QThm (sysWithin w) p) : holds p := sound (individualsOnly_within w) h

/-! ## Identity, R∗ and R_po -/
theorem holds_imp {p q : QF den} : holds (imp p q) ↔ (holds p → holds q) := struct.holds_imp
theorem holds_and {p q : QF den} : holds (QF.and p q) ↔ (holds p ∧ holds q) := struct.holds_and
theorem holds_iff {p q : QF den} : holds (iff p q) ↔ (holds p ↔ holds q) := struct.holds_iff
theorem holds_ex {τ : Ty} {φ : den τ → QF den} : holds (ex φ) ↔ ¬¬ ∃ d, holds (φ d) := struct.holds_ex
/-- A function of two individuals is given if it has the property. -/
theorem given_of {ψ : den .ind → den .ind → QF den} {F : Nat → Nat → Prop} (hF : Inv2 (dom .ind) (dom .ind) F) (h : ∀ x y, holds (ψ x y) ↔ ¬¬ F x y) :
    holds (red2At ψ) := holds_ex.mpr fun c => c ⟨⟨F, fun _ => hF⟩, fun x y => holds_iff.mpr (h x y)⟩
/-- A function of two relations is given in any case. -/
theorem given_high {a b : Ty} (ha : (dom a).pt = false) (hb : (dom b).pt = false) (ψ : den a → den b → QF den) : holds (red2At ψ) :=
  holds_ex.mpr fun c => c ⟨⟨fun x y => holds (ψ x y), fun _ => by unfold Ok2; rw [ha, hb]; trivial⟩, fun x y => holds_iff.mpr (nn _)⟩
theorem lb_holds : holds LB := fun _ => fun _ => given_high rfl rfl _
theorem to_inj {e : Corr} {x y : Nat} : e.to x = e.to y ↔ x = y :=
  ⟨fun h => (e.of_to x).symm.trans ((congrArg e.of h).trans (e.of_to y)), congrArg e.to⟩
theorem eq_inv : Inv2 (dom .ind) (dom .ind) fun x y => x = y := fun c => c ⟨0, fun e _ x x' y y' h k => by
  cases h; cases k; exact not_congr (not_congr to_inj.symm)⟩
theorem ident_holds (x y : den .ind) : holds (ident x y) ↔ ¬¬ x = y :=
  ⟨fun h => holds_imp.mp (h ⟨fun z => x = z, fun _ => fun c => c ⟨(show Nat from x) + 1, fun e he z w k => by
      cases k
      have h : e.to x = e.to z ↔ x = z := to_inj
      rw [show e.to x = x from e.fixed x he] at h
      exact not_congr (not_congr h.symm)⟩⟩) fun c => c rfl,
    fun h => struct.stable _ fun k => h fun h => k (h ▸ fun _ => holds_imp.mpr id)⟩

variable (R : den (Rl .ind))
/-- xRy, in the structure -/
abbrev Edge (x y : Nat) : Prop := holds (.app2 (V := den) R (show Nat from x) (show Nat from y))
/-- y is reached from x by n + 1 steps of R. -/
def Walk : Nat → Nat → Nat → Prop
  | 0, x, y => Edge R x y
  | n + 1, x, y => ∃ z, Walk n x z ∧ Edge R z y
theorem edge_inv : ¬¬ ∃ n, ∀ e : Corr, n ≤ e.deg → ∀ x y, Edge R x y ↔ Edge R (e.to x) (e.to y) :=
  fun c => prop2 R fun ⟨n, h⟩ => c ⟨n, fun e he x y => h e he x _ y _ rfl rfl⟩
theorem walk_inv {e : Corr} (h : ∀ x y, Edge R x y ↔ Edge R (e.to x) (e.to y)) : ∀ n x y, Walk R n x y ↔ Walk R n (e.to x) (e.to y)
  | 0, x, y => h x y
  | n + 1, x, y => ⟨fun ⟨z, k, l⟩ => ⟨e.to z, (walk_inv h n x z).mp k, (h z y).mp l⟩,
      fun ⟨z, k, l⟩ => ⟨e.of z, (walk_inv h n x _).mpr ((e.to_of z).symm ▸ k), (h _ y).mpr ((e.to_of z).symm ▸ l)⟩⟩
def Plus (x y : Nat) : Prop := ∃ n, Walk R n x y
theorem plus_inv {e : Corr} (h : ∀ x y, Edge R x y ↔ Edge R (e.to x) (e.to y)) (x y : Nat) : Plus R x y ↔ Plus R (e.to x) (e.to y) :=
  exists_congr fun n => walk_inv R h n x y
def Field (x : Nat) : Prop := ∃ u, Edge R x u ∨ Edge R u x
theorem field_inv {e : Corr} (h : ∀ x y, Edge R x y ↔ Edge R (e.to x) (e.to y)) (x : Nat) : Field R x ↔ Field R (e.to x) :=
  ⟨fun ⟨u, k⟩ => ⟨e.to u, k.imp (h _ _).mp (h _ _).mp⟩, fun ⟨u, k⟩ => ⟨e.of u, k.imp (fun k => (h _ _).mpr ((e.to_of u).symm ▸ k)) fun k =>
      (h _ _).mpr ((e.to_of u).symm ▸ k)⟩⟩
theorem field_holds (x : den .ind) : holds (fld R x) ↔ ¬¬ Field R x := holds_ex.trans
  ⟨fun h c => h fun ⟨u, k⟩ => k ⟨fun k => c ⟨u, .inl k⟩, fun k => c ⟨u, .inr k⟩⟩, fun h c => h fun ⟨u, k⟩ => c ⟨u, fun l => k.elim l.1 l.2⟩⟩
/-- R∗ in the structure: from a member of the field, no step or some. -/
def Star (x y : Nat) : Prop := Field R x ∧ (x = y ∨ Plus R x y)
theorem star_holds (x y : den .ind) : holds (anc 0 R x y) ↔ ¬¬ Star R x y := holds_and.trans
  ⟨fun ⟨h, k⟩ c => (field_holds R x).mp h fun h =>
    edge_inv R fun ⟨n, l⟩ => holds_imp.mp (k ⟨fun y => x = y ∨ Plus R x y, fun _ => fun c => c ⟨n + ((show Nat from x) + 1), fun e he z w m => by
        cases m
        have hx : e.to x = x := self_ he
        have hp := plus_inv R (l e (Nat.le_trans (Nat.le_add_right _ _) he)) x z
        have ht : x = z ↔ e.to x = e.to z := to_inj.symm
        rw [hx] at hp ht
        exact not_congr (not_congr (or_congr ht hp))⟩⟩)
      (holds_and.mpr ⟨fun z => fun w => holds_imp.mpr fun f c => (holds_and.mp f).1 fun g => c (.inr (g.elim (fun g => ⟨0, g ▸ (holds_and.mp f).2⟩)
        fun ⟨n, g⟩ => ⟨n + 1, z, g, (holds_and.mp f).2⟩)), fun c => c (.inl rfl)⟩) fun g => c ⟨h, g⟩,
    fun h => holds_and.mp <| struct.stable (anc 0 R x y) fun c => h fun ⟨h, k⟩ => c
        (holds_and.mpr ⟨(field_holds R x).mpr fun c => c h, fun μ => holds_imp.mpr fun f =>
      have ⟨f, g⟩ := holds_and.mp f
      have w : ∀ n y, Walk R n x y → holds (.app1 μ (show den .ind from y)) := fun n => by
        induction n with
        | zero => exact fun y w => holds_imp.mp (f x y) (holds_and.mpr ⟨g, w⟩)
        | succ n ih => exact fun y ⟨z, w, l⟩ => holds_imp.mp (f z y) (holds_and.mpr ⟨ih z w, l⟩)
      k.elim (fun k => k ▸ g) fun ⟨n, k⟩ => w n y k⟩)⟩
theorem star_given_ : holds (red2At (anc 0 R)) := given_of (fun c => edge_inv R fun ⟨n, h⟩ => c ⟨n, fun e he x x' y y' k l => by
    cases k; cases l
    exact not_congr (not_congr (and_congr (field_inv R (h e he) x) (or_congr to_inj.symm (plus_inv R (h e he) x y))))⟩) (star_holds R)
/-- For each number of steps there is a power of R. -/
theorem power (n : Nat) : ∃ P : den (Rl .ind), holds (pot R P) ∧ ∀ x y : Nat, Edge P x y ↔ ¬¬ Walk R n x y := by
  induction n with
  | zero => exact ⟨R, third (w := .presupposed) (pot_self R), fun x y => nn (.app2 R x y)⟩
  | succ n ih =>
    have ⟨P, h, k⟩ := ih
    have i : Inv2 (dom .ind) (dom .ind) (Walk R (n + 1)) := fun c => edge_inv R fun ⟨m, h⟩ => c ⟨m, fun e he x x' y y' k l => by
      cases k; cases l; exact not_congr (not_congr (walk_inv R (h e he) (n + 1) x y))⟩
    exact ⟨⟨Walk R (n + 1), fun _ => i⟩, holds_imp.mp (holds_imp.mp (third (w := .presupposed) (pot_step R P _)) h) fun x => fun y =>
      holds_iff.mpr (Iff.trans
      ⟨fun l c => l fun ⟨z, w, e⟩ => c ⟨z, holds_and.mpr ⟨(k x z).mpr fun c => c w, e⟩⟩,
        fun l c => l fun ⟨z, w⟩ => (k x z).mp (holds_and.mp w).1 fun v => c ⟨z, v, (holds_and.mp w).2⟩⟩ holds_ex.symm), fun _ _ => Iff.rfl⟩
theorem po_holds (x y : den .ind) : holds (po R x y) ↔ ¬¬ Plus R x y := holds_ex.trans
  ⟨fun h c => h fun ⟨_, k⟩ =>
    have ⟨k, l⟩ := holds_and.mp k
    holds_imp.mp (k ⟨fun P => ∀ x y : Nat, Edge P x y → ¬¬ Plus R x y, fun _ => inv_fn _⟩) (holds_and.mpr ⟨fun _ => fun _ => holds_imp.mpr fun f c =>
        have ⟨f, g⟩ := holds_and.mp f
        c fun x y t c => holds_ex.mp ((holds_iff.mp (g x y)).mp t) fun ⟨z, t⟩ => f fun f => f x z (holds_and.mp t).1 fun ⟨n, w⟩ =>
          c ⟨n + 1, z, w, (holds_and.mp t).2⟩,
      fun c => c fun _ _ t c => c ⟨0, t⟩⟩) fun g => g x y l c,
    fun h c => h fun ⟨n, w⟩ => have ⟨P, k, l⟩ := power R n; c ⟨P, holds_and.mpr ⟨k, (l x y).mpr fun c => c w⟩⟩⟩
theorem po_given_ : holds (red2At (po R)) := given_of (fun c => edge_inv R fun ⟨n, h⟩ => c ⟨n, fun e he x x' y y' k l => by
    cases k; cases l; exact not_congr (not_congr (plus_inv R (h e he) x y))⟩) (po_holds R)
theorem hats_hold : holds Hats := holds_and.mpr ⟨holds_and.mpr ⟨given_of eq_inv ident_holds, lb_holds⟩, holds_and.mpr ⟨star_given_, po_given_⟩⟩

/-! ## A product that is not given -/
def ev : Nat → Bool
  | 0 => true
  | n + 1 => !ev n
theorem not_ev (n : Nat) (h : ev n = true ↔ ev (n + 1) = true) : False := by
  have k : ev (n + 1) = !ev n := rfl
  rw [k] at h
  cases e : ev n <;> rw [e] at h
  · exact nomatch h.mpr rfl
  · exact nomatch h.mp rfl
theorem lu_fails : ¬ holds LU := fun h =>
  let P : den (Ty.pred2 .ind (Rl .ind)) := ⟨fun x _ => ev x = true, fun _ => nofun⟩
  let Q : den (Ty.pred2 (Rl .ind) .ind) := ⟨fun _ _ => True, fun _ => nofun⟩
  let O : den (Rl .ind) := ⟨fun _ _ => True, fun _ c => c ⟨0, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩⟩
  holds_ex.mp (h P Q) fun ⟨r, k⟩ => prop2 r fun ⟨n, l⟩ =>
    let e := Corr.swap n n (n + 1) (Nat.le_refl n) (Nat.le_succ n)
    have a : e.to n = n + 1 := ite_eq_left rfl
    have at_ (x : Nat) : ev x = true ↔ holds (.app2 (V := den) r (show Nat from x) (show Nat from x)) :=
      Iff.trans ⟨fun h c => c ⟨O, holds_and.mpr ⟨fun c => c h, fun c => c trivial⟩⟩, fun h => match e : ev x with
        | true => rfl
        | false => (h fun ⟨_, h⟩ => (holds_and.mp h).1 fun h => nomatch e.symm.trans h).elim⟩ (holds_ex.symm.trans (holds_iff.mp (k x x)))
    not_ev n ((at_ n).trans ((l e (Nat.le_refl n) n (n + 1) n (n + 1) a a).trans (at_ (n + 1)).symm))
end Permute

/-- `LU` does not follow, even if identity of individuals, R∗ and R_po are given for every R, and `LB`, which gives R_st, R_ts and Pot‘R and with
    identity Potid‘R: neither on the third reading (w = `presupposed`) nor if one goes by orders (w = `orders`). -/
theorem hats_not_lu (w : Apparent) : ¬ ∀ V, QThm (sysWithin (V := V) w) (imp Hats LU) := fun h =>
  Permute.lu_fails (Permute.holds_imp.mp (Permute.third (h _)) Permute.hats_hold)
end WithoutRed
end PM

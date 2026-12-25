import PM.WithoutRed.TwoSteps.Links
import PM.WithoutRed.TwoSteps.Rows41b
import PM.WithoutRed.OneStep.Separate
import PM.WithoutRed.FailsSupports
/-!
  Neither of the two sums gives the other, and the two together do not give the relative product of raw functions `LU`.

  Three structures. In that of PM/WithoutRed/OneStep/Separate.lean every relation between relations is given, and so `HB` holds; but the sum of the
  relations of i to itself alone, i being even, is not given (`hb_not_hu`). In that of PM/WithoutRed/Supports.lean `LU` holds, and with it `HU`, and
  ✱41·32 fails; so `HB` fails there (`lu_not_hb`). In the third (`Twins`) there are two individuals and no predicative function of individuals tells one
  from the other, while every function that has a function for an argument is given. There `HU` and `HB` hold, and P!(x, S) may be "x is the first of
  the two": the product of this P with the Q that always holds is not given (`sums_not_lu`).

  All this is so on the reading of p. 57 and on that of p. 56 alike (w). It is about the systems that grant just that
  (`sysWithin w`); a system that grants more may have both sums. The first two structures have infinitely many individuals.
-/
namespace PM
namespace WithoutRed
open QF
namespace Permute
open Exchange (Corr Inv1 Inv2 Ok2)
def unit (i : Nat) : den (Rl .ind) := ⟨fun x y => (show Nat from x) = i ∧ (show Nat from y) = i, fun _ c => c ⟨i + 1, fun e he x x' y y' h k => by
  cases h; cases k
  have hi : e.to i = i := e.fixed i he
  have a (x : Nat) : e.to x = i ↔ x = i := by
    have h : e.to x = e.to i ↔ x = i := to_inj
    rw [hi] at h; exact h
  exact not_congr (not_congr (and_congr (a _).symm (a _).symm))⟩⟩
theorem ru_fails : ¬ holds (RU den) := fun h =>
  let l : den (Ty.pred1 (Rl .ind)) := ⟨fun M => ∃ i, ev i = true ∧ ∀ x y : Nat, holds (.app2 (V := den) M (show Nat from x) (show Nat from y)) ↔ ¬¬ (x = i ∧ y = i), fun _ => inv_fn _⟩
  holds_ex.mp (h l) fun ⟨r, k⟩ => prop2 r fun ⟨n, m⟩ =>
    let e := Corr.swap n n (n + 1) (Nat.le_refl n) (Nat.le_succ n)
    have a : e.to n = n + 1 := ite_eq_left rfl
    have at_ (x : Nat) : ev x = true ↔ holds (.app2 (V := den) r (show Nat from x) (show Nat from x)) :=
      Iff.trans ⟨fun h c => c ⟨unit x, holds_and.mpr ⟨fun c => c ⟨x, h, fun _ _ => Iff.rfl⟩, fun c => c ⟨rfl, rfl⟩⟩⟩, fun h => match e : ev x with
        | true => rfl
        | false => (h fun ⟨M, h⟩ => (holds_and.mp h).1 fun ⟨i, hi, hM⟩ => (hM x x).mp (holds_and.mp h).2 fun ⟨h, _⟩ =>
            by rw [h, hi] at e; exact nomatch e).elim⟩ (holds_ex.symm.trans (holds_iff.mp (k x x)))
    not_ev n ((at_ n).trans ((m e (Nat.le_refl n) n (n + 1) n (n + 1) a a).trans (at_ (n + 1)).symm))
theorem rb_holds : holds (RB den) := fun _ => given_high rfl rfl _
end Permute
/-- The sums of classes of relations between relations of individuals being given, those of classes of relations between individuals need not be. -/
theorem hb_not_hu (w : Apparent) : ¬ ∀ V, QThm (sysWithin (V := V) w) (imp (HB V) (HU V)) := fun h =>
  have hP : Presupposes .presupposed (sysWithin (V := Permute.den) .presupposed) := presupposes_within _
  Permute.ru_fails (Permute.holds_imp.mp (Permute.third (raw_of_hu hP)) (Permute.holds_imp.mp (Permute.third (h _))
    (Permute.holds_imp.mp (Permute.third (hb_of_raw hP)) Permute.rb_holds)))

namespace Supports
theorem lu_holds : holds (LU (V := den)) := fun (P : den (Ty.pred2 .ind (Rl .ind))) (Q : den (Ty.pred2 (Rl .ind) .ind)) => holds_ex.mpr fun c => have ⟨n, hn⟩ := prop2 P rfl rfl; have ⟨m, hm⟩ := prop2 Q rfl rfl;
  have ⟨r, hr⟩ := make2 .ind .ind 0 (fun x y => holds (relProd (V := den) P Q x y)) fun _ _ _ => ⟨n + m, fun e he x x' y y' hx hy =>
    have he1 := Nat.le_trans (Nat.le_add_right _ _) he
    have he2 := Nat.le_trans (Nat.le_add_left _ _) he
    (holds_ex.trans (Iff.trans (not_congr (not_congr
      ⟨fun ⟨S, h⟩ => have ⟨S', s⟩ := (dom (Rl .ind)).total e S; have h := holds_and.mp h; ⟨S', holds_and.mpr ⟨(not_congr (not_congr (hn e he1 _ _ _ _ hx s))).mp h.1, (not_congr (not_congr (hm e he2 _ _ _ _ s hy))).mp h.2⟩⟩,
       fun ⟨S', h⟩ => have ⟨S, s⟩ := (dom (Rl .ind)).onto e S'; have h := holds_and.mp h; ⟨S, holds_and.mpr ⟨(not_congr (not_congr (hn e he1 _ _ _ _ hx s))).mpr h.1, (not_congr (not_congr (hm e he2 _ _ _ _ s hy))).mpr h.2⟩⟩⟩))
      holds_ex.symm))⟩
  c ⟨r, fun x y => holds_iff.mpr ((PStruct.nn_stable (M := struct) _).trans (not_congr (not_congr (hr x y).symm)))⟩
open PStruct in
theorem hb_fails (hU : holds (HU den)) : ¬ holds (HB den) := fun h =>
  have hP : Presupposes .presupposed (sysWithin (V := den) .presupposed) := presupposes_within _
  have ⟨κ, e⟩ := some_evens
  (lacks_values (G := symRProduct) product_just (fun L L' g => same_values fun _ _ => Reg.all (k := F) (fun _ => (reg_el _).imp (reg_const _)) L L' g)
    (cnv_evens e)).no_eq_right (holds_imp.mp (sound (upToOne_within _) (both_41_32 hP κ)) (holds_and.mpr ⟨hU, h⟩))
end Supports
/-- `LU`, and with it the sums of classes of relations between individuals, being given, those of classes of relations between such relations need not be. -/
theorem lu_not_hb (w : Apparent) : ¬ ∀ V, QThm (sysWithin (V := V) w) (imp LU (HB V)) := fun h =>
  have hP : Presupposes .presupposed (sysWithin (V := Supports.den) .presupposed) := presupposes_within _
  Supports.hb_fails (Supports.holds_imp.mp (Supports.sound (upToOne_within _) (qsyl (sumAt_of_lAt hP .ind) (hu_of_raw hP))) Supports.lu_holds)
    (Supports.holds_imp.mp (Supports.sound (upToOne_within _) (h _)) Supports.lu_holds)
theorem hu_not_hb (w : Apparent) : ¬ ∀ V, QThm (sysWithin (V := V) w) (imp (HU V) (HB V)) := fun h =>
  have hP : Presupposes .presupposed (sysWithin (V := Supports.den) .presupposed) := presupposes_within _
  have hU := Supports.holds_imp.mp (Supports.sound (upToOne_within _) (qsyl (sumAt_of_lAt hP .ind) (hu_of_raw hP))) Supports.lu_holds
  Supports.hb_fails hU (Supports.holds_imp.mp (Supports.sound (upToOne_within _) (h _)) hU)

/-! ## Two individuals that no predicative function tells apart -/
namespace Twins
def den : Ty → Type
  | .ind => Bool
  | .fn1 a k => { f : den a → Prop // k = 0 → isInd a = true → ∀ x y, f x ↔ f y }
  | .fn2 a b k => { f : den a → den b → Prop // k = 0 → isInd a = true → isInd b = true → ∀ x x' y y', f x y ↔ f x' y' }
def struct : PStruct where
  den := den
  ap1 {a k} f x := Subtype.val (p := fun f : den a → Prop => k = 0 → isInd a = true → ∀ x y, f x ↔ f y) f x
  ap2 {a b k} f x y := Subtype.val (p := fun f : den a → den b → Prop => k = 0 → isInd a = true → isInd b = true → ∀ x x' y y', f x y ↔ f x' y') f x y
abbrev holds : QF den → Prop := struct.holds
theorem prop1 (f : den (Ty.pred1 .ind)) (x y : den .ind) : holds (.app1 f x) ↔ holds (.app1 f y) :=
  not_congr (not_congr (Subtype.property (p := fun f : den .ind → Prop => 0 = 0 → isInd .ind = true → ∀ x y, f x ↔ f y) f rfl rfl x y))
theorem prop2 (f : den (Rl .ind)) (x x' y y' : den .ind) : holds (.app2 f x y) ↔ holds (.app2 f x' y') :=
  not_congr (not_congr (Subtype.property (p := fun f : den .ind → den .ind → Prop => 0 = 0 → isInd .ind = true → isInd .ind = true → ∀ x x' y y', f x y ↔ f x' y') f rfl rfl rfl x x' y y'))
/-- The formulas that the third reading grants, and that p. 56 grants, for functions of individuals have the same value for both. -/
theorem fi_same {k : Nat} {φ : Vec den k → QF den} (h : Fi .second k φ) : ∀ v w, holds (φ v) ↔ holds (φ w) := by
  induction h with
  | const _ => exact fun _ _ => Iff.rfl
  | atom _ _ => exact fun _ _ => Iff.rfl
  | app1 f i => exact fun _ _ => prop1 f _ _
  | app2 f i j => exact fun _ _ => prop2 f _ _ _ _
  | @left _ b f i z hb => cases hb rfl; exact fun _ _ => prop2 f _ _ _ _
  | @right _ b f z i hb => cases hb rfl; exact fun _ _ => prop2 f _ _ _ _
  | neg _ ih => exact fun v w => not_congr (ih v w)
  | or _ _ ih1 ih2 => exact fun v w => not_congr (and_congr (not_congr (ih1 v w)) (not_congr (ih2 v w)))
  | all _ ih => exact fun v w => ⟨fun k z => (ih (z, v) (z, w)).mp (k z), fun k z => (ih (z, v) (z, w)).mpr (k z)⟩
theorem nn (q : QF den) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, struct.stable q⟩
theorem sound {S : Sys den} (hS : IndividualsOnly .second S) {p : QF den} (h : QThm S p) : holds p :=
  struct.sound hS.red
    (fun hc => fun {a k} ψ hψ => ⟨⟨fun x => holds (ψ x), fun hk ha => match a, ψ, hψ, ha with
      | .ind, ψ, hψ, _ => by subst hk; exact fun x y => fi_same (hS.one hc ψ hψ) (x, ()) (y, ())⟩, fun x => nn (ψ x)⟩)
    (fun hc => fun {a b k} ψ hψ => ⟨⟨fun x y => holds (ψ x y), fun hk ha hb => match a, b, ψ, hψ, ha, hb with
      | .ind, .ind, ψ, hψ, _, _ => by subst hk; exact fun x x' y y' => fi_same (hS.two hc ψ hψ) (x, y, ()) (x', y', ())⟩, fun x y => nn (ψ x y)⟩) h
theorem third {w : Apparent} {p : QF den} (h : QThm (sysWithin w) p) : holds p := sound (individualsOnly_within w) h
theorem holds_imp {p q : QF den} : holds (imp p q) ↔ (holds p → holds q) := struct.holds_imp
theorem holds_and {p q : QF den} : holds (QF.and p q) ↔ (holds p ∧ holds q) := struct.holds_and
theorem holds_iff {p q : QF den} : holds (iff p q) ↔ (holds p ↔ holds q) := struct.holds_iff
theorem holds_ex {τ : Ty} {φ : den τ → QF den} : holds (ex φ) ↔ ¬¬ ∃ d, holds (φ d) := struct.holds_ex
theorem ru_holds : holds (RU den) := fun l => holds_ex.mpr fun c => c
  ⟨⟨fun x y => ∃ M : den (Rl .ind), holds (.app1 (V := den) l M) ∧ holds (.app2 M x y), fun _ _ _ x x' y y' => exists_congr fun M => and_congr Iff.rfl (prop2 M x x' y y')⟩,
    fun _ _ => holds_iff.mpr (holds_ex.trans (not_congr (not_congr (exists_congr fun _ => holds_and))))⟩
theorem rb_holds : holds (RB den) := fun l => holds_ex.mpr fun c => c
  ⟨⟨fun x y => ∃ M, holds (.app1 (V := den) l M) ∧ holds (.app2 M x y), fun _ ha => nomatch ha⟩,
    fun _ _ => holds_iff.mpr (holds_ex.trans (not_congr (not_congr (exists_congr fun _ => holds_and))))⟩
theorem lu_fails : ¬ holds LU := fun h =>
  let P : den (Ty.pred2 .ind (Rl .ind)) := ⟨fun x _ => (show Bool from x) = true, fun _ _ hb => nomatch hb⟩
  let Q : den (Ty.pred2 (Rl .ind) .ind) := ⟨fun _ _ => True, fun _ ha => nomatch ha⟩
  let O : den (Rl .ind) := ⟨fun _ _ => True, fun _ _ _ _ _ _ _ => Iff.rfl⟩
  holds_ex.mp (h P Q) fun ⟨r, k⟩ =>
    have a := (prop2 r true false true true).mp ((holds_iff.mp (k true true)).mp (holds_ex.mpr fun c => c ⟨O, holds_and.mpr ⟨fun c => c rfl, fun c => c trivial⟩⟩))
    holds_ex.mp ((holds_iff.mp (k false true)).mpr a) fun ⟨_, h⟩ => (holds_and.mp h).1 fun h => nomatch h
end Twins
/-- Both sums supposed, and with them all the propositions of ✱30 to ✱56, `LU` does not follow. -/
theorem sums_not_lu (w : Apparent) : ¬ ∀ V, QThm (sysWithin (V := V) w) (imp (QF.and (HU V) (HB V)) LU) := fun h =>
  have hP : Presupposes .presupposed (sysWithin (V := Twins.den) .presupposed) := presupposes_within _
  Twins.lu_fails (Twins.holds_imp.mp (Twins.third (h _)) (Twins.holds_and.mpr
    ⟨Twins.holds_imp.mp (Twins.third (hu_of_raw hP)) Twins.ru_holds, Twins.holds_imp.mp (Twins.third (hb_of_raw hP)) Twins.rb_holds⟩))
end WithoutRed
end PM

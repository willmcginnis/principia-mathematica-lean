import PM.WithoutRed.TwoSteps.Apart
/-!
  `LB`, the relative product of raw functions of relations, does not follow from the two sums and `LU`.

  In the structure a predicative function of two arguments has a mark, one of two, beside its values. Two relations between individuals with the same values
  and different marks have the same extension, and no predicative function of relations tells one from the other, as none does that PM's Introduction grants.
  But P!(R, N), N being a relation between relations, may be "R has the first mark". The product of this P with the Q that always holds is not given
  (`sums_not_lb`). So it is `HB`, in which a class or a relation is applied by ✱20·01 and ✱21·01, that ✱42·21 comes to, and not `LB`.
-/
namespace PM
namespace WithoutRed
open QF
namespace Tags
set_option genInjectivity false in
structure Dom where
  T : Type
  rel : T → T → Prop
def low (a : Ty) : Bool := Nat.ble a.ord 1
def dom : Ty → Dom
  | .ind => ⟨Bool, fun _ _ => True⟩
  | .fn1 a k => ⟨{ f : (dom a).T → Prop // k = 0 → low a = true → ∀ x y, (dom a).rel x y → (f x ↔ f y) }, fun f g => ∀ x, f.1 x ↔ g.1 x⟩
  | .fn2 a b k => ⟨{ f : (dom a).T → (dom b).T → Prop // k = 0 → low a = true → low b = true → ∀ x x' y y', (dom a).rel x x' → (dom b).rel y y' → (f x y ↔ f x' y') } × Bool,
      fun f g => ∀ x y, f.1.1 x y ↔ g.1.1 x y⟩
def struct : PStruct where
  den τ := (dom τ).T
  ap1 {a k} f x := (show { f : (dom a).T → Prop // k = 0 → low a = true → ∀ x y, (dom a).rel x y → (f x ↔ f y) } from f).1 x
  ap2 {a b k} f x y := (show { f : (dom a).T → (dom b).T → Prop // k = 0 → low a = true → low b = true →
    ∀ x x' y y', (dom a).rel x x' → (dom b).rel y y' → (f x y ↔ f x' y') } × Bool from f).1.1 x y
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
theorem refl : (a : Ty) → (x : den a) → (dom a).rel x x
  | .ind, _ => trivial
  | .fn1 _ _, _ => fun _ => Iff.rfl
  | .fn2 _ _ _, _ => fun _ _ => Iff.rfl
theorem prop1 {a : Ty} (f : den (Ty.pred1 a)) (h : low a = true) {x y : den a} (r : (dom a).rel x y) : struct.ap1 f x ↔ struct.ap1 f y :=
  (show { f : (dom a).T → Prop // 0 = 0 → low a = true → ∀ x y, (dom a).rel x y → (f x ↔ f y) } from f).2 rfl h x y r
theorem prop2 {a b : Ty} (f : den (Ty.pred2 a b)) (h : low a = true) (h' : low b = true) {x x' : den a} {y y' : den b} (r : (dom a).rel x x') (r' : (dom b).rel y y') :
    struct.ap2 f x y ↔ struct.ap2 f x' y' :=
  (show { f : (dom a).T → (dom b).T → Prop // 0 = 0 → low a = true → low b = true →
    ∀ x x' y y', (dom a).rel x x' → (dom b).rel y y' → (f x y ↔ f x' y') } × Bool from f).1.2 rfl h h' x x' y y' r r'
theorem low_of {a : Ty} (h : a.ord ≤ 1) : low a = true := Nat.ble_eq_true_of_le h
theorem of_low {a : Ty} (h : low a = true) : a.ord ≤ 1 := Nat.le_of_ble_eq_true h
def rels : (Γ : List Ty) → Env den Γ → Env den Γ → Prop
  | [], _, _ => True
  | τ :: Γ, v, w => (dom τ).rel v.1 w.1 ∧ rels Γ v.2 w.2
theorem rels_get : {Γ : List Ty} → {a : Ty} → (i : Place Γ a) → {v w : Env den Γ} → rels Γ v w → (dom a).rel (i.get v) (i.get w)
  | _, _, .z, _, _, h => h.1
  | _, _, .s i, _, _, h => rels_get i h.2
theorem term_rel {Γ : List Ty} {a : Ty} : (t : Term den Γ a) → {v w : Env den Γ} → rels Γ v w → (dom a).rel (t.get v) (t.get w)
  | .place i, _, _, h => rels_get i h
  | .var x, _, _, _ => refl a x
theorem nn {p q : Prop} (h : p ↔ q) : ¬¬ p ↔ ¬¬ q := not_congr (not_congr h)
theorem zero_of {m : Nat} : {k : Nat} → m + 1 + k ≤ 1 → k = 0
  | 0, _ => rfl
  | k + 1, h => (Nat.not_succ_le_zero m (Nat.le_trans (Nat.le_add_right (m + 1) k) (Nat.le_of_succ_le_succ h))).elim
theorem firm {P : Ty → Bool} {n : Nat} (hn : n ≤ 1) (hP : ∀ τ, P τ = true → τ.ord ≤ n) : {Γ : List Ty} → (A : Frm den Γ) → A.Ok P n → (∀ {a : Ty}, Place Γ a → a.ord ≤ n) →
    ∀ v w, rels Γ v w → (holds (A.den v) ↔ holds (A.den w))
  | _, .atom _ _, _, _ => fun _ _ _ => Iff.rfl
  | _, @Frm.app1 _ _ a k f x, h, hΓ => match f, x with
    | .var _, .var _ => fun _ _ _ => Iff.rfl
    | .var f, .place i => by
      have hk : k = 0 := h.2.resolve_left fun h => h trivial
      subst hk
      exact fun _ _ hv => nn (prop1 f (low_of (Nat.le_trans (hΓ i) hn)) (rels_get i hv))
    | .place j, x => fun v w hv => by
      have ho := Nat.le_trans (hΓ j) hn
      have hk : k = 0 := zero_of ho
      subst hk
      exact nn ((rels_get j hv (x.get v)).trans (prop1 _ (low_of (Nat.le_trans (Nat.le_succ _) ho)) (term_rel x hv)))
  | _, @Frm.app2 _ _ a b k f x y, h, hΓ => match f with
    | .var f => if hk : k = 0 then by
        subst hk
        have ho : max a.ord b.ord ≤ 1 := Nat.le_trans (Nat.le_of_succ_le_succ h.1) hn
        exact fun _ _ hv => nn (prop2 f (low_of (Nat.le_trans (le_max_left' _ _) ho)) (low_of (Nat.le_trans (le_max_right' _ _) ho)) (term_rel x hv) (term_rel y hv))
      else match x, y, h.2.resolve_right hk with
        | .var _, .var _, _ => fun _ _ _ => Iff.rfl
        | .place _, _, h => (h.1 trivial).elim
        | .var _, .place _, h => (h.2 trivial).elim
    | .place j => fun v w hv => by
      have ho := Nat.le_trans (hΓ j) hn
      have hk : k = 0 := zero_of ho
      subst hk
      have ho : max a.ord b.ord ≤ 1 := Nat.le_trans (Nat.le_succ _) ho
      exact nn ((rels_get j hv (x.get v) (y.get v)).trans
        (prop2 _ (low_of (Nat.le_trans (le_max_left' _ _) ho)) (low_of (Nat.le_trans (le_max_right' _ _) ho)) (term_rel x hv) (term_rel y hv)))
  | _, .neg A, h, hΓ => fun v w hv => not_congr (firm hn hP A h hΓ v w hv)
  | _, .or A B, h, hΓ => fun v w hv => not_congr (and_congr (not_congr (firm hn hP A h.1 hΓ v w hv)) (not_congr (firm hn hP B h.2 hΓ v w hv)))
  | _, .all τ A, h, hΓ => fun v w hv =>
      have ih := firm hn hP A h.2 (fun
        | .z => hP τ h.1
        | .s i => hΓ i)
      ⟨fun k z => (ih (z, v) (z, w) ⟨refl τ z, hv⟩).mp (k z), fun k z => (ih (z, v) (z, w) ⟨refl τ z, hv⟩).mpr (k z)⟩
theorem nn_ (q : QF den) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, struct.stable q⟩
theorem sound {S : Sys den} (hS : UpToOne S) {p : QF den} (h : QThm S p) : holds p :=
  struct.sound hS.red
    (fun _ => fun {a k} ψ hψ => ⟨⟨fun x => holds (ψ x), fun hk ha x y r => by
        subst hk
        have ⟨A, hA, e⟩ := hS.one ψ hψ (of_low ha)
        subst e
        exact firm (of_low ha) (fun _ => Apparent.orders.ord) A hA (fun | .z => Nat.le_refl _) (x, ()) (y, ()) ⟨r, trivial⟩⟩, fun x => nn_ (ψ x)⟩)
    (fun _ => fun {a b k} ψ hψ => ⟨⟨⟨fun x y => holds (ψ x y), fun hk ha hb x x' y y' r r' => by
        subst hk
        have ho := max_le' (of_low ha) (of_low hb)
        have ⟨A, hA, e⟩ := hS.two ψ hψ ho
        subst e
        exact firm ho (fun _ => Apparent.orders.ord2) A hA (fun | .z => le_max_left' _ _ | .s .z => le_max_right' _ _) (x, y, ()) (x', y', ()) ⟨r, r', trivial⟩⟩, true⟩,
      fun x y => nn_ (ψ x y)⟩) h
theorem third {w : Apparent} {p : QF den} (h : QThm (sysWithin w) p) : holds p := sound (upToOne_within w) h
theorem holds_imp {p q : QF den} : holds (imp p q) ↔ (holds p → holds q) := struct.holds_imp
theorem holds_and {p q : QF den} : holds (QF.and p q) ↔ (holds p ∧ holds q) := struct.holds_and
theorem holds_iff {p q : QF den} : holds (iff p q) ↔ (holds p ↔ holds q) := struct.holds_iff
theorem holds_ex {τ : Ty} {φ : den τ → QF den} : holds (ex φ) ↔ ¬¬ ∃ d, holds (φ d) := struct.holds_ex
theorem sum_holds (a b : Ty) (ha : low a = true) (hb : low b = true) : holds (sumAt a b) := fun l => holds_ex.mpr fun c => c
  ⟨⟨⟨fun x y => ∃ M, holds (.app1 (V := den) l M) ∧ holds (.app2 M x y), fun _ _ _ _ _ _ _ r r' => exists_congr fun M => and_congr Iff.rfl (nn (prop2 M ha hb r r'))⟩, true⟩,
    fun _ _ => holds_iff.mpr (holds_ex.trans (not_congr (not_congr (exists_congr fun _ => holds_and))))⟩
theorem lu_holds : holds LU := fun P Q => holds_ex.mpr fun c => c
  ⟨⟨⟨fun x y => ∃ M, holds (.app2 (V := den) P x M) ∧ holds (.app2 Q M y), fun _ _ _ _ _ _ _ r r' => exists_congr fun M =>
      and_congr (nn (prop2 P rfl rfl r (refl _ M))) (nn (prop2 Q rfl rfl (refl _ M) r'))⟩, true⟩,
    fun _ _ => holds_iff.mpr (holds_ex.trans (not_congr (not_congr (exists_congr fun _ => holds_and))))⟩
theorem lb_fails : ¬ holds LB := fun h =>
  let P : den (Ty.pred2 (Rl .ind) (Rl (Rl .ind))) := ⟨⟨fun R _ => R.2 = true, fun _ _ hb => nomatch hb⟩, true⟩
  let Q : den (Ty.pred2 (Rl (Rl .ind)) (Rl .ind)) := ⟨⟨fun _ _ => True, fun _ ha => nomatch ha⟩, true⟩
  let O (t : Bool) : den (Rl .ind) := ⟨⟨fun _ _ => True, fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩, t⟩
  let N : den (Rl (Rl .ind)) := ⟨⟨fun _ _ => True, fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩, true⟩
  holds_ex.mp (h P Q) fun ⟨r, k⟩ =>
    have a := (nn (prop2 r rfl rfl (x := O true) (x' := O false) (y := O true) (y' := O true) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl)).mp
      ((holds_iff.mp (k (O true) (O true))).mp (holds_ex.mpr fun c => c ⟨N, holds_and.mpr ⟨fun c => c rfl, fun c => c trivial⟩⟩))
    holds_ex.mp ((holds_iff.mp (k (O false) (O true))).mpr a) fun ⟨_, h⟩ => (holds_and.mp h).1 fun h => nomatch h
end Tags
/-- Both sums supposed, and `LU`, `LB` does not follow. -/
theorem sums_not_lb (w : Apparent) : ¬ ∀ V, QThm (sysWithin (V := V) w) (imp (QF.and (QF.and (HU V) (HB V)) LU) LB) := fun h =>
  have hP : Presupposes .presupposed (sysWithin (V := Tags.den) .presupposed) := presupposes_within _
  Tags.lb_fails (Tags.holds_imp.mp (Tags.third (h _)) (Tags.holds_and.mpr ⟨Tags.holds_and.mpr
    ⟨Tags.holds_imp.mp (Tags.third (hu_of_raw hP)) (Tags.sum_holds _ _ rfl rfl), Tags.holds_imp.mp (Tags.third (hb_of_raw hP)) (Tags.sum_holds _ _ rfl rfl)⟩, Tags.lu_holds⟩))
end WithoutRed
end PM

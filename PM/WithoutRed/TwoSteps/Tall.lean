import PM.WithoutRed.TwoSteps.Sums
/-!
  Classes of classes and of relations in whose defining function classes of classes, or of relations, are apparent variables.

  By p. 57 the apparent variables of a function are of the types which its arguments presuppose. Here one more argument is taken where one of another
  type is wanted, and then a null value is put for it: the function `P c ∨ ∃!w` depends on both its arguments, and at a w that is null it is P c
  (`wide1`, which asks for such a null value). On the reading of p. 56, where the order alone counts, the step is superfluous.

  From `HB` come the classes of relations and the classes of classes used here (`tall_rels`, `tall_fam`), when the defining function respects identity and the
  class of couples that stands for it is given.
-/
namespace PM
namespace WithoutRed
namespace Sem
open QF
variable {M : PStruct} (g : Good M)
/-- what the null value is to be -/
theorem null1 {A B : Type} {F : A → B → Prop} (h : ∃ z, ∀ u, F z u ↔ False) : ∃ z, ¬ ∃ u, F z u := have ⟨z, k⟩ := h; ⟨z, fun ⟨u, l⟩ => (k u).mp l⟩
theorem null2 {A B C : Type} {F : A → B → C → Prop} (h : ∃ z, ∀ u v, F z u v ↔ False) : ∃ z, ¬ ∃ u v, F z u v := have ⟨z, k⟩ := h; ⟨z, fun ⟨u, v, l⟩ => (k u v).mp l⟩
theorem okp : (p q : Bool) → p = true → (p && (q || true)) = true
  | true, true, _ => rfl
  | true, false, _ => rfl
/-- the field of the sum is the sum of the fields -/
theorem fld_sum {A B : Type} {D : A → Prop} {F G : A → B → Prop} : (∃ z, D z ∧ ∃ y, F z y ∨ G z y) ↔ ∃ y, (∃ z, D z ∧ F z y) ∨ ∃ z, D z ∧ G z y :=
  ⟨fun ⟨z, d, y, h⟩ => ⟨y, h.imp (fun h => ⟨z, d, h⟩) fun h => ⟨z, d, h⟩⟩, fun ⟨y, h⟩ => h.elim (fun ⟨z, d, h⟩ => ⟨z, d, y, .inl h⟩) fun ⟨z, d, h⟩ => ⟨z, d, y, .inr h⟩⟩
include g
/-- a function of two arguments, one of them being given -/
theorem part1 {a b : Ty} (f : M.den (Ty.pred2 a b)) (x : M.den a) (ok : Nat.ble (Ty.pred2 a b).ord (b.ord + 1) = true) : ∃ φ : M.den (Ty.pred1 b), ∀ c, M.ap1 φ c ↔ M.ap2 f x c :=
  raw1 g (.app2 (.var f) (.var x) (.place .z)) (okp _ _ ok) fun _ => Read.app2
theorem part2 {a b : Ty} (f : M.den (Ty.pred2 a b)) (y : M.den b) (ok : Nat.ble (Ty.pred2 a b).ord (a.ord + 1) = true) : ∃ φ : M.den (Ty.pred1 a), ∀ c, M.ap1 φ c ↔ M.ap2 f c y :=
  raw1 g (.app2 (.var f) (.place .z) (.var y)) (okp _ _ ok) fun _ => Read.app2
/-- A class whose defining function has apparent variables which a further argument x allows -/
theorem wide1 {k : Arg} {a : Ty} {N : M.den a → Prop} (hN : ∃ x, ¬ N x) (ok : Nat.ble (Ty.pred2 a k.ty).ord (k.ty.ord + 1) = true) {P : M.den k.ty → Prop}
    (hP : ∀ c d : M.den k.ty, Same k c d → (P c ↔ P d)) (hf : ∃ f : M.den (Ty.pred2 a k.ty), ∀ x c, M.ap2 f x c ↔ (P c ∨ N x)) :
    ∃ z : M.den (Ty.pred1 k.ty), ∀ c : M.den k.ty, In k z c ↔ P c := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨x, hx⟩ := hN
  obtain ⟨z, hz⟩ := part1 g f x ok
  exact ⟨z, fun c => in_of_table k (fun c => (hz c).trans ((hf x c).trans ⟨fun h => h.elim id fun n => (hx n).elim, .inl⟩)) hP c⟩
/-- The sum of the couples {(c, c)} for which P c, there being a class of them, is a relation of relations; and c has that relation to itself just when P c. -/
theorem tall_rels (h : sumB M) {a : Ty} {N : M.den a → Prop} (hN : ∃ x, ¬ N x) (ok : Nat.ble (Ty.pred2 kM.ty a).ord (kM.ty.ord + 1) = true) {P : M.den kL.ty → Prop}
    (hP : ∀ c d : M.den kL.ty, Same kL c d → (P c ↔ P d))
    (hf : ∃ f : M.den (Ty.pred2 kM.ty a), ∀ n x, M.ap2 f n x ↔ ((∃ c : M.den kL.ty, P c ∧ ∀ u v : M.den kL.ty,
      Ho kL kL n u v ↔ ((∀ s t : M.den .ind, u⟪s, t⟫ ↔ c⟪s, t⟫) ∧ ∀ s t : M.den .ind, v⟪s, t⟫ ↔ c⟪s, t⟫)) ∨ N x)) :
    ∃ z : M.den (Ty.pred1 kL.ty), ∀ c : M.den kL.ty, In kL z c ↔ P c := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨x, hx⟩ := hN
  obtain ⟨lam, hr⟩ := part2 g f x ok
  have hl := in_of_table (M := M) kM (fun n => (hr n).trans ((hf n x).trans ⟨fun h => h.elim id fun n => (hx n).elim, .inl⟩)) (fun n m s =>
    exists_congr fun c => and_congr Iff.rfl (forall_congr' fun u => forall_congr' fun v => iff_congr (s u v) Iff.rfl))
  obtain ⟨z, hz⟩ := h lam
  obtain ⟨s, hs⟩ := rels% fun c => Ho kL kL z c c
  refine ⟨s, fun u => ((hs u).trans (hz u u)).trans ⟨fun ⟨n, a, b⟩ => ?_, fun p => ?_⟩⟩
  · obtain ⟨c, k, l⟩ := (hl n).mp a
    exact (hP u c ((l u u).mp b).1).mpr k
  · obtain ⟨n, hn⟩ := relRel% fun a b => (∀ s t, a⟪s, t⟫ ↔ u⟪s, t⟫) ∧ ∀ s t, b⟪s, t⟫ ↔ u⟪s, t⟫
    exact ⟨n, (hl n).mpr ⟨u, p, hn⟩, (hn u u).mpr ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩
/-- The same for classes, a class c being put as the relation c ↑ c -/
theorem tall_fam (h : sumB M) {a : Ty} {N : M.den a → Prop} (hN : ∃ x, ¬ N x) (ok : Nat.ble (Ty.pred2 kM.ty a).ord (kM.ty.ord + 1) = true) {P : M.den kC.ty → Prop}
    (hP : ∀ c d : M.den kC.ty, Same kC c d → (P c ↔ P d))
    (hf : ∃ f : M.den (Ty.pred2 kM.ty a), ∀ n x, M.ap2 f n x ↔ ((∃ c : M.den kC.ty, P c ∧ ∀ u v : M.den kL.ty,
      Ho kL kL n u v ↔ ((∀ s t : M.den .ind, u⟪s, t⟫ ↔ (s ε c ∧ t ε c)) ∧ ∀ s t : M.den .ind, v⟪s, t⟫ ↔ (s ε c ∧ t ε c))) ∨ N x)) :
    ∃ z : M.den (Ty.pred1 kC.ty), ∀ c : M.den kC.ty, In kC z c ↔ P c := by
  obtain ⟨f, hf⟩ := hf
  obtain ⟨x, hx⟩ := hN
  obtain ⟨lam, hr⟩ := part2 g f x ok
  have hl := in_of_table (M := M) kM (fun n => (hr n).trans ((hf n x).trans ⟨fun h => h.elim id fun n => (hx n).elim, .inl⟩)) (fun n m s =>
    exists_congr fun c => and_congr Iff.rfl (forall_congr' fun u => forall_congr' fun v => iff_congr (s u v) Iff.rfl))
  obtain ⟨z, hz⟩ := h lam
  refine wide1 g (k := kC) (a := kL.ty) (N := fun x => ∃ s t, x⟪s, t⟫) (null2 (rel% fun _ _ => False)) rfl hP ?_
  obtain ⟨f, hf⟩ : ∃ f : M.den (Ty.pred2 (Ty.pred2 .ind .ind) (Ty.pred1 .ind)), ∀ R c, M.ap2 f R c ↔
      ((∃ u : M.den (Ty.pred2 .ind .ind), Ho kL kL z u u ∧ ∀ s t : M.den .ind, u⟪s, t⟫ ↔ (s ε c ∧ t ε c)) ∨ ∃ s t : M.den .ind, R⟪s, t⟫) :=
    rawRelCls% fun R c => (∃ u, Sem.Ho kL kL z u u ∧ ∀ s t, u⟪s, t⟫ ↔ (s ε c ∧ t ε c)) ∨ ∃ s t, R⟪s, t⟫
  refine ⟨f, fun x c => (hf x c).trans (or_congr ⟨fun ⟨u, a, b⟩ => ?_, fun p => ?_⟩ Iff.rfl)⟩
  · obtain ⟨n, i, j⟩ := (hz u u).mp a
    obtain ⟨d, k, l⟩ := (hl n).mp i
    have e := ((l u u).mp j).1
    exact (hP c d fun t => ⟨fun m => ((e t t).mp ((b t t).mpr ⟨m, m⟩)).1, fun m => ((b t t).mp ((e t t).mpr ⟨m, m⟩)).1⟩).mpr k
  · obtain ⟨u, hu⟩ := rel% fun s t => s ε c ∧ t ε c
    obtain ⟨n, hn⟩ := relRel% fun a b => (∀ s t, a⟪s, t⟫ ↔ (s ε c ∧ t ε c)) ∧ ∀ s t, b⟪s, t⟫ ↔ (s ε c ∧ t ε c)
    exact ⟨u, (hz u u).mpr ⟨n, (hl n).mpr ⟨c, p, hn⟩, (hn u u).mpr ⟨hu, hu⟩⟩, hu⟩
/-- A function of one or of two individuals, there being a class of its unit classes, or couples -/
theorem big1' (h : sumU M) {P : M.den .ind → Prop} (hP : ∀ x y : M.den .ind, x ≈ y → (P x ↔ P y))
    (hf : ∃ lam : M.den (Ty.pred1 kL.ty), ∀ R, In kL lam R ↔ ∃ x : M.den .ind, P x ∧ ∀ u v : M.den .ind, R⟪u, v⟫ ↔ (u ≈ x ∧ v ≈ x)) :
    ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε z ↔ P u := by
  obtain ⟨i, hi⟩ := idt_of_sums g h
  obtain ⟨lam, hl⟩ := hf
  obtain ⟨z, hz⟩ := h lam
  obtain ⟨s, hs⟩ := class% fun u => z⟪u, u⟫
  refine ⟨s, fun u => ((hs u).trans (hz u u)).trans ⟨fun ⟨R, a, b⟩ => ?_, fun p => ?_⟩⟩
  · obtain ⟨x, k, l⟩ := (hl R).mp a
    exact (hP u x ((l u u).mp b).1).mpr k
  · obtain ⟨R, hR⟩ := rel% fun a b => a ≈ u ∧ b ≈ u
    exact ⟨R, (hl R).mpr ⟨u, p, hR⟩, (hR u u).mpr ⟨id_refl u, id_refl u⟩⟩
theorem big2' (h : sumU M) {P : M.den .ind → M.den .ind → Prop} (hP : ∀ x y : M.den .ind, x ≈ y → ∀ z, P x z ↔ P y z) (hQ : ∀ x y : M.den .ind, x ≈ y → ∀ z, P z x ↔ P z y)
    (hf : ∃ lam : M.den (Ty.pred1 kL.ty), ∀ R, In kL lam R ↔ ∃ x y : M.den .ind, P x y ∧ ∀ u v : M.den .ind, R⟪u, v⟫ ↔ (u ≈ x ∧ v ≈ y)) :
    ∃ z : M.den (Ty.pred2 .ind .ind), ∀ u v : M.den .ind, z⟪u, v⟫ ↔ P u v := by
  obtain ⟨i, hi⟩ := idt_of_sums g h
  obtain ⟨lam, hl⟩ := hf
  obtain ⟨z, hz⟩ := h lam
  refine ⟨z, fun u v => (hz u v).trans ⟨fun ⟨R, a, b⟩ => ?_, fun p => ?_⟩⟩
  · obtain ⟨x, y, k, l⟩ := (hl R).mp a
    have ⟨m, n⟩ := (l u v).mp b
    exact (hP u x m v).mpr ((hQ v y n x).mpr k)
  · obtain ⟨R, hR⟩ := rel% fun a b => a ≈ u ∧ b ≈ v
    exact ⟨R, (hl R).mpr ⟨u, v, p, hR⟩, (hR u v).mpr ⟨id_refl u, id_refl v⟩⟩
/-- A relation of relations, there being a class of its couples; from `HB` -/
theorem tall_rel2 (h : sumB M) {P : M.den kL.ty → M.den kL.ty → Prop} (hP : ∀ a b : M.den kL.ty, Same kL a b → ∀ c, P a c ↔ P b c) (hQ : ∀ a b : M.den kL.ty, Same kL a b → ∀ c, P c a ↔ P c b)
    (hf : ∃ lam : M.den (Ty.pred1 kM.ty), ∀ n, In kM lam n ↔ ∃ a b : M.den kL.ty, P a b ∧ ∀ u v : M.den kL.ty, Ho kL kL n u v ↔
      ((∀ s t : M.den .ind, u⟪s, t⟫ ↔ a⟪s, t⟫) ∧ ∀ s t : M.den .ind, v⟪s, t⟫ ↔ b⟪s, t⟫)) :
    ∃ z : M.den kM.ty, ∀ u v : M.den kL.ty, Ho kL kL z u v ↔ P u v := by
  obtain ⟨lam, hl⟩ := hf
  obtain ⟨z, hz⟩ := h lam
  refine ⟨z, fun u v => (hz u v).trans ⟨fun ⟨n, a, b⟩ => ?_, fun p => ?_⟩⟩
  · obtain ⟨x, y, k, l⟩ := (hl n).mp a
    have ⟨m, n⟩ := (l u v).mp b
    exact (hP u x m v).mpr ((hQ v y n x).mpr k)
  · obtain ⟨n, hn⟩ := relRel% fun a b => (∀ s t, a⟪s, t⟫ ↔ u⟪s, t⟫) ∧ ∀ s t, b⟪s, t⟫ ↔ v⟪s, t⟫
    exact ⟨n, (hl n).mpr ⟨u, v, p, hn⟩, (hn u v).mpr ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩
end Sem
end WithoutRed
end PM

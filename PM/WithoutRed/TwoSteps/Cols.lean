import PM.WithoutRed.TwoSteps.Match
/-!
  ✱72·26 and ✱62·44 and the principle `ColsF` of Converse.lean, that `û(uRα)` is given for a letter R between individuals and classes. Given `HU` the three are equivalent on the reading of
  p. 57, and so on that of p. 56, where each is equivalent to `LU`.
-/
namespace PM.WithoutRed.Sem
variable {M : PStruct}
/-- `∈ | R` is given for a letter R between classes and individuals, by `HU` and `ColsF`: a relation T is put in λ if T is the product of a class x and a unit class `ι‘v`, with xRv -/
theorem in_product (g : Good M) (h : sumU M) (hc : cols M) (R : M.den (Ty.pred2 (Ty.pred1 .ind) .ind)) :
    ∃ z : M.den (Rl .ind), ∀ a v : M.den .ind, z⟪a, v⟫ ↔ ∃ x : M.den (Ty.pred1 .ind), a ε x ∧ Ho kC kI R x v := by
  obtain ⟨i, hi⟩ := idt_of_sums g h
  let P (T : M.den (Rl .ind)) (w : M.den (Ty.pred1 .ind)) : Prop := ∃ v : M.den .ind, ∃ x : M.den (Ty.pred1 .ind), (Ho kC kI R x v ∧ ∀ t : M.den .ind, t ε w → t ε w) ∧ ∀ s t : M.den .ind, T⟪s, t⟫ ↔ (s ε x ∧ i⟪t, v⟫)
  obtain ⟨f, hf⟩ : ∃ f : M.den (Ty.pred2 (Rl .ind) (Ty.pred1 .ind)), ∀ T w, M.ap2 f T w ↔ P T w :=
    rawRelCls% fun T w => ∃ v : M.den .ind, ∃ x : M.den (Ty.pred1 .ind), (Ho kC kI R x v ∧ ∀ t : M.den .ind, t ε w → t ε w) ∧ ∀ s t : M.den .ind, T⟪s, t⟫ ↔ (s ε x ∧ i⟪t, v⟫)
  obtain ⟨w, _⟩ := class% fun _ => False
  obtain ⟨lam, hr⟩ := rawRels% fun T => M.ap2 f T w
  have hl (T : M.den (Rl .ind)) : T ε₂ lam ↔ P T w := in_of_table kL (fun T => (hr T).trans (hf T w)) (fun T T' s =>
    exists_congr fun v => exists_congr fun x => and_congr Iff.rfl (forall_congr' fun a => forall_congr' fun b => iff_congr (s a b) Iff.rfl)) T
  obtain ⟨z, hz⟩ := h lam
  obtain ⟨C, hC⟩ := indCls% fun v x => Ho kC kI R x v
  refine ⟨z, fun a v => (hz a v).trans ⟨fun ⟨T, m, k⟩ => ?_, fun ⟨x, k, l⟩ => ?_⟩⟩
  · obtain ⟨v', x, ⟨l, _⟩, hT⟩ := (hl T).mp m
    have ⟨a1, a2⟩ := (hT a v).mp k
    obtain ⟨y, hy⟩ := hc C x
    have col (t : M.den .ind) : t ε y ↔ Ho kC kI R x t := (hy t).trans (Iff.trans ⟨fun ⟨χ, p, q⟩ => ⟨χ, fun t => (p t).symm, q⟩, fun ⟨χ, p, q⟩ => ⟨χ, fun t => (p t).symm, q⟩⟩ (hC t x))
    exact ⟨x, a1, (col v).mp (in_sub g y (symm g ((hi v v').mp a2)) ((col v').mpr l))⟩
  · obtain ⟨T, hT⟩ := rel% fun s t => s ε x ∧ i⟪t, v⟫
    exact ⟨T, (hl T).mpr ⟨v, x, ⟨l, fun _ => id⟩, hT⟩, (hT a v).mpr ⟨k, (hi v v).mpr (id_refl v)⟩⟩
/-- the column of S at α, by a relation C that says the same of it -/
theorem cols_iff (S : M.den (Ty.pred2 .ind (Ty.pred1 .ind))) (h : ∀ α : M.den (Ty.pred1 .ind), ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε z ↔ Ho kI kC S u α) :
    ∀ α : M.den (Ty.pred1 .ind), ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, M.ap1 z u ↔ ∃ χ : M.den (Ty.pred1 .ind), (∀ t : M.den .ind, M.ap1 χ t ↔ M.ap1 α t) ∧ M.ap2 S u χ := fun α =>
  have ⟨z, hz⟩ := h α
  ⟨z, fun u => (hz u).trans ⟨fun ⟨χ, p, q⟩ => ⟨χ, fun t => (p t).symm, q⟩, fun ⟨χ, p, q⟩ => ⟨χ, fun t => (p t).symm, q⟩⟩⟩
/-- `ColsF` from ✱62·44. The relation uSβ . u ∈ β is contained in ∈, and so its columns are given; and so are those of uS(−β) . u ∈ β. The column of S at α is made up of one of the first, at α, and
    one of the second, at −α. -/
theorem cols_by_members (g : Good M) (H : ∀ R : M.den (Ty.pred2 .ind (Ty.pred1 .ind)), (∀ (x : M.den .ind) (α : M.den (Ty.pred1 .ind)), Ho kI kC R x α → x ε α) →
    ∀ α : M.den (Ty.pred1 .ind), ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε z ↔ Ho kI kC R u α) : cols M := fun S => cols_iff S fun α => by
  obtain ⟨A, hA⟩ := indCls% fun u β => Ho kI kC S u β ∧ u ε β
  obtain ⟨B, hB⟩ := indCls% fun u β => (∃ γ : M.den (Ty.pred1 .ind), (∀ t : M.den .ind, t ε γ ↔ ¬ t ε β) ∧ Ho kI kC S u γ) ∧ u ε β
  obtain ⟨α', hα⟩ := class% fun t => ¬ t ε α
  obtain ⟨a, ha⟩ := H A (fun x β h => ((hA x β).mp h).2) α
  obtain ⟨b, hb⟩ := H B (fun x β h => ((hB x β).mp h).2) α'
  obtain ⟨z, hz⟩ := class% fun u => u ε a ∨ u ε b
  refine ⟨z, fun u => (hz u).trans ⟨fun h => h.elim (fun h => ((hA u α).mp ((ha u).mp h)).1) fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨⟨γ, p, χ, s, q⟩, _⟩ := (hB u α').mp ((hb u).mp h)
    exact ⟨χ, fun t => Iff.trans ⟨fun k => (p t).mpr fun n => (hα t).mp n k, fun k => Classical.byContradiction fun n => (p t).mp k ((hα t).mpr n)⟩ (s t), q⟩
  · by_cases k : u ε α
    · exact .inl ((ha u).mpr ((hA u α).mpr ⟨h, k⟩))
    · exact .inr ((hb u).mpr ((hB u α').mpr ⟨⟨α, fun t => ⟨fun m n => (hα t).mp n m, fun n => Classical.byContradiction fun m => n ((hα t).mpr m)⟩, h⟩, (hα u).mpr k⟩))
/-- `ColsF` from ✱72·26. Let R have, for `R‘v`, V if vSα, and Λ if not; then `∈ | R` holds of a and v just if vSα. -/
theorem cols_by_product (g : Good M) (H : ∀ R : M.den (Ty.pred2 (Ty.pred1 .ind) .ind), (∀ v : M.den .ind, ∃ z : M.den (Ty.pred1 .ind), ∀ x : M.den (Ty.pred1 .ind), Ho kC kI R x v ↔ ∀ u : M.den .ind, u ε x ↔ u ε z) →
    ∀ (u : M.den (Ty.pred1 .ind)) (v : M.den .ind), Ho kC kI R u v ↔ ∀ t : M.den .ind, t ε u ↔ ((∃ z : M.den (Rl .ind), ∀ u v : M.den .ind, z⟪u, v⟫ ↔ ∃ x : M.den (Ty.pred1 .ind), u ε x ∧ Ho kC kI R x v) ∧
      ∃ x : M.den (Ty.pred1 .ind), t ε x ∧ Ho kC kI R x v)) : cols M := fun S => cols_iff S fun α => by
  obtain ⟨R, hR⟩ := classRel% fun x v => (Ho kI kC S v α ∧ ∀ t : M.den .ind, t ε x) ∨ (¬ Ho kI kC S v α ∧ ∀ t : M.den .ind, ¬ t ε x)
  obtain ⟨all, h1⟩ := class% fun t => t ε α ∨ ¬ t ε α
  obtain ⟨none, h0⟩ := class% fun t => t ε α ∧ ¬ t ε α
  have h1 (t : M.den .ind) : t ε all := (h1 t).mpr (Classical.em _)
  have h0 (t : M.den .ind) : ¬ t ε none := fun h => ((h0 t).mp h).2 ((h0 t).mp h).1
  have K := H R fun v => by
    by_cases k : Ho kI kC S v α
    · exact ⟨all, fun x => (hR x v).trans ⟨fun h => h.elim (fun h t => ⟨fun _ => h1 t, fun _ => h.2 t⟩) fun h => absurd k h.1, fun h => .inl ⟨k, fun t => (h t).mpr (h1 t)⟩⟩⟩
    · exact ⟨none, fun x => (hR x v).trans ⟨fun h => h.elim (fun h => absurd h.1 k) fun h t => ⟨fun m => absurd m (h.2 t), fun m => absurd m (h0 t)⟩, fun h => .inr ⟨k, fun t m => h0 t ((h t).mp m)⟩⟩⟩
  by_cases e : ∃ v : M.den .ind, Ho kI kC S v α
  · obtain ⟨v, k⟩ := e
    obtain ⟨⟨z, hz⟩, _⟩ := ((K all v).mp ((hR all v).mpr (.inl ⟨k, h1⟩)) v).mp (h1 v)
    obtain ⟨c, hc⟩ := class% fun u => z⟪u, u⟫
    refine ⟨c, fun u => ((hc u).trans (hz u u)).trans ⟨fun ⟨x, m, l⟩ => ((hR x u).mp l).elim (fun h => h.1) fun h => absurd m (h.2 u), fun m => ⟨all, h1 u, (hR all u).mpr (.inl ⟨m, h1⟩)⟩⟩⟩
  · exact ⟨none, fun u => ⟨fun m => absurd m (h0 u), fun m => absurd ⟨u, m⟩ e⟩⟩
end PM.WithoutRed.Sem
open PM PM.WithoutRed PM.WithoutRed.Sem
yields cols_of_62_44 : q62_44 | ⊢ ColsF at cols by (exact cols_by_members ‹Good _› fun R h => fun α => (((h1 R).mp h) α).1)
yields cols_of_72_26 : q72_26 | ⊢ ColsF at cols by (exact cols_by_product ‹Good _› h1)
by_columns q72_26 by (
  have g := ‹Good _›
  have G := in_product g hU hB R
  exact fun h u v => have ⟨z, hz⟩ := h v
    ⟨fun k t => ⟨fun m => ⟨G, u, m, k⟩, fun ⟨_, x, m, l⟩ => ((hz u).mp k t).mpr (((hz x).mp l t).mp m)⟩,
     fun k => (hz u).mpr fun t => (k t).trans ⟨fun ⟨_, x, m, l⟩ => ((hz x).mp l t).mp m, fun m => ⟨G, z, m, (hz z).mpr fun _ => Iff.rfl⟩⟩⟩)

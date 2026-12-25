import PM.WithoutRed.FoProofs
import PM.WithoutRed.Separated
/-!
  # ✱55 without the axiom of reducibility: what turns on identity between individuals

  For each proposition c of ✱55 named here, for individuals and with predicative letters: `identity_c`, that c follows if identity between individuals is predicative; `needs_c`, that identity
  between individuals is predicative if c holds for all letters (in some cases with the premiss that there are two classes of one individual); and `fails_c`, that no system within the bounds of
  the third reading proves c. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

identical q55_13 q55_132 q55_134 q55_2 q55_201 q55_202 q55_233 q55_28 q55_281 q55_282 q55_283 q55_3 q55_31
identical q55_32 q55_33 q55_34 q55_35 q55_36 q55_37 q55_4 q55_41 q55_42 q55_43 q55_431 q55_44 q55_521 q55_53
identical q55_572 q55_573 q55_62 q55_621
needs q55_13 q55_132 q55_134 q55_2 q55_201 q55_202 q55_28 q55_281 q55_282 q55_283 q55_3 q55_31 q55_32 q55_33
needs q55_34 q55_35 q55_36 q55_37 q55_4 q55_41 q55_42 q55_431 q55_521 q55_53 q55_572 q55_573 q55_62
identical q55_6 by (
  obtain ⟨Z, hZ⟩ := rel% fun p q => R⟪p, z⟫ ∧ T⟪q, w⟫
  obtain ⟨Y, hY⟩ := rel% fun p q => p ≈ z ∧ T⟪q, w⟫
  facts
  have L : ∀ A : Relᵢ, ∀ B : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ B⟪x, q⟫ᵢ) → (∀ p q, B⟪p, q⟫ᵢ ↔ (p ≈ᵢ z ∧ True) ∧ T⟪q, w⟫ᵢ) → ∀ p q, A⟪p, q⟫ᵢ ↔ Z⟪p, q⟫ᵢ := fun A B h k p q => (h p q).trans ⟨fun ⟨x, r, m⟩ => (hZ p q).2 ⟨hor p R ((k x q).1 m).1.1 r, ((k x q).1 m).2⟩, fun m => ⟨z, ((hZ p q).1 m).1, (k z q).2 ⟨⟨re z, trivial⟩, ((hZ p q).1 m).2⟩⟩⟩
  have hY' : ∀ p q, Y⟪p, q⟫ᵢ ↔ (p ≈ᵢ z ∧ True) ∧ T⟪q, w⟫ᵢ := fun p q => (hY p q).trans ⟨fun m => ⟨⟨m.1, trivial⟩, m.2⟩, fun m => ⟨m.1.1, m.2⟩⟩
  have D : ∀ A : Relᵢ, (∃ B : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ B⟪x, q⟫ᵢ) ∧ ∀ p q, B⟪p, q⟫ᵢ ↔ (p ≈ᵢ z ∧ True) ∧ T⟪q, w⟫ᵢ) ↔ ∀ p q, A⟪p, q⟫ᵢ ↔ Z⟪p, q⟫ᵢ := fun A => ⟨fun ⟨B, h, k⟩ => L A B h k, fun l => ⟨Y, fun p q => (l p q).trans ⟨fun m => ⟨z, ((hZ p q).1 m).1, (hY z q).2 ⟨re z, ((hZ p q).1 m).2⟩⟩, fun ⟨x, r, m⟩ => (hZ p q).2 ⟨hor p R ((hY x q).1 m).1 r, ((hY x q).1 m).2⟩⟩, hY'⟩⟩
  exact ⟨Z, D, hZ⟩)
identical q55_232 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  facts
  exact ⟨fun ⟨X, ⟨a, ha, k⟩, b, hb, l⟩ => have m := (l a x).1 ((k a x).2 ⟨re a, re x⟩); ⟨m.2, a, ha, mem β (sy m.1) hb⟩, fun ⟨p, a, ha, hb⟩ => have ⟨X, k⟩ := ex a x; ⟨X, ⟨a, ha, k⟩, a, hb, fun u v => (k u v).trans ⟨fun m => ⟨m.1, tr m.2 p⟩, fun m => ⟨m.1, tr m.2 (sy p)⟩⟩⟩⟩)
identical q55_262 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  facts
  exact fun h u => ⟨fun a => have ⟨X, k⟩ := ex u x; have ⟨b, hb, l⟩ := (h X).1 ⟨u, a, k⟩; mem β (sy ((l u x).1 ((k u x).2 ⟨re u, re x⟩)).1) hb, fun a => have ⟨X, k⟩ := ex u y; have ⟨b, hb, l⟩ := (h X).2 ⟨u, a, k⟩; mem α (sy ((l u y).1 ((k u y).2 ⟨re u, re y⟩)).1) hb⟩)
needs q55_232 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨u, hu⟩ := class% fun _ => True
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  have k := fun u v => (hn u v).1
  exact hab ((h (α := u) (β := u) (x := a) (y := b)).1 ⟨n, ⟨a, (hu a).2 trivial, k⟩, a, (hu a).2 trivial, k⟩).1)
needs q55_233 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨u, hu⟩ := class% fun _ => True
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  have k := fun u v => (hn u v).1
  exact h (α := u) (β := u) (x := a) (y := b) hab n ⟨⟨a, (hu a).2 trivial, k⟩, a, (hu a).2 trivial, k⟩)
needs q55_262 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨s, ha, hb⟩ := PM.WithoutRed.Sem.apart_by hab
  obtain ⟨u, hu⟩ := class% fun _ => True
  facts
  exact hb ((h (α := s) (β := u) (x := a) (y := a) (fun X => ⟨fun ⟨x, _, k⟩ => ⟨x, (hu x).2 trivial, k⟩, fun ⟨_, _, k⟩ => ⟨a, ha, k⟩⟩) b).2 ((hu b).2 trivial)))
needs q55_43 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  facts
  exact hab (h (x := a) (y := a) (z := a) (w := a) (c := b) (d := b)).1.1)
needs q55_44 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  facts
  exact (h (x := a) (y := a) (z := a) (w := a) (a := b) (b := b) (c := b) (d := b)).1.elim (fun k => hab k.2) (fun k => hab k.2))
needs q55_6 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨r, hr⟩ := rel% fun _ _ => True
  obtain ⟨Z, k, l⟩ := h (R := r) (T := r) (z := a) (w := a)
  obtain ⟨B, m, n⟩ := (k Z).2 fun _ _ => Iff.rfl
  obtain ⟨x, _, q⟩ := (m a a).1 ((l a a).2 ⟨(hr a a).2 trivial, (hr a a).2 trivial⟩)
  exact n x a q)
needs q55_621 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  facts
  exact (hn a a).1 (((h (T := n) (x := a) (y := b) (z := a) (w := a) ⟨hab, fun u v => (hn u v).1⟩).1 a).2 (re a)))

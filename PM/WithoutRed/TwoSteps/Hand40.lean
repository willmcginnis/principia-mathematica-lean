import PM.WithoutRed.TwoSteps.Command
open PM PM.WithoutRed PM.WithoutRed.Sem
by_sums q40_19 by (
  obtain ⟨s, hs⟩ := sum_cls ‹Good _› hU κ
  exact ⟨fun ⟨c, a, b⟩ d k => k c a x b, fun k => (hs x).1 (k s fun c a y b => (hs y).2 ⟨c, a, b⟩)⟩)
by_sums q41_19 by (
  obtain ⟨s, hs⟩ := hU lam
  exact ⟨fun ⟨c, a, b⟩ d k => k c a x y b, fun k => (hs x y).1 (k s fun c a u v b => (hs u v).2 ⟨c, a, b⟩)⟩)
by_sums q40_41 by (exact fun H u => ⟨fun k x hx => have ⟨z, hz⟩ := H x hx; ⟨z, hz, k z ⟨x, hx, (hz z).2 fun _ => Iff.rfl⟩⟩,
  fun k c ⟨x, hx, r⟩ => have ⟨z, hz, m⟩ := k x hx; ((hz c).1 r u).2 m⟩)
by_sums q40_43 by (exact fun H => ⟨fun k x hx => have ⟨z, hz⟩ := H x hx; ⟨z, hz, fun u m => k u ⟨z, ⟨x, hx, (hz z).2 fun _ => Iff.rfl⟩, m⟩⟩,
  fun k u ⟨c, ⟨x, hx, r⟩, m⟩ => have ⟨z, hz, l⟩ := k x hx; l u (((hz c).1 r u).1 m)⟩)
by_sums q40_44 by (exact fun H => ⟨fun k x hx => have ⟨z, hz⟩ := H x hx; ⟨z, hz, fun u m => k u m z ⟨x, hx, (hz z).2 fun _ => Iff.rfl⟩⟩,
  fun k u m c ⟨x, hx, r⟩ => have ⟨z, hz, l⟩ := k x hx; ((hz c).1 r u).2 (l u m)⟩)
by_sums q40_45 by (exact fun H u ⟨c, ⟨x, hx, r⟩, m⟩ => have ⟨_, hz, t, ht, l⟩ := H x hx; ⟨t, ⟨x, hx, (ht t).2 fun _ => Iff.rfl⟩, l u (((hz c).1 r u).1 m)⟩)
by_sums q40_42 by (
  intro H
  have A (u) : (∃ x, (∃ x_1, x_1 ∈ᵢ α ∧ Sem.Ho kC kI R x x_1) ∧ u ∈ᵢ x) ↔ ∃ x, ((∃ x_1, x_1 ∈ᵢ α ∧ Sem.Ho kC kI P x x_1) ∨ ∃ x_1, x_1 ∈ᵢ α ∧ Sem.Ho kC kI Q x x_1) ∧ u ∈ᵢ x :=
    ⟨fun ⟨c, ⟨x, hx, r⟩, m⟩ => have ⟨a, b, h1, h2, h3⟩ := H x; (((h1 c).1 r u).1 m).elim
        (fun l => ⟨a, Or.inl ⟨x, hx, (h2 a).2 fun _ => Iff.rfl⟩, l⟩) (fun l => ⟨b, Or.inr ⟨x, hx, (h3 b).2 fun _ => Iff.rfl⟩, l⟩),
      fun ⟨c, k, m⟩ => k.elim
        (fun ⟨x, hx, r⟩ => have ⟨a, b, h1, h2, _⟩ := H x; have ⟨s, hs⟩ := class% fun u => u ∈ᵢ a ∨ u ∈ᵢ b; ⟨s, ⟨x, hx, (h1 s).2 hs⟩, (hs u).2 (Or.inl (((h2 c).1 r u).1 m))⟩)
        (fun ⟨x, hx, r⟩ => have ⟨a, b, h1, _, h3⟩ := H x; have ⟨s, hs⟩ := class% fun u => u ∈ᵢ a ∨ u ∈ᵢ b; ⟨s, ⟨x, hx, (h1 s).2 hs⟩, (hs u).2 (Or.inr (((h3 c).1 r u).1 m))⟩)⟩
  exact ⟨A, fun u => ⟨fun ⟨c, k, m⟩ => k.elim (fun k => Or.inl ⟨c, k, m⟩) (fun k => Or.inr ⟨c, k, m⟩), fun k => k.elim (fun ⟨c, k, m⟩ => ⟨c, Or.inl k, m⟩) (fun ⟨c, k, m⟩ => ⟨c, Or.inr k, m⟩)⟩⟩)

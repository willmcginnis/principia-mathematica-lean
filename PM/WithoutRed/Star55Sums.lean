import PM.WithoutRed.FoProofs
/-!
  # ✱55 without the axiom of reducibility: what is granted

  Each proposition of ✱55 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_55_n`. No premiss on
  identity is made. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q55_21 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  obtain ⟨u, hu⟩ := class% fun _ => True
  exact ⟨⟨⟨u, fun v => ⟨fun _ => ex x v, fun _ => (hu v).2 trivial⟩⟩, fun v => ex x v⟩, ⟨u, fun v => ⟨fun _ => ex v x, fun _ => (hu v).2 trivial⟩⟩, fun v => ex v x⟩) by (
  obtain ⟨u, hu⟩ := class% fun _ => True
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  have ex : ∃ X : Relᵢ, ∀ p q, ¬ X⟪p, q⟫ᵢ := ⟨n, fun p q => (hn p q).1⟩
  have k := fun v => (⟨fun _ => ex, fun _ => (hu v).2 trivial⟩ : _ ↔ _)
  exact ⟨⟨⟨u, k⟩, ex⟩, ⟨u, k⟩, ex⟩)
granted q55_24 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  obtain ⟨z, hz⟩ := rel% fun p q => p ≈ x ∧ q ε α
  facts
  refine (fun k => ⟨⟨z, fun u v => (hz u v).trans (k u v).symm⟩, k⟩) ?_
  intro u v
  exact ⟨fun ⟨X, ⟨y, a, l⟩, m⟩ => ⟨((l u v).1 m).1, mem α (sy ((l u v).1 m).2) a⟩, fun ⟨p, q⟩ => have ⟨X, hX⟩ := ex x v; ⟨X, ⟨v, q, hX⟩, (hX u v).2 ⟨p, re v⟩⟩⟩) by (
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  exact ⟨⟨n, fun u v => ⟨fun m => ((hn u v).1 m).elim, fun ⟨X, ⟨_, _, l⟩, m⟩ => absurd m (l u v)⟩⟩, fun u v ⟨X, ⟨_, _, l⟩, m⟩ => l u v m⟩)
granted q55_241 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  obtain ⟨z, hz⟩ := rel% fun p q => p ε α ∧ q ≈ x
  facts
  refine (fun k => ⟨⟨z, fun u v => (hz u v).trans (k u v).symm⟩, k⟩) ?_
  intro u v
  exact ⟨fun ⟨X, ⟨y, a, l⟩, m⟩ => ⟨mem α (sy ((l u v).1 m).1) a, ((l u v).1 m).2⟩, fun ⟨p, q⟩ => have ⟨X, hX⟩ := ex u x; ⟨X, ⟨u, p, hX⟩, (hX u v).2 ⟨re u, q⟩⟩⟩) by (
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  exact ⟨⟨n, fun u v => ⟨fun m => ((hn u v).1 m).elim, fun ⟨X, ⟨_, _, l⟩, m⟩ => absurd m (l u v)⟩⟩, fun u v ⟨X, ⟨_, _, l⟩, m⟩ => l u v m⟩)
granted q55_25 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  facts
  exact fun ⟨y, a⟩ c => ⟨fun k => have ⟨X, l⟩ := ex x y; ⟨X, ⟨y, a, l⟩, fun u => (k u).trans ⟨fun m => ⟨y, (l u y).2 ⟨m, re y⟩⟩, fun ⟨w, r⟩ => ((l u w).1 r).1⟩⟩, fun ⟨X, ⟨y, a, l⟩, k⟩ u => (k u).trans ⟨fun ⟨w, r⟩ => ((l u w).1 r).1, fun m => ⟨y, (l u y).2 ⟨m, re y⟩⟩⟩⟩) by (
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  exact fun ⟨y, a⟩ c => ⟨fun k => ⟨n, ⟨y, a, fun u v => (hn u v).1⟩, fun u => ⟨fun m => absurd m (k u), fun ⟨w, m⟩ => ((hn _ _).1 m).elim⟩⟩, fun ⟨X, ⟨_, _, l⟩, k⟩ u m => have ⟨w, r⟩ := (k u).1 m; l _ _ r⟩)
granted q55_251 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  facts
  exact fun ⟨y, a⟩ c => ⟨fun k => have ⟨X, l⟩ := ex y x; ⟨X, ⟨y, a, l⟩, fun u => (k u).trans ⟨fun m => ⟨y, (l y u).2 ⟨re y, m⟩⟩, fun ⟨w, r⟩ => ((l w u).1 r).2⟩⟩, fun ⟨X, ⟨y, a, l⟩, k⟩ u => (k u).trans ⟨fun ⟨w, r⟩ => ((l w u).1 r).2, fun m => ⟨y, (l y u).2 ⟨re y, m⟩⟩⟩⟩) by (
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  exact fun ⟨y, a⟩ c => ⟨fun k => ⟨n, ⟨y, a, fun u v => (hn u v).1⟩, fun u => ⟨fun m => absurd m (k u), fun ⟨w, m⟩ => ((hn _ _).1 m).elim⟩⟩, fun ⟨X, ⟨_, _, l⟩, k⟩ u m => have ⟨w, r⟩ := (k u).1 m; l _ _ r⟩)
granted q55_26 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  obtain ⟨z, hz⟩ := fam% fun c => ∃ y, y ∈ᵢ α ∧ ∀ u, u ε c ↔ u ≈ y
  facts
  refine (fun k => ⟨⟨z, fun c => (hz c).trans (k c).symm⟩, k⟩) ?_
  intro c
  exact ⟨fun ⟨X, ⟨y, a, l⟩, k⟩ => ⟨y, a, fun u => (k u).trans ⟨fun ⟨w, r⟩ => ((l w u).1 r).2, fun m => ⟨x, (l x u).2 ⟨re x, m⟩⟩⟩⟩, fun ⟨y, a, k⟩ => have ⟨X, l⟩ := ex x y; ⟨X, ⟨y, a, l⟩, fun u => (k u).trans ⟨fun m => ⟨x, (l x u).2 ⟨re x, m⟩⟩, fun ⟨w, r⟩ => ((l w u).1 r).2⟩⟩⟩) by (
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  obtain ⟨z, hz⟩ := fam% fun c => ∃ y, y ∈ᵢ α ∧ ∀ u, ¬ u ε c
  refine (fun k => ⟨⟨z, fun c => (hz c).trans (k c).symm⟩, k⟩) ?_
  intro c
  exact ⟨fun ⟨X, ⟨y, a, l⟩, k⟩ => ⟨y, a, fun u m => have ⟨w, r⟩ := (k u).1 m; l _ _ r⟩, fun ⟨y, a, k⟩ => ⟨n, ⟨y, a, fun u v => (hn u v).1⟩, fun u => ⟨fun m => absurd m (k u), fun ⟨w, m⟩ => ((hn _ _).1 m).elim⟩⟩⟩)
granted q55_261 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  obtain ⟨z, hz⟩ := fam% fun c => ∃ y, y ∈ᵢ α ∧ ∀ u, u ε c ↔ u ≈ y
  facts
  refine (fun k => ⟨⟨z, fun c => (hz c).trans (k c).symm⟩, k⟩) ?_
  intro c
  exact ⟨fun ⟨X, ⟨y, a, l⟩, k⟩ => ⟨y, a, fun u => (k u).trans ⟨fun ⟨w, r⟩ => ((l u w).1 r).1, fun m => ⟨x, (l u x).2 ⟨m, re x⟩⟩⟩⟩, fun ⟨y, a, k⟩ => have ⟨X, l⟩ := ex y x; ⟨X, ⟨y, a, l⟩, fun u => (k u).trans ⟨fun m => ⟨x, (l u x).2 ⟨m, re x⟩⟩, fun ⟨w, r⟩ => ((l u w).1 r).1⟩⟩⟩) by (
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  obtain ⟨z, hz⟩ := fam% fun c => ∃ y, y ∈ᵢ α ∧ ∀ u, ¬ u ε c
  refine (fun k => ⟨⟨z, fun c => (hz c).trans (k c).symm⟩, k⟩) ?_
  intro c
  exact ⟨fun ⟨X, ⟨y, a, l⟩, k⟩ => ⟨y, a, fun u m => have ⟨w, r⟩ := (k u).1 m; l _ _ r⟩, fun ⟨y, a, k⟩ => ⟨n, ⟨y, a, fun u v => (hn u v).1⟩, fun u => ⟨fun m => absurd m (k u), fun ⟨w, m⟩ => ((hn _ _).1 m).elim⟩⟩⟩)
granted q55_27 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  obtain ⟨z, hz⟩ := fam% fun c => ∃ y, y ∈ᵢ α ∧ ∀ u, u ε c ↔ u ≈ x ∨ u ≈ y
  facts
  refine (fun (k1 : ∀ c, _ ↔ _) (k2 : ∀ c, _ ↔ _) => ⟨⟨⟨z, fun c => (hz c).trans (k1 c).symm⟩, fun c => (k1 c).trans (k2 c).symm⟩, ⟨z, fun c => (hz c).trans (k2 c).symm⟩, k2⟩) ?_ ?_
  · exact fun c => ⟨fun ⟨X, ⟨y, a, l⟩, k⟩ => ⟨y, a, fun u => (k u).trans ⟨fun ⟨w, r⟩ => r.elim (fun r => Or.inr ((l u w).1 r).1) (fun r => Or.inl ((l w u).1 r).2), fun m => m.elim (fun m => ⟨y, Or.inr ((l y u).2 ⟨re y, m⟩)⟩) (fun m => ⟨x, Or.inl ((l u x).2 ⟨m, re x⟩)⟩)⟩⟩, fun ⟨y, a, k⟩ => have ⟨X, l⟩ := ex y x; ⟨X, ⟨y, a, l⟩, fun u => (k u).trans ⟨fun m => m.elim (fun m => ⟨y, Or.inr ((l y u).2 ⟨re y, m⟩)⟩) (fun m => ⟨x, Or.inl ((l u x).2 ⟨m, re x⟩)⟩), fun ⟨w, r⟩ => r.elim (fun r => Or.inr ((l u w).1 r).1) (fun r => Or.inl ((l w u).1 r).2)⟩⟩⟩
  · exact fun c => ⟨fun ⟨X, ⟨y, a, l⟩, k⟩ => ⟨y, a, fun u => (k u).trans ⟨fun ⟨w, r⟩ => r.elim (fun r => Or.inl ((l u w).1 r).1) (fun r => Or.inr ((l w u).1 r).2), fun m => m.elim (fun m => ⟨y, Or.inl ((l u y).2 ⟨m, re y⟩)⟩) (fun m => ⟨x, Or.inr ((l x u).2 ⟨re x, m⟩)⟩)⟩⟩, fun ⟨y, a, k⟩ => have ⟨X, l⟩ := ex x y; ⟨X, ⟨y, a, l⟩, fun u => (k u).trans ⟨fun m => m.elim (fun m => ⟨y, Or.inl ((l u y).2 ⟨m, re y⟩)⟩) (fun m => ⟨x, Or.inr ((l x u).2 ⟨re x, m⟩)⟩), fun ⟨w, r⟩ => r.elim (fun r => Or.inl ((l u w).1 r).1) (fun r => Or.inr ((l w u).1 r).2)⟩⟩⟩) by (
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  obtain ⟨z, hz⟩ := fam% fun c => ∃ y, y ∈ᵢ α ∧ ∀ u, ¬ u ε c
  refine (fun k => ⟨⟨z, fun c => (hz c).trans (k c).symm⟩, ⟨z, fun c => (hz c).trans (k c).symm⟩, k⟩) ?_
  intro c
  exact ⟨fun ⟨X, ⟨y, a, l⟩, k⟩ => ⟨y, a, fun u m => have ⟨w, r⟩ := (k u).1 m; r.elim (l _ _) (l _ _)⟩, fun ⟨y, a, k⟩ => ⟨n, ⟨y, a, fun u v => (hn u v).1⟩, fun u => ⟨fun m => absurd m (k u), fun ⟨w, m⟩ => m.elim (fun m => ((hn _ _).1 m).elim) (fun m => ((hn _ _).1 m).elim)⟩⟩⟩)
granted q55_29 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  obtain ⟨z, hz⟩ := classRel% fun c v => ∀ u, u ε c ↔ u ≈ v
  facts
  refine (fun k => ⟨⟨z, fun c v => (hz c v).trans (k c v).symm⟩, k⟩) ?_
  intro c v
  exact ⟨fun ⟨X, k, l⟩ u => (k u).trans ⟨fun ⟨w, r⟩ => ((l w u).1 r).2, fun m => ⟨x, (l x u).2 ⟨re x, m⟩⟩⟩, fun k => have ⟨X, l⟩ := ex x v; ⟨X, fun u => (k u).trans ⟨fun m => ⟨x, (l x u).2 ⟨re x, m⟩⟩, fun ⟨w, r⟩ => ((l w u).1 r).2⟩, l⟩⟩) by (
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  obtain ⟨z, hz⟩ := classRel% fun c _ => ∀ u, ¬ u ε c
  refine (fun k => ⟨⟨z, fun c v => (hz c v).trans (k c).symm⟩, k⟩) ?_
  intro c
  exact ⟨fun ⟨X, k, l⟩ u m => have ⟨w, r⟩ := (k u).1 m; l _ _ r, fun k => ⟨n, fun u => ⟨fun m => absurd m (k u), fun ⟨w, m⟩ => ((hn _ _).1 m).elim⟩, fun u v => (hn u v).1⟩⟩)
granted q55_291 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  obtain ⟨z, hz⟩ := classRel% fun c v => ∀ u, u ε c ↔ u ≈ v
  facts
  refine (fun k => ⟨⟨z, fun c v => (hz c v).trans (k c v).symm⟩, k⟩) ?_
  intro c v
  exact ⟨fun ⟨X, k, l⟩ u => (k u).trans ⟨fun ⟨w, r⟩ => ((l u w).1 r).1, fun m => ⟨x, (l u x).2 ⟨m, re x⟩⟩⟩, fun k => have ⟨X, l⟩ := ex v x; ⟨X, fun u => (k u).trans ⟨fun m => ⟨x, (l u x).2 ⟨m, re x⟩⟩, fun ⟨w, r⟩ => ((l u w).1 r).1⟩, l⟩⟩) by (
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  obtain ⟨z, hz⟩ := classRel% fun c _ => ∀ u, ¬ u ε c
  refine (fun k => ⟨⟨z, fun c v => (hz c v).trans (k c).symm⟩, k⟩) ?_
  intro c
  exact ⟨fun ⟨X, k, l⟩ u m => have ⟨w, r⟩ := (k u).1 m; l _ _ r, fun k => ⟨n, fun u => ⟨fun m => absurd m (k u), fun ⟨w, m⟩ => ((hn _ _).1 m).elim⟩, fun u v => (hn u v).1⟩⟩)
granted q55_292 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  obtain ⟨z, hz⟩ := classRel% fun c v => ∀ u, u ε c ↔ u ≈ x ∨ u ≈ v
  facts
  refine (fun (k1 : ∀ c v, _ ↔ _) (k2 : ∀ c v, _ ↔ _) => ⟨⟨⟨z, fun c v => (hz c v).trans (k1 c v).symm⟩, fun c v => (k1 c v).trans (k2 c v).symm⟩, ⟨z, fun c v => (hz c v).trans (k2 c v).symm⟩, k2⟩) ?_ ?_
  · exact fun c v => ⟨fun ⟨X, k, l⟩ u => (k u).trans ⟨fun ⟨w, r⟩ => r.elim (fun r => Or.inl ((l u w).1 r).1) (fun r => Or.inr ((l w u).1 r).2), fun m => m.elim (fun m => ⟨v, Or.inl ((l u v).2 ⟨m, re v⟩)⟩) (fun m => ⟨x, Or.inr ((l x u).2 ⟨re x, m⟩)⟩)⟩, fun k => have ⟨X, l⟩ := ex x v; ⟨X, fun u => (k u).trans ⟨fun m => m.elim (fun m => ⟨v, Or.inl ((l u v).2 ⟨m, re v⟩)⟩) (fun m => ⟨x, Or.inr ((l x u).2 ⟨re x, m⟩)⟩), fun ⟨w, r⟩ => r.elim (fun r => Or.inl ((l u w).1 r).1) (fun r => Or.inr ((l w u).1 r).2)⟩, l⟩⟩
  · exact fun c v => ⟨fun ⟨X, k, l⟩ u => (k u).trans ⟨fun ⟨w, r⟩ => r.elim (fun r => Or.inr ((l u w).1 r).1) (fun r => Or.inl ((l w u).1 r).2), fun m => m.elim (fun m => ⟨v, Or.inr ((l v u).2 ⟨re v, m⟩)⟩) (fun m => ⟨x, Or.inl ((l u x).2 ⟨m, re x⟩)⟩)⟩, fun k => have ⟨X, l⟩ := ex v x; ⟨X, fun u => (k u).trans ⟨fun m => m.elim (fun m => ⟨v, Or.inr ((l v u).2 ⟨re v, m⟩)⟩) (fun m => ⟨x, Or.inl ((l u x).2 ⟨m, re x⟩)⟩), fun ⟨w, r⟩ => r.elim (fun r => Or.inr ((l u w).1 r).1) (fun r => Or.inl ((l w u).1 r).2)⟩, l⟩⟩) by (
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  obtain ⟨z, hz⟩ := classRel% fun c _ => ∀ u, ¬ u ε c
  refine (fun k => ⟨⟨z, fun c v => (hz c v).trans (k c).symm⟩, ⟨z, fun c v => (hz c v).trans (k c).symm⟩, k⟩) ?_
  intro c
  exact ⟨fun ⟨X, k, l⟩ u m => have ⟨w, r⟩ := (k u).1 m; r.elim (l _ _) (l _ _), fun k => ⟨n, fun u => ⟨fun m => absurd m (k u), fun ⟨w, m⟩ => m.elim (fun m => ((hn _ _).1 m).elim) (fun m => ((hn _ _).1 m).elim)⟩, fun u v => (hn u v).1⟩⟩)

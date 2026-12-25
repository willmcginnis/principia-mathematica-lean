import PM.WithoutRed.FoProofs
/-!
  # ✱53 without the axiom of reducibility: what is granted

  Each proposition of ✱53 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_53_n`. No premiss on
  identity is made. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q53_01 q53_02 q53_03 q53_04 q53_2 q53_21 q53_5 q53_51 q53_52 q53_53 q53_6 q53_601 q53_602 q53_603
granted q53_604 q53_61 q53_611 q53_614 q53_615 q53_64 q53_641
granted q53_1 by (
  obtain ⟨s, hs⟩ := class% fun u => u ε α ∧ u ε β
  refine (fun k => ⟨⟨s, fun u => (hs u).trans (k u).symm⟩, k⟩) ?_
  intro u
  exact ⟨fun h => ⟨h α (Or.inl fun _ => Iff.rfl), h β (Or.inr fun _ => Iff.rfl)⟩, fun ⟨a, b⟩ x hx => hx.elim (fun m => (m u).2 a) (fun m => (m u).2 b)⟩) by (
  obtain ⟨s, hs⟩ := class% fun u => u ε α ∧ u ε β
  refine (fun k => ⟨⟨s, fun u => (hs u).trans (k u).symm⟩, k⟩) ?_
  intro u
  exact ⟨fun h => ⟨h α (Or.inl fun _ => Iff.rfl), h β (Or.inr fun _ => Iff.rfl)⟩, fun ⟨a, b⟩ x hx => hx.elim (fun m => (m u).2 a) (fun m => (m u).2 b)⟩)
granted q53_12 by (
  obtain ⟨s, hs⟩ := rel% fun u v => R⟪u, v⟫ ∧ T⟪u, v⟫
  refine (fun k => ⟨⟨s, fun u v => (hs u v).trans (k u v).symm⟩, k⟩) ?_
  intro u v
  exact ⟨fun h => ⟨h R (Or.inl fun _ _ => Iff.rfl), h T (Or.inr fun _ _ => Iff.rfl)⟩, fun ⟨a, b⟩ x hx => hx.elim (fun m => (m u v).2 a) (fun m => (m u v).2 b)⟩) by (
  obtain ⟨s, hs⟩ := rel% fun u v => R⟪u, v⟫ ∧ T⟪u, v⟫
  refine (fun k => ⟨⟨s, fun u v => (hs u v).trans (k u v).symm⟩, k⟩) ?_
  intro u v
  exact ⟨fun h => ⟨h R (Or.inl fun _ _ => Iff.rfl), h T (Or.inr fun _ _ => Iff.rfl)⟩, fun ⟨a, b⟩ x hx => hx.elim (fun m => (m u v).2 a) (fun m => (m u v).2 b)⟩)
granted q53_11 by (
  obtain ⟨s, hs⟩ := class% fun u => u ε α ∨ u ε β
  refine (fun k => ⟨⟨s, fun u => (hs u).trans (k u).symm⟩, k⟩) ?_
  intro u
  exact ⟨fun ⟨x, hx, m⟩ => hx.imp (fun k => (k u).1 m) (fun k => (k u).1 m), fun h => h.elim (fun a => ⟨α, Or.inl fun _ => Iff.rfl, a⟩) (fun a => ⟨β, Or.inr fun _ => Iff.rfl, a⟩)⟩) by (
  obtain ⟨s, hs⟩ := class% fun u => u ε α ∨ u ε β
  refine (fun k => ⟨⟨s, fun u => (hs u).trans (k u).symm⟩, k⟩) ?_
  intro u
  exact ⟨fun ⟨x, hx, m⟩ => hx.imp (fun k => (k u).1 m) (fun k => (k u).1 m), fun h => h.elim (fun a => ⟨α, Or.inl fun _ => Iff.rfl, a⟩) (fun a => ⟨β, Or.inr fun _ => Iff.rfl, a⟩)⟩)
granted q53_13 by (
  obtain ⟨s, hs⟩ := rel% fun u v => R⟪u, v⟫ ∨ T⟪u, v⟫
  refine (fun k => ⟨⟨s, fun u v => (hs u v).trans (k u v).symm⟩, k⟩) ?_
  intro u v
  exact ⟨fun ⟨x, hx, m⟩ => hx.imp (fun k => (k u v).1 m) (fun k => (k u v).1 m), fun h => h.elim (fun a => ⟨R, Or.inl fun _ _ => Iff.rfl, a⟩) (fun a => ⟨T, Or.inr fun _ _ => Iff.rfl, a⟩)⟩) by (
  obtain ⟨s, hs⟩ := rel% fun u v => R⟪u, v⟫ ∨ T⟪u, v⟫
  refine (fun k => ⟨⟨s, fun u v => (hs u v).trans (k u v).symm⟩, k⟩) ?_
  intro u v
  exact ⟨fun ⟨x, hx, m⟩ => hx.imp (fun k => (k u v).1 m) (fun k => (k u v).1 m), fun h => h.elim (fun a => ⟨R, Or.inl fun _ _ => Iff.rfl, a⟩) (fun a => ⟨T, Or.inr fun _ _ => Iff.rfl, a⟩)⟩)
granted q53_24 by (
  obtain ⟨e, he⟩ := class% fun _ => False
  constructor
  · intro ⟨_, h⟩
    by_cases k : ∃ x, x ∈ᶜ κ
    · obtain ⟨x, k⟩ := k
      exact Or.inr fun y => ⟨fun m u n => h u ⟨y, m, n⟩, fun m => (in_congr ‹_› (k := .cls (.ind .ind)) κ fun u => ⟨fun n => absurd ⟨x, k, n⟩ (h u), fun n => absurd n (m u)⟩).1 k⟩
    · exact Or.inl fun u m => k ⟨u, m⟩
  · intro h
    have k : ∀ u, ¬ ∃ x, x ∈ᶜ κ ∧ u ε x := fun u ⟨x, m, n⟩ => h.elim (fun h => h x m) (fun h => (h x).1 m u n)
    exact ⟨⟨e, fun u => ⟨fun m => ((he u).1 m).elim, fun m => absurd m (k u)⟩⟩, k⟩) by (
  obtain ⟨e, he⟩ := class% fun _ => False
  constructor
  · intro ⟨_, h⟩
    by_cases k : ∃ x, x ∈ᶜ κ
    · obtain ⟨x, k⟩ := k
      exact Or.inr fun y => ⟨fun m u n => h u ⟨y, m, n⟩, fun m => (in_congr ‹_› (k := .cls (.ind .ind)) κ fun u => ⟨fun n => absurd ⟨x, k, n⟩ (h u), fun n => absurd n (m u)⟩).1 k⟩
    · exact Or.inl fun u m => k ⟨u, m⟩
  · intro h
    have k : ∀ u, ¬ ∃ x, x ∈ᶜ κ ∧ u ε x := fun u ⟨x, m, n⟩ => h.elim (fun h => h x m) (fun h => (h x).1 m u n)
    exact ⟨⟨e, fun u => ⟨fun m => ((he u).1 m).elim, fun m => absurd m (k u)⟩⟩, k⟩)
granted q53_612 q53_613 q53_63 q53_631 by exact fun h c => ⟨fun ⟨x, k⟩ => (Classical.em (∀ u, ¬ u ∈ᵢ c)).elim Or.inr fun m => Or.inl ⟨x, Classical.byContradiction fun n => m fun u a => n ⟨u, (k u).1 a⟩, k⟩, fun k => k.elim (fun ⟨x, _, k⟩ => ⟨x, k⟩) fun m => Classical.byContradiction fun n => h fun u => Classical.byContradiction fun p => n ⟨u, fun v => ⟨fun a => absurd a (m v), fun a => absurd ⟨v, a⟩ p⟩⟩⟩
 by exact fun h c => ⟨fun ⟨x, k⟩ => (Classical.em (∀ u, ¬ u ∈ᵢ c)).elim Or.inr fun m => Or.inl ⟨x, Classical.byContradiction fun n => m fun u a => n ⟨u, (k u).1 a⟩, k⟩, fun k => k.elim (fun ⟨x, _, k⟩ => ⟨x, k⟩) fun m => Classical.byContradiction fun n => h fun u => Classical.byContradiction fun p => n ⟨u, fun v => ⟨fun a => absurd a (m v), fun a => absurd ⟨v, a⟩ p⟩⟩⟩
granted q53_62 q53_621 by exact ⟨fun h c ⟨y, k⟩ => (Classical.em (∀ u, ¬ u ∈ᵢ c)).elim Or.inr fun m => Or.inl (h c ⟨y, Classical.byContradiction fun n => m fun u a => n ⟨u, (k u).1 a⟩, k⟩), fun h c ⟨y, ⟨w, r⟩, k⟩ => (h c ⟨y, k⟩).resolve_right fun m => m w ((k w).2 r)⟩
 by exact ⟨fun h c ⟨y, k⟩ => (Classical.em (∀ u, ¬ u ∈ᵢ c)).elim Or.inr fun m => Or.inl (h c ⟨y, Classical.byContradiction fun n => m fun u a => n ⟨u, (k u).1 a⟩, k⟩), fun h c ⟨y, ⟨w, r⟩, k⟩ => (h c ⟨y, k⟩).resolve_right fun m => m w ((k w).2 r)⟩
granted q53_32 by (
  intro ⟨⟨z, hz⟩, y1, hy⟩
  obtain ⟨s, hs⟩ := class% fun u => u ≈ z
  obtain ⟨t, ht⟩ := class% fun u => u ≈ y1
  facts
  exact ⟨s, fun c => ⟨fun ⟨z', k, l⟩ u => (l u).trans ⟨fun m => (hs u).2 ((hz u).1 ((k u).2 m)), fun m => (k u).1 ((hz u).2 ((hs u).1 m))⟩, fun l => ⟨z, hz, fun u => (l u).trans (hs u)⟩⟩, t, fun c => ⟨fun ⟨z', k, l⟩ u => (l u).trans ⟨fun m => (ht u).2 ((hy u).1 ((k u).2 m)), fun m => (k u).1 ((hy u).2 ((ht u).1 m))⟩, fun l => ⟨y1, hy, fun u => (l u).trans (ht u)⟩⟩, fun u => ⟨fun ⟨w, h, r⟩ => h.imp (fun h => (hs u).2 ((hz u).1 (hor u R h r))) (fun h => (ht u).2 ((hy u).1 (hor u R h r))), fun h => h.elim (fun h => ⟨x, Or.inl (re x), (hz u).2 ((hs u).1 h)⟩) (fun h => ⟨y, Or.inr (re y), (hy u).2 ((ht u).1 h)⟩)⟩⟩) by (
  intro ⟨⟨z, hz⟩, y1, hy⟩
  obtain ⟨e, he⟩ := class% fun _ => False
  exact ⟨e, fun c => ⟨fun ⟨_, _, l⟩ u => ⟨fun m => absurd m (l u), fun m => ((he u).1 m).elim⟩, fun l => ⟨z, hz, fun u m => (he u).1 ((l u).1 m)⟩⟩, e, fun c => ⟨fun ⟨_, _, l⟩ u => ⟨fun m => absurd m (l u), fun m => ((he u).1 m).elim⟩, fun l => ⟨y1, hy, fun u m => (he u).1 ((l u).1 m)⟩⟩, fun u h => h.elim (he u).1 (he u).1⟩)

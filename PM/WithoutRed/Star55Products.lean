import PM.WithoutRed.FoProofs
/-!
  # ✱55 without the axiom of reducibility: what is granted

  Each proposition of ✱55 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_55_n`. No premiss on
  identity is made. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q55_17 by (
  obtain ⟨z, hz⟩ := rel% fun p q => p ≈ x ∧ q ≈ y
  facts
  refine (fun (L : ∀ u, _ ↔ _) => ⟨z, fun X => ⟨fun h => (L X).1 ((h X).2 fun _ _ => Iff.rfl), fun k u => (L u).trans ⟨fun m p q => (m p q).trans (k p q).symm, fun m p q => (m p q).trans (k p q)⟩⟩, hz⟩) ?_
  intro u
  constructor
  · intro ⟨d, c⟩ p q
    constructor
    · exact fun r => (hz p q).2 ⟨(d p).2 ⟨q, r⟩, (c q).2 ⟨p, r⟩⟩
    · intro r
      obtain ⟨w, m⟩ := (d x).1 (re x)
      exact hol q u (sy ((hz p q).1 r).1) (hor x u (tr ((c w).2 ⟨x, m⟩) (sy ((hz p q).1 r).2)) m)
  · intro l
    exact ⟨fun p => ⟨fun m => ⟨y, (l p y).2 ((hz p y).2 ⟨m, re y⟩)⟩, fun ⟨q, r⟩ => ((hz p q).1 ((l p q).1 r)).1⟩, fun q => ⟨fun m => ⟨x, (l x q).2 ((hz x q).2 ⟨re x, m⟩)⟩, fun ⟨p, r⟩ => ((hz p q).1 ((l p q).1 r)).2⟩⟩) by (
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  refine (fun (L : ∀ u, _ ↔ _) => ⟨n, fun X => ⟨fun h => (L X).1 ((h X).2 fun _ _ => Iff.rfl), fun k u => (L u).trans ⟨fun m p q => (m p q).trans (k p q).symm, fun m p q => (m p q).trans (k p q)⟩⟩, fun p q => (hn p q).1⟩) ?_
  exact fun u => ⟨fun ⟨d, _⟩ p q => ⟨fun r => absurd ⟨q, r⟩ (d p), fun r => ((hn p q).1 r).elim⟩, fun l => ⟨fun p ⟨q, r⟩ => (hn p q).1 ((l p q).1 r), fun q ⟨p, r⟩ => (hn p q).1 ((l p q).1 r)⟩⟩)
granted q55_161 by (
  obtain ⟨z, hz⟩ := rel% fun p q => p ≈ x ∧ q ≈ y
  facts
  refine (fun (L : ∀ u, _ ↔ _) => ⟨z, fun X => ⟨fun h => (L X).1 ((h X).2 fun _ _ => Iff.rfl), fun k u => (L u).trans ⟨fun m p q => (m p q).trans (k p q).symm, fun m p q => (m p q).trans (k p q)⟩⟩, hz⟩) ?_
  intro u
  constructor
  · intro ⟨d, c⟩ p q
    constructor
    · exact fun r => (hz p q).2 ⟨(d p).1 ⟨q, r⟩, (c q).1 ⟨p, r⟩⟩
    · intro r
      obtain ⟨w, m⟩ := (d x).2 (re x)
      exact hol q u (sy ((hz p q).1 r).1) (hor x u (tr ((c w).1 ⟨x, m⟩) (sy ((hz p q).1 r).2)) m)
  · intro l
    exact ⟨fun p => Iff.symm (⟨fun m => ⟨y, (l p y).2 ((hz p y).2 ⟨m, re y⟩)⟩, fun ⟨q, r⟩ => ((hz p q).1 ((l p q).1 r)).1⟩), fun q => Iff.symm (⟨fun m => ⟨x, (l x q).2 ((hz x q).2 ⟨re x, m⟩)⟩, fun ⟨p, r⟩ => ((hz p q).1 ((l p q).1 r)).2⟩)⟩) by (
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  refine (fun (L : ∀ u, _ ↔ _) => ⟨n, fun X => ⟨fun h => (L X).1 ((h X).2 fun _ _ => Iff.rfl), fun k u => (L u).trans ⟨fun m p q => (m p q).trans (k p q).symm, fun m p q => (m p q).trans (k p q)⟩⟩, fun p q => (hn p q).1⟩) ?_
  exact fun u => ⟨fun ⟨d, _⟩ p q => ⟨fun r => absurd ⟨q, r⟩ (d p), fun r => ((hn p q).1 r).elim⟩, fun l => ⟨fun p ⟨q, r⟩ => (hn p q).1 ((l p q).1 r), fun q ⟨p, r⟩ => (hn p q).1 ((l p q).1 r)⟩⟩)
granted q55_54 by (
  facts
  intro hxy
  constructor
  · intro ⟨k, l⟩
    have kx := (k x).2 (Or.inl (re x))
    have r0 : ∀ u, ¬ R⟪u, u⟫ᵢ := fun u r => l u u ⟨r, r⟩
    have rl : ∀ u v, R⟪u, v⟫ᵢ → u ≈ᵢ x ∨ u ≈ᵢ y := fun u v r => (k u).1 ⟨v, Or.inl r⟩
    have rr : ∀ u v, R⟪u, v⟫ᵢ → v ≈ᵢ x ∨ v ≈ᵢ y := fun u v r => (k v).1 ⟨u, Or.inr r⟩
    have cl : ∀ {u v w}, R⟪u, v⟫ᵢ → u ≈ᵢ w → v ≈ᵢ w → False := fun {u v w} r p q => r0 w (hol w R p (hor u R q r))
    have key : R⟪x, y⟫ᵢ ∨ R⟪y, x⟫ᵢ := by
      obtain ⟨w, r | r⟩ := kx
      · exact (rr x w r).elim (fun m => (cl r (re x) m).elim) (fun m => Or.inl (hor x R m r))
      · exact (rl w x r).elim (fun m => (cl r m (re x)).elim) (fun m => Or.inr (hol x R m r))
    refine key.imp (fun r u v => ⟨fun m => ?_, fun m => hol v R (sy m.1) (hor x R (sy m.2) r)⟩) (fun r u v => ⟨fun m => ?_, fun m => hol v R (sy m.1) (hor y R (sy m.2) r)⟩)
    · exact (rl u v m).elim (fun p => (rr u v m).elim (fun q => (cl m p q).elim) (fun q => ⟨p, q⟩)) (fun p => (rr u v m).elim (fun q => (l x y ⟨r, hol x R p (hor u R q m)⟩).elim) (fun q => (cl m p q).elim))
    · exact (rl u v m).elim (fun p => (rr u v m).elim (fun q => (cl m p q).elim) (fun q => (l x y ⟨hol y R p (hor u R q m), r⟩).elim)) (fun p => (rr u v m).elim (fun q => ⟨p, q⟩) (fun q => (cl m p q).elim))
  · intro h
    have sw : ∀ a b, ¬ a ≈ᵢ b → (∀ u v, R⟪u, v⟫ᵢ ↔ u ≈ᵢ a ∧ v ≈ᵢ b) → (∀ u, (∃ w, R⟪u, w⟫ᵢ ∨ R⟪w, u⟫ᵢ) ↔ u ≈ᵢ a ∨ u ≈ᵢ b) ∧ ∀ u v, ¬ (R⟪u, v⟫ᵢ ∧ R⟪v, u⟫ᵢ) := fun a b hab h =>
      ⟨fun u => ⟨fun ⟨w, r⟩ => r.imp (fun r => ((h u w).1 r).1) (fun r => ((h w u).1 r).2), fun m => m.elim (fun m => ⟨b, Or.inl ((h u b).2 ⟨m, re b⟩)⟩) (fun m => ⟨a, Or.inr ((h a u).2 ⟨re a, m⟩)⟩)⟩, fun u v r => hab (tr (sy ((h u v).1 r.1).1) ((h v u).1 r.2).2)⟩
    exact h.elim (sw x y hxy) (fun h => have k := sw y x (fun m => hxy (sy m)) h; ⟨fun u => (k.1 u).trans ⟨Or.symm, Or.symm⟩, k.2⟩)) by (
  exact fun _ => ⟨fun ⟨k, _⟩ => Or.inl fun u v r => k u ⟨v, Or.inl r⟩, fun h => have h := h.elim (fun h => h) (fun h => h); ⟨fun u ⟨v, r⟩ => r.elim (h _ _) (h _ _), fun u v r => h _ _ r.1⟩⟩)
granted q55_58 by (
  intro ⟨z, hz⟩
  obtain ⟨s, hs⟩ := class% fun u => u ≈ z
  exact ⟨s, fun c => ⟨fun ⟨z', k, l⟩ u => (l u).trans ⟨fun m => (hs u).2 ((hz u).1 ((k u).2 m)), fun m => (k u).1 ((hz u).2 ((hs u).1 m))⟩, fun l => ⟨z, hz, fun u => (l u).trans (hs u)⟩⟩, fun u v => ⟨fun m => ⟨(hs u).2 ((hz u).1 m.1), m.2.2⟩, fun m => ⟨(hz u).2 ((hs u).1 m.1), trivial, m.2⟩⟩⟩) by (
  intro ⟨z, hz⟩
  obtain ⟨e, he⟩ := class% fun _ => False
  exact ⟨e, fun c => ⟨fun ⟨_, _, l⟩ u => ⟨fun m => absurd m (l u), fun m => ((he u).1 m).elim⟩, fun l => ⟨z, hz, fun u m => (he u).1 ((l u).1 m)⟩⟩⟩)
granted q55_581 by (
  intro ⟨z, hz⟩
  obtain ⟨s, hs⟩ := class% fun u => u ≈ z
  exact ⟨s, fun c => ⟨fun ⟨z', k, l⟩ u => (l u).trans ⟨fun m => (hs u).2 ((hz u).1 ((k u).2 m)), fun m => (k u).1 ((hz u).2 ((hs u).1 m))⟩, fun l => ⟨z, hz, fun u => (l u).trans (hs u)⟩⟩, fun u v => ⟨fun m => ⟨m.1.1, (hs v).2 ((hz v).1 m.2)⟩, fun m => ⟨⟨m.1, trivial⟩, (hz v).2 ((hs v).1 m.2)⟩⟩⟩) by (
  intro ⟨z, hz⟩
  obtain ⟨e, he⟩ := class% fun _ => False
  exact ⟨e, fun c => ⟨fun ⟨_, _, l⟩ u => ⟨fun m => absurd m (l u), fun m => ((he u).1 m).elim⟩, fun l => ⟨z, hz, fun u m => (he u).1 ((l u).1 m)⟩⟩⟩)
granted q55_582 q55_583 by (
  intro ⟨⟨z, hz⟩, w, hw⟩
  obtain ⟨s, hs⟩ := class% fun u => u ≈ z
  obtain ⟨t, ht⟩ := class% fun u => u ≈ w
  exact ⟨s, fun c => ⟨fun ⟨z', k, l⟩ u => (l u).trans ⟨fun m => (hs u).2 ((hz u).1 ((k u).2 m)), fun m => (k u).1 ((hz u).2 ((hs u).1 m))⟩, fun l => ⟨z, hz, fun u => (l u).trans (hs u)⟩⟩, t, fun c => ⟨fun ⟨z', k, l⟩ u => (l u).trans ⟨fun m => (ht u).2 ((hw u).1 ((k u).2 m)), fun m => (k u).1 ((hw u).2 ((ht u).1 m))⟩, fun l => ⟨w, hw, fun u => (l u).trans (ht u)⟩⟩, fun u v => ⟨fun m => ⟨(hs u).2 ((hz u).1 m.1.1), (ht v).2 ((hw v).1 m.2)⟩, fun m => ⟨⟨(hz u).2 ((hs u).1 m.1), trivial, trivial⟩, (hw v).2 ((ht v).1 m.2)⟩⟩⟩) by (
  intro ⟨⟨z, hz⟩, w, hw⟩
  obtain ⟨e, he⟩ := class% fun _ => False
  exact ⟨e, fun c => ⟨fun ⟨_, _, l⟩ u => ⟨fun m => absurd m (l u), fun m => ((he u).1 m).elim⟩, fun l => ⟨z, hz, fun u m => (he u).1 ((l u).1 m)⟩⟩, e, fun c => ⟨fun ⟨_, _, l⟩ u => ⟨fun m => absurd m (l u), fun m => ((he u).1 m).elim⟩, fun l => ⟨w, hw, fun u m => (he u).1 ((l u).1 m)⟩⟩, fun u _ m => (he u).1 m.1⟩)
granted q55_61 by (
  intro ⟨⟨a, ha⟩, b, hb⟩
  obtain ⟨s, hs⟩ := class% fun u => u ≈ a
  obtain ⟨t, ht⟩ := class% fun u => u ≈ b
  obtain ⟨Z, hZ⟩ := rel% fun p q => R⟪p, z⟫ ∧ T⟪q, w⟫
  obtain ⟨Y, hY⟩ := rel% fun p q => p ≈ z ∧ T⟪q, w⟫
  facts
  have L : ∀ A : Relᵢ, ∀ B : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ B⟪x, q⟫ᵢ) → (∀ p q, B⟪p, q⟫ᵢ ↔ (p ≈ᵢ z ∧ True) ∧ T⟪q, w⟫ᵢ) → ∀ p q, A⟪p, q⟫ᵢ ↔ Z⟪p, q⟫ᵢ := fun A B h k p q => (h p q).trans ⟨fun ⟨x, r, m⟩ => (hZ p q).2 ⟨hor p R ((k x q).1 m).1.1 r, ((k x q).1 m).2⟩, fun m => ⟨z, ((hZ p q).1 m).1, (k z q).2 ⟨⟨re z, trivial⟩, ((hZ p q).1 m).2⟩⟩⟩
  have hY' : ∀ p q, Y⟪p, q⟫ᵢ ↔ (p ≈ᵢ z ∧ True) ∧ T⟪q, w⟫ᵢ := fun p q => (hY p q).trans ⟨fun m => ⟨⟨m.1, trivial⟩, m.2⟩, fun m => ⟨m.1.1, m.2⟩⟩
  have D : ∀ A : Relᵢ, (∃ B : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ B⟪x, q⟫ᵢ) ∧ ∀ p q, B⟪p, q⟫ᵢ ↔ (p ≈ᵢ z ∧ True) ∧ T⟪q, w⟫ᵢ) ↔ ∀ p q, A⟪p, q⟫ᵢ ↔ Z⟪p, q⟫ᵢ := fun A => ⟨fun ⟨B, h, k⟩ => L A B h k, fun l => ⟨Y, fun p q => (l p q).trans ⟨fun m => ⟨z, ((hZ p q).1 m).1, (hY z q).2 ⟨re z, ((hZ p q).1 m).2⟩⟩, fun ⟨x, r, m⟩ => (hZ p q).2 ⟨hor p R ((hY x q).1 m).1 r, ((hY x q).1 m).2⟩⟩, hY'⟩⟩
  exact ⟨Z, D, s, fun c => ⟨fun ⟨z', k, l⟩ u => (l u).trans ⟨fun m => (hs u).2 ((ha u).1 ((k u).2 m)), fun m => (k u).1 ((ha u).2 ((hs u).1 m))⟩, fun l => ⟨a, ha, fun u => (l u).trans (hs u)⟩⟩, t, fun c => ⟨fun ⟨z', k, l⟩ u => (l u).trans ⟨fun m => (ht u).2 ((hb u).1 ((k u).2 m)), fun m => (k u).1 ((hb u).2 ((ht u).1 m))⟩, fun l => ⟨b, hb, fun u => (l u).trans (ht u)⟩⟩, fun u v => ⟨fun m => ⟨(hs u).2 ((ha u).1 ((hZ u v).1 m).1), (ht v).2 ((hb v).1 ((hZ u v).1 m).2)⟩, fun m => (hZ u v).2 ⟨(ha u).2 ((hs u).1 m.1), (hb v).2 ((ht v).1 m.2)⟩⟩⟩) by (
  intro ⟨⟨a, ha⟩, b, hb⟩
  obtain ⟨e, he⟩ := class% fun _ => False
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  exact ⟨n, fun X => ⟨fun ⟨B, h, k⟩ p q => (h p q).trans ⟨fun ⟨x, _, m⟩ => absurd m (k x q), fun m => ((hn p q).1 m).elim⟩, fun l => ⟨n, fun p q => (l p q).trans ⟨fun m => ((hn p q).1 m).elim, fun ⟨x, _, m⟩ => ((hn x q).1 m).elim⟩, fun p q => (hn p q).1⟩⟩, e, fun c => ⟨fun ⟨_, _, l⟩ u => ⟨fun m => absurd m (l u), fun m => ((he u).1 m).elim⟩, fun l => ⟨a, ha, fun u m => (he u).1 ((l u).1 m)⟩⟩, e, fun c => ⟨fun ⟨_, _, l⟩ u => ⟨fun m => absurd m (l u), fun m => ((he u).1 m).elim⟩, fun l => ⟨b, hb, fun u m => (he u).1 ((l u).1 m)⟩⟩, fun u v => ⟨fun m => ((hn u v).1 m).elim, fun m => ((he u).1 m.1).elim⟩⟩)
granted q55_63 by (
  have core : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → ∀ B : Relᵢ, ∀ u v s t, P⟪u, s⟫ᵢ → B⟪s, t⟫ᵢ → Q⟪t, v⟫ᵢ → ∃ s t, R⟪u, s⟫ᵢ ∧ B⟪s, t⟫ᵢ ∧ T⟪t, v⟫ᵢ := by
    intro P Q R T h B u v s t a b c
    obtain ⟨X, hX⟩ := rel% fun p q => ∃ x, B⟪p, x⟫ ∧ Q⟪x, q⟫
    obtain ⟨A, hA⟩ := rel% fun p q => ∃ x, P⟪p, x⟫ ∧ X⟪x, q⟫
    obtain ⟨Y, h1, h2⟩ := (h A B).1 ⟨X, hA, hX⟩
    obtain ⟨s', r, m⟩ := (h1 u v).1 ((hA u v).2 ⟨s, a, (hX s v).2 ⟨t, b, c⟩⟩)
    obtain ⟨t', b', c'⟩ := (h2 s' v).1 m
    exact ⟨s', t', r, b', c'⟩
  have left : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, Q⟪a, b⟫ᵢ) → ∀ u v, P⟪u, v⟫ᵢ → R⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, q⟩ u v p
    obtain ⟨B, hB⟩ := rel% fun s _ => ¬ R⟪u, s⟫
    exact Classical.byContradiction fun n => have ⟨s, t, r, m, _⟩ := core P Q R T h B u b v a p ((hB v a).2 n) q; (hB s t).1 m r
  have right : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, P⟪a, b⟫ᵢ) → ∀ u v, Q⟪u, v⟫ᵢ → T⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, p⟩ u v q
    obtain ⟨B, hB⟩ := rel% fun _ t => ¬ T⟪t, v⟫
    exact Classical.byContradiction fun n => have ⟨s, t, _, m, r⟩ := core P Q R T h B a v b u p ((hB b u).2 n) q; (hB s t).1 m r
  exact fun ⟨⟨a, b, q, t⟩, h⟩ u v => ⟨left P Q R T h ⟨a, b, q⟩ u v, left R T P Q (fun A B => (h A B).symm) ⟨a, b, t⟩ u v⟩) by (
  have core : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → ∀ B : Relᵢ, ∀ u v s t, P⟪u, s⟫ᵢ → B⟪s, t⟫ᵢ → Q⟪t, v⟫ᵢ → ∃ s t, R⟪u, s⟫ᵢ ∧ B⟪s, t⟫ᵢ ∧ T⟪t, v⟫ᵢ := by
    intro P Q R T h B u v s t a b c
    obtain ⟨X, hX⟩ := rel% fun p q => ∃ x, B⟪p, x⟫ ∧ Q⟪x, q⟫
    obtain ⟨A, hA⟩ := rel% fun p q => ∃ x, P⟪p, x⟫ ∧ X⟪x, q⟫
    obtain ⟨Y, h1, h2⟩ := (h A B).1 ⟨X, hA, hX⟩
    obtain ⟨s', r, m⟩ := (h1 u v).1 ((hA u v).2 ⟨s, a, (hX s v).2 ⟨t, b, c⟩⟩)
    obtain ⟨t', b', c'⟩ := (h2 s' v).1 m
    exact ⟨s', t', r, b', c'⟩
  have left : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, Q⟪a, b⟫ᵢ) → ∀ u v, P⟪u, v⟫ᵢ → R⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, q⟩ u v p
    obtain ⟨B, hB⟩ := rel% fun s _ => ¬ R⟪u, s⟫
    exact Classical.byContradiction fun n => have ⟨s, t, r, m, _⟩ := core P Q R T h B u b v a p ((hB v a).2 n) q; (hB s t).1 m r
  have right : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, P⟪a, b⟫ᵢ) → ∀ u v, Q⟪u, v⟫ᵢ → T⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, p⟩ u v q
    obtain ⟨B, hB⟩ := rel% fun _ t => ¬ T⟪t, v⟫
    exact Classical.byContradiction fun n => have ⟨s, t, _, m, r⟩ := core P Q R T h B a v b u p ((hB b u).2 n) q; (hB s t).1 m r
  exact fun ⟨⟨a, b, q, t⟩, h⟩ u v => ⟨left P Q R T h ⟨a, b, q⟩ u v, left R T P Q (fun A B => (h A B).symm) ⟨a, b, t⟩ u v⟩)
granted q55_631 by (
  have core : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → ∀ B : Relᵢ, ∀ u v s t, P⟪u, s⟫ᵢ → B⟪s, t⟫ᵢ → Q⟪t, v⟫ᵢ → ∃ s t, R⟪u, s⟫ᵢ ∧ B⟪s, t⟫ᵢ ∧ T⟪t, v⟫ᵢ := by
    intro P Q R T h B u v s t a b c
    obtain ⟨X, hX⟩ := rel% fun p q => ∃ x, B⟪p, x⟫ ∧ Q⟪x, q⟫
    obtain ⟨A, hA⟩ := rel% fun p q => ∃ x, P⟪p, x⟫ ∧ X⟪x, q⟫
    obtain ⟨Y, h1, h2⟩ := (h A B).1 ⟨X, hA, hX⟩
    obtain ⟨s', r, m⟩ := (h1 u v).1 ((hA u v).2 ⟨s, a, (hX s v).2 ⟨t, b, c⟩⟩)
    obtain ⟨t', b', c'⟩ := (h2 s' v).1 m
    exact ⟨s', t', r, b', c'⟩
  have left : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, Q⟪a, b⟫ᵢ) → ∀ u v, P⟪u, v⟫ᵢ → R⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, q⟩ u v p
    obtain ⟨B, hB⟩ := rel% fun s _ => ¬ R⟪u, s⟫
    exact Classical.byContradiction fun n => have ⟨s, t, r, m, _⟩ := core P Q R T h B u b v a p ((hB v a).2 n) q; (hB s t).1 m r
  have right : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, P⟪a, b⟫ᵢ) → ∀ u v, Q⟪u, v⟫ᵢ → T⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, p⟩ u v q
    obtain ⟨B, hB⟩ := rel% fun _ t => ¬ T⟪t, v⟫
    exact Classical.byContradiction fun n => have ⟨s, t, _, m, r⟩ := core P Q R T h B a v b u p ((hB b u).2 n) q; (hB s t).1 m r
  exact fun ⟨⟨a, b, p, r⟩, h⟩ u v => ⟨right P Q R T h ⟨a, b, p⟩ u v, right R T P Q (fun A B => (h A B).symm) ⟨a, b, r⟩ u v⟩) by (
  have core : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → ∀ B : Relᵢ, ∀ u v s t, P⟪u, s⟫ᵢ → B⟪s, t⟫ᵢ → Q⟪t, v⟫ᵢ → ∃ s t, R⟪u, s⟫ᵢ ∧ B⟪s, t⟫ᵢ ∧ T⟪t, v⟫ᵢ := by
    intro P Q R T h B u v s t a b c
    obtain ⟨X, hX⟩ := rel% fun p q => ∃ x, B⟪p, x⟫ ∧ Q⟪x, q⟫
    obtain ⟨A, hA⟩ := rel% fun p q => ∃ x, P⟪p, x⟫ ∧ X⟪x, q⟫
    obtain ⟨Y, h1, h2⟩ := (h A B).1 ⟨X, hA, hX⟩
    obtain ⟨s', r, m⟩ := (h1 u v).1 ((hA u v).2 ⟨s, a, (hX s v).2 ⟨t, b, c⟩⟩)
    obtain ⟨t', b', c'⟩ := (h2 s' v).1 m
    exact ⟨s', t', r, b', c'⟩
  have left : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, Q⟪a, b⟫ᵢ) → ∀ u v, P⟪u, v⟫ᵢ → R⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, q⟩ u v p
    obtain ⟨B, hB⟩ := rel% fun s _ => ¬ R⟪u, s⟫
    exact Classical.byContradiction fun n => have ⟨s, t, r, m, _⟩ := core P Q R T h B u b v a p ((hB v a).2 n) q; (hB s t).1 m r
  have right : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, P⟪a, b⟫ᵢ) → ∀ u v, Q⟪u, v⟫ᵢ → T⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, p⟩ u v q
    obtain ⟨B, hB⟩ := rel% fun _ t => ¬ T⟪t, v⟫
    exact Classical.byContradiction fun n => have ⟨s, t, _, m, r⟩ := core P Q R T h B a v b u p ((hB b u).2 n) q; (hB s t).1 m r
  exact fun ⟨⟨a, b, p, r⟩, h⟩ u v => ⟨right P Q R T h ⟨a, b, p⟩ u v, right R T P Q (fun A B => (h A B).symm) ⟨a, b, r⟩ u v⟩)
granted q55_632 by (
  have core : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → ∀ B : Relᵢ, ∀ u v s t, P⟪u, s⟫ᵢ → B⟪s, t⟫ᵢ → Q⟪t, v⟫ᵢ → ∃ s t, R⟪u, s⟫ᵢ ∧ B⟪s, t⟫ᵢ ∧ T⟪t, v⟫ᵢ := by
    intro P Q R T h B u v s t a b c
    obtain ⟨X, hX⟩ := rel% fun p q => ∃ x, B⟪p, x⟫ ∧ Q⟪x, q⟫
    obtain ⟨A, hA⟩ := rel% fun p q => ∃ x, P⟪p, x⟫ ∧ X⟪x, q⟫
    obtain ⟨Y, h1, h2⟩ := (h A B).1 ⟨X, hA, hX⟩
    obtain ⟨s', r, m⟩ := (h1 u v).1 ((hA u v).2 ⟨s, a, (hX s v).2 ⟨t, b, c⟩⟩)
    obtain ⟨t', b', c'⟩ := (h2 s' v).1 m
    exact ⟨s', t', r, b', c'⟩
  have left : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, Q⟪a, b⟫ᵢ) → ∀ u v, P⟪u, v⟫ᵢ → R⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, q⟩ u v p
    obtain ⟨B, hB⟩ := rel% fun s _ => ¬ R⟪u, s⟫
    exact Classical.byContradiction fun n => have ⟨s, t, r, m, _⟩ := core P Q R T h B u b v a p ((hB v a).2 n) q; (hB s t).1 m r
  have right : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, P⟪a, b⟫ᵢ) → ∀ u v, Q⟪u, v⟫ᵢ → T⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, p⟩ u v q
    obtain ⟨B, hB⟩ := rel% fun _ t => ¬ T⟪t, v⟫
    exact Classical.byContradiction fun n => have ⟨s, t, _, m, r⟩ := core P Q R T h B a v b u p ((hB b u).2 n) q; (hB s t).1 m r
  exact fun ⟨⟨h, a, b, p⟩, c, d, q⟩ => ⟨⟨a, b, p, left P Q R T h ⟨c, d, q⟩ a b p⟩, c, d, q, right P Q R T h ⟨a, b, p⟩ c d q⟩) by (
  have core : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → ∀ B : Relᵢ, ∀ u v s t, P⟪u, s⟫ᵢ → B⟪s, t⟫ᵢ → Q⟪t, v⟫ᵢ → ∃ s t, R⟪u, s⟫ᵢ ∧ B⟪s, t⟫ᵢ ∧ T⟪t, v⟫ᵢ := by
    intro P Q R T h B u v s t a b c
    obtain ⟨X, hX⟩ := rel% fun p q => ∃ x, B⟪p, x⟫ ∧ Q⟪x, q⟫
    obtain ⟨A, hA⟩ := rel% fun p q => ∃ x, P⟪p, x⟫ ∧ X⟪x, q⟫
    obtain ⟨Y, h1, h2⟩ := (h A B).1 ⟨X, hA, hX⟩
    obtain ⟨s', r, m⟩ := (h1 u v).1 ((hA u v).2 ⟨s, a, (hX s v).2 ⟨t, b, c⟩⟩)
    obtain ⟨t', b', c'⟩ := (h2 s' v).1 m
    exact ⟨s', t', r, b', c'⟩
  have left : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, Q⟪a, b⟫ᵢ) → ∀ u v, P⟪u, v⟫ᵢ → R⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, q⟩ u v p
    obtain ⟨B, hB⟩ := rel% fun s _ => ¬ R⟪u, s⟫
    exact Classical.byContradiction fun n => have ⟨s, t, r, m, _⟩ := core P Q R T h B u b v a p ((hB v a).2 n) q; (hB s t).1 m r
  have right : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, P⟪a, b⟫ᵢ) → ∀ u v, Q⟪u, v⟫ᵢ → T⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, p⟩ u v q
    obtain ⟨B, hB⟩ := rel% fun _ t => ¬ T⟪t, v⟫
    exact Classical.byContradiction fun n => have ⟨s, t, _, m, r⟩ := core P Q R T h B a v b u p ((hB b u).2 n) q; (hB s t).1 m r
  exact fun ⟨⟨h, a, b, p⟩, c, d, q⟩ => ⟨⟨a, b, p, left P Q R T h ⟨c, d, q⟩ a b p⟩, c, d, q, right P Q R T h ⟨a, b, p⟩ c d q⟩)
granted q55_64 by (
  have core : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → ∀ B : Relᵢ, ∀ u v s t, P⟪u, s⟫ᵢ → B⟪s, t⟫ᵢ → Q⟪t, v⟫ᵢ → ∃ s t, R⟪u, s⟫ᵢ ∧ B⟪s, t⟫ᵢ ∧ T⟪t, v⟫ᵢ := by
    intro P Q R T h B u v s t a b c
    obtain ⟨X, hX⟩ := rel% fun p q => ∃ x, B⟪p, x⟫ ∧ Q⟪x, q⟫
    obtain ⟨A, hA⟩ := rel% fun p q => ∃ x, P⟪p, x⟫ ∧ X⟪x, q⟫
    obtain ⟨Y, h1, h2⟩ := (h A B).1 ⟨X, hA, hX⟩
    obtain ⟨s', r, m⟩ := (h1 u v).1 ((hA u v).2 ⟨s, a, (hX s v).2 ⟨t, b, c⟩⟩)
    obtain ⟨t', b', c'⟩ := (h2 s' v).1 m
    exact ⟨s', t', r, b', c'⟩
  have left : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, Q⟪a, b⟫ᵢ) → ∀ u v, P⟪u, v⟫ᵢ → R⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, q⟩ u v p
    obtain ⟨B, hB⟩ := rel% fun s _ => ¬ R⟪u, s⟫
    exact Classical.byContradiction fun n => have ⟨s, t, r, m, _⟩ := core P Q R T h B u b v a p ((hB v a).2 n) q; (hB s t).1 m r
  have right : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, P⟪a, b⟫ᵢ) → ∀ u v, Q⟪u, v⟫ᵢ → T⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, p⟩ u v q
    obtain ⟨B, hB⟩ := rel% fun _ t => ¬ T⟪t, v⟫
    exact Classical.byContradiction fun n => have ⟨s, t, _, m, r⟩ := core P Q R T h B a v b u p ((hB b u).2 n) q; (hB s t).1 m r
  intro e
  constructor
  · intro h
    have h' := fun A B => (h A B).symm
    rcases e with ⟨p, q⟩ | ⟨r, t⟩
    · have a := left P Q R T h q
      have b := right P Q R T h p
      exact ⟨fun u v => ⟨a u v, left R T P Q h' (have ⟨c, d, q⟩ := q; ⟨c, d, b c d q⟩) u v⟩, fun u v => ⟨b u v, right R T P Q h' (have ⟨c, d, p⟩ := p; ⟨c, d, a c d p⟩) u v⟩⟩
    · have a := left R T P Q h' t
      have b := right R T P Q h' r
      exact ⟨fun u v => ⟨left P Q R T h (have ⟨c, d, q⟩ := t; ⟨c, d, b c d q⟩) u v, a u v⟩, fun u v => ⟨right P Q R T h (have ⟨c, d, p⟩ := r; ⟨c, d, a c d p⟩) u v, b u v⟩⟩
  · exact fun ⟨k, l⟩ A B => ⟨fun ⟨X, h1, h2⟩ => ⟨X, fun u v => (h1 u v).trans ⟨fun ⟨s, p, m⟩ => ⟨s, (k u s).1 p, m⟩, fun ⟨s, p, m⟩ => ⟨s, (k u s).2 p, m⟩⟩, fun u v => (h2 u v).trans ⟨fun ⟨s, m, p⟩ => ⟨s, m, (l s v).1 p⟩, fun ⟨s, m, p⟩ => ⟨s, m, (l s v).2 p⟩⟩⟩, fun ⟨X, h1, h2⟩ => ⟨X, fun u v => (h1 u v).trans ⟨fun ⟨s, p, m⟩ => ⟨s, (k u s).2 p, m⟩, fun ⟨s, p, m⟩ => ⟨s, (k u s).1 p, m⟩⟩, fun u v => (h2 u v).trans ⟨fun ⟨s, m, p⟩ => ⟨s, m, (l s v).2 p⟩, fun ⟨s, m, p⟩ => ⟨s, m, (l s v).1 p⟩⟩⟩⟩) by (
  have core : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → ∀ B : Relᵢ, ∀ u v s t, P⟪u, s⟫ᵢ → B⟪s, t⟫ᵢ → Q⟪t, v⟫ᵢ → ∃ s t, R⟪u, s⟫ᵢ ∧ B⟪s, t⟫ᵢ ∧ T⟪t, v⟫ᵢ := by
    intro P Q R T h B u v s t a b c
    obtain ⟨X, hX⟩ := rel% fun p q => ∃ x, B⟪p, x⟫ ∧ Q⟪x, q⟫
    obtain ⟨A, hA⟩ := rel% fun p q => ∃ x, P⟪p, x⟫ ∧ X⟪x, q⟫
    obtain ⟨Y, h1, h2⟩ := (h A B).1 ⟨X, hA, hX⟩
    obtain ⟨s', r, m⟩ := (h1 u v).1 ((hA u v).2 ⟨s, a, (hX s v).2 ⟨t, b, c⟩⟩)
    obtain ⟨t', b', c'⟩ := (h2 s' v).1 m
    exact ⟨s', t', r, b', c'⟩
  have left : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, Q⟪a, b⟫ᵢ) → ∀ u v, P⟪u, v⟫ᵢ → R⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, q⟩ u v p
    obtain ⟨B, hB⟩ := rel% fun s _ => ¬ R⟪u, s⟫
    exact Classical.byContradiction fun n => have ⟨s, t, r, m, _⟩ := core P Q R T h B u b v a p ((hB v a).2 n) q; (hB s t).1 m r
  have right : ∀ P Q R T : Relᵢ, (∀ A B : Relᵢ, (∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ Q⟪x, q⟫ᵢ) ↔ ∃ X : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ X⟪x, q⟫ᵢ) ∧ ∀ p q, X⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ T⟪x, q⟫ᵢ) → (∃ a b, P⟪a, b⟫ᵢ) → ∀ u v, Q⟪u, v⟫ᵢ → T⟪u, v⟫ᵢ := by
    intro P Q R T h ⟨a, b, p⟩ u v q
    obtain ⟨B, hB⟩ := rel% fun _ t => ¬ T⟪t, v⟫
    exact Classical.byContradiction fun n => have ⟨s, t, _, m, r⟩ := core P Q R T h B a v b u p ((hB b u).2 n) q; (hB s t).1 m r
  intro e
  constructor
  · intro h
    have h' := fun A B => (h A B).symm
    rcases e with ⟨p, q⟩ | ⟨r, t⟩
    · have a := left P Q R T h q
      have b := right P Q R T h p
      exact ⟨fun u v => ⟨a u v, left R T P Q h' (have ⟨c, d, q⟩ := q; ⟨c, d, b c d q⟩) u v⟩, fun u v => ⟨b u v, right R T P Q h' (have ⟨c, d, p⟩ := p; ⟨c, d, a c d p⟩) u v⟩⟩
    · have a := left R T P Q h' t
      have b := right R T P Q h' r
      exact ⟨fun u v => ⟨left P Q R T h (have ⟨c, d, q⟩ := t; ⟨c, d, b c d q⟩) u v, a u v⟩, fun u v => ⟨right P Q R T h (have ⟨c, d, p⟩ := r; ⟨c, d, a c d p⟩) u v, b u v⟩⟩
  · exact fun ⟨k, l⟩ A B => ⟨fun ⟨X, h1, h2⟩ => ⟨X, fun u v => (h1 u v).trans ⟨fun ⟨s, p, m⟩ => ⟨s, (k u s).1 p, m⟩, fun ⟨s, p, m⟩ => ⟨s, (k u s).2 p, m⟩⟩, fun u v => (h2 u v).trans ⟨fun ⟨s, m, p⟩ => ⟨s, m, (l s v).1 p⟩, fun ⟨s, m, p⟩ => ⟨s, m, (l s v).2 p⟩⟩⟩, fun ⟨X, h1, h2⟩ => ⟨X, fun u v => (h1 u v).trans ⟨fun ⟨s, p, m⟩ => ⟨s, (k u s).2 p, m⟩, fun ⟨s, p, m⟩ => ⟨s, (k u s).1 p, m⟩⟩, fun u v => (h2 u v).trans ⟨fun ⟨s, m, p⟩ => ⟨s, m, (l s v).2 p⟩, fun ⟨s, m, p⟩ => ⟨s, m, (l s v).1 p⟩⟩⟩⟩)

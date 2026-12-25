import PM.WithoutRed.FoProofs
/-!
  # ✱50 without the axiom of reducibility: what is granted

  Each proposition of ✱50 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_50_n`. No premiss on
  identity is made. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q50_17 q50_21 q50_22 q50_23 q50_33 q50_44 q50_45 q50_46 q50_5 q50_51 q50_53 q50_54 q50_57 q50_58
granted q50_34 by (obtain ⟨e, he⟩ := class% fun _ => False; obtain ⟨s, hs⟩ := class% fun _ => True; exact ⟨s, e, fun h => (he y).1 ((h y).1 ((hs y).2 trivial))⟩) by (obtain ⟨e, he⟩ := class% fun _ => False; obtain ⟨s, hs⟩ := class% fun _ => True; exact ⟨s, e, fun h => (he y).1 ((h y).1 ((hs y).2 trivial))⟩)
granted q50_35 by (obtain ⟨e, he⟩ := rel% fun _ _ => False; obtain ⟨s, hs⟩ := rel% fun _ _ => True; exact ⟨s, e, fun h => (he x y).1 ((h x y).1 ((hs x y).2 trivial))⟩) by (obtain ⟨e, he⟩ := rel% fun _ _ => False; obtain ⟨s, hs⟩ := rel% fun _ _ => True; exact ⟨s, e, fun h => (he x y).1 ((h x y).1 ((hs x y).2 trivial))⟩)
granted q50_76 by (
  have K : ∀ P R : Relᵢ, (∀ A B : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ B⟪x, q⟫ᵢ) ↔ ∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ B⟪x, q⟫ᵢ) → ∀ u v, P⟪u, v⟫ᵢ → R⟪u, v⟫ᵢ := by
    intro P R h u v k
    obtain ⟨W, hW⟩ := rel% fun s _ => ¬ R⟪u, s⟫ᵢ
    obtain ⟨A, hU⟩ := rel% fun p q => ∃ s, P⟪p, s⟫ᵢ ∧ W⟪s, q⟫ᵢ
    exact Classical.byContradiction fun n => have ⟨s, a, b⟩ := ((h A W).1 hU u v).1 ((hU u v).2 ⟨v, k, (hW v v).2 n⟩); (hW s v).1 b a
  exact ⟨fun h u v => ⟨K P R h u v, K R P (fun A B => (h A B).symm) u v⟩, fun h A B => ⟨fun k p q => (k p q).trans ⟨fun ⟨x, a, b⟩ => ⟨x, (h p x).1 a, b⟩, fun ⟨x, a, b⟩ => ⟨x, (h p x).2 a, b⟩⟩, fun k p q => (k p q).trans ⟨fun ⟨x, a, b⟩ => ⟨x, (h p x).2 a, b⟩, fun ⟨x, a, b⟩ => ⟨x, (h p x).1 a, b⟩⟩⟩⟩) by (
  have K : ∀ P R : Relᵢ, (∀ A B : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, P⟪p, x⟫ᵢ ∧ B⟪x, q⟫ᵢ) ↔ ∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, R⟪p, x⟫ᵢ ∧ B⟪x, q⟫ᵢ) → ∀ u v, P⟪u, v⟫ᵢ → R⟪u, v⟫ᵢ := by
    intro P R h u v k
    obtain ⟨W, hW⟩ := rel% fun s _ => ¬ R⟪u, s⟫ᵢ
    obtain ⟨A, hU⟩ := rel% fun p q => ∃ s, P⟪p, s⟫ᵢ ∧ W⟪s, q⟫ᵢ
    exact Classical.byContradiction fun n => have ⟨s, a, b⟩ := ((h A W).1 hU u v).1 ((hU u v).2 ⟨v, k, (hW v v).2 n⟩); (hW s v).1 b a
  exact ⟨fun h u v => ⟨K P R h u v, K R P (fun A B => (h A B).symm) u v⟩, fun h A B => ⟨fun k p q => (k p q).trans ⟨fun ⟨x, a, b⟩ => ⟨x, (h p x).1 a, b⟩, fun ⟨x, a, b⟩ => ⟨x, (h p x).2 a, b⟩⟩, fun k p q => (k p q).trans ⟨fun ⟨x, a, b⟩ => ⟨x, (h p x).2 a, b⟩, fun ⟨x, a, b⟩ => ⟨x, (h p x).1 a, b⟩⟩⟩⟩)
granted q50_761 by (
  have K : ∀ P R : Relᵢ, (∀ A B : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ P⟪x, q⟫ᵢ) ↔ ∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ R⟪x, q⟫ᵢ) → ∀ u v, P⟪u, v⟫ᵢ → R⟪u, v⟫ᵢ := by
    intro P R h u v k
    obtain ⟨W, hW⟩ := rel% fun _ s => ¬ R⟪s, v⟫ᵢ
    obtain ⟨A, hU⟩ := rel% fun p q => ∃ s, W⟪p, s⟫ᵢ ∧ P⟪s, q⟫ᵢ
    exact Classical.byContradiction fun n => have ⟨s, a, b⟩ := ((h A W).1 hU u v).1 ((hU u v).2 ⟨u, (hW u u).2 n, k⟩); (hW u s).1 a b
  exact ⟨fun h u v => ⟨K P R h u v, K R P (fun A B => (h A B).symm) u v⟩, fun h A B => ⟨fun k p q => (k p q).trans ⟨fun ⟨x, a, b⟩ => ⟨x, a, (h x q).1 b⟩, fun ⟨x, a, b⟩ => ⟨x, a, (h x q).2 b⟩⟩, fun k p q => (k p q).trans ⟨fun ⟨x, a, b⟩ => ⟨x, a, (h x q).2 b⟩, fun ⟨x, a, b⟩ => ⟨x, a, (h x q).1 b⟩⟩⟩⟩) by (
  have K : ∀ P R : Relᵢ, (∀ A B : Relᵢ, (∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ P⟪x, q⟫ᵢ) ↔ ∀ p q, A⟪p, q⟫ᵢ ↔ ∃ x, B⟪p, x⟫ᵢ ∧ R⟪x, q⟫ᵢ) → ∀ u v, P⟪u, v⟫ᵢ → R⟪u, v⟫ᵢ := by
    intro P R h u v k
    obtain ⟨W, hW⟩ := rel% fun _ s => ¬ R⟪s, v⟫ᵢ
    obtain ⟨A, hU⟩ := rel% fun p q => ∃ s, W⟪p, s⟫ᵢ ∧ P⟪s, q⟫ᵢ
    exact Classical.byContradiction fun n => have ⟨s, a, b⟩ := ((h A W).1 hU u v).1 ((hU u v).2 ⟨u, (hW u u).2 n, k⟩); (hW u s).1 a b
  exact ⟨fun h u v => ⟨K P R h u v, K R P (fun A B => (h A B).symm) u v⟩, fun h A B => ⟨fun k p q => (k p q).trans ⟨fun ⟨x, a, b⟩ => ⟨x, a, (h x q).1 b⟩, fun ⟨x, a, b⟩ => ⟨x, a, (h x q).2 b⟩⟩, fun k p q => (k p q).trans ⟨fun ⟨x, a, b⟩ => ⟨x, a, (h x q).2 b⟩, fun ⟨x, a, b⟩ => ⟨x, a, (h x q).1 b⟩⟩⟩⟩)

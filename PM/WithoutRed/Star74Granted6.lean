import PM.WithoutRed.Principles
import PM.Star74
/-!
  # ✱74 without the axiom of reducibility: what is granted: ✱74·774 to ✱74·833

  Each proposition of ✱74 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_74_n`. No premiss on identity, on sums or on
  products is made. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q74_8 q74_801 q74_82 q74_821 q74_822 q74_823 q74_83 q74_831 q74_832 q74_833
granted q74_774 by (
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, X⟪u, x⟫ᵢ ∧ R⟪v, x⟫ᵢ
  facts
  intro ⟨g, e⟩
  have key : ∀ X Y : Relᵢ, (∀ u v, (∃ x, X⟪u, x⟫ᵢ ∧ R⟪v, x⟫ᵢ) → ∃ x, Y⟪u, x⟫ᵢ ∧ R⟪v, x⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y h a b p
    obtain ⟨t, ht⟩ := e b
    have r := (ht t).2 (re t)
    obtain ⟨b', p', r'⟩ := h a t ⟨b, p, r⟩
    exact hor a Y (g t b' b r' r) p'
  exact ⟨fun X => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h a b).trans (hZ a b).symm, fun h a b => (h a b).trans (hZ a b)⟩⟩,
    fun Z X Y hX hY a b => ⟨key X Y (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩) by (
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, X⟪u, x⟫ᵢ ∧ R⟪v, x⟫ᵢ
  obtain ⟨re, _⟩ := PM.WithoutRed.Sem.equivalence ‹PM.WithoutRed.Good _›
  intro ⟨g, e⟩
  have key : ∀ X Y : Relᵢ, (∀ u v, (∃ x, X⟪u, x⟫ᵢ ∧ R⟪v, x⟫ᵢ) → ∃ x, Y⟪u, x⟫ᵢ ∧ R⟪v, x⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y h a b p
    obtain ⟨t, ht⟩ := e b
    have r := (ht t).2 (re t)
    exact (g t b r).elim
  exact ⟨fun X => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h a b).trans (hZ a b).symm, fun h a b => (h a b).trans (hZ a b)⟩⟩,
    fun Z X Y hX hY a b => ⟨key X Y (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩)

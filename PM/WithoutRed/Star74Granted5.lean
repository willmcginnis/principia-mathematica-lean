import PM.WithoutRed.Principles
import PM.Star74
/-!
  # ✱74 without the axiom of reducibility: what is granted: ✱74·72 to ✱74·772

  Each proposition of ✱74 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_74_n`. No premiss on identity, on sums or on
  products is made. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q74_72 by (
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, X⟪u, x⟫ᵢ ∧ Q⟪x, v⟫ᵢ
  facts
  intro ⟨f, d⟩
  have key : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → (∀ u v, (∃ x, X⟪u, x⟫ᵢ ∧ Q⟪x, v⟫ᵢ) → ∃ x, Y⟪u, x⟫ᵢ ∧ Q⟪x, v⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y k l h a b p
    obtain ⟨w, q⟩ := d X k b ⟨a, p⟩
    obtain ⟨b', p', q'⟩ := h a w ⟨b, p, q⟩
    exact hor a Y (f w b' b q' q) p'
  refine (fun ab c => ⟨ab, c⟩) ?_ ?_
  · exact ⟨fun X k => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h.1 a b).trans (hZ a b).symm, fun h => ⟨fun a b => (h a b).trans (hZ a b), k⟩⟩⟩,
    fun Z X Y ⟨hX, k⟩ ⟨hY, l⟩ a b => ⟨key X Y k l (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X l k (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩
  · exact fun U => ⟨fun ⟨X, k, h⟩ => ⟨X, h, k⟩, fun ⟨X, h, k⟩ => ⟨X, k, h⟩⟩) by (
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, X⟪u, x⟫ᵢ ∧ Q⟪x, v⟫ᵢ
  intro ⟨f, d⟩
  have key : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → (∀ u v, (∃ x, X⟪u, x⟫ᵢ ∧ Q⟪x, v⟫ᵢ) → ∃ x, Y⟪u, x⟫ᵢ ∧ Q⟪x, v⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y k l h a b p
    obtain ⟨w, q⟩ := d X k b ⟨a, p⟩
    exact (f w b q).elim
  refine (fun ab c => ⟨ab, c⟩) ?_ ?_
  · exact ⟨fun X k => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h.1 a b).trans (hZ a b).symm, fun h => ⟨fun a b => (h a b).trans (hZ a b), k⟩⟩⟩,
    fun Z X Y ⟨hX, k⟩ ⟨hY, l⟩ a b => ⟨key X Y k l (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X l k (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩
  · exact fun U => ⟨fun ⟨X, k, h⟩ => ⟨X, h, k⟩, fun ⟨X, h, k⟩ => ⟨X, k, h⟩⟩)
granted q74_721 by (
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, Q⟪u, x⟫ᵢ ∧ X⟪x, v⟫ᵢ
  facts
  intro ⟨f, d⟩
  have key : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → (∀ u v, (∃ x, Q⟪u, x⟫ᵢ ∧ X⟪x, v⟫ᵢ) → ∃ x, Q⟪u, x⟫ᵢ ∧ Y⟪x, v⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y k l h a b p
    obtain ⟨w, q⟩ := d X k a ⟨b, p⟩
    obtain ⟨a', q', p'⟩ := h w b ⟨a, q, p⟩
    exact hol b Y (f w a' a q' q) p'
  refine (fun ab c => ⟨ab, c⟩) ?_ ?_
  · exact ⟨fun X k => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h.1 a b).trans (hZ a b).symm, fun h => ⟨fun a b => (h a b).trans (hZ a b), k⟩⟩⟩,
    fun Z X Y ⟨hX, k⟩ ⟨hY, l⟩ a b => ⟨key X Y k l (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X l k (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩
  · exact fun U => ⟨fun ⟨X, k, h⟩ => ⟨X, h, k⟩, fun ⟨X, h, k⟩ => ⟨X, k, h⟩⟩) by (
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, Q⟪u, x⟫ᵢ ∧ X⟪x, v⟫ᵢ
  intro ⟨f, d⟩
  have key : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → (∀ u v, (∃ x, Q⟪u, x⟫ᵢ ∧ X⟪x, v⟫ᵢ) → ∃ x, Q⟪u, x⟫ᵢ ∧ Y⟪x, v⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y k l h a b p
    obtain ⟨w, q⟩ := d X k a ⟨b, p⟩
    exact (f w a q).elim
  refine (fun ab c => ⟨ab, c⟩) ?_ ?_
  · exact ⟨fun X k => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h.1 a b).trans (hZ a b).symm, fun h => ⟨fun a b => (h a b).trans (hZ a b), k⟩⟩⟩,
    fun Z X Y ⟨hX, k⟩ ⟨hY, l⟩ a b => ⟨key X Y k l (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X l k (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩
  · exact fun U => ⟨fun ⟨X, k, h⟩ => ⟨X, h, k⟩, fun ⟨X, h, k⟩ => ⟨X, k, h⟩⟩)
granted q74_74 by (
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, X⟪u, x⟫ᵢ ∧ Q⟪x, v⟫ᵢ
  facts
  intro ⟨f, _, _, d⟩
  have key : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → (∀ u v, (∃ x, X⟪u, x⟫ᵢ ∧ Q⟪x, v⟫ᵢ) → ∃ x, Y⟪u, x⟫ᵢ ∧ Q⟪x, v⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y k l h a b p
    obtain ⟨w, q⟩ := d b ⟨a, X, k, p⟩
    obtain ⟨b', p', q'⟩ := h a w ⟨b, p, q⟩
    exact hor a Y (f w b' b q' q) p'
  refine (fun ab c => ⟨ab, c⟩) ?_ ?_
  · exact ⟨fun X k => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h.1 a b).trans (hZ a b).symm, fun h => ⟨fun a b => (h a b).trans (hZ a b), k⟩⟩⟩,
    fun Z X Y ⟨hX, k⟩ ⟨hY, l⟩ a b => ⟨key X Y k l (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X l k (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩
  · exact fun U => ⟨fun ⟨X, k, h⟩ => ⟨X, h, k⟩, fun ⟨X, h, k⟩ => ⟨X, k, h⟩⟩) by (
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, X⟪u, x⟫ᵢ ∧ Q⟪x, v⟫ᵢ
  intro ⟨f, _, _, d⟩
  have key : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → (∀ u v, (∃ x, X⟪u, x⟫ᵢ ∧ Q⟪x, v⟫ᵢ) → ∃ x, Y⟪u, x⟫ᵢ ∧ Q⟪x, v⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y k l h a b p
    obtain ⟨w, q⟩ := d b ⟨a, X, k, p⟩
    exact (f w b q).elim
  refine (fun ab c => ⟨ab, c⟩) ?_ ?_
  · exact ⟨fun X k => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h.1 a b).trans (hZ a b).symm, fun h => ⟨fun a b => (h a b).trans (hZ a b), k⟩⟩⟩,
    fun Z X Y ⟨hX, k⟩ ⟨hY, l⟩ a b => ⟨key X Y k l (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X l k (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩
  · exact fun U => ⟨fun ⟨X, k, h⟩ => ⟨X, h, k⟩, fun ⟨X, h, k⟩ => ⟨X, k, h⟩⟩)
granted q74_741 by (
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, Q⟪u, x⟫ᵢ ∧ X⟪x, v⟫ᵢ
  facts
  intro ⟨f, _, _, d⟩
  have key : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → (∀ u v, (∃ x, Q⟪u, x⟫ᵢ ∧ X⟪x, v⟫ᵢ) → ∃ x, Q⟪u, x⟫ᵢ ∧ Y⟪x, v⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y k l h a b p
    obtain ⟨w, q⟩ := d a ⟨b, X, k, p⟩
    obtain ⟨a', q', p'⟩ := h w b ⟨a, q, p⟩
    exact hol b Y (f w a' a q' q) p'
  refine (fun ab c => ⟨ab, c⟩) ?_ ?_
  · exact ⟨fun X k => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h.1 a b).trans (hZ a b).symm, fun h => ⟨fun a b => (h a b).trans (hZ a b), k⟩⟩⟩,
    fun Z X Y ⟨hX, k⟩ ⟨hY, l⟩ a b => ⟨key X Y k l (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X l k (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩
  · exact fun U => ⟨fun ⟨X, k, h⟩ => ⟨X, h, k⟩, fun ⟨X, h, k⟩ => ⟨X, k, h⟩⟩) by (
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, Q⟪u, x⟫ᵢ ∧ X⟪x, v⟫ᵢ
  intro ⟨f, _, _, d⟩
  have key : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → (∀ u v, (∃ x, Q⟪u, x⟫ᵢ ∧ X⟪x, v⟫ᵢ) → ∃ x, Q⟪u, x⟫ᵢ ∧ Y⟪x, v⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y k l h a b p
    obtain ⟨w, q⟩ := d a ⟨b, X, k, p⟩
    exact (f w a q).elim
  refine (fun ab c => ⟨ab, c⟩) ?_ ?_
  · exact ⟨fun X k => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h.1 a b).trans (hZ a b).symm, fun h => ⟨fun a b => (h a b).trans (hZ a b), k⟩⟩⟩,
    fun Z X Y ⟨hX, k⟩ ⟨hY, l⟩ a b => ⟨key X Y k l (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X l k (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩
  · exact fun U => ⟨fun ⟨X, k, h⟩ => ⟨X, h, k⟩, fun ⟨X, h, k⟩ => ⟨X, k, h⟩⟩)
granted q74_76 by (
  facts
  intro ⟨⟨m, f⟩, h⟩ u v
  exact ⟨fun ⟨⟨⟨a, q⟩, p⟩, b, r⟩ => ⟨⟨⟨a, q⟩, have ⟨y, ⟨x, q', p'⟩, r'⟩ := (h a b).1 ⟨v, ⟨u, q, p⟩, r⟩; hol v P' (m a x u q' q) (hor x P' (f b y v r' r) p')⟩, b, r⟩, fun ⟨⟨⟨a, q⟩, p⟩, b, r⟩ => ⟨⟨⟨a, q⟩, have ⟨y, ⟨x, q', p'⟩, r'⟩ := (h a b).2 ⟨v, ⟨u, q, p⟩, r⟩; hol v P (m a x u q' q) (hor x P (f b y v r' r) p')⟩, b, r⟩⟩) by (
  exact fun ⟨⟨m, _⟩, _⟩ u v => ⟨fun ⟨⟨⟨a, q⟩, _⟩, _⟩ => (m a u q).elim, fun ⟨⟨⟨a, q⟩, _⟩, _⟩ => (m a u q).elim⟩)
granted q74_761 by (
  facts
  intro ⟨⟨⟨⟨⟨m, f⟩, d⟩, e⟩, d'⟩, e'⟩
  exact ⟨fun h u v => ⟨fun p => have ⟨a, q⟩ := d u ⟨v, p⟩; have ⟨b, r⟩ := e v ⟨u, p⟩; have ⟨y, ⟨x, q', p'⟩, r'⟩ := (h a b).1 ⟨v, ⟨u, q, p⟩, r⟩; hol v P' (m a x u q' q) (hor x P' (f b y v r' r) p'), fun p => have ⟨a, q⟩ := d' u ⟨v, p⟩; have ⟨b, r⟩ := e' v ⟨u, p⟩; have ⟨y, ⟨x, q', p'⟩, r'⟩ := (h a b).2 ⟨v, ⟨u, q, p⟩, r⟩; hol v P (m a x u q' q) (hor x P (f b y v r' r) p')⟩, fun e u v => ⟨fun ⟨w, ⟨x, q, p⟩, r⟩ => ⟨w, ⟨x, q, (e x w).1 p⟩, r⟩, fun ⟨w, ⟨x, q, p⟩, r⟩ => ⟨w, ⟨x, q, (e x w).2 p⟩, r⟩⟩⟩) by (
  exact fun ⟨⟨⟨⟨⟨m, _⟩, d⟩, _⟩, d'⟩, _⟩ => ⟨fun _ u v => ⟨fun p => have ⟨a, q⟩ := d u ⟨v, p⟩; (m a u q).elim, fun p => have ⟨a, q⟩ := d' u ⟨v, p⟩; (m a u q).elim⟩, fun e u v => ⟨fun ⟨w, ⟨x, q, p⟩, r⟩ => ⟨w, ⟨x, q, (e x w).1 p⟩, r⟩, fun ⟨w, ⟨x, q, p⟩, r⟩ => ⟨w, ⟨x, q, (e x w).2 p⟩, r⟩⟩⟩)
granted q74_772 by (
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, X⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ
  facts
  intro ⟨⟨d, e⟩, f, g⟩
  have key : ∀ X Y : Relᵢ, (∀ u v, (∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, X⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ) → ∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, Y⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y h a b p
    obtain ⟨t, ht⟩ := e b
    have r := (ht t).2 (re t)
    obtain ⟨w, hw⟩ := d a
    have q := (hw w).2 (re w)
    obtain ⟨a', q', b', p', r'⟩ := h w t ⟨a, q, b, p, r⟩
    exact hol b Y (f w a' a q' q) (hor a' Y (g t b' b r' r) p')
  exact ⟨fun X => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h a b).trans (hZ a b).symm, fun h a b => (h a b).trans (hZ a b)⟩⟩,
    fun Z X Y hX hY a b => ⟨key X Y (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩) by (
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, X⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ
  obtain ⟨re, _⟩ := PM.WithoutRed.Sem.equivalence ‹PM.WithoutRed.Good _›
  intro ⟨⟨d, e⟩, f, g⟩
  have key : ∀ X Y : Relᵢ, (∀ u v, (∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, X⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ) → ∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, Y⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y h a b p
    obtain ⟨t, ht⟩ := e b
    have r := (ht t).2 (re t)
    obtain ⟨w, hw⟩ := d a
    have q := (hw w).2 (re w)
    exact (g t b r).elim
  exact ⟨fun X => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h a b).trans (hZ a b).symm, fun h a b => (h a b).trans (hZ a b)⟩⟩,
    fun Z X Y hX hY a b => ⟨key X Y (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩)

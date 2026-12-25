import PM.WithoutRed.SimilarLow
import PM.Star81
/-!
  # ✱81·21 without the axiom of reducibility: a selection and its domain

  That a relation holds, where the relation is `sm` without a bar (✱73·02), requires that `sm` itself be given between the two types. PM/WithoutRed/SimilarLow.lean shows that it is.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q81_21 by (
  have sm := PM.WithoutRed.Sem.sm_low ‹PM.WithoutRed.Good _›
  obtain ⟨D, hD⟩ := tab% (.rel (.cls (.ind .ind)) (.rel (.ind .ind) (.ind .ind))) fun c S => (∀ u, u ∈ᵢ c ↔ ∃ w, S⟪u, w⟫ᵢ) ∧ ((∀ z x y, S⟪x, z⟫ᵢ → S⟪y, z⟫ᵢ → x ≈ᵢ y) ∧ ∀ x y, S⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ κ ↔ ∃ x, S⟪x, u⟫ᵢ
  have dm := fun S : Relᵢ => class% fun u => ∃ w, S⟪u, w⟫ᵢ
  facts
  intro f
  have rec_ : ∀ (z : Clsᵢ) (X Y : Relᵢ), ((∀ u, u ∈ᵢ z ↔ ∃ w, X⟪u, w⟫ᵢ) ∧ ((∀ z x y, X⟪x, z⟫ᵢ → X⟪y, z⟫ᵢ → x ≈ᵢ y) ∧ ∀ x y, X⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ κ ↔ ∃ x, X⟪x, u⟫ᵢ) → ((∀ u, u ∈ᵢ z ↔ ∃ w, Y⟪u, w⟫ᵢ) ∧ ((∀ z x y, Y⟪x, z⟫ᵢ → Y⟪y, z⟫ᵢ → x ≈ᵢ y) ∧ ∀ x y, Y⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ κ ↔ ∃ x, Y⟪x, u⟫ᵢ) → ∀ u v, X⟪u, v⟫ᵢ ↔ Y⟪u, v⟫ᵢ := fun z X Y ⟨hx, sx⟩ ⟨hy, sy'⟩ => by
    have key : ∀ (X Y : Relᵢ), (∀ u v, X⟪u, v⟫ᵢ → P⟪u, v⟫ᵢ ∧ v ∈ᵢ κ) → (∀ u v, Y⟪u, v⟫ᵢ → P⟪u, v⟫ᵢ ∧ v ∈ᵢ κ) → (∀ u, (∃ w, X⟪u, w⟫ᵢ) → ∃ w, Y⟪u, w⟫ᵢ) → ∀ u v, X⟪u, v⟫ᵢ → Y⟪u, v⟫ᵢ :=
      fun X Y s t d u v p => have ⟨w, q⟩ := d u ⟨v, p⟩; hor u Y (f u w v (t u w q) (s u v p)) q
    have a : ∀ u v, X⟪u, v⟫ᵢ → P⟪u, v⟫ᵢ ∧ v ∈ᵢ κ := fun u v p => ⟨sx.1.2 u v p, (sx.2 v).2 ⟨u, p⟩⟩
    have b : ∀ u v, Y⟪u, v⟫ᵢ → P⟪u, v⟫ᵢ ∧ v ∈ᵢ κ := fun u v p => ⟨sy'.1.2 u v p, (sy'.2 v).2 ⟨u, p⟩⟩
    exact fun u v => ⟨key X Y a b (fun u h => (hy u).1 ((hx u).2 h)) u v, key Y X b a (fun u h => (hx u).1 ((hy u).2 h)) u v⟩
  refine ⟨⟨fun S s => have ⟨c, hc⟩ := dm S; ⟨c, fun u => ⟨fun h v => (h.1 v).trans (hc v).symm, fun h => ⟨fun v => (h v).trans (hc v), s⟩⟩⟩, rec_⟩, sm, D, ⟨⟨fun S c c' p q u => ?_, fun c S S' p q => rec_ c S S' ((hD c S).1 p) ((hD c S').1 q)⟩, fun c => ?_⟩, fun S => ?_⟩
  · exact (((hD c S).1 p).1 u).trans (((hD c' S).1 q).1 u).symm
  · exact ⟨fun ⟨S, s, h⟩ => ⟨S, (hD c S).2 ⟨h, s⟩⟩, fun ⟨S, p⟩ => have h := (hD c S).1 p; ⟨S, h.2, h.1⟩⟩
  · exact ⟨fun s => have ⟨c, hc⟩ := dm S; ⟨c, (hD c S).2 ⟨hc, s⟩⟩, fun ⟨c, p⟩ => ((hD c S).1 p).2⟩) by (
  have sm := PM.WithoutRed.Sem.sm_low ‹PM.WithoutRed.Good _›
  obtain ⟨D, hD⟩ := tab% (.rel (.cls (.ind .ind)) (.rel (.ind .ind) (.ind .ind))) fun c S => (∀ u, u ∈ᵢ c ↔ ∃ w, S⟪u, w⟫ᵢ) ∧ ((∀ z x, ¬ S⟪x, z⟫ᵢ) ∧ ∀ x y, S⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ κ ↔ ∃ x, S⟪x, u⟫ᵢ
  have dm := fun S : Relᵢ => class% fun u => ∃ w, S⟪u, w⟫ᵢ
  intro f
  have rec_ : ∀ (z : Clsᵢ) (X Y : Relᵢ), ((∀ u, u ∈ᵢ z ↔ ∃ w, X⟪u, w⟫ᵢ) ∧ ((∀ z x, ¬ X⟪x, z⟫ᵢ) ∧ ∀ x y, X⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ κ ↔ ∃ x, X⟪x, u⟫ᵢ) → ((∀ u, u ∈ᵢ z ↔ ∃ w, Y⟪u, w⟫ᵢ) ∧ ((∀ z x, ¬ Y⟪x, z⟫ᵢ) ∧ ∀ x y, Y⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ κ ↔ ∃ x, Y⟪x, u⟫ᵢ) → ∀ u v, X⟪u, v⟫ᵢ ↔ Y⟪u, v⟫ᵢ := fun z X Y ⟨_, sx⟩ ⟨_, sy'⟩ u v => ⟨fun p => (sx.1.1 v u p).elim, fun p => (sy'.1.1 v u p).elim⟩
  refine ⟨⟨fun S s => have ⟨c, hc⟩ := dm S; ⟨c, fun u => ⟨fun h v => (h.1 v).trans (hc v).symm, fun h => ⟨fun v => (h v).trans (hc v), s⟩⟩⟩, rec_⟩, sm, D, ⟨⟨fun S c c' p q u => ?_, fun c S S' p q => rec_ c S S' ((hD c S).1 p) ((hD c S').1 q)⟩, fun c => ?_⟩, fun S => ?_⟩
  · exact (((hD c S).1 p).1 u).trans (((hD c' S).1 q).1 u).symm
  · exact ⟨fun ⟨S, s, h⟩ => ⟨S, (hD c S).2 ⟨h, s⟩⟩, fun ⟨S, p⟩ => have h := (hD c S).1 p; ⟨S, h.2, h.1⟩⟩
  · exact ⟨fun s => have ⟨c, hc⟩ := dm S; ⟨c, (hD c S).2 ⟨hc, s⟩⟩, fun ⟨c, p⟩ => ((hD c S).1 p).2⟩)

import PM.WithoutRed.TwoSteps.Match
/-!
  ✱72·185 from `HU`
-/
open PM PM.WithoutRed PM.WithoutRed.Sem
by_sums q72_185 by (have g := ‹Good _›; exact ⟨fun w => by
    obtain ⟨z, hz⟩ := rels% fun T => ∃ a, a ε w ∧ ∀ u v, T⟪u, v⟫ᵢ ↔ (i⟪u, a⟫ᵢ ∧ i⟪v, x⟫ᵢ)
    have hz := fun T => (hz T).trans (exists_congr fun a => and_congr Iff.rfl (forall_congr' fun u => forall_congr' fun v => iff_congr Iff.rfl (and_congr (hi u a) (hi v x))))
    exact ⟨z, fun u => forall_congr' fun T => iff_congr Iff.rfl (hz T).symm⟩,
  fun w => ⟨w, fun u => by
    have k (α β : Clsᵢ) (h : ∀ T : Relᵢ, (∃ a, a ε α ∧ ∀ u v, T⟪u, v⟫ᵢ ↔ (u ≈ᵢ a ∧ v ≈ᵢ x)) → ∃ a, a ε β ∧ ∀ u v, T⟪u, v⟫ᵢ ↔ (u ≈ᵢ a ∧ v ≈ᵢ x)) (v : _) (m : v ε α) : v ε β := by
      obtain ⟨T, hT⟩ := rel% fun s t => i⟪s, v⟫ᵢ ∧ i⟪t, x⟫ᵢ
      have hT := fun s t => (hT s t).trans (and_congr (hi s v) (hi t x))
      have ⟨a, n, l⟩ := h T ⟨v, m, hT⟩
      exact in_sub g β (symm g ((l v x).mp ((hT v x).mpr ⟨id_refl v, id_refl (M := ofLetters V ap1 ap2) (τ := Ty.ind) x⟩)).1) n
    exact ⟨fun h v => ⟨k u w (fun T => (h T).mpr) v, k w u (fun T => (h T).mp) v⟩, fun h T => exists_congr fun a => and_congr (h a).symm Iff.rfl⟩⟩⟩)

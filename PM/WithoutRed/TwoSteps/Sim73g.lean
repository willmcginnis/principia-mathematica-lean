import PM.WithoutRed.TwoSteps.Match
/-!
  ✱73·611 from `HU` and `SimLF`
-/
open PM PM.WithoutRed PM.WithoutRed.Sem
beside "simL" SimLF at simLR : q73_611 by (
  have g := ‹Good _›
  obtain ⟨z, hz⟩ := relInd% fun c v => v ε α ∧ ∀ s t : (ofLetters V ap1 ap2).den Ty.ind, c⟪s, t⟫ᵢ ↔ (i⟪s, v⟫ᵢ ∧ i⟪t, x⟫ᵢ)
  have hx : ∀ c v, Ho kL kI z c v ↔ (v ε α ∧ ∀ s t, c⟪s, t⟫ᵢ ↔ (s ≈ᵢ v ∧ t ≈ᵢ x)) := fun c v => (hz c v).trans (and_congr Iff.rfl (forall_congr' fun s => forall_congr' fun t => iff_congr Iff.rfl (and_congr (hi s v) (hi t x))))
  have F1 (v : _) : ∃ c : Relᵢ, ∀ s t, c⟪s, t⟫ᵢ ↔ (s ≈ᵢ v ∧ t ≈ᵢ x) := by obtain ⟨c, hc⟩ := rel% fun s t => i⟪s, v⟫ᵢ ∧ i⟪t, x⟫ᵢ; exact ⟨c, fun s t => (hc s t).trans (and_congr (hi s v) (hi t x))⟩
  have F3 (c : Relᵢ) (u v : _) (h : ∀ s t, c⟪s, t⟫ᵢ ↔ (s ≈ᵢ v ∧ t ≈ᵢ x)) (k : ∀ s t, c⟪s, t⟫ᵢ ↔ (s ≈ᵢ u ∧ t ≈ᵢ x)) : u ≈ᵢ v := ((h u x).mp ((k u x).mpr ⟨id_refl u, id_refl (M := ofLetters V ap1 ap2) (τ := Ty.ind) x⟩)).1
  have F4 (c : Relᵢ) (u v : _) (e : u ≈ᵢ v) (h : ∀ s t, c⟪s, t⟫ᵢ ↔ (s ≈ᵢ v ∧ t ≈ᵢ x)) (s t : _) : c⟪s, t⟫ᵢ ↔ (s ≈ᵢ u ∧ t ≈ᵢ x) := (h s t).trans (and_congr ⟨fun k => id_trans k (symm g e), fun k => id_trans k e⟩ Iff.rfl)
  have m := matchK_units (k := kL) (α := α) g z hx F1 (fun c d v h => ⟨fun k s t => (k s t).trans (h s t).symm, fun k s t => (k s t).trans (h s t)⟩) F3 F4
  exact ⟨⟨simK_of (k := kL) hB, m⟩, ⟨fun w h => have ⟨c, hc⟩ := F1 w; ⟨c, fun u => ⟨fun k s t => (k.1 s t).trans (hc s t).symm, fun k => ⟨fun s t => (k s t).trans (hc s t), h⟩⟩⟩,
    fun w h => ⟨w, fun u => ⟨fun k => have ⟨c, hc⟩ := F1 w; F3 c u w hc fun s t => (hc s t).trans (k.1 s t), fun e => ⟨fun s t => have ⟨c, hc⟩ := F1 w; (hc s t).symm.trans (F4 c u w e hc s t), in_sub g α (symm g e) h⟩⟩⟩⟩,
    fun u => exists_congr fun v => and_comm⟩)

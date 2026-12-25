import PM.WithoutRed.TwoSteps.Match
/-!
  ✱73·61, (x ↓)“α sm α, from `HU` and `SimLF`, that "sm" is given between classes of relations between individuals and classes of individuals
-/
open PM PM.WithoutRed PM.WithoutRed.Sem
beside "simL" SimLF at simLR : q73_61 by (
  have g := ‹Good _›
  obtain ⟨z, hz⟩ := relInd% fun c v => v ε α ∧ ∀ s t : (ofLetters V ap1 ap2).den Ty.ind, c⟪s, t⟫ᵢ ↔ (i⟪s, x⟫ᵢ ∧ i⟪t, v⟫ᵢ)
  have hx : ∀ c v, Ho kL kI z c v ↔ (v ε α ∧ ∀ s t, c⟪s, t⟫ᵢ ↔ (s ≈ᵢ x ∧ t ≈ᵢ v)) := fun c v => (hz c v).trans (and_congr Iff.rfl (forall_congr' fun s => forall_congr' fun t => iff_congr Iff.rfl (and_congr (hi s x) (hi t v))))
  have F1 (v : _) : ∃ c : Relᵢ, ∀ s t, c⟪s, t⟫ᵢ ↔ (s ≈ᵢ x ∧ t ≈ᵢ v) := by obtain ⟨c, hc⟩ := rel% fun s t => i⟪s, x⟫ᵢ ∧ i⟪t, v⟫ᵢ; exact ⟨c, fun s t => (hc s t).trans (and_congr (hi s x) (hi t v))⟩
  have F3 (c : Relᵢ) (u v : _) (h : ∀ s t, c⟪s, t⟫ᵢ ↔ (s ≈ᵢ x ∧ t ≈ᵢ v)) (k : ∀ s t, c⟪s, t⟫ᵢ ↔ (s ≈ᵢ x ∧ t ≈ᵢ u)) : u ≈ᵢ v := ((h x u).mp ((k x u).mpr ⟨id_refl (M := ofLetters V ap1 ap2) (τ := Ty.ind) x, id_refl u⟩)).2
  have F4 (c : Relᵢ) (u v : _) (e : u ≈ᵢ v) (h : ∀ s t, c⟪s, t⟫ᵢ ↔ (s ≈ᵢ x ∧ t ≈ᵢ v)) (s t : _) : c⟪s, t⟫ᵢ ↔ (s ≈ᵢ x ∧ t ≈ᵢ u) := (h s t).trans (and_congr Iff.rfl ⟨fun k => id_trans k (symm g e), fun k => id_trans k e⟩)
  have m := matchK_units (k := kL) (α := α) g z hx F1 (fun c d v h => ⟨fun k s t => (k s t).trans (h s t).symm, fun k s t => (k s t).trans (h s t)⟩) F3 F4
  exact ⟨⟨simK_of (k := kL) hB, m⟩, ⟨fun w h => have ⟨c, hc⟩ := F1 w; ⟨c, fun u => ⟨fun k s t => (k.1 s t).trans (hc s t).symm, fun k => ⟨fun s t => (k s t).trans (hc s t), h⟩⟩⟩,
    fun w h => ⟨w, fun u => ⟨fun k => have ⟨c, hc⟩ := F1 w; F3 c u w hc fun s t => (hc s t).trans (k.1 s t), fun e => ⟨fun s t => have ⟨c, hc⟩ := F1 w; (hc s t).symm.trans (F4 c u w e hc s t), in_sub g α (symm g e) h⟩⟩⟩⟩,
    fun u => exists_congr fun v => and_comm⟩)

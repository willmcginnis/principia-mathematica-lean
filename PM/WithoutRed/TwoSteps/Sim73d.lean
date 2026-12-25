import PM.WithoutRed.TwoSteps.Match
/-!
  ✱73·41, ι“α sm α, from `HU` and `SimCF`, that "sm" is given between classes of classes of individuals and classes of individuals
-/
open PM PM.WithoutRed PM.WithoutRed.Sem
beside "simC" SimCF at simCR : q73_41 by (
  have g := ‹Good _›
  obtain ⟨x, hx⟩ := classRel% fun c v => v ε α ∧ ∀ u, u ε c ↔ i⟪u, v⟫ᵢ
  have m := matchK_units (k := kC) (α := α) g x (F := fun c v => ∀ u, u ε c ↔ u ≈ᵢ v) (fun c v => (hx c v).trans (and_congr Iff.rfl (forall_congr' fun u => iff_congr Iff.rfl (hi u v))))
    (fun v => by obtain ⟨c, hc⟩ := class% fun u => i⟪u, v⟫ᵢ; exact ⟨c, fun u => (hc u).trans (hi u v)⟩)
    (fun c d v h => ⟨fun k u => (k u).trans (h u).symm, fun k u => (k u).trans (h u)⟩) (fun c u v h k => (h u).mp ((k u).mpr (id_refl u)))
    (fun c u v e h t => (h t).trans ⟨fun k => id_trans k (symm g e), fun k => id_trans k e⟩)
  exact ⟨⟨simK_of (k := kC) hB, m⟩, ⟨fun w h => by
      obtain ⟨c, hc⟩ := class% fun u => i⟪u, w⟫ᵢ
      have hc := fun u => (hc u).trans (hi u w)
      exact ⟨c, fun u => ⟨fun k t => (k.1 t).trans (hc t).symm, fun k => ⟨fun t => (k t).trans (hc t), h⟩⟩⟩,
    fun w h => ⟨w, fun u => ⟨fun k => (k.1 u).mpr (id_refl u), fun e => ⟨fun t => ⟨fun k => id_trans k (symm g e), fun k => id_trans k e⟩, in_sub g α (symm g e) h⟩⟩⟩⟩,
    fun u => exists_congr fun v => and_comm⟩)

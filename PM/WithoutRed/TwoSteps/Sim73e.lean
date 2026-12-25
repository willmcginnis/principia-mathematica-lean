import PM.WithoutRed.TwoSteps.Match
/-!
  ✱73·42 from `HU` and `SimCF`
-/
open PM PM.WithoutRed PM.WithoutRed.Sem
beside "simC" SimCF at simCR : q73_42 by (
  have g := ‹Good _›
  obtain ⟨x, hx⟩ := classRel% fun c v => c ∈ᶜ α ∧ ∀ u, u ε c ↔ i⟪u, v⟫ᵢ
  obtain ⟨s, hs⟩ := sum_cls g hU α
  intro h
  exact ⟨simK_of (k := kC) hB, matchK_of (k := kC) x (F := fun c v => c ∈ᶜ α ∧ ∀ u, u ε c ↔ u ≈ᵢ v) (fun c v => (hx c v).trans (and_congr Iff.rfl (forall_congr' fun u => iff_congr Iff.rfl (hi u v))))
    ⟨s, fun u => (hs u).trans ⟨fun ⟨c, a, b⟩ => have ⟨v, hv⟩ := h c a; ⟨c, a, fun t => (hv t).trans ⟨fun k => id_trans k (symm g ((hv u).mp b)), fun k => id_trans k ((hv u).mp b)⟩⟩,
      fun ⟨c, a, b⟩ => ⟨c, a, (b u).mpr (id_refl u)⟩⟩⟩
    (fun c d v h => ⟨fun k u => (k.2 u).trans (h.2 u).symm, fun k => ⟨(in_congr g (k := kC) α k).mpr h.1, fun u => (k u).trans (h.2 u)⟩⟩) (fun c u v h k => (h.2 u).mp ((k.2 u).mpr (id_refl u)))
    (fun c u v e h => ⟨h.1, fun t => (h.2 t).trans ⟨fun k => id_trans k (symm g e), fun k => id_trans k e⟩⟩)
    (fun c => ⟨fun a => have ⟨v, hv⟩ := h c a; ⟨v, a, hv⟩, fun ⟨_, a, _⟩ => a⟩) (fun u => exists_congr fun c => and_comm)⟩)

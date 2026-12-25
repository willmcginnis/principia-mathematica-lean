import PM.WithoutRed.TwoSteps.Match
/-!
  ✱73·35, D‘sm = ᗡ‘sm = Cls, from `HU` and `SimF`
-/
open PM PM.WithoutRed PM.WithoutRed.Sem
beside "sim" SimF at simR : q73_35 by (have g := ‹Good _›; have G := simG_of g hB; exact ⟨⟨G, G, fun u => have ⟨x, ⟨o, a⟩, b⟩ := match_same g ⟨i, hi⟩ u; ⟨fun _ => ⟨x, o, b⟩, fun _ => ⟨x, o, a⟩⟩⟩,
  G, fun u => have ⟨x, ⟨o, _⟩, b⟩ := match_same g ⟨i, hi⟩ u; ⟨x, o, b⟩⟩)

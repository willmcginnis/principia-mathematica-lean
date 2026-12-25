import PM.WithoutRed.TwoSteps.Command
/-! Equation 1 of the seven of ✱42·22, from `HU` and `HB` -/
open PM PM.WithoutRed PM.WithoutRed.Sem
by_link q42_22 7 1 by (exact fun u => ⟨fun ⟨z, w, h, k⟩ => ⟨w, ⟨z, h⟩, k⟩, fun ⟨w, ⟨z, h⟩, k⟩ => ⟨z, w, h, k⟩⟩)

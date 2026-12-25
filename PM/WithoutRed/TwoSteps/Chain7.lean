import PM.WithoutRed.TwoSteps.Command
/-! Equation 7 of the seven of ✱42·22, from `HU` and `HB` -/
open PM PM.WithoutRed PM.WithoutRed.Sem
by_link q42_22 7 7 by (exact fun u => ⟨fun ⟨n, ⟨z, k, f⟩, d⟩ => ⟨z, ⟨n, f, d⟩, k⟩, fun ⟨z, ⟨n, f, d⟩, k⟩ => ⟨n, ⟨z, k, f⟩, d⟩⟩)

import PM.WithoutRed.TwoSteps.Command
/-! Equation 2 of the seven of ✱42·22, from `HU` and `HB` -/
open PM PM.WithoutRed PM.WithoutRed.Sem
by_link q42_22 7 2 by (exact fun u => exists_congr fun z => and_congr fld_sum Iff.rfl)

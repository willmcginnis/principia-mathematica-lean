import PM.WithoutRed.TwoSteps.Command
/-! Equation 6 of the seven of ✱42·22, from `HU` and `HB` -/
open PM PM.WithoutRed PM.WithoutRed.Sem
by_link q42_22 7 6 by (exact fun u => exists_congr fun x => and_congr (exists_congr fun z => and_comm) Iff.rfl)

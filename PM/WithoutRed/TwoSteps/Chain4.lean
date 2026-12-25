import PM.WithoutRed.TwoSteps.Command
/-! Equation 4 of the seven of ✱42·22, from `HU` and `HB` -/
open PM PM.WithoutRed PM.WithoutRed.Sem
by_link q42_22 7 4 by (exact fun u => fld_sum.symm.trans (exists_congr fun z => and_congr fld_sum.symm Iff.rfl))

import PM.WithoutRed.FoProofs
/-! Individuals that are not identical are told apart by some class. -/
open PM PM.WithoutRed PM.WithoutRed.Sem
theorem PM.WithoutRed.Sem.apart_by {M : PStruct} {a b : M.den .ind} (h : ¬ a ≈ b) : ∃ s : M.den (Ty.pred1 .ind), a ε s ∧ ¬ b ε s :=
  Classical.byContradiction fun c => h (Read.all.mpr fun φ => Read.imp.mpr fun p => Read.app1.mpr (Classical.byContradiction fun q => c ⟨φ, Read.app1.mp p, q⟩))

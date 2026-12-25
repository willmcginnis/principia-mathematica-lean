import PM.WithoutRed.TwoSteps.Links
/-! ✱41·13 gives back `HU` too, by the proof for ✱41·11 (Exact.lean). -/
open PM PM.WithoutRed PM.WithoutRed.Sem
yields sums_of_41_13 : q41_13 | ⊢ HU at sumU by (
  intro lam
  by_cases k : ∃ u v c, Sem.In kL lam c ∧ Sem.Ho Sem.kI Sem.kI c u v
  · obtain ⟨u, v, c, a, b⟩ := k
    first
      | exact (h1 lam c a u v b).1
      | exact (h1 c lam a u v b).1
      | show_h1
  · obtain ⟨n, hn⟩ := rel% fun _ _ => False
    exact ⟨n, fun u v => ⟨fun m => ((hn u v).1 m).elim, fun ⟨c, m⟩ => (k ⟨u, v, c, m⟩).elim⟩⟩)

import PM.WithoutRed.TwoSteps.Command
/-! ✱42·2 from `HU`, and ✱42·21 from `HU` and `HB`, by hand -/
open PM PM.WithoutRed PM.WithoutRed.Sem
by_sums q42_2 by (exact ⟨fun u => ⟨fun ⟨x, h⟩ => h.elim (fun ⟨r, d, m⟩ => ⟨r, d, x, .inl m⟩) fun ⟨r, d, m⟩ => ⟨r, d, x, .inr m⟩,
    fun ⟨r, d, x, m⟩ => ⟨x, m.elim (fun m => .inl ⟨r, d, m⟩) fun m => .inr ⟨r, d, m⟩⟩⟩,
  fun u => ⟨fun ⟨r, m, x, d⟩ => ⟨r, ⟨x, d⟩, m⟩, fun ⟨r, ⟨x, d⟩, m⟩ => ⟨r, m, x, d⟩⟩⟩)
by_two_sums q42_21 by (exact ⟨⟨⟨fun u => ⟨fun ⟨z, d, x, q, t⟩ => ⟨x, ⟨z, d, q⟩, t⟩, fun ⟨x, ⟨z, d, q⟩, t⟩ => ⟨z, d, x, q, t⟩⟩,
  fun u => exists_congr fun x => and_congr fld_sum Iff.rfl⟩, fun u => exists_congr fun x => and_congr fld_sum.symm Iff.rfl⟩,
  fun u => exists_congr fun x => and_congr (exists_congr fun z => and_comm) Iff.rfl⟩)

import PM.WithoutRed.TwoSteps.Match
/-!
  ✱60, ✱61 and ✱62 from `HU`: found by the program, but for ✱61·38
-/
open PM PM.WithoutRed PM.WithoutRed.Sem
by_sums q60_37
by_sums q60_52
by_sums q60_53
by_sums q60_54
by_sums q60_57
by_sums q60_6
by_sums q60_61
by_sums q60_62
by_sums q61_37
by_sums q61_52
by_sums q61_53
by_sums q61_54
by_sums q61_6
by_sums q61_62
by_sums q62_3
by_sums q62_31
by_sums q62_43
by_sums q62_5
by_sums q62_52
by_sums q62_53
by_sums q62_54
by_sums q62_55
by_sums q62_56
by_sums q62_57
by_sums q61_38 by (have g := ‹Good _›; exact ⟨fun ⟨x, y, h⟩ S => ⟨fun ⟨a, s, t, b⟩ u v => ⟨a u v, fun k =>
    have e := (h u v).mp k; have e' := (h s t).mp (a s t b)
    ho_subr g _ S (id_trans e'.2 (symm g e.2)) (ho_subl g _ S (id_trans e'.1 (symm g e.1)) b)⟩, fun a => ⟨fun u v => (a u v).mp, x, y, (a x y).mpr ((h x y).mpr ⟨id_refl x, id_refl y⟩)⟩⟩,
  fun H => by
    have ⟨x, y, k⟩ := ((H R).mpr fun _ _ => Iff.rfl).2
    obtain ⟨T, hT⟩ := rel% fun u v => i⟪u, x⟫ᵢ ∧ i⟪v, y⟫ᵢ
    have hT' := fun u v => (hT u v).trans (and_congr (hi u x) (hi v y))
    exact ⟨x, y, fun u v => (((H T).mp ⟨fun u v m => ho_subr g _ R (symm g ((hT' u v).mp m).2) (ho_subl g _ R (symm g ((hT' u v).mp m).1) k), x, y, (hT' x y).mpr ⟨id_refl x, id_refl y⟩⟩) u v).symm.trans (hT' u v)⟩⟩)

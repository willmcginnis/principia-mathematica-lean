import PM.WithoutRed.FoProofs
/-!
  # ✱50 without the axiom of reducibility: what turns on identity between individuals

  For each proposition c of ✱50 named here, for individuals and with predicative letters: `identity_c`, that c follows if identity between individuals is predicative; `needs_c`, that identity
  between individuals is predicative if c holds for all letters (in some cases with the premiss that there are two classes of one individual); and `fails_c`, that no system within the bounds of
  the third reading proves c. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

identical q50_1 q50_11 q50_12 q50_13 q50_14 q50_15 q50_16 q50_2 q50_24 q50_3 q50_31 q50_32 q50_4 q50_41 q50_42
identical q50_43 q50_47 q50_52 q50_55 q50_56 q50_59 q50_6 q50_61 q50_62 q50_63 q50_64 q50_65 q50_7 q50_71 q50_72
identical q50_73 q50_74 q50_75
needs q50_1 q50_11 q50_12 q50_13 q50_14 q50_15 q50_16 q50_2 q50_24 q50_3 q50_31 q50_32 q50_4 q50_41 q50_42
needs q50_43 q50_52 q50_55 q50_56 q50_59 q50_6 q50_61 q50_64 q50_65 q50_72 q50_73
needs q50_47 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨r, hr⟩ := rel% fun _ _ => True
  exact h r (fun x y _ => (hr x y).2 trivial) a a ⟨(hr a a).2 trivial, (hr a a).2 trivial⟩)
needs q50_62 q50_63 q50_7 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨r, hr⟩ := rel% fun _ _ => True
  obtain ⟨s, hs⟩ := class% fun _ => True
  exact h (R := r) (α := s) (fun x _ => (hs x).2 trivial) a a ((hr a a).2 trivial))
needs q50_71 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨r, hr⟩ := rel% fun _ _ => True
  obtain ⟨u, hu⟩ := class% fun _ => True
  exact h (R := r) (α := u) (fun x _ => (hu x).2 trivial) a a ((hr a a).2 trivial))
needs q50_74 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨r, hr⟩ := rel% fun _ _ => True
  obtain ⟨X, k, l⟩ := (h (R := r) r r).2 fun x y => ⟨fun _ => ⟨a, (hr x a).2 trivial, (hr a y).2 trivial⟩, fun _ => (hr x y).2 trivial⟩
  obtain ⟨x, _, m⟩ := (k a a).1 ((hr a a).2 trivial)
  exact l x a m)
needs q50_75 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨r, hr⟩ := rel% fun _ _ => True
  obtain ⟨X, k, l⟩ := (h (R := r) r r).2 fun x y => ⟨fun _ => ⟨a, (hr x a).2 trivial, (hr a y).2 trivial⟩, fun _ => (hr x y).2 trivial⟩
  exact k a a ((hr a a).2 trivial))

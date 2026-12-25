import PM.WithoutRed.FoProofs
/-!
  # ✱51 without the axiom of reducibility: what turns on identity between individuals

  For each proposition c of ✱51 named here, for individuals and with predicative letters: `identity_c`, that c follows if identity between individuals is predicative; `needs_c`, that identity
  between individuals is predicative if c holds for all letters (in some cases with the premiss that there are two classes of one individual); and `fails_c`, that no system within the bounds of
  the third reading proves c. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

identical q51_1 q51_11 q51_13 q51_14 q51_141 q51_15 q51_16 q51_161 q51_2 q51_21 q51_211 q51_22 q51_221 q51_222
identical q51_23 q51_231 q51_232 q51_233 q51_234 q51_235 q51_236 q51_237 q51_238 q51_239 q51_24 q51_3 q51_31
identical q51_34 q51_35 q51_36 q51_37 q51_4 q51_41 q51_42 q51_43 q51_51 q51_511 q51_54 q51_55 q51_56 q51_57
identical q51_59
needs q51_1 q51_11 q51_13 q51_14 q51_141 q51_15 q51_16 q51_161 q51_2 q51_21 q51_211 q51_22 q51_221 q51_222
needs q51_23 q51_231 q51_232 q51_233 q51_234 q51_235 q51_236 q51_237 q51_24 q51_3 q51_31 q51_34 q51_35 q51_36
needs q51_37 q51_4 q51_41 q51_42 q51_43 q51_51 q51_511 q51_56
needs q51_238 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨e, he⟩ := class% fun _ => False
  exact (he a).1 ((h (α := e) (β := e) (ψ := e) (x := a) fun _ => Iff.rfl).1 fun _ m => m).1)
needs q51_239 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨e, he⟩ := class% fun _ => False
  obtain ⟨u, hu⟩ := class% fun _ => True
  obtain ⟨x, k, _⟩ := (h (α := e) (β := e) (ψ := u) (x := a) fun _ => Iff.rfl).2 (Or.inl ((hu a).2 trivial))
  exact (he x).1 k)
needs q51_54 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨e, he⟩ := class% fun _ => False
  obtain ⟨z, k⟩ := (h e).2 fun u => (he u).1
  facts
  exact hab (tr ((k a).1 fun u => (he u).1) (sy ((k b).1 fun u => (he u).1))))
needs_units q51_55 by (
  obtain ⟨a, b, hab, ⟨s, hs⟩, _⟩ := more
  facts
  obtain ⟨z, k⟩ := (h s).2 ⟨a, hs⟩
  exact (k z).2 (re z) a ((hs a).2 (re a)))
needs_units q51_57 by (
  obtain ⟨a, b, hab, ⟨s, hs⟩, _⟩ := more
  facts
  obtain ⟨z, k, _⟩ := (h (ψ := s)).2.2 ⟨a, hs⟩
  exact (k z).2 (re z) a ((hs a).2 (re a)))
needs_units q51_59 by (
  obtain ⟨a, b, hab, ⟨s, hs⟩, _⟩ := more
  facts
  obtain ⟨z, k, _⟩ := (h (ψ := s) (χ := s)).2 ⟨a, hs, (hs a).2 (re a)⟩
  exact (k z).2 (re z) a ((hs a).2 (re a)))

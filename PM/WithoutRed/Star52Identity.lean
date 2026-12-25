import PM.WithoutRed.FoProofs
/-!
  # ✱52 without the axiom of reducibility: what turns on identity between individuals

  For each proposition c of ✱52 named here, for individuals and with predicative letters: `identity_c`, that c follows if identity between individuals is predicative; `needs_c`, that identity
  between individuals is predicative if c holds for all letters (in some cases with the premiss that there are two classes of one individual); and `fails_c`, that no system within the bounds of
  the third reading proves c. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

identical q52_11 q52_12 q52_15 q52_16 q52_17 q52_171 q52_173 q52_18 q52_181 q52_21 q52_41 q52_42 q52_43 q52_44
identical q52_46 q52_6 q52_601 q52_602 q52_61 q52_62
needs q52_11 q52_12 q52_16 q52_17 q52_171 q52_173 q52_18 q52_181 q52_21 q52_42 q52_43 q52_44 q52_46 q52_6
needs q52_601 q52_602 q52_61
identical q52_172 by (
  facts
  constructor
  · intro ⟨x, hx⟩
    exact ⟨α, fun y => ⟨fun ⟨z', k, l⟩ u => (l u).trans (((k z').2 (re z')) u).symm, fun l => ⟨x, fun y => ⟨fun m => (hx y).1 ((m y).2 (re y)), fun m u => (hx u).trans ⟨fun n => tr n (sy m), fun n => tr n m⟩⟩, fun u => (l u).trans (hx u)⟩⟩, fun _ => Iff.rfl⟩
  · intro ⟨z, h, l⟩
    obtain ⟨z', _, k⟩ := (h z).2 fun _ => Iff.rfl
    exact ⟨z', fun u => (l u).symm.trans (k u)⟩)
needs q52_172 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨e, he⟩ := class% fun _ => False
  obtain ⟨z, hz, _⟩ := (h e).1 fun u => (he u).1
  obtain ⟨z', k, _⟩ := (hz z).2 fun _ => Iff.rfl
  facts
  exact hab (tr ((k a).1 fun u => (he u).1) (sy ((k b).1 fun u => (he u).1))))
needs q52_15 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨e, he⟩ := class% fun _ => False
  obtain ⟨z, k⟩ := (h e).1 fun u => (he u).1
  facts
  exact hab (tr ((k a).1 fun u => (he u).1) (sy ((k b).1 fun u => (he u).1))))
needs q52_62 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨e, he⟩ := class% fun _ => False
  obtain ⟨z, k, _⟩ := (h e e ⟨fun u => (he u).1, fun u => (he u).1⟩).1 fun _ => Iff.rfl
  facts
  exact hab (tr ((k a).1 fun u => (he u).1) (sy ((k b).1 fun u => (he u).1))))
needs_units q52_41 by (
  obtain ⟨a, b, hab, ⟨s, hs⟩, _⟩ := more
  facts
  obtain ⟨x, y, ⟨k, l⟩, m⟩ := (h s).1 ⟨⟨a, (hs a).2 (re a)⟩, fun k => k a ((hs a).2 (re a))⟩
  exact m (tr ((hs x).1 k) (sy ((hs y).1 l))))
needs_units q52_4 by (
  obtain ⟨a, b, hab, ⟨s, hs⟩, _⟩ := more
  facts
  have := (h s).2 fun x y k => tr ((hs x).1 k.1) (sy ((hs y).1 k.2))
  have k := (hs a).2 (re a)
  grind)
identical q52_4 by (
  facts
  constructor
  · intro h x y ⟨a, b⟩
    exact h.elim (fun ⟨z, h⟩ => tr ((h x).1 a) (sy ((h y).1 b))) (fun h => absurd a (h x))
  · intro h
    by_cases k : ∃ x, x ∈ᵢ α
    · obtain ⟨x, k⟩ := k
      exact Or.inl ⟨x, fun u => ⟨fun a => h u x ⟨a, k⟩, fun a => mem α (sy a) k⟩⟩
    · exact Or.inr fun u a => k ⟨u, a⟩)

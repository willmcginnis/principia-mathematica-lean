import PM.WithoutRed.FoProofs
import PM.WithoutRed.Separated
/-!
  # ✱53 without the axiom of reducibility: what turns on identity between individuals

  For each proposition c of ✱53 named here, for individuals and with predicative letters: `identity_c`, that c follows if identity between individuals is predicative; `needs_c`, that identity
  between individuals is predicative if c holds for all letters (in some cases with the premiss that there are two classes of one individual); and `fails_c`, that no system within the bounds of
  the third reading proves c. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

identical q53_221 q53_231 q53_3 q53_301 q53_302 q53_4
needs q53_22 q53_221 q53_301 q53_302 q53_4
identical q53_31 by (
  intro ⟨z, hz⟩
  obtain ⟨s, hs⟩ := class% fun u => u ≈ z
  exact ⟨⟨s, fun c => ⟨fun ⟨z', k, l⟩ u => (l u).trans ⟨fun m => (hs u).2 ((hz u).1 ((k u).2 m)), fun m => (k u).1 ((hz u).2 ((hs u).1 m))⟩, fun l => ⟨z, hz, fun u => (l u).trans (hs u)⟩⟩, fun u => (hs u).trans (hz u).symm⟩, s, fun c => ⟨fun ⟨z', k, l⟩ u => (l u).trans ⟨fun m => (hs u).2 ((hz u).1 ((k u).2 m)), fun m => (k u).1 ((hz u).2 ((hs u).1 m))⟩, fun l => ⟨z, hz, fun u => (l u).trans (hs u)⟩⟩, fun u => (hs u).trans (hz u).symm⟩)
identical q53_22 by (
  have ex := fun u => class% fun v => v ≈ u
  facts
  exact fun u => ⟨fun a => have ⟨s, hs⟩ := ex u; ⟨s, ⟨u, a, hs⟩, (hs u).2 (re u)⟩, fun ⟨c, ⟨x, a, k⟩, m⟩ => mem α (sy ((k u).1 m)) a⟩)
identical q53_222 by (
  have ex := fun u => class% fun v => v ≈ u
  facts
  exact fun h u => ⟨fun a => have ⟨s, hs⟩ := ex u; ⟨s, (h s).2 ⟨u, a, hs⟩, hs⟩, fun ⟨c, k, l⟩ => have ⟨x, a, m⟩ := (h c).1 k; mem α (sy ((m u).1 ((l u).2 (re u)))) a⟩)
needs q53_222 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨s, ha, hb⟩ := PM.WithoutRed.Sem.apart_by hab
  obtain ⟨e, he⟩ := class% fun _ => False
  obtain ⟨k, hk⟩ := fam% fun c => ∀ u, ¬ u ε c
  facts
  exact hb ((h (κ := k) (α := s) (fun c => (hk c).trans ⟨fun m => ⟨a, ha, m⟩, fun ⟨_, _, m⟩ => m⟩) b).2 ⟨e, (hk e).2 fun u => (he u).1, fun u => (he u).1⟩))
needs_units q53_231 by (
  obtain ⟨a, b, hab, ⟨s, hs⟩, _⟩ := more
  facts
  exact ((h (α := s) (y := a)).1 fun x m => (hs x).1 m).elim (fun m => m a ((hs a).2 (re a))) (fun m => m a ((hs a).2 (re a))))
needs q53_3 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨r, hr⟩ := rel% fun _ _ => False
  facts
  have ⟨z, k⟩ := (h (R := r) (x := a)).2 fun u => (hr u a).1
  exact (hr z a).1 ((k z).2 (re z)))
needs_units q53_31 by (
  obtain ⟨a, b, hab, ⟨s, hs⟩, _⟩ := more
  obtain ⟨r, hr⟩ := rel% fun u _ => u ε s
  facts
  obtain ⟨_, z, k, l⟩ := h (R := r) (x := a) ⟨a, fun u => (hr u a).trans (hs u)⟩
  obtain ⟨_, _, m⟩ := (k z).2 fun _ => Iff.rfl
  exact m a ((l a).2 ((hr a a).2 ((hs a).2 (re a)))))

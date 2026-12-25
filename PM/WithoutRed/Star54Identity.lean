import PM.WithoutRed.FoProofs
import PM.WithoutRed.Separated
/-!
  # ✱54 without the axiom of reducibility: what turns on identity between individuals

  For each proposition c of ✱54 named here, for individuals and with predicative letters: `identity_c`, that c follows if identity between individuals is predicative; `needs_c`, that identity
  between individuals is predicative if c holds for all letters (in some cases with the premiss that there are two classes of one individual); and `fails_c`, that no system within the bounds of
  the third reading proves c. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

identical q54_21 q54_22 q54_25 q54_3 q54_44 q54_441 q54_442 q54_443 q54_45 q54_451 q54_452 q54_46 q54_531 q54_54
identical q54_6
needs q54_21 q54_22 q54_25 q54_26 q54_3 q54_44 q54_441 q54_442 q54_443 q54_45 q54_46
identical q54_26 by (
  facts
  exact ⟨fun ⟨a, b, n, k⟩ m => n (((k a).2 (Or.inl (re a))).elim (fun p => ((k b).2 (Or.inr (re b))).elim (fun q => tr p (sy q)) (fun q => tr p (tr m (sy q)))) (fun p => ((k b).2 (Or.inr (re b))).elim (fun q => tr p (tr (sy m) (sy q))) (fun q => tr p (sy q)))), fun n => ⟨x, y, n, fun _ => Iff.rfl⟩⟩)
identical q54_55 by (
  facts
  intro c
  constructor
  · intro h x y ⟨⟨a, b⟩, n⟩
    rcases h with ((h | ⟨z, h⟩) | ⟨z, w, _, h⟩)
    · exact absurd a (h x)
    · exact absurd (tr ((h x).1 a) (sy ((h y).1 b))) n
    · have := (h x).1 a
      have := (h y).1 b
      intro u
      have := h u
      grind
  · intro h
    by_cases k : ∃ x, x ∈ᵢ c
    · obtain ⟨x, k⟩ := k
      by_cases l : ∃ y, y ∈ᵢ c ∧ ¬ x ≈ᵢ y
      · obtain ⟨y, l, n⟩ := l
        exact Or.inr ⟨x, y, n, h x y ⟨⟨k, l⟩, n⟩⟩
      · exact Or.inl (Or.inr ⟨x, fun u => ⟨fun m => sy (Classical.byContradiction fun n => l ⟨u, m, n⟩), fun m => mem c (sy m) k⟩⟩)
    · exact Or.inl (Or.inl fun u m => k ⟨u, m⟩))
identical q54_56 by (
  facts
  constructor
  · intro h
    by_cases k : ∃ x, x ∈ᵢ α
    · obtain ⟨x, k⟩ := k
      by_cases l : ∃ y, y ∈ᵢ α ∧ ¬ x ≈ᵢ y
      · obtain ⟨y, l, n⟩ := l
        by_cases p : ∃ z, (z ∈ᵢ α ∧ ¬ x ≈ᵢ z) ∧ ¬ y ≈ᵢ z
        · obtain ⟨z, ⟨p, q⟩, r⟩ := p
          exact ⟨x, y, z, ⟨⟨⟨⟨k, l⟩, p⟩, n⟩, q⟩, r⟩
        · exact absurd (Or.inr ⟨x, y, n, fun u => ⟨fun m => Classical.byContradiction fun q => p ⟨u, ⟨m, fun r => q (Or.inl (sy r))⟩, fun r => q (Or.inr (sy r))⟩, fun m => m.elim (fun m => mem α (sy m) k) (fun m => mem α (sy m) l)⟩⟩) h
      · exact absurd (Or.inl (Or.inr ⟨x, fun u => ⟨fun m => sy (Classical.byContradiction fun n => l ⟨u, m, n⟩), fun m => mem α (sy m) k⟩⟩)) h
    · exact absurd (Or.inl (Or.inl fun u m => k ⟨u, m⟩)) h
  · intro ⟨x, y, z, ⟨⟨⟨⟨a, b⟩, c⟩, n⟩, p⟩, q⟩ h
    rcases h with ((h | ⟨w, h⟩) | ⟨v, w, _, h⟩)
    · exact h x a
    · exact n (tr ((h x).1 a) (sy ((h y).1 b)))
    · have := (h x).1 a
      have := (h y).1 b
      have := (h z).1 c
      grind)
needs q54_451 q54_452 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨s, ha, hb⟩ := PM.WithoutRed.Sem.apart_by hab
  obtain ⟨r, hr⟩ := rel% fun u v => (u ε s ∧ ¬ v ε s) ∨ (¬ u ε s ∧ v ε s)
  facts
  have h := @h
  have h := h (ψ := r) (x := a) (y := b)
  have aa : ¬ r⟪a, a⟫ := fun k => ((hr a a).1 k).elim (fun m => m.2 m.1) (fun m => m.1 m.2)
  have bb : ¬ r⟪b, b⟫ := fun k => ((hr b b).1 k).elim (fun m => m.2 m.1) (fun m => m.1 m.2)
  have ab : r⟪a, b⟫ := (hr a b).2 (Or.inl ⟨ha, hb⟩)
  have ba : r⟪b, a⟫ := (hr b a).2 (Or.inr ⟨hb, ha⟩)
  first | exact h ⟨aa, bb⟩ (Or.inl ab) | exact h ⟨⟨aa, bb⟩, fun _ => ba, fun _ => ab⟩ ab)
needs q54_531 q54_54 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨e, he⟩ := class% fun _ => False
  have h := h (α := e)
  facts
  grind)
needs_units q54_55 q54_56 by (
  obtain ⟨a, b, hab, ⟨s, hs⟩, _⟩ := more
  have h := h
  first | have h := h (α := s) | skip
  first | have h := h s | skip
  facts
  have := (hs a).2 (re a)
  grind)
needs q54_6 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨s, ha, hb⟩ := PM.WithoutRed.Sem.apart_by hab
  obtain ⟨n, hn⟩ := class% fun u => ¬ u ε s
  have k : ∃ c d, ¬ c ≈ᵢ d ∧ ((c ε s ∧ d ε s) ∨ (¬ c ε s ∧ ¬ d ε s)) := Classical.byContradiction fun k => no (by
    obtain ⟨r, hr⟩ := rel% fun u v => (u ε s ∧ v ε s) ∨ (¬ u ε s ∧ ¬ v ε s)
    have g := ‹PM.WithoutRed.Good _›
    refine ⟨r, fun x y => (hr x y).trans ?_⟩
    clear no
    facts
    exact ⟨fun m => Classical.byContradiction fun e => k ⟨x, y, e, m⟩, fun e => (Classical.em (x ε s)).elim (fun m => Or.inl ⟨m, mem s e m⟩) (fun m => Or.inr ⟨m, fun q => m (mem s (sy e) q)⟩)⟩)
  obtain ⟨c, d, e, m⟩ := k
  have dis : ∀ u, ¬ (u ε s ∧ u ε n) := fun u m => (hn u).1 m.2 m.1
  have dis' : ∀ u, ¬ (u ε n ∧ u ε s) := fun u m => (hn u).1 m.1 m.2
  facts
  exact m.elim (fun m => e (h (α := s) (β := n) (x := c) (x' := d) (y := b) (y' := b) ⟨⟨dis, m⟩, (hn b).2 hb, (hn b).2 hb⟩).1)
    (fun m => e (h (α := n) (β := s) (x := c) (x' := d) (y := a) (y' := a) ⟨⟨dis', (hn c).2 m.1, (hn d).2 m.2⟩, ha, ha⟩).1))

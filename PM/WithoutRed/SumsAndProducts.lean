import PM.WithoutRed.InShuffle
/-!
  # ✱52, ✱53 and ✱56 without the axiom of reducibility: what fails even if identity between individuals is predicative

  For each proposition c named here, for individuals and with predicative letters: `sums_c`, that c, if it holds for all letters, excludes `SumsNotGiven` (PM/WithoutRed/Shuffle.lean); and `fails_c`, that
  no system within the bounds of the third reading proves c, not even from the premiss that identity between individuals is predicative. The refutations rest on this: a class of classes, each of one individual, need not have a given sum (nor a class of classes a given
  product), and the same for relations. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

sums q52_31 by (
  have ex := fun u => class% fun v => v ≈ u
  obtain ⟨κ, k1, k2⟩ := more.1
  facts
  obtain ⟨x, l⟩ := (h (κ := κ)).1 k1
  exact k2 x fun u => ⟨fun m => have ⟨s, hs⟩ := ex u; ⟨s, (l s).2 ⟨u, m, hs⟩, (hs u).2 (re u)⟩, fun ⟨c, hc, m⟩ => have ⟨y, hy, q⟩ := (l c).1 hc; mem x (sy ((q u).1 m)) hy⟩)
sums q53_14 by (
  obtain ⟨κ, k2⟩ := more.2.1
  obtain ⟨u, hu⟩ := class% fun _ => True
  obtain ⟨⟨z, hz⟩, _⟩ := h (κ := κ) (α := u)
  exact k2 z fun v => (hz v).trans ⟨fun k c hc => k c (Or.inl hc), fun k c hc => hc.elim (k c) (fun l => (l v).2 ((hu v).2 trivial))⟩)
sums q53_15 by (
  obtain ⟨κ, k1, k2⟩ := more.1
  obtain ⟨e, he⟩ := class% fun _ => False
  obtain ⟨⟨z, hz⟩, _⟩ := h (κ := κ) (α := e)
  exact k2 z fun u => (hz u).trans ⟨fun ⟨c, hc, m⟩ => hc.elim (fun hc => ⟨c, hc, m⟩) (fun l => ((he u).1 ((l u).1 m)).elim), fun ⟨c, hc, m⟩ => ⟨c, Or.inl hc, m⟩⟩)
sums q53_16 by (
  obtain ⟨μ, k2⟩ := more.2.2.2
  obtain ⟨r, hr⟩ := rel% fun _ _ => True
  obtain ⟨⟨z, hz⟩, _⟩ := h (lam := μ) (R := r)
  exact k2 z fun u v => (hz u v).trans ⟨fun k c hc => k c (Or.inl hc), fun k c hc => hc.elim (k c) (fun l => (l u v).2 ((hr u v).2 trivial))⟩)
sums q53_17 by (
  obtain ⟨μ, k1, k2⟩ := more.2.2.1
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  obtain ⟨⟨z, hz⟩, _⟩ := h (lam := μ) (R := n)
  exact k2 z fun u v => (hz u v).trans ⟨fun ⟨c, hc, m⟩ => hc.elim (fun hc => ⟨c, hc, m⟩) (fun l => ((hn u v).1 ((l u v).1 m)).elim), fun ⟨c, hc, m⟩ => ⟨c, Or.inl hc, m⟩⟩)
sums q53_18 by (
  obtain ⟨κ, k1, k2⟩ := more.1
  obtain ⟨⟨z, hz⟩, _⟩ := h (α := κ)
  exact k2 z fun u => (hz u).trans ⟨fun ⟨c, hc, m⟩ => ⟨c, hc.1, m⟩, fun ⟨c, hc, m⟩ => ⟨c, ⟨hc, fun n => n u m⟩, m⟩⟩)
sums q53_181 by (
  obtain ⟨μ, k1, k2⟩ := more.2.2.1
  obtain ⟨⟨z, hz⟩, _⟩ := h (lam := μ)
  exact k2 z fun u v => (hz u v).trans ⟨fun ⟨c, hc, m⟩ => ⟨c, hc.1, m⟩, fun ⟨c, hc, m⟩ => ⟨c, ⟨hc, fun n => n u v m⟩, m⟩⟩)
sums q53_23 by (
  obtain ⟨κ, k1, k2⟩ := more.1
  obtain ⟨⟨z, hz⟩, _⟩ := h (κ := κ) k1
  exact k2 z hz)
sums q53_25 by (
  obtain ⟨κ, k1, k2⟩ := more.1
  obtain ⟨e, he⟩ := class% fun _ => False
  facts
  rcases h (κ := κ) (lam := κ) ⟨⟨e, fun u => ⟨fun m => ((he u).1 m).elim, fun m => (m.1.1.elim k2).elim⟩⟩, fun u m => m.1.1.elim k2⟩ with l | l
  · exact k2 e fun u => ⟨fun m => ((he u).1 m).elim, fun ⟨c, hc, _⟩ => (l c ⟨hc, hc⟩).elim⟩
  · obtain ⟨x, k⟩ := k1 e ((l e).1 fun u => (he u).1).1
    exact (he x).1 ((k x).2 (re x)))
sums q53_33 by (
  obtain ⟨κ, k1, k2⟩ := more.1
  obtain ⟨⟨z, hz⟩, _⟩ := h (κ := κ)
  exact k2 z hz)
sums q53_34 by (
  obtain ⟨κ, k1, k2⟩ := more.1
  obtain ⟨⟨z, hz⟩, _⟩ := h (κ := κ) (lam := κ)
  exact k2 z hz)
sums q53_35 by (
  obtain ⟨κ, k1, k2⟩ := more.1
  obtain ⟨e, he⟩ := class% fun _ => False
  have l := (h (κ := κ) (lam := κ)).2.2
  exact k2 e fun u => ⟨fun m => ((he u).1 m).elim, fun ⟨c, hc, m⟩ => ((l u).2 ⟨c, Or.inl hc, m⟩).elim (fun m => (m.1.elim k2).elim) (fun m => (m.1.elim k2).elim)⟩)
sums q56_4 by (
  obtain ⟨μ, k1, k2⟩ := more.2.2.1
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  by_cases k : ∃ X, PM.WithoutRed.Sem.In (.rel (.ind .ind) (.ind .ind)) μ X
  · obtain ⟨X, k⟩ := k
    obtain ⟨x, y, l⟩ := k1 X k
    obtain ⟨⟨z, hz⟩, _⟩ := (h (μ := μ) (x := x) (y := y) k1).1 ⟨X, l, k⟩
    exact k2 z hz
  · exact k2 n fun u v => ⟨fun m => ((hn u v).1 m).elim, fun ⟨X, l, _⟩ => (k ⟨X, l⟩).elim⟩)

import PM.WithoutRed.FoProofs
/-!
  # ✱56 without the axiom of reducibility: what turns on identity between individuals

  For each proposition c of ✱56 named here, for individuals and with predicative letters: `identity_c`, that c follows if identity between individuals is predicative; `needs_c`, that identity
  between individuals is predicative if c holds for all letters (in some cases with the premiss that there are two classes of one individual); and `fails_c`, that no system within the bounds of
  the third reading proves c. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

identical q56_103 q56_122 q56_15 q56_19 q56_191 q56_2 q56_21 q56_22 q56_262 q56_28 q56_31
needs q56_103 q56_17 q56_19 q56_191 q56_21 q56_22 q56_262 q56_27 q56_28 q56_31
identical q56_13 by (
  facts
  exact fun X => ⟨fun ⟨⟨a, b, l⟩, k⟩ => have m : a ≈ᵢ b := Classical.byContradiction fun n => k ⟨a, b, n, l⟩; ⟨a, fun u v => (l u v).trans ⟨fun n => ⟨n.1, tr n.2 (sy m)⟩, fun n => ⟨n.1, tr n.2 m⟩⟩⟩, fun ⟨a, l⟩ => ⟨⟨a, a, l⟩, fun ⟨c, d, n, k⟩ => have p := (k a a).1 ((l a a).2 ⟨re a, re a⟩); n (tr (sy p.1) p.2)⟩⟩)
identical q56_39 by (
  have c3 := fun X : Relᵢ => class% fun u => ∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ
  facts
  have mv : ∀ (X : Relᵢ) u v p q, u ≈ᵢ p → v ≈ᵢ q → X⟪u, v⟫ᵢ → X⟪p, q⟫ᵢ := fun X u v p q m n r => hor p X n (hol v X m r)
  have t : ∀ (X : Relᵢ) x, (∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) ↔ u ≈ᵢ x) ↔ ∀ u v, X⟪u, v⟫ᵢ ↔ u ≈ᵢ x ∧ v ≈ᵢ x := fun X x => ⟨fun h u v => ⟨fun r => ⟨(h u).1 ⟨v, Or.inl r⟩, (h v).1 ⟨u, Or.inr r⟩⟩, fun m => have ⟨w, r⟩ := (h x).2 (re x); r.elim (fun r => mv X x w u v (sy m.1) (tr ((h w).1 ⟨x, Or.inr r⟩) (sy m.2)) r) (fun r => mv X w x u v (tr ((h w).1 ⟨x, Or.inl r⟩) (sy m.1)) (sy m.2) r)⟩, fun l u => ⟨fun ⟨w, r⟩ => r.elim (fun r => ((l u w).1 r).1) (fun r => ((l w u).1 r).2), fun m => ⟨x, Or.inl ((l u x).2 ⟨m, re x⟩)⟩⟩⟩
  exact fun X => ⟨fun ⟨⟨a, b, l⟩, k⟩ => have m : a ≈ᵢ b := Classical.byContradiction fun n => k ⟨a, b, n, l⟩; have ⟨c, hc⟩ := c3 X; ⟨c, ⟨a, fun u => (hc u).trans ((t X a).2 (fun u v => (l u v).trans ⟨fun n => ⟨n.1, tr n.2 (sy m)⟩, fun n => ⟨n.1, tr n.2 m⟩⟩) u)⟩, hc⟩, fun ⟨c, ⟨a, l⟩, hc⟩ => have l := (t X a).1 fun u => (hc u).symm.trans (l u); ⟨⟨a, a, l⟩, fun ⟨c, d, n, k⟩ => have p := (k a a).1 ((l a a).2 ⟨re a, re a⟩); n (tr (sy p.1) p.2)⟩⟩)
identical q56_151 by (
  facts
  have ran : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ b := fun X a b l u => ⟨fun ⟨q, r⟩ => ((l q u).1 r).2, fun m => ⟨a, (l a u).2 ⟨re a, m⟩⟩⟩
  exact fun X => ⟨fun ⟨⟨a, l⟩, n⟩ => ⟨⟨a, x, fun m => n fun u v => (l u v).trans ⟨fun k => ⟨tr k.1 m, k.2⟩, fun k => ⟨tr k.1 (sy m), k.2⟩⟩, l⟩, fun u => (ran X a x l u).symm⟩, fun ⟨⟨a, b, n, l⟩, k⟩ => have m := (ran X a b l x).1 ((k x).1 (re x)); ⟨⟨a, fun u v => (l u v).trans ⟨fun n => ⟨n.1, tr n.2 (sy m)⟩, fun n => ⟨n.1, tr n.2 m⟩⟩⟩, fun h => n (tr ((h a b).1 ((l a b).2 ⟨re a, re b⟩)).1 m)⟩⟩)
identical q56_17 by (
  facts
  have K : ∀ x y, (∃ a b, ¬ a ≈ᵢ b ∧ ∀ u v, u ≈ᵢ x ∧ v ≈ᵢ y ↔ u ≈ᵢ a ∧ v ≈ᵢ b) ↔ ¬ x ≈ᵢ y := fun x y => ⟨fun ⟨a, b, n, k⟩ m => have p := (k x y).1 ⟨re x, re y⟩; n (tr (sy p.1) (tr m p.2)), fun n => ⟨x, y, n, fun _ _ => Iff.rfl⟩⟩
  have s : ¬ y ≈ᵢ x ↔ ¬ x ≈ᵢ y := ⟨fun h m => h (sy m), fun h m => h (sy m)⟩
  exact ⟨(K x y).trans (s.symm.trans (K y x).symm), (K y x).trans s⟩)
identical q56_18 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  facts
  refine (fun (K1 : _ ↔ _) (K2 : _ ↔ _) => ⟨K1, K1.symm.trans K2⟩) ?_ ?_
  · exact ⟨fun n X ⟨y, a, l⟩ => ⟨x, y, fun m => n (mem α (sy m) a), l⟩, fun h m => have ⟨X, l⟩ := ex x x; have ⟨a, b, n, k⟩ := h X ⟨x, m, l⟩; have p := (k x x).1 ((l x x).2 ⟨re x, re x⟩); n (tr (sy p.1) p.2)⟩
  · exact ⟨fun n X ⟨y, a, l⟩ => ⟨y, x, fun m => n (mem α m a), l⟩, fun h m => have ⟨X, l⟩ := ex x x; have ⟨a, b, n, k⟩ := h X ⟨x, m, l⟩; have p := (k x x).1 ((l x x).2 ⟨re x, re x⟩); n (tr (sy p.1) p.2)⟩)
identical q56_26 by (
  facts
  constructor
  · exact fun h x y z w ⟨r, s⟩ => h.elim (fun ⟨a, b, l⟩ => ⟨tr ((l x y).1 r).1 (sy ((l z w).1 s).1), tr ((l x y).1 r).2 (sy ((l z w).1 s).2)⟩) (fun h => absurd r (h x y))
  · intro h
    by_cases k : ∃ u v, R⟪u, v⟫ᵢ
    · obtain ⟨u, v, r⟩ := k
      exact Or.inl ⟨u, v, fun p q => ⟨fun s => h p q u v ⟨s, r⟩, fun m => hor p R (sy m.2) (hol v R (sy m.1) r)⟩⟩
    · exact Or.inr fun u v r => k ⟨u, v, r⟩)
identical q56_27 by (
  facts
  have mv : ∀ (X : Relᵢ) u v p q, u ≈ᵢ p → v ≈ᵢ q → X⟪u, v⟫ᵢ → X⟪p, q⟫ᵢ := fun X u v p q m n r => hor p X n (hol v X m r)
  exact fun ⟨a, b, l⟩ => ⟨fun ⟨u, v, r, t⟩ => ⟨a, b, fun p q => ⟨fun m => (l p q).1 m.1, fun m => ⟨(l p q).2 m, mv T u v p q (tr ((l u v).1 r).1 (sy m.1)) (tr ((l u v).1 r).2 (sy m.2)) t⟩⟩⟩, fun ⟨x, y, k⟩ => ⟨x, y, (k x y).2 ⟨re x, re y⟩⟩⟩)
identical q56_281 by (
  facts
  have mv : ∀ (X : Relᵢ) u v p q, u ≈ᵢ p → v ≈ᵢ q → X⟪u, v⟫ᵢ → X⟪p, q⟫ᵢ := fun X u v p q m n r => hor p X n (hol v X m r)
  exact fun ⟨a, b, n, l⟩ => ⟨⟨⟨fun ⟨u, v, r, t⟩ p q s => mv T u v p q (tr ((l u v).1 r).1 (sy ((l p q).1 s).1)) (tr ((l u v).1 r).2 (sy ((l p q).1 s).2)) t, fun h => ⟨a, b, (l a b).2 ⟨re a, re b⟩, h a b ((l a b).2 ⟨re a, re b⟩)⟩⟩, fun h u v => ⟨fun r => ⟨r, h u v r⟩, fun m => m.1⟩, fun h u v r => ((h u v).1 r).2⟩, fun h => ⟨a, b, n, fun u v => (h u v).symm.trans (l u v)⟩, fun ⟨x, y, _, k⟩ p q => ⟨fun s => have ⟨r, t⟩ := (k x y).2 ⟨re x, re y⟩; ⟨s, mv T x y p q (tr ((l x y).1 r).1 (sy ((l p q).1 s).1)) (tr ((l x y).1 r).2 (sy ((l p q).1 s).2)) t⟩, fun m => m.1⟩⟩)
identical q56_3 by (
  facts
  intro ⟨⟨a, b, l⟩, c, d, k⟩
  have eq : a ≈ᵢ c → b ≈ᵢ d → ∀ u v, P⟪u, v⟫ᵢ ↔ Q⟪u, v⟫ᵢ := fun m n u v => (l u v).trans (Iff.trans ⟨fun h => ⟨tr h.1 m, tr h.2 n⟩, fun h => ⟨tr h.1 (sy m), tr h.2 (sy n)⟩⟩ (k u v).symm)
  have pab := (l a b).2 ⟨re a, re b⟩
  exact ⟨⟨fun h => have m := (k a b).1 (h a b pab); eq m.1 m.2, fun h u v => (h u v).1⟩, fun h => ⟨a, b, pab, (h a b).1 pab⟩, fun ⟨u, v, p, q⟩ => eq (tr (sy ((l u v).1 p).1) ((k u v).1 q).1) (tr (sy ((l u v).1 p).2) ((k u v).1 q).2)⟩)
needs q56_122 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  have ⟨x, y, r⟩ := h (R := n) ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, fun u v => (hn u v).1⟩
  exact (hn x y).1 r)
needs q56_13 q56_39 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  obtain ⟨e, he⟩ := class% fun _ => False
  first | exact ((h.2 n).2 fun u v => (hn u v).1).2.2 ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, fun u v => (hn u v).1⟩ | exact ((h.2 n).2 ⟨e, fun u => (he u).1, fun u => ⟨fun m => ((he u).1 m).elim, fun ⟨w, r⟩ => r.elim (fun r => ((hn u w).1 r).elim) (fun r => ((hn w u).1 r).elim)⟩⟩).2.2 ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, fun u v => (hn u v).1⟩)
needs q56_15 q56_151 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  first | exact ((h (x := a) n).2 ⟨⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, fun u v => (hn u v).1⟩, fun u ⟨v, r⟩ => (hn u v).1 r⟩).2 fun u v => (hn u v).1 | exact ((h (x := a) n).2 ⟨⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, fun u v => (hn u v).1⟩, fun u ⟨v, r⟩ => (hn v u).1 r⟩).2 fun u v => (hn u v).1 | exact ((h n).2 ⟨⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, fun u v => (hn u v).1⟩, fun u ⟨v, r⟩ => (hn u v).1 r⟩).2 fun u v => (hn u v).1 | exact ((h n).2 ⟨⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, fun u v => (hn u v).1⟩, fun u ⟨v, r⟩ => (hn v u).1 r⟩).2 fun u v => (hn u v).1)
needs q56_18 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  obtain ⟨u, hu⟩ := class% fun _ => True
  exact (h (α := u) (x := a)).2 (fun X ⟨_, _, m⟩ => ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, m⟩) ((hu a).2 trivial))
needs q56_2 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  facts
  obtain ⟨x, y, k⟩ := (h (R := n)).1 fun u v => (hn u v).1
  exact (hn x y).1 ((k x y).2 ⟨re x, re y⟩))
needs_units q56_26 by (
  obtain ⟨a, b, hab, ⟨s, hs⟩, t, ht⟩ := more
  obtain ⟨r, hr⟩ := rel% fun u v => u ε s ∧ v ε t
  facts
  have k := (h (R := r)).2 fun x y z w m => ⟨tr ((hs x).1 ((hr x y).1 m.1).1) (sy ((hs z).1 ((hr z w).1 m.2).1)), tr ((ht y).1 ((hr x y).1 m.1).2) (sy ((ht w).1 ((hr z w).1 m.2).2))⟩
  have m := (hr a b).2 ⟨(hs a).2 (re a), (ht b).2 (re b)⟩
  exact k.elim (fun k => k a b m) (fun k => k a b m))
needs q56_281 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  obtain ⟨x, y, r, _⟩ := (h (R := n) (T := n) ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, fun u v => (hn u v).1⟩).1.1.2 fun x y r => r
  exact (hn x y).1 r)
needs q56_3 by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  obtain ⟨x, y, r, _⟩ := (h (P := n) (Q := n) ⟨fun u v => (hn u v).1, fun u v => (hn u v).1⟩).2.1 fun _ _ => Iff.rfl
  exact (hn x y).1 r)

import PM.WithoutRed.FoProofs
/-!
  # ✱56 without the axiom of reducibility: what is granted

  Each proposition of ✱56 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_56_n`. No premiss on
  identity is made. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q56_1 q56_101 q56_104 q56_121 q56_14 q56_16 q56_29 q56_33
granted q56_11 by (
  trivial) by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  exact ⟨fun h => h.2, fun h => ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, h⟩⟩)
granted q56_12 by (
  facts
  exact ⟨fun ⟨a, b, n, l⟩ => ⟨⟨a, b, l⟩, fun x y r m => n (tr (sy ((l x y).1 r).1) (tr m ((l x y).1 r).2))⟩, fun ⟨⟨a, b, l⟩, k⟩ => ⟨a, b, k a b ((l a b).2 ⟨re a, re b⟩), l⟩⟩) by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  first | exact ⟨fun ⟨_, _, _, _, m⟩ => m, fun m => ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, m⟩⟩ | exact ⟨fun ⟨_, _, _, _, m⟩ => ⟨m, fun x y r => absurd r (m x y)⟩, fun ⟨m, _⟩ => ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, m⟩⟩)
granted q56_111 by (
  facts
  have dom : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ q, X⟪u, q⟫ᵢ) ↔ u ≈ᵢ a := fun X a b l u => ⟨fun ⟨q, r⟩ => ((l u q).1 r).1, fun m => ⟨b, (l u b).2 ⟨m, re b⟩⟩⟩
  have ran : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ b := fun X a b l u => ⟨fun ⟨q, r⟩ => ((l q u).1 r).2, fun m => ⟨a, (l a u).2 ⟨re a, m⟩⟩⟩
  have mv : ∀ (X : Relᵢ) u v p q, u ≈ᵢ p → v ≈ᵢ q → X⟪u, v⟫ᵢ → X⟪p, q⟫ᵢ := fun X u v p q m n r => hor p X n (hol v X m r)
  have cp : ∀ (X : Relᵢ) a b, (∀ u, (∃ q, X⟪u, q⟫ᵢ) ↔ u ≈ᵢ a) → (∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ b) → (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) := fun X a b d c u v => ⟨fun r => ⟨(d u).1 ⟨v, r⟩, (c v).1 ⟨u, r⟩⟩, fun m => have ⟨q, r⟩ := (d a).2 (re a); mv X a q u v (sy m.1) (tr ((c q).1 ⟨a, r⟩) (sy m.2)) r⟩
  exact ⟨fun ⟨a, b, n, l⟩ => ⟨⟨⟨a, dom R a b l⟩, b, ran R a b l⟩, fun u m => n (tr (sy ((dom R a b l u).1 m.1)) ((ran R a b l u).1 m.2))⟩, fun ⟨⟨⟨a, d⟩, b, c⟩, k⟩ => ⟨a, b, fun m => k a ⟨(d a).2 (re a), (c a).2 m⟩, cp R a b d c⟩⟩) by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  exact ⟨fun ⟨_, _, _, _, m⟩ => ⟨⟨fun u ⟨v, r⟩ => m u v r, fun u ⟨v, r⟩ => m v u r⟩, fun u k => have ⟨v, r⟩ := k.1; m u v r⟩, fun ⟨⟨k, _⟩, _⟩ => ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, fun u v r => k u ⟨v, r⟩⟩⟩)
granted q56_24 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  facts
  exact ⟨have ⟨X, l⟩ := ex x y; ⟨X, x, y, l⟩, n, fun ⟨a, b, l⟩ => (hn a b).1 ((l a b).2 ⟨re a, re b⟩)⟩) by (
  obtain ⟨r, hr⟩ := rel% fun _ _ => True
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  exact ⟨⟨n, fun u v => (hn u v).1⟩, r, fun h => h x y ((hr x y).2 trivial)⟩)
granted q56_25 by (
  have ex := fun a b => rel% fun p q => p ≈ a ∧ q ≈ b
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  facts
  exact ⟨fun h => have ⟨X, l⟩ := ex x y; h X ⟨x, y, l⟩, fun h => have ⟨a, b, l⟩ := h n; (hn a b).1 ((l a b).2 ⟨re a, re b⟩)⟩) by (
  obtain ⟨r, hr⟩ := rel% fun _ _ => True
  obtain ⟨n, hn⟩ := rel% fun _ _ => False
  exact ⟨fun h => h n fun u v => (hn u v).1, fun h => h r x y ((hr x y).2 trivial)⟩)
granted q56_141 by (
  facts
  have ran : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ b := fun X a b l u => ⟨fun ⟨q, r⟩ => ((l q u).1 r).2, fun m => ⟨a, (l a u).2 ⟨re a, m⟩⟩⟩
  exact fun X => ⟨fun ⟨a, l⟩ => ⟨⟨a, x, l⟩, fun u => (ran X a x l u).symm⟩, fun ⟨⟨a, b, l⟩, k⟩ => have m := (ran X a b l x).1 ((k x).1 (re x)); ⟨a, fun u v => (l u v).trans ⟨fun n => ⟨n.1, tr n.2 (sy m)⟩, fun n => ⟨n.1, tr n.2 m⟩⟩⟩⟩) by (
  exact fun X => ⟨fun m => ⟨m, fun u ⟨p, r⟩ => m p u r⟩, fun m => m.1⟩)
granted q56_261 by (
  facts
  have mv : ∀ (X : Relᵢ) u v p q, u ≈ᵢ p → v ≈ᵢ q → X⟪u, v⟫ᵢ → X⟪p, q⟫ᵢ := fun X u v p q m n r => hor p X n (hol v X m r)
  intro ⟨a, b, l⟩
  refine ⟨fun h => ?_, fun h u v r => h.elim (fun h => absurd r (h u v)) (fun h => (h u v).1 r)⟩
  by_cases k : ∃ u v, T⟪u, v⟫ᵢ
  · obtain ⟨u, v, t⟩ := k
    have m := (l u v).1 (h u v t)
    exact Or.inr fun p q => ⟨h p q, fun r => mv T u v p q (tr m.1 (sy ((l p q).1 r).1)) (tr m.2 (sy ((l p q).1 r).2)) t⟩
  · exact Or.inl fun u v t => k ⟨u, v, t⟩) by (
  exact fun k => ⟨fun h => Or.inl fun u v r => k u v (h u v r), fun h u v r => h.elim (fun h => absurd r (h u v)) (fun h => (h u v).1 r)⟩)
granted q56_32 by (
  obtain ⟨Z, hZ⟩ := rel% fun p q => P⟪p, q⟫ᵢ ∧ Q⟪p, q⟫ᵢ
  facts
  have mv : ∀ (X : Relᵢ) u v p q, u ≈ᵢ p → v ≈ᵢ q → X⟪u, v⟫ᵢ → X⟪p, q⟫ᵢ := fun X u v p q m n r => hor p X n (hol v X m r)
  intro ⟨a, b, l⟩
  by_cases k : Q⟪a, b⟫ᵢ
  · exact Or.inl ⟨a, b, fun u v => ⟨fun m => (l u v).1 m.1, fun m => ⟨(l u v).2 m, mv Q a b u v (sy m.1) (sy m.2) k⟩⟩⟩
  · exact Or.inr ⟨Z, hZ, fun u v m => k (mv Q u v a b ((l u v).1 ((hZ u v).1 m).1).1 ((l u v).1 ((hZ u v).1 m).1).2 ((hZ u v).1 m).2)⟩) by (
  exact fun k => Or.inl fun u v m => k u v m.1)
granted q56_34 by (
  facts
  have mv : ∀ (X : Relᵢ) u v p q, u ≈ᵢ p → v ≈ᵢ q → X⟪u, v⟫ᵢ → X⟪p, q⟫ᵢ := fun X u v p q m n r => hor p X n (hol v X m r)
  intro ⟨⟨⟨a, b, l⟩, c, d, k⟩, n⟩
  have sub : ∀ (X Y : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → Y⟪a, b⟫ᵢ → ∀ u v, X⟪u, v⟫ᵢ → Y⟪u, v⟫ᵢ := fun X Y a b l y u v x => mv Y a b u v (sy ((l u v).1 x).1) (sy ((l u v).1 x).2) y
  have pa := (l a b).2 ⟨re a, re b⟩
  have qc := (k c d).2 ⟨re c, re d⟩
  have ne : ¬ P⟪c, d⟫ᵢ := fun p => n fun u v => ⟨sub P Q a b l (mv Q c d a b ((l c d).1 p).1 ((l c d).1 p).2 qc) u v, sub Q P c d k p u v⟩
  have ne' : ¬ Q⟪a, b⟫ᵢ := fun q => n fun u v => ⟨sub P Q a b l q u v, sub Q P c d k (mv P a b c d ((k a b).1 q).1 ((k a b).1 q).2 pa) u v⟩
  constructor
  · intro ⟨⟨h, u, v, r⟩, m⟩
    by_cases x : R⟪a, b⟫ᵢ
    · by_cases y : R⟪c, d⟫ᵢ
      · exact absurd (fun u v => ⟨h u v, fun s => s.elim (sub P R a b l x u v) (sub Q R c d k y u v)⟩) m
      · exact Or.inl fun u v => ⟨fun r => (h u v r).elim (fun p => p) (fun q => absurd (mv R u v c d ((k u v).1 q).1 ((k u v).1 q).2 r) y), sub P R a b l x u v⟩
    · by_cases y : R⟪c, d⟫ᵢ
      · exact Or.inr fun u v => ⟨fun r => (h u v r).elim (fun p => absurd (mv R u v a b ((l u v).1 p).1 ((l u v).1 p).2 r) x) (fun q => q), sub Q R c d k y u v⟩
      · exact (h u v r).elim (fun p => absurd (mv R u v a b ((l u v).1 p).1 ((l u v).1 p).2 r) x) (fun q => absurd (mv R u v c d ((k u v).1 q).1 ((k u v).1 q).2 r) y)
  · exact fun h => h.elim (fun h => ⟨⟨fun u v r => Or.inl ((h u v).1 r), a, b, (h a b).2 pa⟩, fun m => ne ((h c d).1 ((m c d).2 (Or.inr qc)))⟩) (fun h => ⟨⟨fun u v r => Or.inr ((h u v).1 r), c, d, (h c d).2 qc⟩, fun m => ne' ((h a b).1 ((m a b).2 (Or.inl pa)))⟩)) by (
  exact fun ⟨⟨k, l⟩, m⟩ => absurd (fun u v => ⟨fun r => absurd r (k u v), fun r => absurd r (l u v)⟩) m)
granted q56_35 by (
  facts
  have mv : ∀ (X : Relᵢ) u v p q, u ≈ᵢ p → v ≈ᵢ q → X⟪u, v⟫ᵢ → X⟪p, q⟫ᵢ := fun X u v p q m n r => hor p X n (hol v X m r)
  have key : ∀ (X : Relᵢ) x y, ¬ x ≈ᵢ y → (∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) ↔ u ≈ᵢ x ∨ u ≈ᵢ y) → (∀ u v, ¬ (X⟪u, v⟫ᵢ ∧ X⟪v, u⟫ᵢ)) → (∀ u v, X⟪u, v⟫ᵢ ↔ u ≈ᵢ x ∧ v ≈ᵢ y) ∨ ∀ u v, X⟪u, v⟫ᵢ ↔ u ≈ᵢ y ∧ v ≈ᵢ x := by
    intro R x y hxy k l
    have rl : ∀ u v, R⟪u, v⟫ᵢ → u ≈ᵢ x ∨ u ≈ᵢ y := fun u v r => (k u).1 ⟨v, Or.inl r⟩
    have rr : ∀ u v, R⟪u, v⟫ᵢ → v ≈ᵢ x ∨ v ≈ᵢ y := fun u v r => (k v).1 ⟨u, Or.inr r⟩
    have cl : ∀ {u v w}, R⟪u, v⟫ᵢ → u ≈ᵢ w → v ≈ᵢ w → False := fun {u v w} r p q => have r := mv R u v w w p q r; l w w ⟨r, r⟩
    have xy : R⟪x, y⟫ᵢ ∨ R⟪y, x⟫ᵢ := by
      obtain ⟨w, r⟩ := (k x).2 (Or.inl (re x))
      exact r.elim (fun r => (rr x w r).elim (fun m => (cl r (re x) m).elim) (fun m => Or.inl (hor x R m r))) (fun r => (rl w x r).elim (fun m => (cl r m (re x)).elim) (fun m => Or.inr (hol x R m r)))
    refine xy.imp (fun r u v => ⟨fun m => ?_, fun m => mv R x y u v (sy m.1) (sy m.2) r⟩) (fun r u v => ⟨fun m => ?_, fun m => mv R y x u v (sy m.1) (sy m.2) r⟩)
    · exact (rl u v m).elim (fun p => (rr u v m).elim (fun q => (cl m p q).elim) (fun q => ⟨p, q⟩)) (fun p => (rr u v m).elim (fun q => (l x y ⟨r, mv R u v y x p q m⟩).elim) (fun q => (cl m p q).elim))
    · exact (rl u v m).elim (fun p => (rr u v m).elim (fun q => (cl m p q).elim) (fun q => (l x y ⟨mv R u v x y p q m, r⟩).elim)) (fun p => (rr u v m).elim (fun q => ⟨p, q⟩) (fun q => (cl m p q).elim))
  exact fun ⟨⟨x, y, n, f⟩, k⟩ => (key R x y n f k).elim (fun l => ⟨x, y, n, l⟩) (fun l => ⟨y, x, fun m => n (sy m), l⟩)) by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  exact fun ⟨⟨_, _, _, k⟩, _⟩ => ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, fun u v r => k u ⟨v, Or.inl r⟩⟩)
granted q56_36 by (
  facts
  have fld : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) ↔ u ≈ᵢ a ∨ u ≈ᵢ b := fun X a b l u => ⟨fun ⟨w, r⟩ => r.imp (fun r => ((l u w).1 r).1) (fun r => ((l w u).1 r).2), fun m => m.elim (fun m => ⟨b, Or.inl ((l u b).2 ⟨m, re b⟩)⟩) (fun m => ⟨a, Or.inr ((l a u).2 ⟨re a, m⟩)⟩)⟩
  exact fun ⟨a, b, n, l⟩ => ⟨⟨a, b, n, fld R a b l⟩, fun u v r => n (tr (sy ((l u v).1 r.1).1) ((l v u).1 r.2).2)⟩) by (
  exact fun ⟨_, x, y, n, m⟩ => ⟨⟨x, y, n, fun u ⟨v, r⟩ => r.elim (m u v) (m v u)⟩, fun u v r => m u v r.1⟩)
granted q56_37 by (
  facts
  have mv : ∀ (X : Relᵢ) u v p q, u ≈ᵢ p → v ≈ᵢ q → X⟪u, v⟫ᵢ → X⟪p, q⟫ᵢ := fun X u v p q m n r => hor p X n (hol v X m r)
  have fld : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) ↔ u ≈ᵢ a ∨ u ≈ᵢ b := fun X a b l u => ⟨fun ⟨w, r⟩ => r.imp (fun r => ((l u w).1 r).1) (fun r => ((l w u).1 r).2), fun m => m.elim (fun m => ⟨b, Or.inl ((l u b).2 ⟨m, re b⟩)⟩) (fun m => ⟨a, Or.inr ((l a u).2 ⟨re a, m⟩)⟩)⟩
  have key : ∀ (X : Relᵢ) x y, ¬ x ≈ᵢ y → (∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) ↔ u ≈ᵢ x ∨ u ≈ᵢ y) → (∀ u v, ¬ (X⟪u, v⟫ᵢ ∧ X⟪v, u⟫ᵢ)) → (∀ u v, X⟪u, v⟫ᵢ ↔ u ≈ᵢ x ∧ v ≈ᵢ y) ∨ ∀ u v, X⟪u, v⟫ᵢ ↔ u ≈ᵢ y ∧ v ≈ᵢ x := by
    intro R x y hxy k l
    have rl : ∀ u v, R⟪u, v⟫ᵢ → u ≈ᵢ x ∨ u ≈ᵢ y := fun u v r => (k u).1 ⟨v, Or.inl r⟩
    have rr : ∀ u v, R⟪u, v⟫ᵢ → v ≈ᵢ x ∨ v ≈ᵢ y := fun u v r => (k v).1 ⟨u, Or.inr r⟩
    have cl : ∀ {u v w}, R⟪u, v⟫ᵢ → u ≈ᵢ w → v ≈ᵢ w → False := fun {u v w} r p q => have r := mv R u v w w p q r; l w w ⟨r, r⟩
    have xy : R⟪x, y⟫ᵢ ∨ R⟪y, x⟫ᵢ := by
      obtain ⟨w, r⟩ := (k x).2 (Or.inl (re x))
      exact r.elim (fun r => (rr x w r).elim (fun m => (cl r (re x) m).elim) (fun m => Or.inl (hor x R m r))) (fun r => (rl w x r).elim (fun m => (cl r m (re x)).elim) (fun m => Or.inr (hol x R m r)))
    refine xy.imp (fun r u v => ⟨fun m => ?_, fun m => mv R x y u v (sy m.1) (sy m.2) r⟩) (fun r u v => ⟨fun m => ?_, fun m => mv R y x u v (sy m.1) (sy m.2) r⟩)
    · exact (rl u v m).elim (fun p => (rr u v m).elim (fun q => (cl m p q).elim) (fun q => ⟨p, q⟩)) (fun p => (rr u v m).elim (fun q => (l x y ⟨r, mv R u v y x p q m⟩).elim) (fun q => (cl m p q).elim))
    · exact (rl u v m).elim (fun p => (rr u v m).elim (fun q => (cl m p q).elim) (fun q => (l x y ⟨mv R u v x y p q m, r⟩).elim)) (fun p => (rr u v m).elim (fun q => ⟨p, q⟩) (fun q => (cl m p q).elim))
  exact ⟨fun ⟨a, b, n, l⟩ => ⟨⟨a, b, n, fld R a b l⟩, fun u v r => n (tr (sy ((l u v).1 r.1).1) ((l v u).1 r.2).2)⟩, fun ⟨⟨x, y, n, f⟩, k⟩ => (key R x y n f k).elim (fun l => ⟨x, y, n, l⟩) (fun l => ⟨y, x, fun m => n (sy m), l⟩)⟩) by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  exact ⟨fun ⟨_, x, y, n, m⟩ => ⟨⟨x, y, n, fun u ⟨v, r⟩ => r.elim (m u v) (m v u)⟩, fun u v r => m u v r.1⟩, fun ⟨⟨_, _, _, k⟩, _⟩ => ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, fun u v r => k u ⟨v, Or.inl r⟩⟩⟩)
granted q56_381 by (
  facts
  have mv : ∀ (X : Relᵢ) u v p q, u ≈ᵢ p → v ≈ᵢ q → X⟪u, v⟫ᵢ → X⟪p, q⟫ᵢ := fun X u v p q m n r => hor p X n (hol v X m r)
  exact ⟨fun h u v => ⟨fun r => ⟨(h u).1 ⟨v, Or.inl r⟩, (h v).1 ⟨u, Or.inr r⟩⟩, fun m => have ⟨w, r⟩ := (h x).2 (re x); r.elim (fun r => mv R x w u v (sy m.1) (tr ((h w).1 ⟨x, Or.inr r⟩) (sy m.2)) r) (fun r => mv R w x u v (tr ((h w).1 ⟨x, Or.inl r⟩) (sy m.1)) (sy m.2) r)⟩, fun l u => ⟨fun ⟨w, r⟩ => r.elim (fun r => ((l u w).1 r).1) (fun r => ((l w u).1 r).2), fun m => ⟨x, Or.inl ((l u x).2 ⟨m, re x⟩)⟩⟩⟩) by (
  exact ⟨fun h u v r => h u ⟨v, Or.inl r⟩, fun h u ⟨v, r⟩ => r.elim (h u v) (h v u)⟩)

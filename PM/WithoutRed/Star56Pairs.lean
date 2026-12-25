import PM.WithoutRed.FoProofs
/-!
  # ✱56 without the axiom of reducibility: what is granted

  Each proposition of ✱56 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_56_n`. No premiss on
  identity is made. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q56_112 by (
  facts
  have dom : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ q, X⟪u, q⟫ᵢ) ↔ u ≈ᵢ a := fun X a b l u => ⟨fun ⟨q, r⟩ => ((l u q).1 r).1, fun m => ⟨b, (l u b).2 ⟨m, re b⟩⟩⟩
  have ran : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ b := fun X a b l u => ⟨fun ⟨q, r⟩ => ((l q u).1 r).2, fun m => ⟨a, (l a u).2 ⟨re a, m⟩⟩⟩
  have mv : ∀ (X : Relᵢ) u v p q, u ≈ᵢ p → v ≈ᵢ q → X⟪u, v⟫ᵢ → X⟪p, q⟫ᵢ := fun X u v p q m n r => hor p X n (hol v X m r)
  have cp : ∀ (X : Relᵢ) a b, (∀ u, (∃ q, X⟪u, q⟫ᵢ) ↔ u ≈ᵢ a) → (∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ b) → (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) := fun X a b d c u v => ⟨fun r => ⟨(d u).1 ⟨v, r⟩, (c v).1 ⟨u, r⟩⟩, fun m => have ⟨q, r⟩ := (d a).2 (re a); mv X a q u v (sy m.1) (tr ((c q).1 ⟨a, r⟩) (sy m.2)) r⟩
  have fld : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) ↔ u ≈ᵢ a ∨ u ≈ᵢ b := fun X a b l u => ⟨fun ⟨w, r⟩ => r.imp (fun r => ((l u w).1 r).1) (fun r => ((l w u).1 r).2), fun m => m.elim (fun m => ⟨b, Or.inl ((l u b).2 ⟨m, re b⟩)⟩) (fun m => ⟨a, Or.inr ((l a u).2 ⟨re a, m⟩)⟩)⟩
  exact ⟨fun ⟨a, b, n, l⟩ => ⟨⟨⟨a, dom R a b l⟩, b, ran R a b l⟩, a, b, n, fld R a b l⟩, fun ⟨⟨⟨a, d⟩, b, c⟩, x, y, n, f⟩ => ⟨a, b, fun m =>
    have k : ∀ u, (∃ w, R⟪u, w⟫ᵢ ∨ R⟪w, u⟫ᵢ) → u ≈ᵢ a := fun u ⟨w, r⟩ => r.elim (fun r => (d u).1 ⟨w, r⟩) (fun r => tr ((c u).1 ⟨w, r⟩) (sy m))
    n (tr (k x ((f x).2 (Or.inl (re x)))) (sy (k y ((f y).2 (Or.inr (re y)))))), cp R a b d c⟩⟩) by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  exact ⟨fun ⟨_, x, y, n, m⟩ => ⟨⟨fun u ⟨v, r⟩ => m u v r, fun u ⟨v, r⟩ => m v u r⟩, x, y, n, fun u ⟨v, r⟩ => r.elim (m u v) (m v u)⟩, fun ⟨⟨k, _⟩, _⟩ => ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, a, b, hab, fun u v r => k u ⟨v, r⟩⟩⟩)
granted q56_113 by (
  have c3 := fun X : Relᵢ => class% fun u => ∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ
  obtain ⟨z3, hz3⟩ := rels% fun X => (∃ x y, ¬ x ≈ᵢ y ∧ ∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) ↔ u ≈ᵢ x ∨ u ≈ᵢ y)
  facts
  have fld : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) ↔ u ≈ᵢ a ∨ u ≈ᵢ b := fun X a b l u => ⟨fun ⟨w, r⟩ => r.imp (fun r => ((l u w).1 r).1) (fun r => ((l w u).1 r).2), fun m => m.elim (fun m => ⟨b, Or.inl ((l u b).2 ⟨m, re b⟩)⟩) (fun m => ⟨a, Or.inr ((l a u).2 ⟨re a, m⟩)⟩)⟩
  have k3 : ∀ X : Relᵢ, (∃ x y, ¬ x ≈ᵢ y ∧ ∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) ↔ u ≈ᵢ x ∨ u ≈ᵢ y) ↔ (∃ c : Clsᵢ, (∃ x y, ¬ x ≈ᵢ y ∧ ∀ u, u ∈ᵢ c ↔ u ≈ᵢ x ∨ u ≈ᵢ y) ∧ ∀ u, u ∈ᵢ c ↔ ∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) := fun X => ⟨fun ⟨x, y, n, l⟩ => have ⟨c, hc⟩ := c3 X; ⟨c, ⟨x, y, n, fun u => (hc u).trans (l u)⟩, hc⟩, fun ⟨c, ⟨x, y, n, l⟩, hc⟩ => ⟨x, y, n, fun u => (hc u).symm.trans (l u)⟩⟩
  exact fun X => ⟨fun ⟨a, b, n, l⟩ => ⟨⟨a, b, l⟩, ⟨z3, fun X => (hz3 X).trans (k3 X)⟩, (k3 X).1 ⟨a, b, n, fld X a b l⟩⟩, fun ⟨⟨a, b, l⟩, _, k⟩ => have ⟨x, y, n, f⟩ := (k3 X).2 k; ⟨a, b, fun m =>
    have k : ∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) → u ≈ᵢ a := fun u h => ((fld X a b l u).1 h).elim (fun p => p) (fun p => tr p (sy m))
    n (tr (k x ((f x).2 (Or.inl (re x)))) (sy (k y ((f y).2 (Or.inr (re y)))))), l⟩⟩) by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  obtain ⟨e, he⟩ := class% fun _ => False
  have n3 : ∀ X : Relᵢ, (∀ u v, ¬ X⟪u, v⟫ᵢ) ↔ (∃ c : Clsᵢ, (∃ x y, ¬ x ≈ᵢ y ∧ ∀ u, ¬ u ∈ᵢ c) ∧ ∀ u, u ∈ᵢ c ↔ ∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) := fun X => ⟨fun m => ⟨e, ⟨a, b, hab, fun u => (he u).1⟩, fun u => ⟨fun m => ((he u).1 m).elim, fun ⟨w, r⟩ => (r.elim (m u w) (m w u) : False).elim⟩⟩, fun ⟨c, ⟨_, _, _, k⟩, h⟩ u v r => k u ((h u).2 ⟨v, Or.inl r⟩)⟩
  exact ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, fun X => ⟨fun ⟨_, _, _, m⟩ => ⟨m, ⟨z0, fun X => (h0 X).trans (n3 X)⟩, (n3 X).1 m⟩, fun ⟨m, _⟩ => ⟨a, b, hab, m⟩⟩⟩)
granted q56_114 by (
  have c1 := fun X : Relᵢ => class% fun u => ∃ q, X⟪u, q⟫ᵢ
  have c2 := fun X : Relᵢ => class% fun u => ∃ q, X⟪q, u⟫ᵢ
  have c3 := fun X : Relᵢ => class% fun u => ∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ
  obtain ⟨z1, hz1⟩ := rels% fun X => (∃ y, ∀ u, (∃ q, X⟪u, q⟫ᵢ) ↔ u ≈ᵢ y)
  obtain ⟨z2, hz2⟩ := rels% fun X => (∃ y, ∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ y)
  obtain ⟨z3, hz3⟩ := rels% fun X => (∃ x y, ¬ x ≈ᵢ y ∧ ∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) ↔ u ≈ᵢ x ∨ u ≈ᵢ y)
  obtain ⟨z4, hz4⟩ := rels% fun X => (∃ y, ∀ u, (∃ q, X⟪u, q⟫ᵢ) ↔ u ≈ᵢ y) ∧ (∃ y, ∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ y)
  facts
  have dom : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ q, X⟪u, q⟫ᵢ) ↔ u ≈ᵢ a := fun X a b l u => ⟨fun ⟨q, r⟩ => ((l u q).1 r).1, fun m => ⟨b, (l u b).2 ⟨m, re b⟩⟩⟩
  have ran : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ b := fun X a b l u => ⟨fun ⟨q, r⟩ => ((l q u).1 r).2, fun m => ⟨a, (l a u).2 ⟨re a, m⟩⟩⟩
  have mv : ∀ (X : Relᵢ) u v p q, u ≈ᵢ p → v ≈ᵢ q → X⟪u, v⟫ᵢ → X⟪p, q⟫ᵢ := fun X u v p q m n r => hor p X n (hol v X m r)
  have cp : ∀ (X : Relᵢ) a b, (∀ u, (∃ q, X⟪u, q⟫ᵢ) ↔ u ≈ᵢ a) → (∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ b) → (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) := fun X a b d c u v => ⟨fun r => ⟨(d u).1 ⟨v, r⟩, (c v).1 ⟨u, r⟩⟩, fun m => have ⟨q, r⟩ := (d a).2 (re a); mv X a q u v (sy m.1) (tr ((c q).1 ⟨a, r⟩) (sy m.2)) r⟩
  have fld : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) ↔ u ≈ᵢ a ∨ u ≈ᵢ b := fun X a b l u => ⟨fun ⟨w, r⟩ => r.imp (fun r => ((l u w).1 r).1) (fun r => ((l w u).1 r).2), fun m => m.elim (fun m => ⟨b, Or.inl ((l u b).2 ⟨m, re b⟩)⟩) (fun m => ⟨a, Or.inr ((l a u).2 ⟨re a, m⟩)⟩)⟩
  have k1 : ∀ X : Relᵢ, (∃ y, ∀ u, (∃ q, X⟪u, q⟫ᵢ) ↔ u ≈ᵢ y) ↔ (∃ c : Clsᵢ, (∃ y, ∀ u, u ∈ᵢ c ↔ u ≈ᵢ y) ∧ ∀ u, u ∈ᵢ c ↔ ∃ q, X⟪u, q⟫ᵢ) := fun X => ⟨fun ⟨y, l⟩ => have ⟨c, hc⟩ := c1 X; ⟨c, ⟨y, fun u => (hc u).trans (l u)⟩, hc⟩, fun ⟨c, ⟨y, l⟩, hc⟩ => ⟨y, fun u => (hc u).symm.trans (l u)⟩⟩
  have k2 : ∀ X : Relᵢ, (∃ y, ∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ y) ↔ (∃ c : Clsᵢ, (∃ y, ∀ u, u ∈ᵢ c ↔ u ≈ᵢ y) ∧ ∀ u, u ∈ᵢ c ↔ ∃ q, X⟪q, u⟫ᵢ) := fun X => ⟨fun ⟨y, l⟩ => have ⟨c, hc⟩ := c2 X; ⟨c, ⟨y, fun u => (hc u).trans (l u)⟩, hc⟩, fun ⟨c, ⟨y, l⟩, hc⟩ => ⟨y, fun u => (hc u).symm.trans (l u)⟩⟩
  have k3 : ∀ X : Relᵢ, (∃ x y, ¬ x ≈ᵢ y ∧ ∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) ↔ u ≈ᵢ x ∨ u ≈ᵢ y) ↔ (∃ c : Clsᵢ, (∃ x y, ¬ x ≈ᵢ y ∧ ∀ u, u ∈ᵢ c ↔ u ≈ᵢ x ∨ u ≈ᵢ y) ∧ ∀ u, u ∈ᵢ c ↔ ∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) := fun X => ⟨fun ⟨x, y, n, l⟩ => have ⟨c, hc⟩ := c3 X; ⟨c, ⟨x, y, n, fun u => (hc u).trans (l u)⟩, hc⟩, fun ⟨c, ⟨x, y, n, l⟩, hc⟩ => ⟨x, y, n, fun u => (hc u).symm.trans (l u)⟩⟩
  exact fun X => ⟨fun ⟨a, b, n, l⟩ => ⟨⟨⟨z4, fun X => (hz4 X).trans ⟨fun ⟨d, c⟩ => ⟨⟨⟨z1, fun X => (hz1 X).trans (k1 X)⟩, (k1 X).1 d⟩, ⟨z2, fun X => (hz2 X).trans (k2 X)⟩, (k2 X).1 c⟩, fun k => ⟨(k1 X).2 k.1.2, (k2 X).2 k.2.2⟩⟩⟩, have d := ⟨a, dom X a b l⟩; have c := ⟨b, ran X a b l⟩; ⟨⟨⟨z1, fun X => (hz1 X).trans (k1 X)⟩, (k1 X).1 d⟩, ⟨z2, fun X => (hz2 X).trans (k2 X)⟩, (k2 X).1 c⟩⟩, ⟨z3, fun X => (hz3 X).trans (k3 X)⟩, (k3 X).1 ⟨a, b, n, fld X a b l⟩⟩, fun ⟨⟨_, k⟩, _, f⟩ =>
    have ⟨a, d⟩ := (k1 X).2 k.1.2; have ⟨b, c⟩ := (k2 X).2 k.2.2; have ⟨x, y, n, f⟩ := (k3 X).2 f
    ⟨a, b, fun m =>
      have k : ∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) → u ≈ᵢ a := fun u ⟨w, r⟩ => r.elim (fun r => (d u).1 ⟨w, r⟩) (fun r => tr ((c u).1 ⟨w, r⟩) (sy m))
      n (tr (k x ((f x).2 (Or.inl (re x)))) (sy (k y ((f y).2 (Or.inr (re y)))))), cp X a b d c⟩⟩) by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  obtain ⟨e, he⟩ := class% fun _ => False
  have n1 : ∀ X : Relᵢ, (∀ u v, ¬ X⟪u, v⟫ᵢ) ↔ (∃ c : Clsᵢ, (∀ u, ¬ u ∈ᵢ c) ∧ ∀ u, u ∈ᵢ c ↔ ∃ q, X⟪u, q⟫ᵢ) := fun X => ⟨fun m => ⟨e, fun u => (he u).1, fun u => ⟨fun m => ((he u).1 m).elim, fun ⟨q, r⟩ => (m u q r).elim⟩⟩, fun ⟨c, k, h⟩ u v r => k u ((h u).2 ⟨v, r⟩)⟩
  have n2 : ∀ X : Relᵢ, (∀ u v, ¬ X⟪u, v⟫ᵢ) ↔ (∃ c : Clsᵢ, (∀ u, ¬ u ∈ᵢ c) ∧ ∀ u, u ∈ᵢ c ↔ ∃ q, X⟪q, u⟫ᵢ) := fun X => ⟨fun m => ⟨e, fun u => (he u).1, fun u => ⟨fun m => ((he u).1 m).elim, fun ⟨q, r⟩ => (m q u r).elim⟩⟩, fun ⟨c, k, h⟩ u v r => k v ((h v).2 ⟨u, r⟩)⟩
  have n3 : ∀ X : Relᵢ, (∀ u v, ¬ X⟪u, v⟫ᵢ) ↔ (∃ c : Clsᵢ, (∃ x y, ¬ x ≈ᵢ y ∧ ∀ u, ¬ u ∈ᵢ c) ∧ ∀ u, u ∈ᵢ c ↔ ∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) := fun X => ⟨fun m => ⟨e, ⟨a, b, hab, fun u => (he u).1⟩, fun u => ⟨fun m => ((he u).1 m).elim, fun ⟨w, r⟩ => (r.elim (m u w) (m w u) : False).elim⟩⟩, fun ⟨c, ⟨_, _, _, k⟩, h⟩ u v r => k u ((h u).2 ⟨v, Or.inl r⟩)⟩
  exact ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, fun X => ⟨fun ⟨_, _, _, m⟩ => ⟨⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨⟨⟨z0, fun X => (h0 X).trans (n1 X)⟩, (n1 X).1 m⟩, ⟨z0, fun X => (h0 X).trans (n2 X)⟩, (n2 X).1 m⟩, fun k => (n1 X).2 k.1.2⟩⟩, ⟨⟨z0, fun X => (h0 X).trans (n1 X)⟩, (n1 X).1 m⟩, ⟨z0, fun X => (h0 X).trans (n2 X)⟩, (n2 X).1 m⟩, ⟨z0, fun X => (h0 X).trans (n3 X)⟩, (n3 X).1 m⟩, fun ⟨⟨_, k⟩, _⟩ => ⟨a, b, hab, (n1 X).2 k.1.2⟩⟩⟩)
granted q56_102 by (
  have c1 := fun X : Relᵢ => class% fun u => ∃ q, X⟪u, q⟫ᵢ
  have c2 := fun X : Relᵢ => class% fun u => ∃ q, X⟪q, u⟫ᵢ
  obtain ⟨z1, hz1⟩ := rels% fun X => (∃ y, ∀ u, (∃ q, X⟪u, q⟫ᵢ) ↔ u ≈ᵢ y)
  obtain ⟨z2, hz2⟩ := rels% fun X => (∃ y, ∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ y)
  facts
  have dom : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ q, X⟪u, q⟫ᵢ) ↔ u ≈ᵢ a := fun X a b l u => ⟨fun ⟨q, r⟩ => ((l u q).1 r).1, fun m => ⟨b, (l u b).2 ⟨m, re b⟩⟩⟩
  have ran : ∀ (X : Relᵢ) a b, (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) → ∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ b := fun X a b l u => ⟨fun ⟨q, r⟩ => ((l q u).1 r).2, fun m => ⟨a, (l a u).2 ⟨re a, m⟩⟩⟩
  have mv : ∀ (X : Relᵢ) u v p q, u ≈ᵢ p → v ≈ᵢ q → X⟪u, v⟫ᵢ → X⟪p, q⟫ᵢ := fun X u v p q m n r => hor p X n (hol v X m r)
  have cp : ∀ (X : Relᵢ) a b, (∀ u, (∃ q, X⟪u, q⟫ᵢ) ↔ u ≈ᵢ a) → (∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ b) → (∀ p q, X⟪p, q⟫ᵢ ↔ p ≈ᵢ a ∧ q ≈ᵢ b) := fun X a b d c u v => ⟨fun r => ⟨(d u).1 ⟨v, r⟩, (c v).1 ⟨u, r⟩⟩, fun m => have ⟨q, r⟩ := (d a).2 (re a); mv X a q u v (sy m.1) (tr ((c q).1 ⟨a, r⟩) (sy m.2)) r⟩
  have k1 : ∀ X : Relᵢ, (∃ y, ∀ u, (∃ q, X⟪u, q⟫ᵢ) ↔ u ≈ᵢ y) ↔ (∃ c : Clsᵢ, (∃ y, ∀ u, u ∈ᵢ c ↔ u ≈ᵢ y) ∧ ∀ u, u ∈ᵢ c ↔ ∃ q, X⟪u, q⟫ᵢ) := fun X => ⟨fun ⟨y, l⟩ => have ⟨c, hc⟩ := c1 X; ⟨c, ⟨y, fun u => (hc u).trans (l u)⟩, hc⟩, fun ⟨c, ⟨y, l⟩, hc⟩ => ⟨y, fun u => (hc u).symm.trans (l u)⟩⟩
  have k2 : ∀ X : Relᵢ, (∃ y, ∀ u, (∃ q, X⟪q, u⟫ᵢ) ↔ u ≈ᵢ y) ↔ (∃ c : Clsᵢ, (∃ y, ∀ u, u ∈ᵢ c ↔ u ≈ᵢ y) ∧ ∀ u, u ∈ᵢ c ↔ ∃ q, X⟪q, u⟫ᵢ) := fun X => ⟨fun ⟨y, l⟩ => have ⟨c, hc⟩ := c2 X; ⟨c, ⟨y, fun u => (hc u).trans (l u)⟩, hc⟩, fun ⟨c, ⟨y, l⟩, hc⟩ => ⟨y, fun u => (hc u).symm.trans (l u)⟩⟩
  exact fun X => ⟨fun ⟨a, b, l⟩ => ⟨⟨⟨z1, fun X => (hz1 X).trans (k1 X)⟩, (k1 X).1 ⟨a, dom X a b l⟩⟩, ⟨z2, fun X => (hz2 X).trans (k2 X)⟩, (k2 X).1 ⟨b, ran X a b l⟩⟩, fun ⟨⟨_, d⟩, _, c⟩ => have ⟨a, d⟩ := (k1 X).2 d; have ⟨b, c⟩ := (k2 X).2 c; ⟨a, b, cp X a b d c⟩⟩) by (
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  obtain ⟨e, he⟩ := class% fun _ => False
  have n1 : ∀ X : Relᵢ, (∀ u v, ¬ X⟪u, v⟫ᵢ) ↔ (∃ c : Clsᵢ, (∀ u, ¬ u ∈ᵢ c) ∧ ∀ u, u ∈ᵢ c ↔ ∃ q, X⟪u, q⟫ᵢ) := fun X => ⟨fun m => ⟨e, fun u => (he u).1, fun u => ⟨fun m => ((he u).1 m).elim, fun ⟨q, r⟩ => (m u q r).elim⟩⟩, fun ⟨c, k, h⟩ u v r => k u ((h u).2 ⟨v, r⟩)⟩
  have n2 : ∀ X : Relᵢ, (∀ u v, ¬ X⟪u, v⟫ᵢ) ↔ (∃ c : Clsᵢ, (∀ u, ¬ u ∈ᵢ c) ∧ ∀ u, u ∈ᵢ c ↔ ∃ q, X⟪q, u⟫ᵢ) := fun X => ⟨fun m => ⟨e, fun u => (he u).1, fun u => ⟨fun m => ((he u).1 m).elim, fun ⟨q, r⟩ => (m q u r).elim⟩⟩, fun ⟨c, k, h⟩ u v r => k v ((h v).2 ⟨u, r⟩)⟩
  exact fun X => ⟨fun m => ⟨⟨⟨z0, fun X => (h0 X).trans (n1 X)⟩, (n1 X).1 m⟩, ⟨z0, fun X => (h0 X).trans (n2 X)⟩, (n2 X).1 m⟩, fun k => (n1 X).2 k.1.2⟩)
granted q56_38 by (
  have c3 := fun X : Relᵢ => class% fun u => ∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ
  obtain ⟨z3, hz3⟩ := rels% fun X => (∃ x y, ¬ x ≈ᵢ y ∧ ∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) ↔ u ≈ᵢ x ∨ u ≈ᵢ y)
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
  have k3 : ∀ X : Relᵢ, (∃ x y, ¬ x ≈ᵢ y ∧ ∀ u, (∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) ↔ u ≈ᵢ x ∨ u ≈ᵢ y) ↔ (∃ c : Clsᵢ, (∃ x y, ¬ x ≈ᵢ y ∧ ∀ u, u ∈ᵢ c ↔ u ≈ᵢ x ∨ u ≈ᵢ y) ∧ ∀ u, u ∈ᵢ c ↔ ∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) := fun X => ⟨fun ⟨x, y, n, l⟩ => have ⟨c, hc⟩ := c3 X; ⟨c, ⟨x, y, n, fun u => (hc u).trans (l u)⟩, hc⟩, fun ⟨c, ⟨x, y, n, l⟩, hc⟩ => ⟨x, y, n, fun u => (hc u).symm.trans (l u)⟩⟩
  exact fun X => ⟨fun ⟨a, b, n, l⟩ => ⟨⟨⟨z3, fun X => (hz3 X).trans (k3 X)⟩, (k3 X).1 ⟨a, b, n, fld X a b l⟩⟩, fun u v r => n (tr (sy ((l u v).1 r.1).1) ((l v u).1 r.2).2)⟩, fun ⟨⟨_, f⟩, k⟩ => have ⟨x, y, n, f⟩ := (k3 X).2 f; (key X x y n f k).elim (fun l => ⟨x, y, n, l⟩) (fun l => ⟨y, x, fun m => n (sy m), l⟩)⟩) by (
  obtain ⟨a, b, hab⟩ := PM.WithoutRed.Sem.two ‹_› no
  obtain ⟨z0, h0⟩ := rels% fun X => ∀ u v, ¬ X⟪u, v⟫ᵢ
  obtain ⟨e, he⟩ := class% fun _ => False
  have n3 : ∀ X : Relᵢ, (∀ u v, ¬ X⟪u, v⟫ᵢ) ↔ (∃ c : Clsᵢ, (∃ x y, ¬ x ≈ᵢ y ∧ ∀ u, ¬ u ∈ᵢ c) ∧ ∀ u, u ∈ᵢ c ↔ ∃ w, X⟪u, w⟫ᵢ ∨ X⟪w, u⟫ᵢ) := fun X => ⟨fun m => ⟨e, ⟨a, b, hab, fun u => (he u).1⟩, fun u => ⟨fun m => ((he u).1 m).elim, fun ⟨w, r⟩ => (r.elim (m u w) (m w u) : False).elim⟩⟩, fun ⟨c, ⟨_, _, _, k⟩, h⟩ u v r => k u ((h u).2 ⟨v, Or.inl r⟩)⟩
  exact ⟨⟨z0, fun X => (h0 X).trans ⟨fun m => ⟨a, b, hab, m⟩, fun ⟨_, _, _, m⟩ => m⟩⟩, fun X => ⟨fun ⟨_, _, _, m⟩ => ⟨⟨⟨z0, fun X => (h0 X).trans (n3 X)⟩, (n3 X).1 m⟩, fun u v r => m u v r.1⟩, fun ⟨⟨_, k⟩, _⟩ => ⟨a, b, hab, (n3 X).2 k⟩⟩⟩)

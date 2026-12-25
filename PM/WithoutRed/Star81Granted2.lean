import PM.WithoutRed.Principles
import PM.Star81
/-!
  # ✱81 without the axiom of reducibility: what is granted: ✱81·221 to ✱81·31

  Each proposition of ✱81 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_81_n`. No premiss on identity, on sums or on
  products is made. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q81_221
granted q81_23 by (
  have un := fun w => class% fun u => u ≈ᵢ w
  facts
  have col : ∀ (X : Relᵢ) x y, (∀ a, X⟪a, y⟫ᵢ → a ≈ᵢ x) → X⟪x, y⟫ᵢ → ∀ a, X⟪a, y⟫ᵢ ↔ a ≈ᵢ x := fun X x y h p a => ⟨h a, fun s => hol y X (sy s) p⟩
  intro ⟨⟨f, ⟨g, s⟩, k⟩, b⟩
  obtain ⟨w, r⟩ := (k y).1 b
  obtain ⟨z, hz⟩ := un w
  have c := col R w y (fun a q => g y a w q r) r
  exact ⟨z, fun c' => ⟨fun ⟨w', h, h'⟩ u => (h' u).trans (⟨fun e => tr e (sy ((h w).1 r)), fun e => tr e ((h w).1 r)⟩ : _ ↔ _) |>.trans (hz u).symm, fun h => ⟨w, c, fun u => (h u).trans (hz u)⟩⟩,
    fun u => ⟨fun ⟨d, n⟩ => ⟨d, fun e => n (s u y (hol y R (sy ((hz u).1 e)) r))⟩, fun ⟨⟨x, q⟩, n⟩ => ⟨⟨x, q⟩, fun p => n ((hz u).2 (g y u w (hor u R (f u x y ⟨s u x q, (k x).2 ⟨u, q⟩⟩ ⟨p, b⟩) q) r))⟩⟩⟩) by (
  intro ⟨⟨f, ⟨g, s⟩, k⟩, b⟩
  exact have ⟨x, p⟩ := (k y).1 b; (g y x p).elim)
granted q81_24 by (
  have cut := fun (X : Relᵢ) => rel% fun u v => X⟪u, v⟫ᵢ ∧ ¬ v ≈ᵢ y
  facts
  intro ⟨⟨f, S, ⟨⟨g, s⟩, k⟩, m⟩, b⟩
  obtain ⟨Y, hY⟩ := cut S
  exact ⟨Y, ⟨⟨fun z a c p q => g z a c ((hY a z).1 p).1 ((hY c z).1 q).1, fun a c p => s a c ((hY a c).1 p).1⟩, fun u => ⟨fun ⟨a, n⟩ => have ⟨x, p⟩ := (k u).1 a; ⟨x, (hY x u).2 ⟨p, n⟩⟩, fun ⟨x, p⟩ => have p := (hY x u).1 p; ⟨(k u).2 ⟨x, p.1⟩, p.2⟩⟩⟩,
    fun u => ⟨fun ⟨a, n⟩ => have ⟨v, p⟩ := (m u).1 a; ⟨v, (hY u v).2 ⟨p, fun e => n (s u y (hor u S e p))⟩⟩, fun ⟨v, p⟩ => have p := (hY u v).1 p; ⟨(m u).2 ⟨v, p.1⟩, fun q => p.2 (f u v y ⟨s u v p.1, (k v).2 ⟨u, p.1⟩⟩ ⟨q, b⟩)⟩⟩⟩) by (
  intro ⟨⟨_, S, ⟨⟨g, s⟩, k⟩, m⟩, b⟩
  exact have ⟨x, p⟩ := (k y).1 b; (g y x p).elim)
granted q81_25 by (
  have jn := fun (X : Relᵢ) => rel% fun u v => X⟪u, v⟫ᵢ ∨ (u ≈ᵢ x ∧ v ≈ᵢ y)
  facts
  intro ⟨⟨b, p⟩, S, ⟨⟨g, s⟩, k⟩, m⟩
  obtain ⟨Y, hY⟩ := jn S
  exact ⟨Y, ⟨⟨fun z a c p q => ((hY a z).1 p).elim (fun p => ((hY c z).1 q).elim (g z a c p) (fun q => (((k z).2 ⟨a, p⟩).2 q.2).elim)) (fun p => ((hY c z).1 q).elim (fun q => (((k z).2 ⟨c, q⟩).2 p.2).elim) (fun q => tr p.1 (sy q.1))),
      fun a c q => ((hY a c).1 q).elim (s a c) (fun q => hol c P (sy q.1) (hor x P (sy q.2) p))⟩,
      fun u => ⟨fun a => (Classical.em (u ≈ᵢ y)).elim (fun e => ⟨x, (hY x u).2 (Or.inr ⟨re x, e⟩)⟩) (fun n => have ⟨x', q⟩ := (k u).1 ⟨a, n⟩; ⟨x', (hY x' u).2 (Or.inl q)⟩), fun ⟨x', q⟩ => ((hY x' u).1 q).elim (fun q => ((k u).2 ⟨x', q⟩).1) (fun q => mem κ (sy q.2) b)⟩⟩,
      fun u => ⟨fun h => h.elim (fun a => have ⟨v, q⟩ := (m u).1 a; ⟨v, (hY u v).2 (Or.inl q)⟩) (fun e => ⟨y, (hY u y).2 (Or.inr ⟨e, re y⟩)⟩), fun ⟨v, q⟩ => ((hY u v).1 q).imp (fun q => (m u).2 ⟨v, q⟩) (·.1)⟩⟩) by (
  intro ⟨⟨b, _⟩, S, ⟨⟨g, s⟩, k⟩, m⟩
  exact have ⟨x, p⟩ := (k y).1 b; (g y x p).elim)
granted q81_26 by (
  have jn := fun (X : Relᵢ) x => rel% fun u v => X⟪u, v⟫ᵢ ∨ (u ≈ᵢ x ∧ v ≈ᵢ y)
  have cut := fun (X : Relᵢ) => rel% fun u v => X⟪u, v⟫ᵢ ∧ ¬ v ≈ᵢ y
  facts
  intro ⟨⟨f, b⟩, w, hw⟩
  constructor
  · intro ⟨S, ⟨⟨g, s⟩, k⟩, m⟩
    have p := ((hw w).2 (re w)).2
    obtain ⟨Y, hY⟩ := jn S w
    exact ⟨Y, ⟨⟨fun z a c p q => ((hY a z).1 p).elim (fun p => ((hY c z).1 q).elim (g z a c p) (fun q => (((k z).2 ⟨a, p⟩).2 q.2).elim)) (fun p => ((hY c z).1 q).elim (fun q => (((k z).2 ⟨c, q⟩).2 p.2).elim) (fun q => tr p.1 (sy q.1))),
      fun a c q => ((hY a c).1 q).elim (s a c) (fun q => hol c P (sy q.1) (hor w P (sy q.2) p))⟩,
      fun u => ⟨fun a => (Classical.em (u ≈ᵢ y)).elim (fun e => ⟨w, (hY w u).2 (Or.inr ⟨re w, e⟩)⟩) (fun n => have ⟨x', q⟩ := (k u).1 ⟨a, n⟩; ⟨x', (hY x' u).2 (Or.inl q)⟩), fun ⟨x', q⟩ => ((hY x' u).1 q).elim (fun q => ((k u).2 ⟨x', q⟩).1) (fun q => mem κ (sy q.2) b)⟩⟩,
      fun u => ⟨fun a => (Classical.em (P⟪u, y⟫ᵢ)).elim (fun q => ⟨y, (hY u y).2 (Or.inr ⟨(hw u).1 ⟨a, q⟩, re y⟩)⟩) (fun n => have ⟨v, q⟩ := (m u).1 ⟨a, n⟩; ⟨v, (hY u v).2 (Or.inl q)⟩), fun ⟨v, q⟩ => ((hY u v).1 q).elim (fun q => ((m u).2 ⟨v, q⟩).1) (fun q => ((hw u).2 q.1).1)⟩⟩
  · intro ⟨S, ⟨⟨g, s⟩, k⟩, m⟩
    obtain ⟨Y, hY⟩ := cut S
    exact ⟨Y, ⟨⟨fun z a c p q => g z a c ((hY a z).1 p).1 ((hY c z).1 q).1, fun a c p => s a c ((hY a c).1 p).1⟩, fun u => ⟨fun ⟨a, n⟩ => have ⟨x, p⟩ := (k u).1 a; ⟨x, (hY x u).2 ⟨p, n⟩⟩, fun ⟨x, p⟩ => have p := (hY x u).1 p; ⟨(k u).2 ⟨x, p.1⟩, p.2⟩⟩⟩,
    fun u => ⟨fun ⟨a, n⟩ => have ⟨v, p⟩ := (m u).1 a; ⟨v, (hY u v).2 ⟨p, fun e => n (s u y (hor u S e p))⟩⟩, fun ⟨v, p⟩ => have p := (hY u v).1 p; ⟨(m u).2 ⟨v, p.1⟩, fun q => p.2 (f u v y ⟨s u v p.1, (k v).2 ⟨u, p.1⟩⟩ ⟨q, b⟩)⟩⟩⟩) by (
  intro ⟨⟨_, b⟩, _⟩
  exact ⟨fun ⟨S, ⟨⟨g, s⟩, k⟩, m⟩ => have ⟨x, p⟩ := (k y).1 b; (g y x p).elim, fun ⟨S, ⟨⟨g, s⟩, k⟩, m⟩ => have ⟨x, p⟩ := (k y).1 b; (g y x p).elim⟩)
granted q81_31 by (
  have sec := fun (X : Relᵢ) y => class% fun u => X⟪u, y⟫ᵢ
  have mk := fun (X S : Relᵢ) => rel% fun u v => (X⟪u, v⟫ᵢ ∧ v ∈ᵢ κ) ∧ ∃ w, S⟪u, w⟫ᵢ
  facts
  have key : ∀ A B : Relᵢ, (∀ z x y, A⟪z, x⟫ᵢ ∧ x ∈ᵢ κ → A⟪z, y⟫ᵢ ∧ y ∈ᵢ κ → x ≈ᵢ y) → (∀ x, x ∈ᵢ κ → ∃ v, v ∈ᵢ κ ∧ ∀ u, A⟪u, x⟫ᵢ ↔ B⟪u, v⟫ᵢ) → (∀ v, v ∈ᵢ κ → ∃ x, x ∈ᵢ κ ∧ ∀ u, A⟪u, x⟫ᵢ ↔ B⟪u, v⟫ᵢ) →
      ∀ c : Clsᵢ, (∃ S : Relᵢ, (((∀ z x y, S⟪x, z⟫ᵢ → S⟪y, z⟫ᵢ → x ≈ᵢ y) ∧ ∀ x y, S⟪x, y⟫ᵢ → A⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ κ ↔ ∃ x, S⟪x, u⟫ᵢ) ∧ ∀ u, u ∈ᵢ c ↔ ∃ x, S⟪u, x⟫ᵢ) → ∃ S : Relᵢ, (((∀ z x y, S⟪x, z⟫ᵢ → S⟪y, z⟫ᵢ → x ≈ᵢ y) ∧ ∀ x y, S⟪x, y⟫ᵢ → B⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ κ ↔ ∃ x, S⟪x, u⟫ᵢ) ∧ ∀ u, u ∈ᵢ c ↔ ∃ x, S⟪u, x⟫ᵢ := by
    intro A B f e1 e2 c ⟨S, ⟨⟨g, s⟩, k⟩, m⟩
    obtain ⟨Y, hY⟩ := mk B S
    refine ⟨Y, ⟨⟨fun v a a' p q => ?_, fun a v p => ((hY a v).1 p).1.1⟩, fun v => ⟨fun b => ?_, fun ⟨a, p⟩ => ((hY a v).1 p).1.2⟩⟩, fun u => (m u).trans ⟨fun ⟨w, q⟩ => ?_, fun ⟨v, p⟩ => ((hY u v).1 p).2⟩⟩
    · obtain ⟨⟨p, b⟩, w, r⟩ := (hY a v).1 p
      obtain ⟨⟨q, _⟩, w', r'⟩ := (hY a' v).1 q
      obtain ⟨x, h, e⟩ := e2 v b
      exact g x a a' (hor a S (f a w x ⟨s a w r, (k w).2 ⟨a, r⟩⟩ ⟨(e a).2 p, h⟩) r) (hor a' S (f a' w' x ⟨s a' w' r', (k w').2 ⟨a', r'⟩⟩ ⟨(e a').2 q, h⟩) r')
    · obtain ⟨x, h, e⟩ := e2 v b
      obtain ⟨a, r⟩ := (k x).1 h
      exact ⟨a, (hY a v).2 ⟨⟨(e a).1 (s a x r), b⟩, x, r⟩⟩
    · obtain ⟨v, b, e⟩ := e1 w ((k w).2 ⟨u, q⟩)
      exact ⟨v, (hY u v).2 ⟨⟨(e u).1 (s u w q), b⟩, w, q⟩⟩
  intro ⟨⟨f, g⟩, E⟩
  have e1 : ∀ x, x ∈ᵢ κ → ∃ v, v ∈ᵢ κ ∧ ∀ u, P⟪u, x⟫ᵢ ↔ Q⟪u, v⟫ᵢ := fun x a => have ⟨c, h⟩ := sec P x; have ⟨v, b, h'⟩ := (E c).1 ⟨x, a, h⟩; ⟨v, b, fun u => (h u).symm.trans (h' u)⟩
  have e2 : ∀ v, v ∈ᵢ κ → ∃ x, x ∈ᵢ κ ∧ ∀ u, P⟪u, x⟫ᵢ ↔ Q⟪u, v⟫ᵢ := fun x a => have ⟨c, h⟩ := sec Q x; have ⟨v, b, h'⟩ := (E c).2 ⟨x, a, h⟩; ⟨v, b, fun u => (h' u).symm.trans (h u)⟩
  exact fun c => ⟨key P Q f e1 e2 c, key Q P g (fun x a => have ⟨v, b, h⟩ := e2 x a; ⟨v, b, fun u => (h u).symm⟩) (fun x a => have ⟨v, b, h⟩ := e1 x a; ⟨v, b, fun u => (h u).symm⟩) c⟩) by (
  intro _ c
  exact ⟨fun ⟨S, ⟨⟨n, _⟩, k⟩, m⟩ => ⟨S, ⟨⟨n, fun a b p => (n b a p).elim⟩, k⟩, m⟩, fun ⟨S, ⟨⟨n, _⟩, k⟩, m⟩ => ⟨S, ⟨⟨n, fun a b p => (n b a p).elim⟩, k⟩, m⟩⟩)

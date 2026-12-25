import PM.WithoutRed.Principles
import PM.Star80
/-!
  # ✱80 without the axiom of reducibility: what is granted: ✱80·35 to ✱80·5

  Each proposition of ✱80 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_80_n`. No premiss on identity, on sums or on
  products is made. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q80_35 q80_36 q80_4
granted q80_41 by (
  facts
  have col : ∀ (X : Relᵢ) x y, (∀ a, X⟪a, y⟫ᵢ → a ≈ᵢ x) → X⟪x, y⟫ᵢ → ∀ a, X⟪a, y⟫ᵢ ↔ a ≈ᵢ x := fun X x y h p a => ⟨h a, fun s => hol y X (sy s) p⟩
  intro ⟨⟨⟨⟨f, s⟩, k⟩, b⟩, p'⟩
  obtain ⟨z, r⟩ := (k y).1 b
  refine ⟨z, col R z y (fun a q => f y a z q r) r, ?_⟩
  have key : ∀ a c, R⟪a, c⟫ᵢ ∧ ¬ (a ≈ᵢ z ∧ c ≈ᵢ y) → c ≈ᵢ y → False := fun a c p e => p.2 ⟨f y a z (hor a R e p.1) r, e⟩
  refine ⟨⟨fun c a b p q => ?_, fun a c p => p.elim (fun p => s a c p.1) (fun p => hol c P (sy p.1) (hor x' P (sy p.2) p'))⟩, fun u => ⟨fun a => ?_, fun ⟨x, p⟩ => p.elim (fun p => (k u).2 ⟨x, p.1⟩) (fun p => mem κ (sy p.2) b)⟩⟩
  · exact p.elim (fun p => q.elim (fun q => f c a b p.1 q.1) (fun q => (key a c p q.2).elim)) (fun p => q.elim (fun q => (key b c q p.2).elim) (fun q => tr p.1 (sy q.1)))
  · by_cases e : u ≈ᵢ y
    · exact ⟨x', Or.inr ⟨re x', e⟩⟩
    · have ⟨x, q⟩ := (k u).1 a
      exact ⟨x, Or.inl ⟨q, fun h => e h.2⟩⟩) by (
  exact fun ⟨⟨⟨⟨f, _⟩, k⟩, b⟩, _⟩ => have ⟨x, p⟩ := (k y).1 b; (f y x p).elim)
granted q80_42 by (
  obtain ⟨Z, hZ⟩ := rel% fun u v => P⟪u, v⟫ᵢ ∧ v ∈ᵢ κ
  have ch := fun (X : Relᵢ) u v => rel% fun a b => (X⟪a, b⟫ᵢ ∧ ¬ b ≈ᵢ v) ∨ (a ≈ᵢ u ∧ b ≈ᵢ v)
  facts
  intro ⟨X, ⟨f, s⟩, k⟩
  refine (fun (h : ∀ u v, _ ↔ P⟪u, v⟫ᵢ ∧ v ∈ᵢ κ) => ⟨⟨Z, fun u v => (hZ u v).trans (h u v).symm⟩, h⟩) ?_
  intro u v
  refine ⟨fun ⟨Y, ⟨⟨_, t⟩, l⟩, p⟩ => ⟨t u v p, (l v).2 ⟨u, p⟩⟩, fun ⟨p, a⟩ => ?_⟩
  obtain ⟨Y, hY⟩ := ch X u v
  exact ⟨Y, ⟨⟨fun z a b p q => ((hY a z).1 p).elim (fun p => ((hY b z).1 q).elim (fun q => f z a b p.1 q.1) (fun q => (p.2 q.2).elim)) (fun p => ((hY b z).1 q).elim (fun q => (q.2 p.2).elim) (fun q => tr p.1 (sy q.1))),
    fun a b q => ((hY a b).1 q).elim (fun q => s a b q.1) (fun q => hol b P (sy q.1) (hor u P (sy q.2) p))⟩,
    fun w => ⟨fun c => (Classical.em (w ≈ᵢ v)).elim (fun e => ⟨u, (hY u w).2 (Or.inr ⟨re u, e⟩)⟩) (fun e => have ⟨x, q⟩ := (k w).1 c; ⟨x, (hY x w).2 (Or.inl ⟨q, e⟩)⟩), fun ⟨x, q⟩ => ((hY x w).1 q).elim (fun q => (k w).2 ⟨x, q.1⟩) (fun q => mem κ (sy q.2) a)⟩⟩, (hY u v).2 (Or.inr ⟨re u, re v⟩)⟩) by (
  obtain ⟨Z, hZ⟩ := rel% fun u v => P⟪u, v⟫ᵢ ∧ v ∈ᵢ κ
  intro ⟨X, ⟨f, s⟩, k⟩
  refine (fun (h : ∀ u v, _ ↔ P⟪u, v⟫ᵢ ∧ v ∈ᵢ κ) => ⟨⟨Z, fun u v => (hZ u v).trans (h u v).symm⟩, h⟩) ?_
  intro u v
  refine ⟨fun ⟨Y, ⟨⟨_, t⟩, l⟩, p⟩ => ⟨t u v p, (l v).2 ⟨u, p⟩⟩, fun ⟨p, a⟩ => ?_⟩
  exact have ⟨x, q⟩ := (k v).1 a; (f v x q).elim)
granted q80_5 by (
  exact fun ⟨⟨n, ⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩ => ⟨⟨fun z x y p q => p.elim (fun p => q.elim (f z x y p) (fun q => (n z ⟨(k z).2 ⟨x, p⟩, (l z).2 ⟨y, q⟩⟩).elim)) (fun p => q.elim (fun q => (n z ⟨(k z).2 ⟨y, q⟩, (l z).2 ⟨x, p⟩⟩).elim) (g z x y p)), fun u v p => p.imp (s u v) (t u v)⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, Or.inl p⟩) (fun a => have ⟨x, p⟩ := (l u).1 a; ⟨x, Or.inr p⟩), fun ⟨x, p⟩ => p.imp (fun p => (k u).2 ⟨x, p⟩) (fun p => (l u).2 ⟨x, p⟩)⟩⟩) by (
  exact fun ⟨⟨n, ⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩ => ⟨⟨fun z x p => p.elim (f z x) (g z x), fun u v p => p.imp (s u v) (t u v)⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, Or.inl p⟩) (fun a => have ⟨x, p⟩ := (l u).1 a; ⟨x, Or.inr p⟩), fun ⟨x, p⟩ => p.imp (fun p => (k u).2 ⟨x, p⟩) (fun p => (l u).2 ⟨x, p⟩)⟩⟩)

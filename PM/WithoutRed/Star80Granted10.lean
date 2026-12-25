import PM.WithoutRed.Principles
import PM.Star80
/-!
  # ✱80 without the axiom of reducibility: what is granted: ✱80·78 to ✱80·82

  Each proposition of ✱80 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_80_n`. No premiss on identity, on sums or on
  products is made. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q80_78 q80_81 q80_82
granted q80_8 by (
  obtain ⟨Z, hZ⟩ := rel% fun u v => P⟪u, v⟫ᵢ ∧ v ∈ᵢ κ
  have ch := fun (X : Relᵢ) u v => rel% fun a b => (X⟪a, b⟫ᵢ ∧ ¬ b ≈ᵢ v) ∨ (a ≈ᵢ u ∧ b ≈ᵢ v)
  facts
  intro ⟨X, ⟨f, s⟩, k⟩
  refine ⟨⟨Z, fun u v => (hZ u v).trans ⟨fun ⟨p, a⟩ => ?_, fun ⟨Y, ⟨⟨_, t⟩, l⟩, p⟩ => ⟨t u v p, (l v).2 ⟨u, p⟩⟩⟩⟩, ⟨κ, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, X, ⟨⟨f, s⟩, k⟩, p⟩, fun ⟨x, Y, ⟨_, l⟩, p⟩ => (l u).2 ⟨x, p⟩⟩⟩, fun u => ⟨fun ⟨x, Y, ⟨_, l⟩, p⟩ => (l u).2 ⟨x, p⟩, fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, X, ⟨⟨f, s⟩, k⟩, p⟩⟩⟩
  obtain ⟨Y, hY⟩ := ch X u v
  exact ⟨Y, ⟨⟨fun z a b p q => ((hY a z).1 p).elim (fun p => ((hY b z).1 q).elim (fun q => f z a b p.1 q.1) (fun q => (p.2 q.2).elim)) (fun p => ((hY b z).1 q).elim (fun q => (q.2 p.2).elim) (fun q => tr p.1 (sy q.1))),
    fun a b q => ((hY a b).1 q).elim (fun q => s a b q.1) (fun q => hol b P (sy q.1) (hor u P (sy q.2) p))⟩,
    fun w => ⟨fun c => (Classical.em (w ≈ᵢ v)).elim (fun e => ⟨u, (hY u w).2 (Or.inr ⟨re u, e⟩)⟩) (fun e => have ⟨x, q⟩ := (k w).1 c; ⟨x, (hY x w).2 (Or.inl ⟨q, e⟩)⟩), fun ⟨x, q⟩ => ((hY x w).1 q).elim (fun q => (k w).2 ⟨x, q.1⟩) (fun q => mem κ (sy q.2) a)⟩⟩, (hY u v).2 (Or.inr ⟨re u, re v⟩)⟩) by (
  obtain ⟨Z, hZ⟩ := rel% fun u v => P⟪u, v⟫ᵢ ∧ v ∈ᵢ κ
  intro ⟨X, ⟨f, s⟩, k⟩
  exact ⟨⟨Z, fun u v => (hZ u v).trans ⟨fun ⟨p, a⟩ => have ⟨x, q⟩ := (k v).1 a; (f v x q).elim, fun ⟨Y, ⟨⟨n, _⟩, _⟩, p⟩ => (n v u p).elim⟩⟩, ⟨κ, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, X, ⟨⟨f, s⟩, k⟩, p⟩, fun ⟨x, Y, ⟨_, l⟩, p⟩ => (l u).2 ⟨x, p⟩⟩⟩, fun u => ⟨fun ⟨x, Y, ⟨_, l⟩, p⟩ => (l u).2 ⟨x, p⟩, fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, X, ⟨⟨f, s⟩, k⟩, p⟩⟩⟩)

import PM.WithoutRed.FoProofs
/-!
  # ✱52 without the axiom of reducibility: what is granted

  Each proposition of ✱52 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_52_n`. No premiss on
  identity is made. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q52_1 q52_13 q52_14 q52_2 q52_22 q52_3 q52_45 q52_63 q52_7
granted q52_23 by (obtain ⟨s, hs⟩ := class% fun u => u ≈ x; obtain ⟨e, he⟩ := class% fun _ => False; facts; exact ⟨⟨s, x, hs⟩, ⟨e, fun ⟨y, hy⟩ => (he y).1 ((hy y).2 (re y))⟩⟩) by (obtain ⟨s, hs⟩ := class% fun _ => True; obtain ⟨e, he⟩ := class% fun _ => False; exact ⟨⟨e, fun u => (he u).1⟩, ⟨s, fun h => h x ((hs x).2 trivial)⟩⟩)
granted q52_24 by (obtain ⟨s, hs⟩ := class% fun u => u ≈ x; obtain ⟨e, he⟩ := class% fun _ => False; facts; exact ⟨fun h => h s ⟨x, hs⟩, fun h => have ⟨y, hy⟩ := h e; (he y).1 ((hy y).2 (re y))⟩) by (obtain ⟨s, hs⟩ := class% fun _ => True; obtain ⟨e, he⟩ := class% fun _ => False; exact ⟨fun h => h e fun u => (he u).1, fun h => h s x ((hs x).2 trivial)⟩)
granted q52_64 by (
  obtain ⟨z, hz⟩ := class% fun u => u ε α ∧ u ε β
  intro ⟨x, hx⟩
  facts
  by_cases k : x ε β
  · exact Or.inl ⟨x, fun u => ⟨fun a => (hx u).1 a.1, fun a => ⟨(hx u).2 a, mem β (sy a) k⟩⟩⟩
  · exact Or.inr ⟨z, hz, fun u a => k (mem β ((hx u).1 ((hz u).1 a).1) ((hz u).1 a).2)⟩) by (exact fun h => Or.inl fun u a => h u a.1)

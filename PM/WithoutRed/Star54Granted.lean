import PM.WithoutRed.FoProofs
/-!
  # ✱54 without the axiom of reducibility: what is granted

  Each proposition of ✱54 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_54_n`. No premiss on
  identity is made. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q54_1 q54_101 q54_102 q54_4 q54_42 q54_43 q54_5 q54_51 q54_52 q54_53
granted q54_27 by (
  facts
  exact (Classical.em (x ≈ᵢ y)).elim (fun k => Or.inl ⟨x, fun u => ⟨fun m => m.elim (fun m => m) (fun m => tr m (sy k)), Or.inl⟩⟩) (fun k => Or.inr ⟨x, y, k, fun _ => Iff.rfl⟩)) by (facts; fo_search 2)
granted q54_271 by (
  facts
  exact fun c => ⟨fun h => h.elim (fun ⟨x, k⟩ => ⟨x, x, fun u => (k u).trans ⟨Or.inl, fun m => m.elim (fun m => m) (fun m => m)⟩⟩) (fun ⟨x, y, _, k⟩ => ⟨x, y, k⟩), fun ⟨x, y, k⟩ => (Classical.em (x ≈ᵢ y)).elim (fun l => Or.inl ⟨x, fun u => (k u).trans ⟨fun m => m.elim (fun m => m) (fun m => tr m (sy l)), Or.inl⟩⟩) (fun l => Or.inr ⟨x, y, l, k⟩)⟩) by exact fun c => ⟨fun h => h.elim (fun h => h) (fun ⟨_, _, _, k⟩ => k), Or.inl⟩
granted q54_41 q54_411 by (
  facts
  intro ⟨x, y, n, k⟩ s
  by_cases p : x ∈ᵢ β
  · by_cases q : y ∈ᵢ β
    · exact Or.inr ⟨x, y, n, fun u => ⟨fun m => (k u).1 (s u m), fun m => m.elim (fun m => mem β (sy m) p) (fun m => mem β (sy m) q)⟩⟩
    · exact Or.inl (Or.inr ⟨x, fun u => ⟨fun m => ((k u).1 (s u m)).resolve_right (fun r => q (mem β r m)), fun m => mem β (sy m) p⟩⟩)
  · by_cases q : y ∈ᵢ β
    · exact Or.inl (Or.inr ⟨y, fun u => ⟨fun m => ((k u).1 (s u m)).resolve_left (fun r => p (mem β r m)), fun m => mem β (sy m) q⟩⟩)
    · exact Or.inl (Or.inl fun u m => ((k u).1 (s u m)).elim (fun r => p (mem β r m)) (fun r => q (mem β r m)))) by exact fun ⟨_, _, _, k⟩ s => Or.inl (Or.inl fun u m => k u (s u m))

import PM.WithoutRed.Principles
import PM.Star74
/-!
  # ✱74 without the axiom of reducibility: what is granted: ✱74·4 to ✱74·53

  Each proposition of ✱74 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_74_n`. No premiss on identity, on sums or on
  products is made. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q74_41 q74_44 q74_5 q74_51 q74_511
granted q74_4 by (
  exact ⟨fun h v ⟨w, ⟨u, p⟩, q⟩ => have ⟨_, _, _, a⟩ := (h u v).2 ⟨w, p, q⟩; a, fun h u v => ⟨fun ⟨w, p, q, _⟩ => ⟨w, p, q⟩, fun ⟨w, p, q⟩ => ⟨w, p, q, h v ⟨w, ⟨u, p⟩, q⟩⟩⟩⟩) by (
  exact ⟨fun h v ⟨w, ⟨u, p⟩, q⟩ => have ⟨_, _, _, a⟩ := (h u v).2 ⟨w, p, q⟩; a, fun h u v => ⟨fun ⟨w, p, q, _⟩ => ⟨w, p, q⟩, fun ⟨w, p, q⟩ => ⟨w, p, q, h v ⟨w, ⟨u, p⟩, q⟩⟩⟩⟩)
granted q74_42 by (
  exact fun h u => ⟨fun ⟨_, ⟨w, p, _⟩, _⟩ => ⟨w, p⟩, fun ⟨w, p⟩ => have ⟨v, a, q⟩ := h w ⟨u, p⟩; ⟨v, ⟨w, p, q⟩, a⟩⟩) by (
  exact fun h u => ⟨fun ⟨_, ⟨w, p, _⟩, _⟩ => ⟨w, p⟩, fun ⟨w, p⟩ => have ⟨v, a, q⟩ := h w ⟨u, p⟩; ⟨v, ⟨w, p, q⟩, a⟩⟩)
granted q74_43 by (
  exact fun h u => ⟨fun ⟨_, ⟨w, _, q⟩, a⟩ => ⟨⟨w, q⟩, a⟩, fun ⟨⟨w, q⟩, a⟩ => have ⟨v, p⟩ := h w ⟨u, a, q⟩; ⟨v, ⟨w, p, q⟩, a⟩⟩) by (
  exact fun h u => ⟨fun ⟨_, ⟨w, _, q⟩, a⟩ => ⟨⟨w, q⟩, a⟩, fun ⟨⟨w, q⟩, a⟩ => have ⟨v, p⟩ := h w ⟨u, a, q⟩; ⟨v, ⟨w, p, q⟩, a⟩⟩)
granted q74_52 by (
  facts
  have col : ∀ (X : Relᵢ) x y, (∀ a, X⟪a, y⟫ᵢ → a ≈ᵢ x) → X⟪x, y⟫ᵢ → ∀ a, X⟪a, y⟫ᵢ ↔ a ≈ᵢ x := fun X x y h p a => ⟨h a, fun s => hol y X (sy s) p⟩
  intro ⟨⟨f, d⟩, b⟩
  obtain ⟨x, p⟩ := d y b
  have c := col T x y (fun a q => f y a x ⟨⟨y, b, q⟩, q⟩ ⟨⟨y, b, p⟩, p⟩) p
  exact ⟨⟨x, fun a => ⟨fun q => (c a).1 q.2, fun s => ⟨⟨y, b, (c a).2 s⟩, (c a).2 s⟩⟩, c⟩, x, c⟩) by (
  exact fun ⟨⟨f, d⟩, b⟩ => have ⟨x, p⟩ := d y b; (f y x ⟨⟨y, b, p⟩, p⟩).elim)
granted q74_521 by (
  facts
  have row : ∀ (X : Relᵢ) x y, (∀ a, X⟪x, a⟫ᵢ → a ≈ᵢ y) → X⟪x, y⟫ᵢ → ∀ a, X⟪x, a⟫ᵢ ↔ a ≈ᵢ y := fun X x y h p a => ⟨h a, fun s => hor x X (sy s) p⟩
  intro ⟨⟨f, d⟩, b⟩
  obtain ⟨x, p⟩ := d y b
  have c := row T y x (fun a q => f y a x ⟨q, y, b, q⟩ ⟨p, y, b, p⟩) p
  exact ⟨⟨x, fun a => ⟨fun q => (c a).1 q.2, fun s => ⟨⟨y, b, (c a).2 s⟩, (c a).2 s⟩⟩, c⟩, x, c⟩) by (
  exact fun ⟨⟨f, d⟩, b⟩ => have ⟨x, p⟩ := d y b; (f y x ⟨p, y, b, p⟩).elim)
granted q74_53 by (
  facts
  have col : ∀ (X : Relᵢ) x y, (∀ a, X⟪a, y⟫ᵢ → a ≈ᵢ x) → X⟪x, y⟫ᵢ → ∀ a, X⟪a, y⟫ᵢ ↔ a ≈ᵢ x := fun X x y h p a => ⟨h a, fun s => hol y X (sy s) p⟩
  intro ⟨⟨⟨f, m⟩, d⟩, b⟩ x
  obtain ⟨w, p⟩ := d y b
  exact ⟨fun ⟨z, k, t⟩ => m w x y ⟨⟨y, b, p⟩, hol x T (sy ((k w).1 p)) t⟩ ⟨⟨y, b, p⟩, p⟩, fun s => ⟨w, col T w y (fun a q => f y a w ⟨⟨y, b, q⟩, q⟩ ⟨⟨y, b, p⟩, p⟩) p, hor w T (sy s) p⟩⟩) by (
  exact fun ⟨⟨⟨f, m⟩, d⟩, b⟩ => have ⟨x, p⟩ := d y b; (f y x ⟨⟨y, b, p⟩, p⟩).elim)

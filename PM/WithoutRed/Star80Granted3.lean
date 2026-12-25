import PM.WithoutRed.Principles
import PM.Star80
/-!
  # ✱80 without the axiom of reducibility: what is granted: ✱80·27 to ✱80·34

  Each proposition of ✱80 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_80_n`. No premiss on identity, on sums or on
  products is made. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q80_27 q80_28 q80_29 q80_291 q80_31 q80_33
granted q80_3 by (
  facts
  have col : ∀ (X : Relᵢ) x y, (∀ a, X⟪a, y⟫ᵢ → a ≈ᵢ x) → X⟪x, y⟫ᵢ → ∀ a, X⟪a, y⟫ᵢ ↔ a ≈ᵢ x := fun X x y h p a => ⟨h a, fun s => hol y X (sy s) p⟩
  exact fun ⟨⟨⟨f, _⟩, k⟩, b⟩ => have ⟨x, p⟩ := (k y).1 b; ⟨x, col R x y (fun a q => f y a x q p) p⟩) by (
  exact fun ⟨⟨⟨f, _⟩, k⟩, b⟩ => have ⟨x, p⟩ := (k y).1 b; (f y x p).elim)
granted q80_32 by (
  facts
  have col : ∀ (X : Relᵢ) x y, (∀ a, X⟪a, y⟫ᵢ → a ≈ᵢ x) → X⟪x, y⟫ᵢ → ∀ a, X⟪a, y⟫ᵢ ↔ a ≈ᵢ x := fun X x y h p a => ⟨h a, fun s => hol y X (sy s) p⟩
  exact fun ⟨⟨f, s⟩, k⟩ => ⟨⟨fun b => have ⟨x, p⟩ := (k y).1 b; ⟨x, col R x y (fun a q => f y a x q p) p⟩, fun ⟨z, c⟩ => (k y).2 ⟨z, (c z).2 (re z)⟩⟩, ⟨fun ⟨z, c⟩ => ⟨z, c, s z y ((c z).2 (re z))⟩, fun ⟨z, c, _⟩ => ⟨z, c⟩⟩⟩) by (
  facts
  exact fun ⟨⟨f, s⟩, k⟩ => ⟨⟨fun b => have ⟨x, p⟩ := (k y).1 b; (f y x p).elim, fun ⟨z, c⟩ => (k y).2 ⟨z, (c z).2 (re z)⟩⟩, ⟨fun ⟨z, c⟩ => ⟨z, c, s z y ((c z).2 (re z))⟩, fun ⟨z, c, _⟩ => ⟨z, c⟩⟩⟩)
granted q80_34 by (
  facts
  have col : ∀ (X : Relᵢ) x y, (∀ a, X⟪a, y⟫ᵢ → a ≈ᵢ x) → X⟪x, y⟫ᵢ → ∀ a, X⟪a, y⟫ᵢ ↔ a ≈ᵢ x := fun X x y h p a => ⟨h a, fun s => hol y X (sy s) p⟩
  exact fun ⟨⟨f, _⟩, k⟩ => ⟨fun y b => have ⟨x, p⟩ := (k y).1 b; ⟨x, col R x y (fun a q => f y a x q p) p⟩, fun u => ⟨fun ⟨x, p⟩ => ⟨x, (k x).2 ⟨u, p⟩, p⟩, fun ⟨x, _, p⟩ => ⟨x, p⟩⟩⟩) by (
  exact fun ⟨⟨f, _⟩, k⟩ => ⟨fun y b => have ⟨x, p⟩ := (k y).1 b; (f y x p).elim, fun u => ⟨fun ⟨x, p⟩ => ⟨x, (k x).2 ⟨u, p⟩, p⟩, fun ⟨x, _, p⟩ => ⟨x, p⟩⟩⟩)

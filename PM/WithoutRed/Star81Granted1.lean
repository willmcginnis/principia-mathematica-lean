import PM.WithoutRed.Principles
import PM.Star81
/-!
  # ✱81 without the axiom of reducibility: what is granted: ✱81·1 to ✱81·211

  Each proposition of ✱81 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_81_n`. No premiss on identity, on sums or on
  products is made. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q81_1 q81_11 q81_12 q81_13 q81_14 q81_2
granted q81_15 by (
  facts
  have col : ∀ (X : Relᵢ) x y, (∀ a, X⟪a, y⟫ᵢ → a ≈ᵢ x) → X⟪x, y⟫ᵢ → ∀ a, X⟪a, y⟫ᵢ ↔ a ≈ᵢ x := fun X x y h p a => ⟨h a, fun s => hol y X (sy s) p⟩
  intro ⟨⟨m, ⟨f, s⟩, k⟩, b⟩ c
  obtain ⟨w, r⟩ := (k y).1 b
  have c0 := col R w y (fun a q => f y a w q r) r
  have E : ∀ u, u ≈ᵢ w ↔ (∃ x, R⟪u, x⟫ᵢ) ∧ P⟪u, y⟫ᵢ := fun u => ⟨fun e => ⟨⟨y, (c0 u).2 e⟩, s u y ((c0 u).2 e)⟩, fun ⟨⟨x, q⟩, p⟩ => (c0 u).1 (hor u R (m u x y ⟨s u x q, (k x).2 ⟨u, q⟩⟩ ⟨p, b⟩) q)⟩
  exact ⟨fun ⟨z, d, e⟩ u => (e u).trans ⟨fun h => (E u).1 (tr h (sy ((d w).1 r))), fun h => tr ((E u).2 h) ((d w).1 r)⟩, fun e => ⟨w, c0, fun u => (e u).trans (E u).symm⟩⟩) by (
  exact fun ⟨⟨_, ⟨f, _⟩, k⟩, b⟩ => have ⟨x, p⟩ := (k y).1 b; (f y x p).elim)
granted q81_211 by (
  facts
  intro f S ⟨⟨g, s⟩, k⟩
  refine ⟨fun y a => ?_, fun x ⟨v, p⟩ => ⟨v, (k v).2 ⟨x, p⟩, s x v p⟩⟩
  obtain ⟨w, r⟩ := (k y).1 a
  exact ⟨w, fun u => ⟨fun ⟨⟨x, q⟩, p⟩ => g y u w (hor u S (f u x y ⟨s u x q, (k x).2 ⟨u, q⟩⟩ ⟨p, a⟩) q) r, fun e => have q := hol y S (sy e) r; ⟨⟨y, q⟩, s u y q⟩⟩⟩) by (
  intro f S ⟨⟨g, s⟩, k⟩
  exact ⟨fun y a u ⟨⟨x, p⟩, _⟩ => g x u p, fun x ⟨v, p⟩ => (g v x p).elim⟩)

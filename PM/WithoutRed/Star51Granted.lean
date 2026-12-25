import PM.WithoutRed.FoProofs
/-!
  # ✱51 without the axiom of reducibility: what is granted

  Each proposition of ✱51 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_51_n`. No premiss on
  identity is made. The statement is the library's own, at these letters.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q51_12 q51_131 q51_25 q51_401 q51_421 q51_53 q51_58
granted q51_17 by (obtain ⟨s, hs⟩ := class% fun u => True; have ex := fun u => class% fun v => v ≈ u; exact ⟨⟨s, fun u => ⟨fun _ => ex u, fun _ => (hs u).2 trivial⟩⟩, ex⟩) by (obtain ⟨s, hs⟩ := class% fun u => True; obtain ⟨e, he⟩ := class% fun u => False; exact ⟨⟨s, fun u => ⟨fun _ => ⟨e, fun u => (he u).1⟩, fun _ => (hs u).2 trivial⟩⟩, ⟨e, fun u => (he u).1⟩⟩)
granted q51_52 by (
  constructor
  · intro ⟨z, h⟩
    facts
    have hz := (h z).2 (re z)
    exact ⟨α, fun y => ⟨fun ⟨z', k, l⟩ u => (l u).trans (((k z').2 (re z')) u).symm, fun l => ⟨z, h, fun u => (l u).trans (hz u)⟩⟩, fun _ => Iff.rfl⟩
  · intro ⟨z, h, _⟩
    obtain ⟨z', k, _⟩ := (h z).2 fun _ => Iff.rfl
    exact ⟨z', k⟩) by (
  constructor
  · intro ⟨z, h⟩
    facts
    have hz := (h z).2 (re z)
    exact ⟨α, fun y => ⟨fun ⟨z', _, l⟩ u => ⟨fun a => absurd a (l u), fun a => absurd a (hz u)⟩, fun l => ⟨z, h, fun u a => hz u ((l u).1 a)⟩⟩, fun _ => Iff.rfl⟩
  · intro ⟨z, h, _⟩
    obtain ⟨z', k, _⟩ := (h z).2 fun _ => Iff.rfl
    exact ⟨z', k⟩)

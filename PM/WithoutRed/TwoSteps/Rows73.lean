import PM.WithoutRed.TwoSteps.Match
/-!
  ✱73·69, ✱73·7 and ✱73·801 to ·84 from `HU`. ✱73·7 has "α sm β" for a premiss, and so that "sm" is given.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem
by_sums q73_801
by_sums q73_84
by_sums q73_81 by (have g := ‹Good _›; obtain ⟨z, hz⟩ := prod_cls g hU κ; exact fun ⟨h, k⟩ => ⟨z, hz, chain_prod h k hz⟩)
by_sums q73_82 by (have g := ‹Good _›; obtain ⟨z, hz⟩ := prod_cls g hU κ; exact fun ⟨⟨h, k⟩, n⟩ =>
  have s := chain_split g (idt_of_sums g hU) h k hz
  have m : ¬ x ∈ᵢ z := fun l => n (((s x).mp l).imp id fun ⟨y, a, b⟩ => ⟨y, (hz y).mp a, b⟩)
  ⟨fun u => ⟨fun l => l.1, fun l => ⟨l, fun e => m (in_sub g z e ((hz u).mpr l))⟩⟩, fun l => m ((hz x).mpr l)⟩)
by_sums q73_83 by (have g := ‹Good _›; obtain ⟨z, hz⟩ := prod_cls g hU κ; exact fun ⟨h, k⟩ =>
  have s := fun u => (hz u).symm.trans ((chain_split g (idt_of_sums g hU) h k hz u).trans (or_congr Iff.rfl (exists_congr fun y => and_congr (hz y) Iff.rfl)))
  ⟨fun u => ⟨fun l => ((s u).mp l.1).elim (fun m => absurd m l.2) id, fun l => ⟨(s u).mpr (.inr l), fun m => m.2 (l.elim fun y a => ⟨y, a.2⟩)⟩⟩, s⟩)
by_sums q73_69 by (have g := ‹Good _›; obtain ⟨x, hx⟩ := rel% fun u v => R⟪u, v⟫ᵢ ∨ (i⟪u, v⟫ᵢ ∧ v ε γ); exact fun ⟨⟨⟨⟨o, a⟩, b⟩, c⟩, d⟩ =>
  have hx := fun u v => (hx u v).trans (or_congr Iff.rfl (and_congr (hi u v) Iff.rfl))
  have m := match_union g x hx o a b c d
  ⟨⟨⟨fun w ⟨u, k⟩ => have ⟨z, hz⟩ := m.1.1.1 w ⟨u, (hx u w).mpr k⟩; ⟨z, fun t => (hx t w).symm.trans (hz t)⟩,
      fun w ⟨u, k⟩ => have ⟨z, hz⟩ := m.1.1.2 w ⟨u, (hx w u).mpr k⟩; ⟨z, fun t => (hx w t).symm.trans (hz t)⟩⟩, fun u => (m.1.2 u).trans (exists_congr (hx u))⟩, fun u => (m.2 u).trans (exists_congr fun v => hx v u)⟩)
by_sums q73_7 by (
  have g := ‹Good _›
  intro ⟨⟨⟨G, R, ⟨o, a⟩, b⟩, c⟩, d⟩
  obtain ⟨x, hx⟩ := rel% fun u v => R⟪u, v⟫ᵢ ∨ (i⟪u, v⟫ᵢ ∧ v ε γ)
  exact ⟨G, x, match_union g x (fun u v => (hx u v).trans (or_congr Iff.rfl (and_congr (hi u v) Iff.rfl))) o a b c d⟩)
-- its hypothesis has "sm" of two classes, and so supplies the printed sign (✱21·01)
by_sums q73_88 by (exact fun ⟨⟨⟨m, n⟩, h⟩, k⟩ => ⟨m.1, match_crossed ‹Good _› hU m.2 n.2 h k⟩)

import PM.WithoutRed.Principles
import PM.WithoutRed.Separated
import PM.Star51
import PM.Star52
import PM.Star53
import PM.Star54
import PM.Star56
/-!
  # ✱51 to ✱56 without the axiom of reducibility: ten propositions, and one class of one individual

  For each of ✱51·55·57·59, ✱52·4·41, ✱53·231·31, ✱54·55·56 and ✱56·26, for individuals and with predicative letters: `gives_unit_c`, that if c holds for all letters, then identity between individuals is
  predicative wherever some class of one individual is given (`UnitIdentity`, PM/WithoutRed/Principles.lean); and `with_unit_c`, the converse. So in a system that grants what the third reading does, c is
  a theorem for all letters if and only if that conditional is. That c is not a theorem there is shown in the files Star51Identity to Star56Identity.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

gives_unit q51_55 by (
  exact fun _ => ⟨i, hi⟩) by (
  refine fun ⟨a, s, hs⟩ => False.elim ?_
  facts
  obtain ⟨z, k⟩ := (h s).2 ⟨a, hs⟩
  exact (k z).2 (re z) a ((hs a).2 (re a)))
gives_unit q51_57 by (
  exact fun _ => ⟨i, hi⟩) by (
  refine fun ⟨a, s, hs⟩ => False.elim ?_
  facts
  obtain ⟨z, k, _⟩ := (h (ψ := s)).2.2 ⟨a, hs⟩
  exact (k z).2 (re z) a ((hs a).2 (re a)))
gives_unit q51_59 by (
  exact fun _ => ⟨i, hi⟩) by (
  refine fun ⟨a, s, hs⟩ => False.elim ?_
  facts
  obtain ⟨z, k, _⟩ := (h (ψ := s) (χ := s)).2 ⟨a, hs, (hs a).2 (re a)⟩
  exact (k z).2 (re z) a ((hs a).2 (re a)))
gives_unit q52_41 by (
  exact fun _ => ⟨i, hi⟩) by (
  refine fun ⟨a, s, hs⟩ => False.elim ?_
  facts
  obtain ⟨x, y, ⟨k, l⟩, m⟩ := (h s).1 ⟨⟨a, (hs a).2 (re a)⟩, fun k => k a ((hs a).2 (re a))⟩
  exact m (tr ((hs x).1 k) (sy ((hs y).1 l))))
gives_unit q52_4 by (
  exact fun _ => ⟨i, hi⟩) by (
  refine fun ⟨a, s, hs⟩ => False.elim ?_
  facts
  have := (h s).2 fun x y k => tr ((hs x).1 k.1) (sy ((hs y).1 k.2))
  have k := (hs a).2 (re a)
  grind)
gives_unit q53_231 by (
  exact fun _ => ⟨i, hi⟩) by (
  refine fun ⟨a, s, hs⟩ => False.elim ?_
  facts
  exact ((h (α := s) (y := a)).1 fun x m => (hs x).1 m).elim (fun m => m a ((hs a).2 (re a))) (fun m => m a ((hs a).2 (re a))))
gives_unit q53_31 by (
  exact fun _ => ⟨i, hi⟩) by (
  refine fun ⟨a, s, hs⟩ => False.elim ?_
  obtain ⟨r, hr⟩ := rel% fun u _ => u ε s
  facts
  obtain ⟨_, k⟩ := h (R := r) (x := a) ⟨a, fun u => (hr u a).trans (hs u)⟩
  obtain ⟨_, _, m⟩ := (k s).2 fun u => (hr u a).symm
  exact m a ((hs a).2 (re a)))
gives_unit q54_55 q54_56 by (
  exact fun _ => ⟨i, hi⟩) by (
  refine fun ⟨a, s, hs⟩ => False.elim ?_
  have h := h
  first | have h := h (α := s) | skip
  first | have h := h s | skip
  facts
  have := (hs a).2 (re a)
  grind)
gives_unit q56_26 by (
  exact fun _ => ⟨i, hi⟩) by (
  refine fun ⟨a, s, hs⟩ => False.elim ?_
  obtain ⟨r, hr⟩ := rel% fun u v => u ε s ∧ v ε s
  facts
  have k := (h (R := r)).2 fun x y z w m => ⟨tr ((hs x).1 ((hr x y).1 m.1).1) (sy ((hs z).1 ((hr z w).1 m.2).1)), tr ((hs y).1 ((hr x y).1 m.1).2) (sy ((hs w).1 ((hr z w).1 m.2).2))⟩
  have m := (hr a a).2 ⟨(hs a).2 (re a), (hs a).2 (re a)⟩
  exact k.elim (fun k => k a a m) (fun k => k a a m))
with_unit q51_55 by (
  fo?) by (
  have nu : ∀ a φ, ¬ ∀ x, x ε φ ↔ x ≈ a := fun a φ e => no (s ⟨a, φ, e⟩)
  clear s
  facts
  have al : ∀ (P : Prop) z, ¬ ∀ x, P ↔ x ≈ z := fun P z h => have ⟨a, b, n⟩ := apart
    have p := (h z).2 (re z); n (tr ((h a).1 p) (sy ((h b).1 p)))
  exact ⟨fun ⟨z, h⟩ => (al _ z h).elim, fun ⟨z, h⟩ => (nu z _ h).elim⟩)
with_unit q51_57 by (
  fo?) by (
  have nu : ∀ a φ, ¬ ∀ x, x ε φ ↔ x ≈ a := fun a φ e => no (s ⟨a, φ, e⟩)
  clear s
  facts
  have al : ∀ (P : Prop) z, ¬ ∀ x, P ↔ x ≈ z := fun P z h => have ⟨a, b, n⟩ := apart
    have p := (h z).2 (re z); n (tr ((h a).1 p) (sy ((h b).1 p)))
  exact ⟨⟨fun ⟨z, h⟩ => (al _ z h).elim, fun ⟨z, h, _⟩ => (al _ z h).elim⟩, fun ⟨z, h, _⟩ => (al _ z h).elim, fun ⟨z, h⟩ => (nu z _ h).elim⟩)
with_unit q51_59 by (
  fo?) by (
  have nu : ∀ a φ, ¬ ∀ x, x ε φ ↔ x ≈ a := fun a φ e => no (s ⟨a, φ, e⟩)
  clear s
  facts
  have al : ∀ (P : Prop) z, ¬ ∀ x, P ↔ x ≈ z := fun P z h => have ⟨a, b, n⟩ := apart
    have p := (h z).2 (re z); n (tr ((h a).1 p) (sy ((h b).1 p)))
  exact ⟨fun ⟨z, h, _⟩ => (al _ z h).elim, fun ⟨z, h, _⟩ => (nu z _ h).elim⟩)
with_unit q52_4 by (
  facts
  constructor
  · intro h x y ⟨a, b⟩
    exact h.elim (fun ⟨z, h⟩ => tr ((h x).1 a) (sy ((h y).1 b))) (fun h => absurd a (h x))
  · intro h
    by_cases k : ∃ x, x ∈ᵢ α
    · obtain ⟨x, k⟩ := k
      exact Or.inl ⟨x, fun u => ⟨fun a => h u x ⟨a, k⟩, fun a => mem α (sy a) k⟩⟩
    · exact Or.inr fun u a => k ⟨u, a⟩) by (
  have nu : ∀ a φ, ¬ ∀ x, x ε φ ↔ x ≈ a := fun a φ e => no (s ⟨a, φ, e⟩)
  clear s
  facts
  have tw : ∀ φ a, a ε φ → ∃ b, b ε φ ∧ ¬ b ≈ a := fun φ a m => Classical.byContradiction fun c =>
    nu a φ fun x => ⟨fun k => Classical.byContradiction fun n => c ⟨x, k, n⟩, fun e => mem φ (sy e) m⟩
  exact ⟨fun h x _ m => (h.elim (· x m.1) (· x m.1)).elim, fun h => Or.inl fun x m => have ⟨y, k, n⟩ := tw α x m; n (h y x ⟨k, m⟩)⟩)
with_unit q52_41 by (
  fo?) by (
  have nu : ∀ a φ, ¬ ∀ x, x ε φ ↔ x ≈ a := fun a φ e => no (s ⟨a, φ, e⟩)
  clear s
  facts
  have tw : ∀ φ a, a ε φ → ∃ b, b ε φ ∧ ¬ b ≈ a := fun φ a m => Classical.byContradiction fun c =>
    nu a φ fun x => ⟨fun k => Classical.byContradiction fun n => c ⟨x, k, n⟩, fun e => mem φ (sy e) m⟩
  exact ⟨fun ⟨⟨x, m⟩, _⟩ => have ⟨y, k, n⟩ := tw α x m; ⟨y, x, ⟨k, m⟩, n⟩, fun ⟨x, _, ⟨m, _⟩, _⟩ => ⟨⟨x, m⟩, fun k => k x m⟩⟩)
with_unit q53_231 by (
  fo?) by (
  have nu : ∀ a φ, ¬ ∀ x, x ε φ ↔ x ≈ a := fun a φ e => no (s ⟨a, φ, e⟩)
  clear s
  facts
  have tw : ∀ φ a, a ε φ → ∃ b, b ε φ ∧ ¬ b ≈ a := fun φ a m => Classical.byContradiction fun c =>
    nu a φ fun x => ⟨fun k => Classical.byContradiction fun n => c ⟨x, k, n⟩, fun e => mem φ (sy e) m⟩
  exact ⟨fun h => Or.inl fun x m => have ⟨z, k, n⟩ := tw α x m; n (tr (h z k) (sy (h x m))), fun h x m => (h.elim (· x m) (· x m)).elim⟩)
with_unit q53_31 by (
  fo?) by (
  have nu : ∀ a φ, ¬ ∀ x, x ε φ ↔ x ≈ a := fun a φ e => no (s ⟨a, φ, e⟩)
  clear s
  obtain ⟨c, hc⟩ := class% fun u => R⟪u, x⟫
  facts
  exact fun ⟨z, k⟩ => (nu z c fun u => (hc u).trans (k u)).elim)
with_unit q54_55 by (
  facts
  intro c
  constructor
  · intro h x y ⟨⟨a, b⟩, n⟩
    rcases h with ((h | ⟨z, h⟩) | ⟨z, w, _, h⟩)
    · exact absurd a (h x)
    · exact absurd (tr ((h x).1 a) (sy ((h y).1 b))) n
    · have := (h x).1 a
      have := (h y).1 b
      intro u
      have := h u
      grind
  · intro h
    by_cases k : ∃ x, x ∈ᵢ c
    · obtain ⟨x, k⟩ := k
      by_cases l : ∃ y, y ∈ᵢ c ∧ ¬ x ≈ᵢ y
      · obtain ⟨y, l, n⟩ := l
        exact Or.inr ⟨x, y, n, h x y ⟨⟨k, l⟩, n⟩⟩
      · exact Or.inl (Or.inr ⟨x, fun u => ⟨fun m => sy (Classical.byContradiction fun n => l ⟨u, m, n⟩), fun m => mem c (sy m) k⟩⟩)
    · exact Or.inl (Or.inl fun u m => k ⟨u, m⟩)) by (
  have nu : ∀ a φ, ¬ ∀ x, x ε φ ↔ x ≈ a := fun a φ e => no (s ⟨a, φ, e⟩)
  clear s
  facts
  have tw : ∀ φ a, a ε φ → ∃ b, b ε φ ∧ ¬ b ≈ a := fun φ a m => Classical.byContradiction fun c =>
    nu a φ fun x => ⟨fun k => Classical.byContradiction fun n => c ⟨x, k, n⟩, fun e => mem φ (sy e) m⟩
  exact fun u => ⟨fun h x y m => (h.elim (·.elim (· x m.1.1) (· x m.1.1)) (fun ⟨_, _, _, k⟩ => k x m.1.1)).elim,
    fun h => Or.inl (Or.inl fun x m => have ⟨y, k, n⟩ := tw u x m; h y x ⟨⟨k, m⟩, n⟩ x m)⟩)
with_unit q54_56 by (
  facts
  constructor
  · intro h
    by_cases k : ∃ x, x ∈ᵢ α
    · obtain ⟨x, k⟩ := k
      by_cases l : ∃ y, y ∈ᵢ α ∧ ¬ x ≈ᵢ y
      · obtain ⟨y, l, n⟩ := l
        by_cases p : ∃ z, (z ∈ᵢ α ∧ ¬ x ≈ᵢ z) ∧ ¬ y ≈ᵢ z
        · obtain ⟨z, ⟨p, q⟩, r⟩ := p
          exact ⟨x, y, z, ⟨⟨⟨⟨k, l⟩, p⟩, n⟩, q⟩, r⟩
        · exact absurd (Or.inr ⟨x, y, n, fun u => ⟨fun m => Classical.byContradiction fun q => p ⟨u, ⟨m, fun r => q (Or.inl (sy r))⟩, fun r => q (Or.inr (sy r))⟩, fun m => m.elim (fun m => mem α (sy m) k) (fun m => mem α (sy m) l)⟩⟩) h
      · exact absurd (Or.inl (Or.inr ⟨x, fun u => ⟨fun m => sy (Classical.byContradiction fun n => l ⟨u, m, n⟩), fun m => mem α (sy m) k⟩⟩)) h
    · exact absurd (Or.inl (Or.inl fun u m => k ⟨u, m⟩)) h
  · intro ⟨x, y, z, ⟨⟨⟨⟨a, b⟩, c⟩, n⟩, p⟩, q⟩ h
    rcases h with ((h | ⟨w, h⟩) | ⟨v, w, _, h⟩)
    · exact h x a
    · exact n (tr ((h x).1 a) (sy ((h y).1 b)))
    · have := (h x).1 a
      have := (h y).1 b
      have := (h z).1 c
      grind) by (
  have nu : ∀ a φ, ¬ ∀ x, x ε φ ↔ x ≈ a := fun a φ e => no (s ⟨a, φ, e⟩)
  clear s
  have meet : ∀ t : Clsᵢ, ∃ c : Clsᵢ, ∀ u, u ε c ↔ u ε α ∧ u ε t := fun t => class% fun u => u ε α ∧ u ε t
  facts
  have tw : ∀ φ a, a ε φ → ∃ b, b ε φ ∧ ¬ b ≈ a := fun φ a m => Classical.byContradiction fun c =>
    nu a φ fun x => ⟨fun k => Classical.byContradiction fun n => c ⟨x, k, n⟩, fun e => mem φ (sy e) m⟩
  constructor
  · intro h
    have ⟨x, m⟩ : ∃ x, x ε α := Classical.byContradiction fun k => h (Or.inl (Or.inl fun u m => k ⟨u, m⟩))
    obtain ⟨y, k, n⟩ := tw α x m
    obtain ⟨t, p, q⟩ := PM.WithoutRed.Sem.apart_by n
    obtain ⟨c, hc⟩ := meet t
    obtain ⟨z, l, o⟩ := tw c y ((hc y).2 ⟨k, p⟩)
    have l := (hc z).1 l
    exact ⟨x, y, z, ⟨⟨⟨⟨m, k⟩, l.1⟩, fun e => n (sy e)⟩, fun e => q (mem t (sy e) l.2)⟩, fun e => o (sy e)⟩
  · exact fun ⟨x, _, _, ⟨⟨⟨⟨m, _⟩, _⟩, _⟩, _⟩, _⟩ h => h.elim (·.elim (· x m) (· x m)) (fun ⟨_, _, _, k⟩ => k x m))
with_unit q56_26 by (
  facts
  constructor
  · exact fun h x y z w ⟨r, s⟩ => h.elim (fun ⟨a, b, l⟩ => ⟨tr ((l x y).1 r).1 (sy ((l z w).1 s).1), tr ((l x y).1 r).2 (sy ((l z w).1 s).2)⟩) (fun h => absurd r (h x y))
  · intro h
    by_cases k : ∃ u v, R⟪u, v⟫ᵢ
    · obtain ⟨u, v, r⟩ := k
      exact Or.inl ⟨u, v, fun p q => ⟨fun s => h p q u v ⟨s, r⟩, fun m => hor p R (sy m.2) (hol v R (sy m.1) r)⟩⟩
    · exact Or.inr fun u v r => k ⟨u, v, r⟩) by (
  have nu : ∀ a φ, ¬ ∀ x, x ε φ ↔ x ≈ a := fun a φ e => no (s ⟨a, φ, e⟩)
  clear s
  have col : ∀ v, ∃ c : Clsᵢ, ∀ u, u ε c ↔ R⟪u, v⟫ := fun v => class% fun u => R⟪u, v⟫
  facts
  have tw : ∀ φ a, a ε φ → ∃ b, b ε φ ∧ ¬ b ≈ a := fun φ a m => Classical.byContradiction fun c =>
    nu a φ fun x => ⟨fun k => Classical.byContradiction fun n => c ⟨x, k, n⟩, fun e => mem φ (sy e) m⟩
  constructor
  · exact fun h x y _ _ m => (h.elim (· x y m.1) (· x y m.1)).elim
  · intro h
    refine Or.inl fun u v m => ?_
    obtain ⟨c, hc⟩ := col v
    obtain ⟨b, k, n⟩ := tw c u ((hc u).2 m)
    exact n (h b v u v ⟨(hc b).1 k, m⟩).1)

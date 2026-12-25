import PM.WithoutRed.SimilarHigh
import PM.Star80
/-!
  # ✱80·83 and ✱80·84 without the axiom of reducibility: multiplicative classes that do not vanish

  That a relation holds, where the relation is `sm` without a bar (✱73·02), requires that `sm` itself be given between the two types. PM/WithoutRed/SimilarHigh.lean shows that it is. ✱80·83 needs nothing of the kind.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q80_83 by (
  have gv := fun z : Clsᵢ => rels% fun S => ((∀ z x y, S⟪x, z⟫ᵢ → S⟪y, z⟫ᵢ → x ≈ᵢ y) ∧ ∀ x y, S⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ z ↔ ∃ x, S⟪x, u⟫ᵢ
  refine ⟨fun z n => ?_, fun z n => ⟨z, fun u => ⟨fun ⟨_, h⟩ v => ?_, fun h => ⟨n, fun S => and_congr_right fun _ => forall_congr' fun v => iff_congr (h v).symm Iff.rfl⟩⟩⟩⟩
  · obtain ⟨L, hL⟩ := gv z
    exact ⟨L, fun U => ⟨fun ⟨_, h⟩ S => (h S).trans (hL S).symm, fun h => ⟨fun a => n fun S s => a S ((h S).2 ((hL S).2 s)), fun S => (h S).trans (hL S)⟩⟩⟩
  · refine Classical.byContradiction fun e => n fun S s => e ?_
    exact (((h S).1 s).2 v).trans (s.2 v).symm) by (
  have gv := fun z : Clsᵢ => rels% fun S => ((∀ z x, ¬ S⟪x, z⟫ᵢ) ∧ ∀ x y, S⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ z ↔ ∃ x, S⟪x, u⟫ᵢ
  refine ⟨fun z n => ?_, fun z n => ⟨z, fun u => ⟨fun ⟨_, h⟩ v => ?_, fun h => ⟨n, fun S => and_congr_right fun _ => forall_congr' fun v => iff_congr (h v).symm Iff.rfl⟩⟩⟩⟩
  · obtain ⟨L, hL⟩ := gv z
    exact ⟨L, fun U => ⟨fun ⟨_, h⟩ S => (h S).trans (hL S).symm, fun h => ⟨fun a => n fun S s => a S ((h S).2 ((hL S).2 s)), fun S => (h S).trans (hL S)⟩⟩⟩
  · refine Classical.byContradiction fun e => n fun S s => e ?_
    exact (((h S).1 s).2 v).trans (s.2 v).symm)
granted q80_84 by (
  have sm := PM.WithoutRed.Sem.sm_high ‹PM.WithoutRed.Good _›
  obtain ⟨D, hD⟩ := tab% (.rel (.cls (.rel (.ind .ind) (.ind .ind))) (.cls (.ind .ind))) fun U c => c ∈ᶜ κ ∧ ∀ S : Relᵢ, S ∈ᵣ U ↔ ((∀ z x y, S⟪x, z⟫ᵢ → S⟪y, z⟫ᵢ → x ≈ᵢ y) ∧ ∀ x y, S⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ c ↔ ∃ x, S⟪x, u⟫ᵢ
  have pd := fun c : Clsᵢ => rels% fun S => ((∀ z x y, S⟪x, z⟫ᵢ → S⟪y, z⟫ᵢ → x ≈ᵢ y) ∧ ∀ x y, S⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ c ↔ ∃ x, S⟪x, u⟫ᵢ
  factsK
  intro n
  have ne : ∀ c, c ∈ᶜ κ → ∃ S : Relᵢ, ((∀ z x y, S⟪x, z⟫ᵢ → S⟪y, z⟫ᵢ → x ≈ᵢ y) ∧ ∀ x y, S⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ c ↔ ∃ x, S⟪x, u⟫ᵢ := fun c k => Classical.byContradiction fun e => n ⟨c, k, fun S s => e ⟨S, s⟩⟩
  have cod : ∀ c, c ∈ᶜ κ ↔ ∃ U, PM.WithoutRed.Sem.Ho _ _ D U c := fun c => ⟨fun k => have ⟨U, h⟩ := pd c; ⟨U, (hD U c).2 ⟨k, h⟩⟩, fun ⟨U, p⟩ => ((hD U c).1 p).1⟩
  refine ⟨sm, D, ⟨⟨⟨⟨κ, cod⟩, fun c U U' p q S => (((hD U c).1 p).2 S).trans (((hD U' c).1 q).2 S).symm⟩, fun c' ⟨U, ⟨a, p⟩, e⟩ => ⟨a, fun u => (e u).trans ⟨fun q => ?_, fun h => ?_⟩⟩⟩, fun U => ⟨fun ⟨c, k, h⟩ => ⟨c, (hD U c).2 ⟨k, h⟩⟩, fun ⟨c, p⟩ => ⟨c, (hD U c).1 p⟩⟩⟩, cod⟩
  · obtain ⟨k, h⟩ := (hD U a).1 p
    obtain ⟨S, s⟩ := ne a k
    exact fun v => ((((hD U u).1 q).2 S).1 ((h S).2 s)).2 v |>.trans (s.2 v).symm
  · obtain ⟨k, i⟩ := (hD U a).1 p
    exact (hD U u).2 ⟨(ic κ u a h).2 k, fun S => (i S).trans (and_congr_right fun _ => forall_congr' fun v => iff_congr (h v).symm Iff.rfl)⟩) by (
  have sm := PM.WithoutRed.Sem.sm_high ‹PM.WithoutRed.Good _›
  obtain ⟨D, hD⟩ := tab% (.rel (.cls (.rel (.ind .ind) (.ind .ind))) (.cls (.ind .ind))) fun U c => c ∈ᶜ κ ∧ ∀ S : Relᵢ, S ∈ᵣ U ↔ ((∀ z x, ¬ S⟪x, z⟫ᵢ) ∧ ∀ x y, S⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ c ↔ ∃ x, S⟪x, u⟫ᵢ
  have pd := fun c : Clsᵢ => rels% fun S => ((∀ z x, ¬ S⟪x, z⟫ᵢ) ∧ ∀ x y, S⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ c ↔ ∃ x, S⟪x, u⟫ᵢ
  factsK
  intro n
  have ne : ∀ c, c ∈ᶜ κ → ∃ S : Relᵢ, ((∀ z x, ¬ S⟪x, z⟫ᵢ) ∧ ∀ x y, S⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ c ↔ ∃ x, S⟪x, u⟫ᵢ := fun c k => Classical.byContradiction fun e => n ⟨c, k, fun S s => e ⟨S, s⟩⟩
  have cod : ∀ c, c ∈ᶜ κ ↔ ∃ U, PM.WithoutRed.Sem.Ho _ _ D U c := fun c => ⟨fun k => have ⟨U, h⟩ := pd c; ⟨U, (hD U c).2 ⟨k, h⟩⟩, fun ⟨U, p⟩ => ((hD U c).1 p).1⟩
  refine ⟨sm, D, ⟨⟨⟨⟨κ, cod⟩, fun c U U' p q S => (((hD U c).1 p).2 S).trans (((hD U' c).1 q).2 S).symm⟩, fun c' ⟨U, ⟨a, p⟩, e⟩ => ⟨a, fun u => (e u).trans ⟨fun q => ?_, fun h => ?_⟩⟩⟩, fun U => ⟨fun ⟨c, k, h⟩ => ⟨c, (hD U c).2 ⟨k, h⟩⟩, fun ⟨c, p⟩ => ⟨c, (hD U c).1 p⟩⟩⟩, cod⟩
  · obtain ⟨k, h⟩ := (hD U a).1 p
    obtain ⟨S, s⟩ := ne a k
    exact fun v => ((((hD U u).1 q).2 S).1 ((h S).2 s)).2 v |>.trans (s.2 v).symm
  · obtain ⟨k, i⟩ := (hD U a).1 p
    exact (hD U u).2 ⟨(ic κ u a h).2 k, fun S => (i S).trans (and_congr_right fun _ => forall_congr' fun v => iff_congr (h v).symm Iff.rfl)⟩)

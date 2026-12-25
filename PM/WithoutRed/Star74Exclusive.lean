import PM.WithoutRed.Principles
import PM.Star74
/-!
  # ✱74 without the axiom of reducibility: relations with mutually exclusive domains

  For each proposition c named here, for individuals and with predicative letters: `with_exclusive_c`, that c follows if every class of mutually exclusive classes has a sum (`ExclusiveSums`); `gives_exclusive_c`, that this is so if c
  holds for all letters; and `fails_c`, that no system within the bounds of the third reading proves c, not even from the premiss that identity between individuals is predicative. The statement is the
  library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

with_exclusive q74_63 by (
  obtain ⟨K, hK⟩ := fam% fun c => ∃ X, X ∈ᵣ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, X⟪u, v⟫ᵢ
  have dm := fun X : Relᵢ => class% fun u => ∃ v, X⟪u, v⟫ᵢ
  factsK
  constructor
  · intro h
    have same : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → ∀ u, (∃ v, X⟪u, v⟫ᵢ) → (∃ v, Y⟪u, v⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ ↔ Y⟪a, b⟫ᵢ :=
      fun X Y k l u a b => Classical.byContradiction fun n => h X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩
    refine ⟨?_, fun u X Y ⟨a, k⟩ ⟨b, l⟩ => same X Y k l u a b⟩
    obtain ⟨z, hz⟩ := s K fun c d hc hd ⟨u, a, b⟩ => by
      obtain ⟨X, k, e⟩ := (hK c).1 hc
      obtain ⟨Y, l, e'⟩ := (hK d).1 hd
      have q := same X Y k l u ((e u).1 a) ((e' u).1 b)
      exact fun u => ((e u).trans (exists_congr fun v => q u v)).trans (e' u).symm
    exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, m, a⟩ => have ⟨X, k, e⟩ := (hK c).1 m; ⟨X, (e u).1 a, k⟩, fun ⟨X, a, k⟩ => have ⟨c, e⟩ := dm X; ⟨c, (hK c).2 ⟨X, k, e⟩, (e u).2 a⟩⟩⟩
  · intro ⟨_, f⟩ X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩
    exact n (f u X Y ⟨a, k⟩ ⟨b, l⟩)) by (
  obtain ⟨K, hK⟩ := fam% fun c => ∃ X, X ∈ᵣ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, X⟪u, v⟫ᵢ
  have dm := fun X : Relᵢ => class% fun u => ∃ v, X⟪u, v⟫ᵢ
  factsK
  constructor
  · intro h
    have same : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → ∀ u, (∃ v, X⟪u, v⟫ᵢ) → (∃ v, Y⟪u, v⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ ↔ Y⟪a, b⟫ᵢ :=
      fun X Y k l u a b => Classical.byContradiction fun n => h X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩
    refine ⟨?_, fun u X Y ⟨a, k⟩ ⟨b, l⟩ => same X Y k l u a b⟩
    obtain ⟨z, hz⟩ := s K fun c d hc hd ⟨u, a, b⟩ => by
      obtain ⟨X, k, e⟩ := (hK c).1 hc
      obtain ⟨Y, l, e'⟩ := (hK d).1 hd
      have q := same X Y k l u ((e u).1 a) ((e' u).1 b)
      exact fun u => ((e u).trans (exists_congr fun v => q u v)).trans (e' u).symm
    exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, m, a⟩ => have ⟨X, k, e⟩ := (hK c).1 m; ⟨X, (e u).1 a, k⟩, fun ⟨X, a, k⟩ => have ⟨c, e⟩ := dm X; ⟨c, (hK c).2 ⟨X, k, e⟩, (e u).2 a⟩⟩⟩
  · intro ⟨_, f⟩ X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩
    exact n (f u X Y ⟨a, k⟩ ⟨b, l⟩))
gives_exclusive q74_63 by (
  intro κ ex
  obtain ⟨L, hL⟩ := rels% fun X => ∃ c, c ∈ᶜ κ ∧ ∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c
  have sq := fun c : Clsᵢ => rel% fun u v => u ∈ᵢ c ∧ v ∈ᵢ c
  factsK
  have on : ∀ (c : Clsᵢ) (X : Relᵢ), (∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c) → ∀ u, (∃ v, X⟪u, v⟫ᵢ) ↔ u ∈ᵢ c := fun c X e u => ⟨fun ⟨v, p⟩ => ((e u v).1 p).1, fun a => ⟨u, (e u u).2 ⟨a, a⟩⟩⟩
  obtain ⟨⟨z, hz⟩, _⟩ := (h L).1 fun X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩ => by
    obtain ⟨c, m, e⟩ := (hL X).1 k
    obtain ⟨d, m', e'⟩ := (hL Y).1 l
    have q := ex c d m m' ⟨u, (on c X e u).1 a, (on d Y e' u).1 b⟩
    exact n fun x y => ((e x y).trans (and_congr (q x) (q y))).trans (e' x y).symm
  exact ⟨z, fun u => (hz u).trans ⟨fun ⟨X, a, k⟩ => have ⟨c, m, e⟩ := (hL X).1 k; ⟨c, m, (on c X e u).1 a⟩, fun ⟨c, m, a⟩ => have ⟨X, e⟩ := sq c; ⟨X, (on c X e u).2 a, (hL X).2 ⟨c, m, e⟩⟩⟩⟩) by (
  intro κ ex
  obtain ⟨L, hL⟩ := rels% fun X => ∃ c, c ∈ᶜ κ ∧ ∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c
  have sq := fun c : Clsᵢ => rel% fun u v => u ∈ᵢ c ∧ v ∈ᵢ c
  factsK
  have on : ∀ (c : Clsᵢ) (X : Relᵢ), (∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c) → ∀ u, (∃ v, X⟪u, v⟫ᵢ) ↔ u ∈ᵢ c := fun c X e u => ⟨fun ⟨v, p⟩ => ((e u v).1 p).1, fun a => ⟨u, (e u u).2 ⟨a, a⟩⟩⟩
  obtain ⟨⟨z, hz⟩, _⟩ := (h L).1 fun X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩ => by
    obtain ⟨c, m, e⟩ := (hL X).1 k
    obtain ⟨d, m', e'⟩ := (hL Y).1 l
    have q := ex c d m m' ⟨u, (on c X e u).1 a, (on d Y e' u).1 b⟩
    exact n fun x y => ((e x y).trans (and_congr (q x) (q y))).trans (e' x y).symm
  exact ⟨z, fun u => (hz u).trans ⟨fun ⟨X, a, k⟩ => have ⟨c, m, e⟩ := (hL X).1 k; ⟨c, m, (on c X e u).1 a⟩, fun ⟨c, m, a⟩ => have ⟨X, e⟩ := sq c; ⟨X, (on c X e u).2 a, (hL X).2 ⟨c, m, e⟩⟩⟩⟩)
with_exclusive q74_631 by (
  obtain ⟨K, hK⟩ := fam% fun c => ∃ X, X ∈ᵣ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, X⟪v, u⟫ᵢ
  have dm := fun X : Relᵢ => class% fun u => ∃ v, X⟪v, u⟫ᵢ
  factsK
  constructor
  · intro h
    have same : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → ∀ u, (∃ v, X⟪v, u⟫ᵢ) → (∃ v, Y⟪v, u⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ ↔ Y⟪a, b⟫ᵢ :=
      fun X Y k l u a b => Classical.byContradiction fun n => h X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩
    refine ⟨?_, fun u X Y ⟨a, k⟩ ⟨b, l⟩ => same X Y k l u a b⟩
    obtain ⟨z, hz⟩ := s K fun c d hc hd ⟨u, a, b⟩ => by
      obtain ⟨X, k, e⟩ := (hK c).1 hc
      obtain ⟨Y, l, e'⟩ := (hK d).1 hd
      have q := same X Y k l u ((e u).1 a) ((e' u).1 b)
      exact fun u => ((e u).trans (exists_congr fun v => q v u)).trans (e' u).symm
    exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, m, a⟩ => have ⟨X, k, e⟩ := (hK c).1 m; ⟨X, (e u).1 a, k⟩, fun ⟨X, a, k⟩ => have ⟨c, e⟩ := dm X; ⟨c, (hK c).2 ⟨X, k, e⟩, (e u).2 a⟩⟩⟩
  · intro ⟨_, f⟩ X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩
    exact n (f u X Y ⟨a, k⟩ ⟨b, l⟩)) by (
  obtain ⟨K, hK⟩ := fam% fun c => ∃ X, X ∈ᵣ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, X⟪v, u⟫ᵢ
  have dm := fun X : Relᵢ => class% fun u => ∃ v, X⟪v, u⟫ᵢ
  factsK
  constructor
  · intro h
    have same : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → ∀ u, (∃ v, X⟪v, u⟫ᵢ) → (∃ v, Y⟪v, u⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ ↔ Y⟪a, b⟫ᵢ :=
      fun X Y k l u a b => Classical.byContradiction fun n => h X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩
    refine ⟨?_, fun u X Y ⟨a, k⟩ ⟨b, l⟩ => same X Y k l u a b⟩
    obtain ⟨z, hz⟩ := s K fun c d hc hd ⟨u, a, b⟩ => by
      obtain ⟨X, k, e⟩ := (hK c).1 hc
      obtain ⟨Y, l, e'⟩ := (hK d).1 hd
      have q := same X Y k l u ((e u).1 a) ((e' u).1 b)
      exact fun u => ((e u).trans (exists_congr fun v => q v u)).trans (e' u).symm
    exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, m, a⟩ => have ⟨X, k, e⟩ := (hK c).1 m; ⟨X, (e u).1 a, k⟩, fun ⟨X, a, k⟩ => have ⟨c, e⟩ := dm X; ⟨c, (hK c).2 ⟨X, k, e⟩, (e u).2 a⟩⟩⟩
  · intro ⟨_, f⟩ X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩
    exact n (f u X Y ⟨a, k⟩ ⟨b, l⟩))
gives_exclusive q74_631 by (
  intro κ ex
  obtain ⟨L, hL⟩ := rels% fun X => ∃ c, c ∈ᶜ κ ∧ ∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c
  have sq := fun c : Clsᵢ => rel% fun u v => u ∈ᵢ c ∧ v ∈ᵢ c
  factsK
  have on : ∀ (c : Clsᵢ) (X : Relᵢ), (∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c) → ∀ u, (∃ v, X⟪v, u⟫ᵢ) ↔ u ∈ᵢ c := fun c X e u => ⟨fun ⟨v, p⟩ => ((e v u).1 p).2, fun a => ⟨u, (e u u).2 ⟨a, a⟩⟩⟩
  obtain ⟨⟨z, hz⟩, _⟩ := (h L).1 fun X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩ => by
    obtain ⟨c, m, e⟩ := (hL X).1 k
    obtain ⟨d, m', e'⟩ := (hL Y).1 l
    have q := ex c d m m' ⟨u, (on c X e u).1 a, (on d Y e' u).1 b⟩
    exact n fun x y => ((e x y).trans (and_congr (q x) (q y))).trans (e' x y).symm
  exact ⟨z, fun u => (hz u).trans ⟨fun ⟨X, a, k⟩ => have ⟨c, m, e⟩ := (hL X).1 k; ⟨c, m, (on c X e u).1 a⟩, fun ⟨c, m, a⟩ => have ⟨X, e⟩ := sq c; ⟨X, (on c X e u).2 a, (hL X).2 ⟨c, m, e⟩⟩⟩⟩) by (
  intro κ ex
  obtain ⟨L, hL⟩ := rels% fun X => ∃ c, c ∈ᶜ κ ∧ ∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c
  have sq := fun c : Clsᵢ => rel% fun u v => u ∈ᵢ c ∧ v ∈ᵢ c
  factsK
  have on : ∀ (c : Clsᵢ) (X : Relᵢ), (∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c) → ∀ u, (∃ v, X⟪v, u⟫ᵢ) ↔ u ∈ᵢ c := fun c X e u => ⟨fun ⟨v, p⟩ => ((e v u).1 p).2, fun a => ⟨u, (e u u).2 ⟨a, a⟩⟩⟩
  obtain ⟨⟨z, hz⟩, _⟩ := (h L).1 fun X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩ => by
    obtain ⟨c, m, e⟩ := (hL X).1 k
    obtain ⟨d, m', e'⟩ := (hL Y).1 l
    have q := ex c d m m' ⟨u, (on c X e u).1 a, (on d Y e' u).1 b⟩
    exact n fun x y => ((e x y).trans (and_congr (q x) (q y))).trans (e' x y).symm
  exact ⟨z, fun u => (hz u).trans ⟨fun ⟨X, a, k⟩ => have ⟨c, m, e⟩ := (hL X).1 k; ⟨c, m, (on c X e u).1 a⟩, fun ⟨c, m, a⟩ => have ⟨X, e⟩ := sq c; ⟨X, (on c X e u).2 a, (hL X).2 ⟨c, m, e⟩⟩⟩⟩)
with_exclusive q74_632 by (
  obtain ⟨K, hK⟩ := fam% fun c => ∃ X, X ∈ᵣ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, X⟪u, v⟫ᵢ ∨ X⟪v, u⟫ᵢ
  have dm := fun X : Relᵢ => class% fun u => ∃ v, X⟪u, v⟫ᵢ ∨ X⟪v, u⟫ᵢ
  factsK
  constructor
  · intro h
    have same : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → ∀ u, (∃ v, X⟪u, v⟫ᵢ ∨ X⟪v, u⟫ᵢ) → (∃ v, Y⟪u, v⟫ᵢ ∨ Y⟪v, u⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ ↔ Y⟪a, b⟫ᵢ :=
      fun X Y k l u a b => Classical.byContradiction fun n => h X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩
    refine ⟨?_, fun u X Y ⟨a, k⟩ ⟨b, l⟩ => same X Y k l u a b⟩
    obtain ⟨z, hz⟩ := s K fun c d hc hd ⟨u, a, b⟩ => by
      obtain ⟨X, k, e⟩ := (hK c).1 hc
      obtain ⟨Y, l, e'⟩ := (hK d).1 hd
      have q := same X Y k l u ((e u).1 a) ((e' u).1 b)
      exact fun u => ((e u).trans (exists_congr fun v => or_congr (q u v) (q v u))).trans (e' u).symm
    exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, m, a⟩ => have ⟨X, k, e⟩ := (hK c).1 m; ⟨X, (e u).1 a, k⟩, fun ⟨X, a, k⟩ => have ⟨c, e⟩ := dm X; ⟨c, (hK c).2 ⟨X, k, e⟩, (e u).2 a⟩⟩⟩
  · intro ⟨_, f⟩ X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩
    exact n (f u X Y ⟨a, k⟩ ⟨b, l⟩)) by (
  obtain ⟨K, hK⟩ := fam% fun c => ∃ X, X ∈ᵣ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, X⟪u, v⟫ᵢ ∨ X⟪v, u⟫ᵢ
  have dm := fun X : Relᵢ => class% fun u => ∃ v, X⟪u, v⟫ᵢ ∨ X⟪v, u⟫ᵢ
  factsK
  constructor
  · intro h
    have same : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → ∀ u, (∃ v, X⟪u, v⟫ᵢ ∨ X⟪v, u⟫ᵢ) → (∃ v, Y⟪u, v⟫ᵢ ∨ Y⟪v, u⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ ↔ Y⟪a, b⟫ᵢ :=
      fun X Y k l u a b => Classical.byContradiction fun n => h X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩
    refine ⟨?_, fun u X Y ⟨a, k⟩ ⟨b, l⟩ => same X Y k l u a b⟩
    obtain ⟨z, hz⟩ := s K fun c d hc hd ⟨u, a, b⟩ => by
      obtain ⟨X, k, e⟩ := (hK c).1 hc
      obtain ⟨Y, l, e'⟩ := (hK d).1 hd
      have q := same X Y k l u ((e u).1 a) ((e' u).1 b)
      exact fun u => ((e u).trans (exists_congr fun v => or_congr (q u v) (q v u))).trans (e' u).symm
    exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, m, a⟩ => have ⟨X, k, e⟩ := (hK c).1 m; ⟨X, (e u).1 a, k⟩, fun ⟨X, a, k⟩ => have ⟨c, e⟩ := dm X; ⟨c, (hK c).2 ⟨X, k, e⟩, (e u).2 a⟩⟩⟩
  · intro ⟨_, f⟩ X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩
    exact n (f u X Y ⟨a, k⟩ ⟨b, l⟩))
gives_exclusive q74_632 by (
  intro κ ex
  obtain ⟨L, hL⟩ := rels% fun X => ∃ c, c ∈ᶜ κ ∧ ∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c
  have sq := fun c : Clsᵢ => rel% fun u v => u ∈ᵢ c ∧ v ∈ᵢ c
  factsK
  have on : ∀ (c : Clsᵢ) (X : Relᵢ), (∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c) → ∀ u, (∃ v, X⟪u, v⟫ᵢ ∨ X⟪v, u⟫ᵢ) ↔ u ∈ᵢ c := fun c X e u => ⟨fun ⟨v, p⟩ => p.elim (fun p => ((e u v).1 p).1) (fun p => ((e v u).1 p).2), fun a => ⟨u, Or.inl ((e u u).2 ⟨a, a⟩)⟩⟩
  obtain ⟨⟨z, hz⟩, _⟩ := (h L).1 fun X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩ => by
    obtain ⟨c, m, e⟩ := (hL X).1 k
    obtain ⟨d, m', e'⟩ := (hL Y).1 l
    have q := ex c d m m' ⟨u, (on c X e u).1 a, (on d Y e' u).1 b⟩
    exact n fun x y => ((e x y).trans (and_congr (q x) (q y))).trans (e' x y).symm
  exact ⟨z, fun u => (hz u).trans ⟨fun ⟨X, a, k⟩ => have ⟨c, m, e⟩ := (hL X).1 k; ⟨c, m, (on c X e u).1 a⟩, fun ⟨c, m, a⟩ => have ⟨X, e⟩ := sq c; ⟨X, (on c X e u).2 a, (hL X).2 ⟨c, m, e⟩⟩⟩⟩) by (
  intro κ ex
  obtain ⟨L, hL⟩ := rels% fun X => ∃ c, c ∈ᶜ κ ∧ ∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c
  have sq := fun c : Clsᵢ => rel% fun u v => u ∈ᵢ c ∧ v ∈ᵢ c
  factsK
  have on : ∀ (c : Clsᵢ) (X : Relᵢ), (∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c) → ∀ u, (∃ v, X⟪u, v⟫ᵢ ∨ X⟪v, u⟫ᵢ) ↔ u ∈ᵢ c := fun c X e u => ⟨fun ⟨v, p⟩ => p.elim (fun p => ((e u v).1 p).1) (fun p => ((e v u).1 p).2), fun a => ⟨u, Or.inl ((e u u).2 ⟨a, a⟩)⟩⟩
  obtain ⟨⟨z, hz⟩, _⟩ := (h L).1 fun X Y ⟨⟨k, l⟩, n⟩ u ⟨a, b⟩ => by
    obtain ⟨c, m, e⟩ := (hL X).1 k
    obtain ⟨d, m', e'⟩ := (hL Y).1 l
    have q := ex c d m m' ⟨u, (on c X e u).1 a, (on d Y e' u).1 b⟩
    exact n fun x y => ((e x y).trans (and_congr (q x) (q y))).trans (e' x y).symm
  exact ⟨z, fun u => (hz u).trans ⟨fun ⟨X, a, k⟩ => have ⟨c, m, e⟩ := (hL X).1 k; ⟨c, m, (on c X e u).1 a⟩, fun ⟨c, m, a⟩ => have ⟨X, e⟩ := sq c; ⟨X, (on c X e u).2 a, (hL X).2 ⟨c, m, e⟩⟩⟩⟩)

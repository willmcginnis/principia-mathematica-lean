import PM.WithoutRed.Principles
import PM.Star74
/-!
  # ✱74 without the axiom of reducibility: products with two relations

  For each proposition c named here, for individuals and with predicative letters: `with_sums_c`, that c follows if every class of classes has a sum (`SumsGiven`); `gives_sums_c`, that this is so if c
  holds for all letters; and `fails_c`, that no system within the bounds of the third reading proves c, not even from the premiss that identity between individuals is predicative. The statement is the
  library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

with_sums q74_773 by (
  obtain ⟨Kd, hKd⟩ := fam% fun c => ∃ X, X ∈ᵣ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, X⟪u, v⟫ᵢ
  have dmd := fun X : Relᵢ => class% fun u => ∃ v, X⟪u, v⟫ᵢ
  have sgd : ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ lam ∧ ∃ v, X⟪u, v⟫ᵢ := by
    obtain ⟨z, hz⟩ := s Kd
    exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, m, a⟩ => have ⟨X, k, e⟩ := (hKd c).1 m; ⟨X, k, (e u).1 a⟩, fun ⟨X, k, a⟩ => have ⟨c, e⟩ := dmd X; ⟨c, (hKd c).2 ⟨X, k, e⟩, (e u).2 a⟩⟩⟩
  obtain ⟨Kr, hKr⟩ := fam% fun c => ∃ X, X ∈ᵣ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, X⟪v, u⟫ᵢ
  have dmr := fun X : Relᵢ => class% fun u => ∃ v, X⟪v, u⟫ᵢ
  have sgr : ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ lam ∧ ∃ v, X⟪v, u⟫ᵢ := by
    obtain ⟨z, hz⟩ := s Kr
    exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, m, a⟩ => have ⟨X, k, e⟩ := (hKr c).1 m; ⟨X, k, (e u).1 a⟩, fun ⟨X, k, a⟩ => have ⟨c, e⟩ := dmr X; ⟨c, (hKr c).2 ⟨X, k, e⟩, (e u).2 a⟩⟩⟩
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, X⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ
  facts
  intro ⟨⟨⟨⟨⟨f, g⟩, d⟩, e⟩, m⟩, m'⟩
  have key : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → (∀ u v, (∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, X⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ) → ∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, Y⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y k l h a b p
    obtain ⟨w, q⟩ := d a (m a ⟨sgd, X, k, b, p⟩)
    obtain ⟨t, r⟩ := e b (m' b ⟨sgr, X, k, a, p⟩)
    obtain ⟨a', q', b', p', r'⟩ := h w t ⟨a, q, b, p, r⟩
    exact hol b Y (f w a' a ⟨q', m a' ⟨sgd, Y, l, b', p'⟩⟩ ⟨q, m a ⟨sgd, X, k, b, p⟩⟩) (hor a' Y (g t b' b ⟨r', m' b' ⟨sgr, Y, l, a', p'⟩⟩ ⟨r, m' b ⟨sgr, X, k, a, p⟩⟩) p')
  refine (fun ab c => ⟨ab, ab, c⟩) ?_ ?_
  · exact ⟨fun X k => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h.1 a b).trans (hZ a b).symm, fun h => ⟨fun a b => (h a b).trans (hZ a b), k⟩⟩⟩,
    fun Z X Y ⟨hX, k⟩ ⟨hY, l⟩ a b => ⟨key X Y k l (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X l k (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩
  · exact fun U => ⟨fun ⟨X, k, h⟩ => ⟨X, h, k⟩, fun ⟨X, h, k⟩ => ⟨X, k, h⟩⟩) by (
  obtain ⟨Kd, hKd⟩ := fam% fun c => ∃ X, X ∈ᵣ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, X⟪u, v⟫ᵢ
  have dmd := fun X : Relᵢ => class% fun u => ∃ v, X⟪u, v⟫ᵢ
  have sgd : ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ lam ∧ ∃ v, X⟪u, v⟫ᵢ := by
    obtain ⟨z, hz⟩ := s Kd
    exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, m, a⟩ => have ⟨X, k, e⟩ := (hKd c).1 m; ⟨X, k, (e u).1 a⟩, fun ⟨X, k, a⟩ => have ⟨c, e⟩ := dmd X; ⟨c, (hKd c).2 ⟨X, k, e⟩, (e u).2 a⟩⟩⟩
  obtain ⟨Kr, hKr⟩ := fam% fun c => ∃ X, X ∈ᵣ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, X⟪v, u⟫ᵢ
  have dmr := fun X : Relᵢ => class% fun u => ∃ v, X⟪v, u⟫ᵢ
  have sgr : ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ lam ∧ ∃ v, X⟪v, u⟫ᵢ := by
    obtain ⟨z, hz⟩ := s Kr
    exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, m, a⟩ => have ⟨X, k, e⟩ := (hKr c).1 m; ⟨X, k, (e u).1 a⟩, fun ⟨X, k, a⟩ => have ⟨c, e⟩ := dmr X; ⟨c, (hKr c).2 ⟨X, k, e⟩, (e u).2 a⟩⟩⟩
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, X⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ
  intro ⟨⟨⟨⟨⟨f, g⟩, d⟩, e⟩, m⟩, m'⟩
  have key : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → (∀ u v, (∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, X⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ) → ∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, Y⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y k l h a b p
    obtain ⟨w, q⟩ := d a (m a ⟨sgd, X, k, b, p⟩)
    obtain ⟨t, r⟩ := e b (m' b ⟨sgr, X, k, a, p⟩)
    exact (f w a ⟨q, m a ⟨sgd, X, k, b, p⟩⟩).elim
  refine (fun ab c => ⟨ab, ab, c⟩) ?_ ?_
  · exact ⟨fun X k => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h.1 a b).trans (hZ a b).symm, fun h => ⟨fun a b => (h a b).trans (hZ a b), k⟩⟩⟩,
    fun Z X Y ⟨hX, k⟩ ⟨hY, l⟩ a b => ⟨key X Y k l (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X l k (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩
  · exact fun U => ⟨fun ⟨X, k, h⟩ => ⟨X, h, k⟩, fun ⟨X, h, k⟩ => ⟨X, k, h⟩⟩)
gives_sums q74_773 by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨L, hL⟩ := rels% fun X => ∃ c, c ∈ᶜ κ ∧ ∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c
  have sq := fun c : Clsᵢ => rel% fun u v => u ∈ᵢ c ∧ v ∈ᵢ c
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  have nd : ¬ ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ L ∧ ∃ v, X⟪u, v⟫ᵢ := fun ⟨z, hz⟩ => n ⟨z, fun u => (hz u).trans ⟨fun ⟨X, k, v, p⟩ => have ⟨c, m, e⟩ := (hL X).1 k; ⟨c, m, ((e u v).1 p).1⟩, fun ⟨c, m, a⟩ => have ⟨X, e⟩ := sq c; ⟨X, (hL X).2 ⟨c, m, e⟩, u, (e u u).2 ⟨a, a⟩⟩⟩⟩
  have nr : ¬ ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ L ∧ ∃ v, X⟪v, u⟫ᵢ := fun ⟨z, hz⟩ => n ⟨z, fun u => (hz u).trans ⟨fun ⟨X, k, v, p⟩ => have ⟨c, m, e⟩ := (hL X).1 k; ⟨c, m, ((e v u).1 p).2⟩, fun ⟨c, m, a⟩ => have ⟨X, e⟩ := sq c; ⟨X, (hL X).2 ⟨c, m, e⟩, u, (e u u).2 ⟨a, a⟩⟩⟩⟩
  have ⟨⟨_, i⟩, _⟩ := h L O O N N ⟨⟨⟨⟨⟨fun _ _ _ p => ((hO _ _).1 p.1).elim, fun _ _ _ p => ((hO _ _).1 p.1).elim⟩, fun u a => ((hN u).1 a).elim⟩, fun u a => ((hN u).1 a).elim⟩, fun u a => (nd a.1).elim⟩, fun u a => (nr a.1).elim⟩
  by_cases e : ∃ c, c ∈ᶜ κ ∧ ∃ w, w ∈ᵢ c
  · obtain ⟨c, l, w, b⟩ := e
    obtain ⟨X, eX⟩ := sq c
    refine n ⟨c, fun u => ⟨fun a => ⟨c, l, a⟩, fun ⟨d, l', a⟩ => ?_⟩⟩
    obtain ⟨Y, eY⟩ := sq d
    have j := i O X Y ⟨fun u v => ⟨fun p => ((hO u v).1 p).elim, fun ⟨_, q, _⟩ => ((hO _ _).1 q).elim⟩, (hL X).2 ⟨c, l, eX⟩⟩ ⟨fun u v => ⟨fun p => ((hO u v).1 p).elim, fun ⟨_, q, _⟩ => ((hO _ _).1 q).elim⟩, (hL Y).2 ⟨d, l', eY⟩⟩
    exact ((eX u u).1 ((j u u).2 ((eY u u).2 ⟨a, a⟩))).1
  · exact n ⟨N, fun u => ⟨fun a => ((hN u).1 a).elim, fun ⟨c, l, a⟩ => (e ⟨c, l, u, a⟩).elim⟩⟩) by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨L, hL⟩ := rels% fun X => ∃ c, c ∈ᶜ κ ∧ ∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c
  have sq := fun c : Clsᵢ => rel% fun u v => u ∈ᵢ c ∧ v ∈ᵢ c
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  have nd : ¬ ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ L ∧ ∃ v, X⟪u, v⟫ᵢ := fun ⟨z, hz⟩ => n ⟨z, fun u => (hz u).trans ⟨fun ⟨X, k, v, p⟩ => have ⟨c, m, e⟩ := (hL X).1 k; ⟨c, m, ((e u v).1 p).1⟩, fun ⟨c, m, a⟩ => have ⟨X, e⟩ := sq c; ⟨X, (hL X).2 ⟨c, m, e⟩, u, (e u u).2 ⟨a, a⟩⟩⟩⟩
  have nr : ¬ ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ L ∧ ∃ v, X⟪v, u⟫ᵢ := fun ⟨z, hz⟩ => n ⟨z, fun u => (hz u).trans ⟨fun ⟨X, k, v, p⟩ => have ⟨c, m, e⟩ := (hL X).1 k; ⟨c, m, ((e v u).1 p).2⟩, fun ⟨c, m, a⟩ => have ⟨X, e⟩ := sq c; ⟨X, (hL X).2 ⟨c, m, e⟩, u, (e u u).2 ⟨a, a⟩⟩⟩⟩
  have ⟨⟨_, i⟩, _⟩ := h L O O N N ⟨⟨⟨⟨⟨fun _ _ p => (hO _ _).1 p.1, fun _ _ p => (hO _ _).1 p.1⟩, fun u a => ((hN u).1 a).elim⟩, fun u a => ((hN u).1 a).elim⟩, fun u a => (nd a.1).elim⟩, fun u a => (nr a.1).elim⟩
  by_cases e : ∃ c, c ∈ᶜ κ ∧ ∃ w, w ∈ᵢ c
  · obtain ⟨c, l, w, b⟩ := e
    obtain ⟨X, eX⟩ := sq c
    refine n ⟨c, fun u => ⟨fun a => ⟨c, l, a⟩, fun ⟨d, l', a⟩ => ?_⟩⟩
    obtain ⟨Y, eY⟩ := sq d
    have j := i O X Y ⟨fun u v => ⟨fun p => ((hO u v).1 p).elim, fun ⟨_, q, _⟩ => ((hO _ _).1 q).elim⟩, (hL X).2 ⟨c, l, eX⟩⟩ ⟨fun u v => ⟨fun p => ((hO u v).1 p).elim, fun ⟨_, q, _⟩ => ((hO _ _).1 q).elim⟩, (hL Y).2 ⟨d, l', eY⟩⟩
    exact ((eX u u).1 ((j u u).2 ((eY u u).2 ⟨a, a⟩))).1
  · exact n ⟨N, fun u => ⟨fun a => ((hN u).1 a).elim, fun ⟨c, l, a⟩ => (e ⟨c, l, u, a⟩).elim⟩⟩)
with_sums q74_775 by (
  obtain ⟨Kd, hKd⟩ := fam% fun c => ∃ X, X ∈ᵣ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, X⟪u, v⟫ᵢ
  have dmd := fun X : Relᵢ => class% fun u => ∃ v, X⟪u, v⟫ᵢ
  have sgd : ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ lam ∧ ∃ v, X⟪u, v⟫ᵢ := by
    obtain ⟨z, hz⟩ := s Kd
    exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, m, a⟩ => have ⟨X, k, e⟩ := (hKd c).1 m; ⟨X, k, (e u).1 a⟩, fun ⟨X, k, a⟩ => have ⟨c, e⟩ := dmd X; ⟨c, (hKd c).2 ⟨X, k, e⟩, (e u).2 a⟩⟩⟩
  obtain ⟨Kr, hKr⟩ := fam% fun c => ∃ X, X ∈ᵣ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, X⟪v, u⟫ᵢ
  have dmr := fun X : Relᵢ => class% fun u => ∃ v, X⟪v, u⟫ᵢ
  have sgr : ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ lam ∧ ∃ v, X⟪v, u⟫ᵢ := by
    obtain ⟨z, hz⟩ := s Kr
    exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, m, a⟩ => have ⟨X, k, e⟩ := (hKr c).1 m; ⟨X, k, (e u).1 a⟩, fun ⟨X, k, a⟩ => have ⟨c, e⟩ := dmr X; ⟨c, (hKr c).2 ⟨X, k, e⟩, (e u).2 a⟩⟩⟩
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, X⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ
  facts
  intro ⟨⟨⟨⟨_, f⟩, _, g⟩, d⟩, e⟩
  have key : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → (∀ u v, (∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, X⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ) → ∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, Y⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y k l h a b p
    obtain ⟨w, q⟩ := d a ⟨sgd, X, k, b, p⟩
    obtain ⟨t, r⟩ := e b ⟨sgr, X, k, a, p⟩
    obtain ⟨a', q', b', p', r'⟩ := h w t ⟨a, q, b, p, r⟩
    exact hol b Y (f w a' a ⟨q', ⟨sgd, Y, l, b', p'⟩⟩ ⟨q, ⟨sgd, X, k, b, p⟩⟩) (hor a' Y (g t b' b ⟨r', ⟨sgr, Y, l, a', p'⟩⟩ ⟨r, ⟨sgr, X, k, a, p⟩⟩) p')
  refine (fun ab c => ⟨ab, ab, c⟩) ?_ ?_
  · exact ⟨fun X k => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h.1 a b).trans (hZ a b).symm, fun h => ⟨fun a b => (h a b).trans (hZ a b), k⟩⟩⟩,
    fun Z X Y ⟨hX, k⟩ ⟨hY, l⟩ a b => ⟨key X Y k l (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X l k (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩
  · exact fun U => ⟨fun ⟨X, k, h⟩ => ⟨X, h, k⟩, fun ⟨X, h, k⟩ => ⟨X, k, h⟩⟩) by (
  obtain ⟨Kd, hKd⟩ := fam% fun c => ∃ X, X ∈ᵣ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, X⟪u, v⟫ᵢ
  have dmd := fun X : Relᵢ => class% fun u => ∃ v, X⟪u, v⟫ᵢ
  have sgd : ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ lam ∧ ∃ v, X⟪u, v⟫ᵢ := by
    obtain ⟨z, hz⟩ := s Kd
    exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, m, a⟩ => have ⟨X, k, e⟩ := (hKd c).1 m; ⟨X, k, (e u).1 a⟩, fun ⟨X, k, a⟩ => have ⟨c, e⟩ := dmd X; ⟨c, (hKd c).2 ⟨X, k, e⟩, (e u).2 a⟩⟩⟩
  obtain ⟨Kr, hKr⟩ := fam% fun c => ∃ X, X ∈ᵣ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, X⟪v, u⟫ᵢ
  have dmr := fun X : Relᵢ => class% fun u => ∃ v, X⟪v, u⟫ᵢ
  have sgr : ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ lam ∧ ∃ v, X⟪v, u⟫ᵢ := by
    obtain ⟨z, hz⟩ := s Kr
    exact ⟨z, fun u => (hz u).trans ⟨fun ⟨c, m, a⟩ => have ⟨X, k, e⟩ := (hKr c).1 m; ⟨X, k, (e u).1 a⟩, fun ⟨X, k, a⟩ => have ⟨c, e⟩ := dmr X; ⟨c, (hKr c).2 ⟨X, k, e⟩, (e u).2 a⟩⟩⟩
  have im := fun X : Relᵢ => rel% fun u v => ∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, X⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ
  intro ⟨⟨⟨⟨_, f⟩, _, g⟩, d⟩, e⟩
  have key : ∀ X Y : Relᵢ, X ∈ᵣ lam → Y ∈ᵣ lam → (∀ u v, (∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, X⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ) → ∃ x, Q⟪u, x⟫ᵢ ∧ ∃ y, Y⟪x, y⟫ᵢ ∧ R⟪v, y⟫ᵢ) → ∀ a b, X⟪a, b⟫ᵢ → Y⟪a, b⟫ᵢ := by
    intro X Y k l h a b p
    obtain ⟨w, q⟩ := d a ⟨sgd, X, k, b, p⟩
    obtain ⟨t, r⟩ := e b ⟨sgr, X, k, a, p⟩
    exact (f w a ⟨q, ⟨sgd, X, k, b, p⟩⟩).elim
  refine (fun ab c => ⟨ab, ab, c⟩) ?_ ?_
  · exact ⟨fun X k => have ⟨Z, hZ⟩ := im X; ⟨Z, fun U => ⟨fun h a b => (h.1 a b).trans (hZ a b).symm, fun h => ⟨fun a b => (h a b).trans (hZ a b), k⟩⟩⟩,
    fun Z X Y ⟨hX, k⟩ ⟨hY, l⟩ a b => ⟨key X Y k l (fun a b p => (hY a b).1 ((hX a b).2 p)) a b, key Y X l k (fun a b p => (hX a b).1 ((hY a b).2 p)) a b⟩⟩
  · exact fun U => ⟨fun ⟨X, k, h⟩ => ⟨X, h, k⟩, fun ⟨X, h, k⟩ => ⟨X, k, h⟩⟩)
gives_sums q74_775 by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨L, hL⟩ := rels% fun X => ∃ c, c ∈ᶜ κ ∧ ∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c
  have sq := fun c : Clsᵢ => rel% fun u v => u ∈ᵢ c ∧ v ∈ᵢ c
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  have nd : ¬ ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ L ∧ ∃ v, X⟪u, v⟫ᵢ := fun ⟨z, hz⟩ => n ⟨z, fun u => (hz u).trans ⟨fun ⟨X, k, v, p⟩ => have ⟨c, m, e⟩ := (hL X).1 k; ⟨c, m, ((e u v).1 p).1⟩, fun ⟨c, m, a⟩ => have ⟨X, e⟩ := sq c; ⟨X, (hL X).2 ⟨c, m, e⟩, u, (e u u).2 ⟨a, a⟩⟩⟩⟩
  have nr : ¬ ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ L ∧ ∃ v, X⟪v, u⟫ᵢ := fun ⟨z, hz⟩ => n ⟨z, fun u => (hz u).trans ⟨fun ⟨X, k, v, p⟩ => have ⟨c, m, e⟩ := (hL X).1 k; ⟨c, m, ((e v u).1 p).2⟩, fun ⟨c, m, a⟩ => have ⟨X, e⟩ := sq c; ⟨X, (hL X).2 ⟨c, m, e⟩, u, (e u u).2 ⟨a, a⟩⟩⟩⟩
  have ⟨⟨_, i⟩, _⟩ := h L O O ⟨⟨⟨⟨⟨O, fun u v => ⟨fun p => ((hO u v).1 p).elim, fun p => ((hO u v).1 p.1).elim⟩⟩, fun _ _ _ p => ((hO _ _).1 p.1).elim⟩, ⟨O, fun u v => ⟨fun p => ((hO u v).1 p).elim, fun p => ((hO u v).1 p.1).elim⟩⟩, fun _ _ _ p => ((hO _ _).1 p.1).elim⟩, fun u a => (nd a.1).elim⟩, fun u a => (nr a.1).elim⟩
  by_cases e : ∃ c, c ∈ᶜ κ ∧ ∃ w, w ∈ᵢ c
  · obtain ⟨c, l, w, b⟩ := e
    obtain ⟨X, eX⟩ := sq c
    refine n ⟨c, fun u => ⟨fun a => ⟨c, l, a⟩, fun ⟨d, l', a⟩ => ?_⟩⟩
    obtain ⟨Y, eY⟩ := sq d
    have j := i O X Y ⟨fun u v => ⟨fun p => ((hO u v).1 p).elim, fun ⟨_, q, _⟩ => ((hO _ _).1 q).elim⟩, (hL X).2 ⟨c, l, eX⟩⟩ ⟨fun u v => ⟨fun p => ((hO u v).1 p).elim, fun ⟨_, q, _⟩ => ((hO _ _).1 q).elim⟩, (hL Y).2 ⟨d, l', eY⟩⟩
    exact ((eX u u).1 ((j u u).2 ((eY u u).2 ⟨a, a⟩))).1
  · exact n ⟨N, fun u => ⟨fun a => ((hN u).1 a).elim, fun ⟨c, l, a⟩ => (e ⟨c, l, u, a⟩).elim⟩⟩) by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨L, hL⟩ := rels% fun X => ∃ c, c ∈ᶜ κ ∧ ∀ u v, X⟪u, v⟫ᵢ ↔ u ∈ᵢ c ∧ v ∈ᵢ c
  have sq := fun c : Clsᵢ => rel% fun u v => u ∈ᵢ c ∧ v ∈ᵢ c
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  have nd : ¬ ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ L ∧ ∃ v, X⟪u, v⟫ᵢ := fun ⟨z, hz⟩ => n ⟨z, fun u => (hz u).trans ⟨fun ⟨X, k, v, p⟩ => have ⟨c, m, e⟩ := (hL X).1 k; ⟨c, m, ((e u v).1 p).1⟩, fun ⟨c, m, a⟩ => have ⟨X, e⟩ := sq c; ⟨X, (hL X).2 ⟨c, m, e⟩, u, (e u u).2 ⟨a, a⟩⟩⟩⟩
  have nr : ¬ ∃ z : Clsᵢ, ∀ u, u ∈ᵢ z ↔ ∃ X, X ∈ᵣ L ∧ ∃ v, X⟪v, u⟫ᵢ := fun ⟨z, hz⟩ => n ⟨z, fun u => (hz u).trans ⟨fun ⟨X, k, v, p⟩ => have ⟨c, m, e⟩ := (hL X).1 k; ⟨c, m, ((e v u).1 p).2⟩, fun ⟨c, m, a⟩ => have ⟨X, e⟩ := sq c; ⟨X, (hL X).2 ⟨c, m, e⟩, u, (e u u).2 ⟨a, a⟩⟩⟩⟩
  have ⟨⟨_, i⟩, _⟩ := h L O O ⟨⟨⟨⟨⟨O, fun u v => ⟨fun p => ((hO u v).1 p).elim, fun p => ((hO u v).1 p.1).elim⟩⟩, fun _ _ p => (hO _ _).1 p.1⟩, ⟨O, fun u v => ⟨fun p => ((hO u v).1 p).elim, fun p => ((hO u v).1 p.1).elim⟩⟩, fun _ _ p => (hO _ _).1 p.1⟩, fun u a => (nd a.1).elim⟩, fun u a => (nr a.1).elim⟩
  by_cases e : ∃ c, c ∈ᶜ κ ∧ ∃ w, w ∈ᵢ c
  · obtain ⟨c, l, w, b⟩ := e
    obtain ⟨X, eX⟩ := sq c
    refine n ⟨c, fun u => ⟨fun a => ⟨c, l, a⟩, fun ⟨d, l', a⟩ => ?_⟩⟩
    obtain ⟨Y, eY⟩ := sq d
    have j := i O X Y ⟨fun u v => ⟨fun p => ((hO u v).1 p).elim, fun ⟨_, q, _⟩ => ((hO _ _).1 q).elim⟩, (hL X).2 ⟨c, l, eX⟩⟩ ⟨fun u v => ⟨fun p => ((hO u v).1 p).elim, fun ⟨_, q, _⟩ => ((hO _ _).1 q).elim⟩, (hL Y).2 ⟨d, l', eY⟩⟩
    exact ((eX u u).1 ((j u u).2 ((eY u u).2 ⟨a, a⟩))).1
  · exact n ⟨N, fun u => ⟨fun a => ((hN u).1 a).elim, fun ⟨c, l, a⟩ => (e ⟨c, l, u, a⟩).elim⟩⟩)

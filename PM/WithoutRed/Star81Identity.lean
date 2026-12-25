import PM.WithoutRed.Principles
import PM.Star81
/-!
  # ✱81 without the axiom of reducibility: what turns on identity between individuals

  For each proposition c of ✱81 named here, for individuals and with predicative letters: `identity_c`, that c follows if identity between individuals is predicative; `needs_c`, that identity between
  individuals is predicative if c holds for all letters; and `fails_c`, that no system within the bounds of the third reading proves c. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

identical q81_212 by (
  obtain ⟨S, hS⟩ := rel% fun u v => (u ∈ᵢ μ ∧ P⟪u, v⟫ᵢ) ∧ v ∈ᵢ κ
  facts
  intro ⟨A, B⟩
  have one : ∀ z x y, (x ∈ᵢ μ ∧ P⟪x, z⟫ᵢ) ∧ z ∈ᵢ κ → (y ∈ᵢ μ ∧ P⟪y, z⟫ᵢ) ∧ z ∈ᵢ κ → x ≈ᵢ y := fun z x y p q => have ⟨w, k⟩ := A z p.2; tr ((k x).1 p.1) (sy ((k y).1 q.1))
  exact ⟨⟨S, ⟨⟨fun z x y p q => one z x y ((hS x z).1 p) ((hS y z).1 q), fun x v p => ((hS x v).1 p).1.2⟩, fun u => ⟨fun a => have ⟨w, k⟩ := A u a; ⟨w, (hS w u).2 ⟨(k w).2 (re w), a⟩⟩, fun ⟨x, p⟩ => ((hS x u).1 p).2⟩⟩, fun u => ⟨fun a => have ⟨v, b, p⟩ := B u a; ⟨v, (hS u v).2 ⟨⟨a, p⟩, b⟩⟩, fun ⟨v, p⟩ => ((hS u v).1 p).1.1⟩⟩, ⟨one, fun x v p => p.1.2⟩, fun u => ⟨fun a => have ⟨w, k⟩ := A u a; ⟨w, (k w).2 (re w), a⟩, fun ⟨x, p⟩ => p.2⟩⟩)
needs q81_212 by (
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  obtain ⟨W, hW⟩ := class% fun _ => True
  facts
  obtain ⟨y, z, n⟩ := apart
  obtain ⟨⟨S, ⟨⟨f, _⟩, k⟩, _⟩, _⟩ := h O W N ⟨fun _ _ u p => (hO _ _).1 p.2, fun u a => ((hN u).1 a).elim⟩
  obtain ⟨x, p⟩ := (k y).1 ((hW y).2 trivial)
  exact f _ _ p)
identical q81_22 by (
  have lim := fun m : Clsᵢ => rel% fun u v => (u ∈ᵢ m ∧ P⟪u, v⟫ᵢ) ∧ v ∈ᵢ κ
  facts
  intro f c
  have fw : ∀ (c : Clsᵢ) (S : Relᵢ), (((∀ z x y, S⟪x, z⟫ᵢ → S⟪y, z⟫ᵢ → x ≈ᵢ y) ∧ ∀ x y, S⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ κ ↔ ∃ x, S⟪x, u⟫ᵢ) → (∀ u, u ∈ᵢ c ↔ ∃ x, S⟪u, x⟫ᵢ) → (∀ x, x ∈ᵢ κ → ∃ w, ∀ u, u ∈ᵢ c ∧ P⟪u, x⟫ᵢ ↔ u ≈ᵢ w) ∧ ∀ x, x ∈ᵢ c → ∃ v, v ∈ᵢ κ ∧ P⟪x, v⟫ᵢ := by
    intro c S ⟨⟨g, s⟩, k⟩ m
    refine ⟨fun y a => ?_, fun x b => have ⟨v, p⟩ := (m x).1 b; ⟨v, (k v).2 ⟨x, p⟩, s x v p⟩⟩
    obtain ⟨w, r⟩ := (k y).1 a
    exact ⟨w, fun u => ⟨fun ⟨b, p⟩ => have ⟨x, q⟩ := (m u).1 b; g y u w (hor u S (f u x y ⟨s u x q, (k x).2 ⟨u, q⟩⟩ ⟨p, a⟩) q) r, fun e => have q := hol y S (sy e) r; ⟨(m u).2 ⟨y, q⟩, s u y q⟩⟩⟩
  refine ⟨fun ⟨S, k, m⟩ => fw c S k m, fun ⟨A, B⟩ => ?_⟩
  obtain ⟨S, hS⟩ := lim c
  have one : ∀ z x y, (x ∈ᵢ c ∧ P⟪x, z⟫ᵢ) ∧ z ∈ᵢ κ → (y ∈ᵢ c ∧ P⟪y, z⟫ᵢ) ∧ z ∈ᵢ κ → x ≈ᵢ y := fun z x y p q => have ⟨w, k⟩ := A z p.2; tr ((k x).1 p.1) (sy ((k y).1 q.1))
  exact ⟨S, ⟨⟨fun z x y p q => one z x y ((hS x z).1 p) ((hS y z).1 q), fun x v p => ((hS x v).1 p).1.2⟩, fun u => ⟨fun a => have ⟨w, k⟩ := A u a; ⟨w, (hS w u).2 ⟨(k w).2 (re w), a⟩⟩, fun ⟨x, p⟩ => ((hS x u).1 p).2⟩⟩, fun u => ⟨fun a => have ⟨v, b, p⟩ := B u a; ⟨v, (hS u v).2 ⟨⟨a, p⟩, b⟩⟩, fun ⟨v, p⟩ => ((hS u v).1 p).1.1⟩⟩)
needs q81_22 by (
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  obtain ⟨W, hW⟩ := class% fun _ => True
  facts
  obtain ⟨y, z, n⟩ := apart
  obtain ⟨S, ⟨⟨f, _⟩, k⟩, _⟩ := (h O W (fun _ _ p => (hO _ _).1 p.1) N).2 ⟨fun _ _ u p => (hO _ _).1 p.2, fun u a => ((hN u).1 a).elim⟩
  obtain ⟨x, p⟩ := (k y).1 ((hW y).2 trivial)
  exact f _ _ p)
identical q81_3 by (
  have lim := fun m : Clsᵢ => rel% fun u v => (u ∈ᵢ m ∧ P⟪u, v⟫ᵢ) ∧ v ∈ᵢ κ
  have sec := fun y => class% fun u => P⟪u, y⟫ᵢ
  obtain ⟨W, hW⟩ := class% fun u => ∃ x, x ∈ᵢ κ ∧ P⟪u, x⟫ᵢ
  facts
  intro ⟨f, L⟩ c
  have fw : ∀ (c : Clsᵢ) (S : Relᵢ), (((∀ z x y, S⟪x, z⟫ᵢ → S⟪y, z⟫ᵢ → x ≈ᵢ y) ∧ ∀ x y, S⟪x, y⟫ᵢ → P⟪x, y⟫ᵢ) ∧ ∀ u, u ∈ᵢ κ ↔ ∃ x, S⟪x, u⟫ᵢ) → (∀ u, u ∈ᵢ c ↔ ∃ x, S⟪u, x⟫ᵢ) → (∀ x, x ∈ᵢ κ → ∃ w, ∀ u, u ∈ᵢ c ∧ P⟪u, x⟫ᵢ ↔ u ≈ᵢ w) ∧ ∀ x, x ∈ᵢ c → ∃ v, v ∈ᵢ κ ∧ P⟪x, v⟫ᵢ := by
    intro c S ⟨⟨g, s⟩, k⟩ m
    refine ⟨fun y a => ?_, fun x b => have ⟨v, p⟩ := (m x).1 b; ⟨v, (k v).2 ⟨x, p⟩, s x v p⟩⟩
    obtain ⟨w, r⟩ := (k y).1 a
    exact ⟨w, fun u => ⟨fun ⟨b, p⟩ => have ⟨x, q⟩ := (m u).1 b; g y u w (hor u S (f u x y ⟨s u x q, (k x).2 ⟨u, q⟩⟩ ⟨p, a⟩) q) r, fun e => have q := hol y S (sy e) r; ⟨(m u).2 ⟨y, q⟩, s u y q⟩⟩⟩
  have sum : ∀ u, u ∈ᵢ W ↔ ∃ d, d ∈ᶜ lam ∧ u ∈ᵢ d := fun u => (hW u).trans ⟨fun ⟨x, a, p⟩ => have ⟨d, e⟩ := sec x; ⟨d, (L d).2 ⟨x, a, e⟩, (e u).2 p⟩, fun ⟨d, l, b⟩ => have ⟨x, a, e⟩ := (L d).1 l; ⟨x, a, (e u).1 b⟩⟩
  constructor
  · intro ⟨S, k, m⟩
    obtain ⟨A, B⟩ := fw c S k m
    exact ⟨fun d l => have ⟨x, a, e⟩ := (L d).1 l; have ⟨w, h⟩ := A x a; ⟨w, fun u => (and_congr_right fun _ => e u).trans (h u)⟩, fun x b => ⟨⟨W, sum⟩, (sum x).1 ((hW x).2 (B x b))⟩⟩
  · intro ⟨A', B'⟩
    have A : ∀ x, x ∈ᵢ κ → ∃ w, ∀ u, u ∈ᵢ c ∧ P⟪u, x⟫ᵢ ↔ u ≈ᵢ w := fun x a => have ⟨d, e⟩ := sec x; have ⟨w, h⟩ := A' d ((L d).2 ⟨x, a, e⟩); ⟨w, fun u => (and_congr_right fun _ => (e u).symm).trans (h u)⟩
    have B : ∀ x, x ∈ᵢ c → ∃ v, v ∈ᵢ κ ∧ P⟪x, v⟫ᵢ := fun x b => (hW x).1 ((sum x).2 (B' x b).2)
    obtain ⟨S, hS⟩ := lim c
    have one : ∀ z x y, (x ∈ᵢ c ∧ P⟪x, z⟫ᵢ) ∧ z ∈ᵢ κ → (y ∈ᵢ c ∧ P⟪y, z⟫ᵢ) ∧ z ∈ᵢ κ → x ≈ᵢ y := fun z x y p q => have ⟨w, k⟩ := A z p.2; tr ((k x).1 p.1) (sy ((k y).1 q.1))
    exact ⟨S, ⟨⟨fun z x y p q => one z x y ((hS x z).1 p) ((hS y z).1 q), fun x v p => ((hS x v).1 p).1.2⟩, fun u => ⟨fun a => have ⟨w, k⟩ := A u a; ⟨w, (hS w u).2 ⟨(k w).2 (re w), a⟩⟩, fun ⟨x, p⟩ => ((hS x u).1 p).2⟩⟩, fun u => ⟨fun a => have ⟨v, b, p⟩ := B u a; ⟨v, (hS u v).2 ⟨⟨a, p⟩, b⟩⟩, fun ⟨v, p⟩ => ((hS u v).1 p).1.1⟩⟩)
needs q81_3 by (
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  obtain ⟨W, hW⟩ := class% fun _ => True
  obtain ⟨L, hL⟩ := fam% fun c => ∀ u, ¬ u ∈ᵢ c
  facts
  obtain ⟨y, z, n⟩ := apart
  obtain ⟨S, ⟨⟨f, _⟩, k⟩, _⟩ := (h O W L ⟨fun _ _ p => (hO _ _).1 p.1, fun c => (hL c).trans ⟨fun e => ⟨y, (hW y).2 trivial, fun u => ⟨fun a => (e u a).elim, fun p => ((hO _ _).1 p).elim⟩⟩, fun ⟨x, _, e⟩ u a => (hO _ _).1 ((e u).1 a)⟩⟩ N).2 ⟨fun _ _ u p => (hN u).1 p.1, fun u a => ((hN u).1 a).elim⟩
  obtain ⟨x, p⟩ := (k y).1 ((hW y).2 trivial)
  exact f _ _ p)

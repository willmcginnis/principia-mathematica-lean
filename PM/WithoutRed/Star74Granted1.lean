import PM.WithoutRed.Principles
import PM.Star74
/-!
  # ✱74 without the axiom of reducibility: what is granted: ✱74·1 to ✱74·23

  Each proposition of ✱74 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_74_n`. No premiss on identity, on sums or on
  products is made. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q74_14 q74_141 q74_15 q74_151 q74_16 q74_161 q74_2 q74_201 q74_21 q74_211 q74_22 q74_221 q74_23
granted q74_1 by (
  facts
  intro f
  constructor
  · intro ⟨_, m⟩ x y ⟨⟨a, b⟩, z, k, l⟩
    exact m z x y ⟨(k z).2 (re z), a⟩ ⟨(l z).2 (re z), b⟩
  · intro h
    exact ⟨f, fun z x y ⟨p, a⟩ ⟨q, b⟩ => h x y ⟨⟨a, b⟩, z, fun u => ⟨fun r => f x u z ⟨r, a⟩ ⟨p, a⟩, fun s => hol x R (sy s) p⟩, fun u => ⟨fun r => f y u z ⟨r, b⟩ ⟨q, b⟩, fun s => hol y R (sy s) q⟩⟩⟩) by (
  facts
  exact fun f => ⟨fun _ x y ⟨⟨a, _⟩, z, k, _⟩ => (f x z ⟨(k z).2 (re z), a⟩).elim, fun _ => ⟨f, fun z u r => f u z r⟩⟩)
granted q74_13 by (
  have im := fun z : Clsᵢ => class% fun u => ∃ x, x ∈ᵢ z ∧ R⟪x, u⟫ᵢ
  facts
  intro f
  refine ⟨fun z d => have ⟨x, hx⟩ := im z; ⟨x, fun u => ⟨fun h v => (h.1 v).trans (hx v).symm, fun h => ⟨fun v => (h v).trans (hx v), d⟩⟩⟩, ?_⟩
  have key : ∀ z x y : Clsᵢ, (∀ u, u ∈ᵢ z ↔ ∃ v, v ∈ᵢ x ∧ R⟪v, u⟫ᵢ) → (∀ v, v ∈ᵢ x → ∃ u, R⟪v, u⟫ᵢ) → (∀ u, u ∈ᵢ z ↔ ∃ v, v ∈ᵢ y ∧ R⟪v, u⟫ᵢ) → ∀ u, u ∈ᵢ x → u ∈ᵢ y := fun z x y hx d hy u a =>
    have ⟨w, r⟩ := d u a
    have ⟨v, b, r'⟩ := (hy w).1 ((hx w).2 ⟨u, a, r⟩); mem y (f w v u r' r) b
  exact fun z x y ⟨hx, d⟩ ⟨hy, e⟩ u => ⟨key z x y hx d hy u, key z y x hy e hx u⟩) by (
  have im := fun z : Clsᵢ => class% fun u => ∃ x, x ∈ᵢ z ∧ R⟪x, u⟫ᵢ
  facts
  intro f
  refine ⟨fun z d => have ⟨x, hx⟩ := im z; ⟨x, fun u => ⟨fun h v => (h.1 v).trans (hx v).symm, fun h => ⟨fun v => (h v).trans (hx v), d⟩⟩⟩, ?_⟩
  have key : ∀ z x y : Clsᵢ, (∀ u, u ∈ᵢ z ↔ ∃ v, v ∈ᵢ x ∧ R⟪v, u⟫ᵢ) → (∀ v, v ∈ᵢ x → ∃ u, R⟪v, u⟫ᵢ) → (∀ u, u ∈ᵢ z ↔ ∃ v, v ∈ᵢ y ∧ R⟪v, u⟫ᵢ) → ∀ u, u ∈ᵢ x → u ∈ᵢ y := fun z x y hx d hy u a =>
    have ⟨w, r⟩ := d u a
    (f w u r).elim
  exact fun z x y ⟨hx, d⟩ ⟨hy, e⟩ u => ⟨key z x y hx d hy u, key z y x hy e hx u⟩)
granted q74_131 by (
  have im := fun z : Clsᵢ => class% fun u => ∃ x, x ∈ᵢ z ∧ R⟪u, x⟫ᵢ
  facts
  intro f
  refine ⟨fun z d => have ⟨x, hx⟩ := im z; ⟨x, fun u => ⟨fun h v => (h.1 v).trans (hx v).symm, fun h => ⟨fun v => (h v).trans (hx v), d⟩⟩⟩, ?_⟩
  have key : ∀ z x y : Clsᵢ, (∀ u, u ∈ᵢ z ↔ ∃ v, v ∈ᵢ x ∧ R⟪u, v⟫ᵢ) → (∀ v, v ∈ᵢ x → ∃ u, R⟪u, v⟫ᵢ) → (∀ u, u ∈ᵢ z ↔ ∃ v, v ∈ᵢ y ∧ R⟪u, v⟫ᵢ) → ∀ u, u ∈ᵢ x → u ∈ᵢ y := fun z x y hx d hy u a =>
    have ⟨w, r⟩ := d u a
    have ⟨v, b, r'⟩ := (hy w).1 ((hx w).2 ⟨u, a, r⟩); mem y (f w v u r' r) b
  exact fun z x y ⟨hx, d⟩ ⟨hy, e⟩ u => ⟨key z x y hx d hy u, key z y x hy e hx u⟩) by (
  have im := fun z : Clsᵢ => class% fun u => ∃ x, x ∈ᵢ z ∧ R⟪u, x⟫ᵢ
  facts
  intro f
  refine ⟨fun z d => have ⟨x, hx⟩ := im z; ⟨x, fun u => ⟨fun h v => (h.1 v).trans (hx v).symm, fun h => ⟨fun v => (h v).trans (hx v), d⟩⟩⟩, ?_⟩
  have key : ∀ z x y : Clsᵢ, (∀ u, u ∈ᵢ z ↔ ∃ v, v ∈ᵢ x ∧ R⟪u, v⟫ᵢ) → (∀ v, v ∈ᵢ x → ∃ u, R⟪u, v⟫ᵢ) → (∀ u, u ∈ᵢ z ↔ ∃ v, v ∈ᵢ y ∧ R⟪u, v⟫ᵢ) → ∀ u, u ∈ᵢ x → u ∈ᵢ y := fun z x y hx d hy u a =>
    have ⟨w, r⟩ := d u a
    (f w u r).elim
  exact fun z x y ⟨hx, d⟩ ⟨hy, e⟩ u => ⟨key z x y hx d hy u, key z y x hy e hx u⟩)
granted q74_17 by (
  facts
  exact fun ⟨f, d⟩ u => ⟨fun a => have ⟨w, q⟩ := d u a; ⟨w, ⟨u, a, q⟩, q⟩, fun ⟨w, ⟨v, a, q⟩, r⟩ => mem κ (f w v u ⟨q, v, a, q⟩ ⟨r, v, a, q⟩) a⟩) by (
  exact fun ⟨f, d⟩ u => ⟨fun a => have ⟨w, q⟩ := d u a; ⟨w, ⟨u, a, q⟩, q⟩, fun ⟨w, ⟨v, a, q⟩, r⟩ => (f w v ⟨q, v, a, q⟩).elim⟩)
granted q74_171 by (
  facts
  exact fun ⟨f, d⟩ u => ⟨fun a => have ⟨w, q⟩ := d u a; ⟨w, ⟨u, a, q⟩, q⟩, fun ⟨w, ⟨v, a, q⟩, r⟩ => mem lam (f w v u ⟨⟨v, a, q⟩, q⟩ ⟨⟨v, a, q⟩, r⟩) a⟩) by (
  exact fun ⟨f, d⟩ u => ⟨fun a => have ⟨w, q⟩ := d u a; ⟨w, ⟨u, a, q⟩, q⟩, fun ⟨w, ⟨v, a, q⟩, r⟩ => (f w v ⟨⟨v, a, q⟩, q⟩).elim⟩)

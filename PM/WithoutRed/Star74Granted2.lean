import PM.WithoutRed.Principles
import PM.Star74
/-!
  # ✱74 without the axiom of reducibility: what is granted: ✱74·231 to ✱74·32

  Each proposition of ✱74 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_74_n`. No premiss on identity, on sums or on
  products is made. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q74_231 q74_24 q74_25 q74_251 q74_26 q74_3 q74_301 q74_31 q74_311
granted q74_27 by (
  facts
  constructor
  · intro ⟨⟨f, m⟩, k⟩
    exact ⟨⟨fun z x y ⟨s, p⟩ ⟨_, q⟩ => have b := (k z).2 ⟨x, s, p⟩; f z x y ⟨p, b⟩ ⟨q, b⟩, fun z x y ⟨s, p⟩ ⟨_, q⟩ => m z x y ⟨p, (k x).2 ⟨z, s, p⟩⟩ ⟨q, (k y).2 ⟨z, s, q⟩⟩⟩, fun x b => have ⟨w, _, q⟩ := (k x).1 b; ⟨w, q⟩⟩
  · intro ⟨⟨f, m⟩, d⟩
    exact ⟨⟨fun z x y ⟨p, b⟩ ⟨q, _⟩ => f z x y ⟨⟨z, b, p⟩, p⟩ ⟨⟨z, b, q⟩, q⟩, fun z x y ⟨p, a⟩ ⟨q, _⟩ => m z x y ⟨⟨x, a, p⟩, p⟩ ⟨⟨x, a, p⟩, q⟩⟩,
      fun u => ⟨fun a => have ⟨w, q⟩ := d u a; ⟨w, ⟨u, a, q⟩, q⟩, fun ⟨w, ⟨v, a, p⟩, q⟩ => mem β (m w v u ⟨⟨v, a, p⟩, p⟩ ⟨⟨v, a, p⟩, q⟩) a⟩⟩) by (
  constructor
  · intro ⟨⟨f, m⟩, k⟩
    exact ⟨⟨fun z x ⟨s, p⟩ => f z x ⟨p, (k z).2 ⟨x, s, p⟩⟩, fun z x ⟨s, p⟩ => m z x ⟨p, (k x).2 ⟨z, s, p⟩⟩⟩, fun x b => have ⟨w, _, q⟩ := (k x).1 b; ⟨w, q⟩⟩
  · intro ⟨⟨f, m⟩, d⟩
    exact ⟨⟨fun z x ⟨p, b⟩ => f z x ⟨⟨z, b, p⟩, p⟩, fun z x ⟨p, a⟩ => m z x ⟨⟨x, a, p⟩, p⟩⟩,
      fun u => ⟨fun a => have ⟨w, q⟩ := d u a; ⟨w, ⟨u, a, q⟩, q⟩, fun ⟨w, ⟨v, a, p⟩, q⟩ => (m w v ⟨⟨v, a, p⟩, p⟩).elim⟩⟩)
granted q74_271 by (
  facts
  constructor
  · intro ⟨⟨f, m⟩, k⟩
    exact ⟨⟨fun z x y ⟨p, s⟩ ⟨q, s'⟩ => f z x y ⟨(k x).2 ⟨z, s, p⟩, p⟩ ⟨(k y).2 ⟨z, s', q⟩, q⟩, fun z x y ⟨p, s⟩ ⟨q, _⟩ => m z x y ⟨(k z).2 ⟨x, s, p⟩, p⟩ ⟨(k z).2 ⟨x, s, p⟩, q⟩⟩, fun x b => have ⟨w, _, q⟩ := (k x).1 b; ⟨w, q⟩⟩
  · intro ⟨⟨f, m⟩, d⟩
    exact ⟨⟨fun z x y ⟨a, p⟩ ⟨_, q⟩ => f z x y ⟨p, x, a, p⟩ ⟨q, x, a, p⟩, fun z x y ⟨a, p⟩ ⟨_, q⟩ => m z x y ⟨p, z, a, p⟩ ⟨q, z, a, q⟩⟩,
      fun u => ⟨fun a => have ⟨w, q⟩ := d u a; ⟨w, ⟨u, a, q⟩, q⟩, fun ⟨w, ⟨v, a, p⟩, q⟩ => mem α (f w v u ⟨p, v, a, p⟩ ⟨q, v, a, p⟩) a⟩⟩) by (
  constructor
  · intro ⟨⟨f, m⟩, k⟩
    exact ⟨⟨fun z x ⟨p, s⟩ => f z x ⟨(k x).2 ⟨z, s, p⟩, p⟩, fun z x ⟨p, s⟩ => m z x ⟨(k z).2 ⟨x, s, p⟩, p⟩⟩, fun x b => have ⟨w, _, q⟩ := (k x).1 b; ⟨w, q⟩⟩
  · intro ⟨⟨f, m⟩, d⟩
    exact ⟨⟨fun z x ⟨a, p⟩ => f z x ⟨p, x, a, p⟩, fun z x ⟨a, p⟩ => m z x ⟨p, z, a, p⟩⟩,
      fun u => ⟨fun a => have ⟨w, q⟩ := d u a; ⟨w, ⟨u, a, q⟩, q⟩, fun ⟨w, ⟨v, a, p⟩, q⟩ => (f w v ⟨p, v, a, p⟩).elim⟩⟩)
granted q74_32 by (
  have se := fun z => class% fun u => R⟪u, z⟫ᵢ
  facts
  intro ⟨d, m⟩
  refine ⟨fun z a => have ⟨x, hx⟩ := se z; ⟨x, fun u => ⟨fun h v => (h.1 v).trans (hx v).symm, fun h => ⟨fun v => (h v).trans (hx v), a⟩⟩⟩, ?_⟩
  exact fun z a => ⟨z, fun u => ⟨fun ⟨e, b⟩ => have ⟨w, r⟩ := d z a; m w u z ⟨(e w).1 r, b⟩ ⟨r, a⟩, fun s => ⟨fun w => ⟨hor w R (sy s), hor w R s⟩, mem κ (sy s) a⟩⟩⟩) by (
  have se := fun z => class% fun u => R⟪u, z⟫ᵢ
  facts
  intro ⟨d, m⟩
  refine ⟨fun z a => have ⟨x, hx⟩ := se z; ⟨x, fun u => ⟨fun h v => (h.1 v).trans (hx v).symm, fun h => ⟨fun v => (h v).trans (hx v), a⟩⟩⟩, ?_⟩
  exact fun z a => have ⟨w, r⟩ := d z a; (m w z ⟨r, a⟩).elim)

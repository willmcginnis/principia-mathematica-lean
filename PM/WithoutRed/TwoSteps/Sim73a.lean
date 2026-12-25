import PM.WithoutRed.TwoSteps.Match
/-!
  ✱73·25, ·28 and ·3 from `HU` and `SimF`, that "sm" is given between classes of individuals
-/
open PM PM.WithoutRed PM.WithoutRed.Sem
beside "sim" SimF at simR : q73_25 by (have g := ‹Good _›; obtain ⟨x, hx⟩ := rel% fun u v => v ε β ∧ R⟪u, v⟫ᵢ; exact fun ⟨a, b⟩ => ⟨simG_of g hB, x,
  ⟨oneOne_of g x (fun u u' w h k => have ⟨z, hz⟩ := a w; id_trans ((hz u).mp ((hx _ _).mp h).2) (symm g ((hz u').mp ((hx _ _).mp k).2)))
    (fun w u u' h k => b u u' ⟨⟨((hx _ _).mp h).1, ((hx _ _).mp k).1⟩, have ⟨z, hz⟩ := a u; have ⟨z', hz'⟩ := a u'; ⟨z, hz, fun v => (hz' v).trans
      ⟨fun e => id_trans e (id_trans (symm g ((hz' w).mp ((hx _ _).mp k).2)) ((hz w).mp ((hx _ _).mp h).2)), fun e => id_trans e (id_trans (symm g ((hz w).mp ((hx _ _).mp h).2)) ((hz' w).mp ((hx _ _).mp k).2))⟩⟩⟩),
    fun u => exists_congr fun v => (hx u v).symm⟩, fun u => ⟨fun h => have ⟨z, hz⟩ := a u; ⟨z, (hx z u).mpr ⟨h, (hz z).mpr (id_refl z)⟩⟩, fun ⟨v, h⟩ => ((hx v u).mp h).1⟩⟩)
beside "sim" SimF at simR : q73_28 by (have g := ‹Good _›; obtain ⟨x, hx⟩ := rel% fun u v => R⟪u, v⟫ᵢ ∧ v ε β; exact fun h =>
  have a (v : _) (k : v ε β) : ∃ z, ∀ u, R⟪u, v⟫ᵢ ↔ u ≈ᵢ z := have ⟨z, hz, _⟩ := (h v v ⟨k, k⟩).mpr (id_refl v); ⟨z, hz⟩
  have m := match_limit (β := β) g x hx a fun v w u kv kw r s => (h v w ⟨kv, kw⟩).mp
    (have ⟨z, hz⟩ := a v kv; have ⟨y, hy⟩ := a w kw; have e := id_trans (symm g ((hy u).mp s)) ((hz u).mp r); ⟨z, hz, fun t => (hy t).trans ⟨fun k => id_trans k e, fun k => id_trans k (symm g e)⟩⟩)
  ⟨⟨simG_of g hB, x, m⟩, ⟨⟨fun w ⟨u, k⟩ => have ⟨z, hz⟩ := m.1.1.1 w ⟨u, (hx u w).mpr k⟩; ⟨z, fun t => (hx t w).symm.trans (hz t)⟩,
      fun w ⟨u, k⟩ => have ⟨z, hz⟩ := m.1.1.2 w ⟨u, (hx w u).mpr k⟩; ⟨z, fun t => (hx w t).symm.trans (hz t)⟩⟩, fun u => (m.1.2 u).trans (exists_congr (hx u))⟩, fun u => (m.2 u).trans (exists_congr fun v => hx v u)⟩)
beside "sim" SimF at simR : q73_3 by (have g := ‹Good _›; exact ⟨⟨simG_of g hB, match_same g ⟨i, hi⟩ α⟩,
  fun w h => ⟨w, fun u => ⟨fun k => k.1, fun k => ⟨k, h⟩⟩⟩, fun w h => ⟨w, fun u => ⟨fun k => symm g k.1, fun k => ⟨symm g k, in_sub g α (symm g k) h⟩⟩⟩⟩)

import PM.WithoutRed.TwoSteps.Match
/-!
  ✱71 from `HU`; and ✱72, the propositions on one-many sums and products, on `x ♀ y` (taken to be x, y, or an individual c) and on `R“p‘κ`
-/
open PM PM.WithoutRed PM.WithoutRed.Sem
by_sums q71_16
by_sums q71_161
by_sums q71_162
by_sums q71_166
by_sums q71_167
by_sums q72_17
by_sums q72_3 by (have g := ‹Good _›; exact fun ⟨P, m, o⟩ w ⟨x, h⟩ => have ⟨a, ha⟩ := o w ⟨x, h P m⟩; ⟨a, fun u => ⟨fun k => (ha u).mp (k P m), fun e Q q =>
  ho_subl g _ Q (id_trans ((ha x).mp (h P m)) (symm g e)) (h Q q)⟩⟩)
by_sums q72_301 by (have g := ‹Good _›; exact fun ⟨P, m, o⟩ w α ⟨⟨x, h⟩, hα⟩ => have ⟨a, ha⟩ := o w ⟨x, h P m⟩; ⟨a, fun u => (hα u).trans ⟨fun k => (ha u).mp (k P m), fun e Q q =>
  ho_subr g _ Q (id_trans ((ha x).mp (h P m)) (symm g e)) (h Q q)⟩⟩)
by_sums q72_302 by (have g := ‹Good _›; exact fun ⟨P, m, o, o'⟩ => ⟨fun w ⟨x, h⟩ => have ⟨a, ha⟩ := o w ⟨x, h P m⟩; ⟨a, fun u => ⟨fun k => (ha u).mp (k P m), fun e Q q =>
  ho_subl g _ Q (id_trans ((ha x).mp (h P m)) (symm g e)) (h Q q)⟩⟩,
  fun w α ⟨⟨x, h⟩, hα⟩ => have ⟨a, ha⟩ := o' w ⟨x, h P m⟩; ⟨a, fun u => (hα u).trans ⟨fun k => (ha u).mp (k P m), fun e Q q =>
  ho_subr g _ Q (id_trans ((ha x).mp (h P m)) (symm g e)) (h Q q)⟩⟩⟩)
by_sums q72_303 by (have g := ‹Good _›; exact fun ⟨⟨P, m, o⟩, P', m', o'⟩ => ⟨fun w ⟨x, h⟩ => have ⟨a, ha⟩ := o w ⟨x, h P m⟩; ⟨a, fun u => ⟨fun k => (ha u).mp (k P m), fun e Q q =>
  ho_subl g _ Q (id_trans ((ha x).mp (h P m)) (symm g e)) (h Q q)⟩⟩,
  fun w α ⟨⟨x, h⟩, hα⟩ => have ⟨a, ha⟩ := o' w ⟨x, h P' m'⟩; ⟨a, fun u => (hα u).trans ⟨fun k => (ha u).mp (k P' m'), fun e Q q =>
  ho_subr g _ Q (id_trans ((ha x).mp (h P' m')) (symm g e)) (h Q q)⟩⟩⟩)
by_sums q72_322 by (exact fun ⟨⟨o, h⟩, h'⟩ => ⟨fun w ⟨x, P, m, k⟩ => have ⟨a, ha⟩ := (o P m).1 w ⟨x, k⟩; ⟨a, fun u => ⟨fun ⟨Q, q, l⟩ => (ha u).mp ((h P Q ⟨⟨m, q⟩, w, ⟨x, k⟩, ⟨u, l⟩⟩ u w).mpr l),
  fun e => ⟨P, m, (ha u).mpr e⟩⟩⟩,
  fun w α ⟨⟨x, P, m, k⟩, hα⟩ => have ⟨a, ha⟩ := (o P m).2 w ⟨x, k⟩; ⟨a, fun u => (hα u).trans ⟨fun ⟨Q, q, l⟩ => (ha u).mp ((h' P Q ⟨⟨m, q⟩, w, ⟨x, k⟩, ⟨u, l⟩⟩ w u).mpr l),
  fun e => ⟨P, m, (ha u).mpr e⟩⟩⟩⟩)
by_sums q72_323 by (exact fun ⟨o, h⟩ => ⟨fun w ⟨x, P, m, k⟩ => have ⟨a, ha⟩ := (o P m).1 w ⟨x, k⟩; ⟨a, fun u => ⟨fun ⟨Q, q, l⟩ => (ha u).mp ((h P Q ⟨⟨m, q⟩, w, ⟨x, .inr k⟩, ⟨u, .inr l⟩⟩ u w).mpr l),
  fun e => ⟨P, m, (ha u).mpr e⟩⟩⟩,
  fun w α ⟨⟨x, P, m, k⟩, hα⟩ => have ⟨a, ha⟩ := (o P m).2 w ⟨x, k⟩; ⟨a, fun u => (hα u).trans ⟨fun ⟨Q, q, l⟩ => (ha u).mp ((h P Q ⟨⟨m, q⟩, w, ⟨x, .inl k⟩, ⟨u, .inl l⟩⟩ w u).mpr l),
  fun e => ⟨P, m, (ha u).mpr e⟩⟩⟩⟩)
by_sums q72_32 by (have g := ‹Good _›; exact fun ⟨o, h⟩ w ⟨x, P, m, k⟩ => have ⟨a, ha⟩ := o P m w ⟨x, k⟩; ⟨a, fun u => ⟨fun ⟨Q, q, l⟩ => (ha u).mp ((h P Q ⟨⟨m, q⟩, w, ⟨x, k⟩, ⟨u, l⟩⟩ u w).mpr l),
  fun e => ⟨P, m, (ha u).mpr e⟩⟩⟩)
by_sums q72_321 by (have g := ‹Good _›; exact fun ⟨o, h⟩ w α ⟨⟨x, P, m, k⟩, hα⟩ => have ⟨a, ha⟩ := o P m w ⟨x, k⟩; ⟨a, fun u => (hα u).trans ⟨fun ⟨Q, q, l⟩ => (ha u).mp ((h P Q ⟨⟨m, q⟩, w, ⟨x, k⟩, ⟨u, l⟩⟩ w u).mpr l),
  fun e => ⟨P, m, (ha u).mpr e⟩⟩⟩)
by_sums q72_34 by (have g := ‹Good _›; exact fun ⟨o, γ, m⟩ u => ⟨fun h => have ⟨x, a, b⟩ := h γ m; ⟨x, fun δ d => have ⟨y, a', b'⟩ := h δ d; have ⟨z, hz⟩ := o u ⟨x, b⟩
  in_sub g δ (id_trans ((hz y).mp b') (symm g ((hz x).mp b))) a', b⟩, fun ⟨x, h, b⟩ δ d => ⟨x, h δ d, b⟩⟩)
by_sums q72_341 by (have g := ‹Good _›; exact fun ⟨o, γ, m⟩ u => ⟨fun h => have ⟨x, a, b⟩ := h γ m; ⟨x, fun δ d => have ⟨y, a', b'⟩ := h δ d; have ⟨z, hz⟩ := o u ⟨x, b⟩
  in_sub g δ (id_trans ((hz y).mp b') (symm g ((hz x).mp b))) a', b⟩, fun ⟨x, h, b⟩ δ d => ⟨x, h δ d, b⟩⟩)
by_sums_op q72_14 1 by (exact fun _ => ⟨x, fun _ => Iff.rfl⟩)
by_sums_op q72_14 2 by (exact fun _ => ⟨y, fun _ => Iff.rfl⟩)
by_sums_op q72_14 3 by (exact ⟨fun _ => ⟨c, fun _ => Iff.rfl⟩, fun _ => ⟨c, fun _ => Iff.rfl⟩⟩)

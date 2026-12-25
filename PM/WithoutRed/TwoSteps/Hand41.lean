import PM.WithoutRed.TwoSteps.Command
open PM PM.WithoutRed PM.WithoutRed.Sem
by_sums q41_6 by (exact fun H u v => ⟨fun ⟨c, ⟨x, hx, r⟩, m⟩ => have ⟨a, b, h1, h2, h3⟩ := H x hx; (((h1 c).1 r u v).1 m).elim
    (fun l => Or.inl ⟨a, ⟨x, hx, (h2 a).2 fun _ _ => Iff.rfl⟩, l⟩) (fun l => Or.inr ⟨b, ⟨x, hx, (h3 b).2 fun _ _ => Iff.rfl⟩, l⟩),
  fun k => k.elim
    (fun ⟨c, ⟨x, hx, r⟩, m⟩ => have ⟨a, b, h1, h2, _⟩ := H x hx; have ⟨s, hs⟩ := rel% fun u v => a⟪u, v⟫ ∨ b⟪u, v⟫; ⟨s, ⟨x, hx, (h1 s).2 hs⟩, (hs u v).2 (Or.inl (((h2 c).1 r u v).1 m))⟩)
    (fun ⟨c, ⟨x, hx, r⟩, m⟩ => have ⟨a, b, h1, _, h3⟩ := H x hx; have ⟨s, hs⟩ := rel% fun u v => a⟪u, v⟫ ∨ b⟪u, v⟫; ⟨s, ⟨x, hx, (h1 s).2 hs⟩, (hs u v).2 (Or.inr (((h3 c).1 r u v).1 m))⟩)⟩)
by_sums q43_51 by (exact fun ⟨A, B⟩ u v => and_congr_left_iff.2 fun m => forall_congr' fun a => forall_congr' fun b => iff_congr Iff.rfl (Iff.intro
  (fun ⟨x, p, y, q, r⟩ => ⟨x, ⟨p, A x ⟨v, m, y, q⟩⟩, y, q, B y ⟨v, m, x, q⟩, r⟩) fun ⟨x, p, y, q, r⟩ => ⟨x, p.1, y, q, r.2⟩))
by_sums q52_31 by (exact ⟨fun H => have ⟨s, hs⟩ := sum_cls ‹Good _› hU κ; ⟨s, fun c => ⟨fun hc => have ⟨x, hx⟩ := H c hc; ⟨x, (hs x).2 ⟨c, hc, (hx x).2 (id_refl x)⟩, hx⟩,
    fun ⟨x, m, hx⟩ => have ⟨d, hd, n⟩ := (hs x).1 m; have ⟨y, hy⟩ := H d hd; have e := (hy x).1 n
      (in_congr (k := .cls (.ind .ind)) ‹Good _› κ fun u => ((hx u).trans ⟨fun k => id_trans k e, fun k => id_trans k (id_symm ‹Good _› e)⟩).trans (hy u).symm).2 hd⟩⟩,
  fun ⟨_, hs⟩ c hc => have ⟨x, _, hx⟩ := (hs c).1 hc; ⟨x, hx⟩⟩)
by_sums q53_25 by (
  intro H
  by_cases k : ∃ c, c ∈ᶜ κ ∧ c ∈ᶜ lam
  · obtain ⟨c, a, b⟩ := k
    have e (d : Clsᵢ) (p : d ∈ᶜ κ ∧ d ∈ᶜ lam) (u) : ¬ u ∈ᵢ d := fun m => H u ⟨⟨d, p.1, m⟩, d, p.2, m⟩
    refine Or.inr fun d => ⟨fun n => ?_, e d⟩
    have s : Same kC d c := fun u => ⟨fun m => (n u m).elim, fun m => (e c ⟨a, b⟩ u m).elim⟩
    exact ⟨(in_congr (k := .cls (.ind .ind)) ‹Good _› κ s).2 a, (in_congr (k := .cls (.ind .ind)) ‹Good _› lam s).2 b⟩
  · exact Or.inl fun d p => k ⟨d, p⟩)

import PM.WithoutRed.TwoSteps.SimOnly
/-! ✱73·34·5·501 where "sm" is given between classes of individuals. -/
namespace PM.WithoutRed.Sem
variable {M : PStruct}
/-- `R_ε` limited to the classes contained in `ᗡ‘R` is contained in "sm", if and only if R is one-one: one side, ✱73·5. -/
theorem sm_of_one (g : Good M) (R : M.den (Rl .ind)) (o : OneOne R) (α β : M.den (Ty.pred1 .ind)) (hα : ∀ u : M.den .ind, u ε α ↔ ∃ v : M.den .ind, v ε β ∧ R⟪u, v⟫)
    (hβ : ∀ v : M.den .ind, v ε β → ∃ u : M.den .ind, R⟪u, v⟫) : Match (fun u : M.den .ind => u ε α) (fun u : M.den .ind => u ε β) := by
  obtain ⟨x, hx⟩ := rel% fun u v => R⟪u, v⟫ ∧ v ε β
  exact Match.congr (fun u => (hα u).symm) (fun _ => Iff.rfl) ⟨x, match_limit g x hx (fun v h => o.1 v (hβ v h)) fun _ _ _ _ _ h k => o.right g h k⟩
/-- and the other -/
theorem one_of_sm (g : Good M) (h : Idt M) (R : M.den (Rl .ind)) (H : ∀ α β : M.den (Ty.pred1 .ind), (∀ u : M.den .ind, u ε α ↔ ∃ v : M.den .ind, v ε β ∧ R⟪u, v⟫) → (∀ v : M.den .ind, v ε β → ∃ u : M.den .ind, R⟪u, v⟫) →
    Match (fun u : M.den .ind => u ε α) (fun u : M.den .ind => u ε β)) : OneOne R := by
  obtain ⟨i, hi⟩ := h
  have one (u u' w : M.den .ind) (a : R⟪u, w⟫) (b : R⟪u', w⟫) : u ≈ u' := by
    obtain ⟨β, hβ⟩ := class% fun v => i⟪v, w⟫
    have hβ := fun v => (hβ v).trans (hi v w)
    obtain ⟨α, hα⟩ := class% fun u => ∃ v : M.den .ind, v ε β ∧ R⟪u, v⟫
    obtain ⟨x, ⟨o, d⟩, e⟩ := H α β hα fun v m => ⟨u, ho_subr g _ R (symm g ((hβ v).mp m)) a⟩
    have at_ (u : M.den .ind) (a : R⟪u, w⟫) : x⟪u, w⟫ := by
      obtain ⟨v, m⟩ := (d u).mp ((hα u).mpr ⟨w, (hβ w).mpr (id_refl w), a⟩)
      exact ho_subr g _ x ((hβ v).mp ((e v).mpr ⟨u, m⟩)) m
    exact o.left g (at_ u a) (at_ u' b)
  refine oneOne_of g R one fun w u u' a b => ?_
  obtain ⟨β, hβ⟩ := class% fun v => i⟪v, u⟫ ∨ i⟪v, u'⟫
  have hβ := fun v => (hβ v).trans (or_congr (hi v u) (hi v u'))
  obtain ⟨α, hα⟩ := class% fun t => ∃ v : M.den .ind, v ε β ∧ R⟪t, v⟫
  obtain ⟨x, ⟨o, d⟩, e⟩ := H α β hα fun v m => ((hβ v).mp m).elim (fun m => ⟨w, ho_subr g _ R (symm g m) a⟩) fun m => ⟨w, ho_subr g _ R (symm g m) b⟩
  have at_ (v : M.den .ind) (m : v ε β) : x⟪w, v⟫ := by
    obtain ⟨t, k⟩ := (e v).mp m
    obtain ⟨v', m', r⟩ := (hα t).mp ((d t).mpr ⟨v, k⟩)
    have q : t ≈ w := ((hβ v').mp m').elim (fun q => one t w u (ho_subr g _ R q r) a) fun q => one t w u' (ho_subr g _ R q r) b
    exact ho_subl g _ x q k
  exact o.right g (at_ u ((hβ u).mpr (.inl (id_refl u)))) (at_ u' ((hβ u').mpr (.inr (id_refl u'))))
/-- where identity is not given no class but Λ has a unit class for a part, and only Λ is similar to anything -/
@[reducible] def Bare (x : M.den (Rl .ind)) : Prop := (∀ w : M.den .ind, (∃ y : M.den .ind, x⟪y, w⟫) → ∀ u : M.den .ind, ¬ x⟪u, w⟫) ∧ ∀ w : M.den .ind, (∃ y : M.den .ind, x⟪w, y⟫) → ∀ u : M.den .ind, ¬ x⟪w, u⟫
theorem Bare.no {x : M.den (Rl .ind)} (h : Bare x) (u v : M.den .ind) : ¬ x⟪u, v⟫ := fun k => h.1 v ⟨u, k⟩ u k
@[reducible] def Bares (A B : M.den .ind → Prop) : Prop := ∃ x : M.den (Rl .ind), (Bare x ∧ ∀ u : M.den .ind, A u ↔ ∃ y : M.den .ind, x⟪u, y⟫) ∧ ∀ u : M.den .ind, B u ↔ ∃ y : M.den .ind, x⟪y, u⟫
theorem bares_iff (g : Good M) (A B : M.den .ind → Prop) : Bares A B ↔ ((∀ u, ¬ A u) ∧ ∀ u, ¬ B u) := by
  refine ⟨fun ⟨x, ⟨o, a⟩, b⟩ => ⟨fun u h => have ⟨y, k⟩ := (a u).mp h; o.no u y k, fun u h => have ⟨y, k⟩ := (b u).mp h; o.no y u k⟩, fun ⟨a, b⟩ => ?_⟩
  obtain ⟨x, hx⟩ := rel% fun _ _ => False
  exact ⟨x, ⟨⟨fun _ _ _ h => (hx _ _).mp h, fun _ _ _ h => (hx _ _).mp h⟩, fun u => ⟨fun h => absurd h (a u), fun ⟨_, h⟩ => ((hx _ _).mp h).elim⟩⟩, fun u => ⟨fun h => absurd h (b u), fun ⟨_, h⟩ => ((hx _ _).mp h).elim⟩⟩
theorem bares_given (g : Good M) : ∃ z : M.den (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)), ∀ α β : M.den (Ty.pred1 .ind), Ho kC kC z α β ↔ Bares (fun u : M.den .ind => u ε α) (fun u : M.den .ind => u ε β) := by
  obtain ⟨z, hz⟩ : ∃ z : M.den (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)), ∀ α β, M.ap2 z α β ↔ ((∀ u : M.den .ind, ¬ u ε α) ∧ ∀ u : M.den .ind, ¬ u ε β) := rawRelC% fun α β => (∀ u : M.den .ind, ¬ u ε α) ∧ ∀ u : M.den .ind, ¬ u ε β
  exact ⟨z, fun α β => (ho_of_table kC kC hz (fun _ _ _ _ s t => and_congr (forall_congr' fun u => not_congr (s u)) (forall_congr' fun u => not_congr (t u))) α β).trans (bares_iff g _ _).symm⟩
end PM.WithoutRed.Sem
open PM PM.WithoutRed PM.WithoutRed.Sem
sim_only q73_5 by (
    have g := ‹Good _›; have G := simG_of g s
    exact ⟨fun o α β h => ⟨G, sm_of_one g R o α β h.1 h.2⟩, fun H => one_of_sm g ⟨i, hi⟩ R fun α β a b => (H α β ⟨a, b⟩).2⟩)
  by (
    have g := ‹Good _›; have G := bares_given g
    refine ⟨fun (o : Bare R) α β h => ⟨G, (bares_iff g _ _).mpr ⟨fun u m => have ⟨v, _, k⟩ := (h.1 u).mp m; o.no u v k, fun v m => have ⟨u, k⟩ := h.2 v m; o.no u v k⟩⟩, fun H => ?_⟩
    obtain ⟨β, hβ⟩ := class% fun v => ∃ u, R⟪u, v⟫ᵢ
    obtain ⟨α, hα⟩ := class% fun u => ∃ v, v ε β ∧ R⟪u, v⟫ᵢ
    have n := ((bares_iff g _ _).mp (H α β ⟨hα, fun v => (hβ v).mp⟩).2).2
    exact ⟨fun w h => absurd ((hβ w).mpr h) (n w), fun w ⟨y, h⟩ => absurd ((hβ y).mpr ⟨w, h⟩) (n y)⟩)
sim_only q73_501 by (
    have g := ‹Good _›; have G := simG_of g s
    obtain ⟨T, hT⟩ := rel% fun u v => R⟪v, u⟫ᵢ
    have c : OneOne T ↔ OneOne R := ⟨fun o => oneOne_of g R (fun _ _ _ h k => o.right g ((hT _ _).mpr h) ((hT _ _).mpr k)) fun _ _ _ h k => o.left g ((hT _ _).mpr h) ((hT _ _).mpr k),
      fun o => oneOne_of g T (fun _ _ _ h k => o.right g ((hT _ _).mp h) ((hT _ _).mp k)) fun _ _ _ h k => o.left g ((hT _ _).mp h) ((hT _ _).mp k)⟩
    exact ⟨fun o α β h => ⟨G, sm_of_one g T (c.mpr o) α β (fun u => (h.1 u).trans (exists_congr fun v => and_congr Iff.rfl (hT u v).symm)) fun v m => have ⟨u, k⟩ := h.2 v m; ⟨u, (hT u v).mpr k⟩⟩,
      fun H => c.mp (one_of_sm g ⟨i, hi⟩ T fun α β a b => (H α β ⟨fun u => (a u).trans (exists_congr fun v => and_congr Iff.rfl (hT u v)), fun v m => have ⟨u, k⟩ := b v m; ⟨u, (hT u v).mp k⟩⟩).2)⟩)
  by (
    have g := ‹Good _›; have G := bares_given g
    refine ⟨fun (o : Bare R) α β h => ⟨G, (bares_iff g _ _).mpr ⟨fun u m => have ⟨v, _, k⟩ := (h.1 u).mp m; o.no v u k, fun v m => have ⟨u, k⟩ := h.2 v m; o.no v u k⟩⟩, fun H => ?_⟩
    obtain ⟨β, hβ⟩ := class% fun v => ∃ u, R⟪v, u⟫ᵢ
    obtain ⟨α, hα⟩ := class% fun u => ∃ v, v ε β ∧ R⟪v, u⟫ᵢ
    have n := ((bares_iff g _ _).mp (H α β ⟨hα, fun v => (hβ v).mp⟩).2).2
    exact ⟨fun w ⟨y, h⟩ => absurd ((hβ y).mpr ⟨w, h⟩) (n y), fun w h => absurd ((hβ w).mpr h) (n w)⟩)
sim_only q73_34 by (
    have g := ‹Good _›; have G := simG_of g s
    have K (u v : Clsᵢ) (A : Prop) (a : A) : (∃ z : Relᵢ, (A ∧ OneOne z ∧ ∀ t : (ofLetters V ap1 ap2).den Ty.ind, t ε u ↔ ∃ y : (ofLetters V ap1 ap2).den Ty.ind, z⟪t, y⟫ᵢ) ∧
        A ∧ Match (fun t : (ofLetters V ap1 ap2).den Ty.ind => ∃ y : (ofLetters V ap1 ap2).den Ty.ind, z⟪y, t⟫ᵢ) (fun t : (ofLetters V ap1 ap2).den Ty.ind => t ε v)) ↔ Match (fun t : (ofLetters V ap1 ap2).den Ty.ind => t ε u) (fun t : (ofLetters V ap1 ap2).den Ty.ind => t ε v) := by
      refine ⟨fun ⟨z, ⟨_, o, d⟩, _, m⟩ => match_comp g ⟨z, ⟨o, d⟩, fun _ => Iff.rfl⟩ m, fun ⟨z, ⟨o, d⟩, e⟩ => ⟨z, ⟨a, o, d⟩, a, ?_⟩⟩
      exact Match.congr e (fun _ => Iff.rfl) (match_same g ⟨i, hi⟩ v)
    exact ⟨have ⟨z, hz⟩ := G; ⟨z, fun u v => (hz u v).trans (K u v _ G).symm⟩, fun u v => K u v _ G⟩)
  by (
    have g := ‹Good _›; have G := bares_given g
    have K (u v : Clsᵢ) (A : Prop) (a : A) : (∃ z : Relᵢ, (A ∧ Bare z ∧ ∀ t : (ofLetters V ap1 ap2).den Ty.ind, t ε u ↔ ∃ y : (ofLetters V ap1 ap2).den Ty.ind, z⟪t, y⟫ᵢ) ∧
        A ∧ Bares (fun t : (ofLetters V ap1 ap2).den Ty.ind => ∃ y : (ofLetters V ap1 ap2).den Ty.ind, z⟪y, t⟫ᵢ) (fun t : (ofLetters V ap1 ap2).den Ty.ind => t ε v)) ↔ Bares (fun t : (ofLetters V ap1 ap2).den Ty.ind => t ε u) (fun t : (ofLetters V ap1 ap2).den Ty.ind => t ε v) :=
      ⟨fun ⟨z, ⟨_, o, d⟩, _, m⟩ => (bares_iff g _ _).mpr ⟨fun t k => have ⟨y, h⟩ := (d t).mp k; o.no t y h, ((bares_iff g _ _).mp m).2⟩,
       fun h => have ⟨z, ⟨o, d⟩, _⟩ := h; ⟨z, ⟨a, o, d⟩, a, (bares_iff g _ _).mpr ⟨fun t ⟨y, k⟩ => o.no y t k, ((bares_iff g _ _).mp h).2⟩⟩⟩
    exact ⟨have ⟨z, hz⟩ := G; ⟨z, fun u v => (hz u v).trans (K u v _ G).symm⟩, fun u v => K u v _ G⟩)

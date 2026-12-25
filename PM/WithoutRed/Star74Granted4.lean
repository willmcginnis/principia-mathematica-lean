import PM.WithoutRed.Principles
import PM.Star74
/-!
  # ✱74 without the axiom of reducibility: what is granted: ✱74·531 to ✱74·711

  Each proposition of ✱74 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_74_n`. No premiss on identity, on sums or on
  products is made. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q74_701
granted q74_531 by (
  facts
  have row : ∀ (X : Relᵢ) x y, (∀ a, X⟪x, a⟫ᵢ → a ≈ᵢ y) → X⟪x, y⟫ᵢ → ∀ a, X⟪x, a⟫ᵢ ↔ a ≈ᵢ y := fun X x y h p a => ⟨h a, fun s => hor x X (sy s) p⟩
  intro ⟨⟨⟨f, m⟩, d⟩, b⟩ x
  obtain ⟨w, p⟩ := d y b
  exact ⟨fun ⟨z, k, t⟩ => f w x y ⟨hor x T (sy ((k w).1 p)) t, y, b, p⟩ ⟨p, y, b, p⟩, fun s => ⟨w, row T y w (fun a q => m y a w ⟨q, y, b, q⟩ ⟨p, y, b, p⟩) p, hol w T (sy s) p⟩⟩) by (
  exact fun ⟨⟨⟨f, m⟩, d⟩, b⟩ => have ⟨x, p⟩ := d y b; (f x y ⟨p, y, b, p⟩).elim)
granted q74_6 by (
  have ic := fun (κ : (PM.WithoutRed.ofLetters V ap1 ap2).den PM.Ty.ind.pred1.pred1) (c d : Clsᵢ) (h : ∀ u, u ∈ᵢ c ↔ u ∈ᵢ d) => PM.WithoutRed.Sem.in_congr ‹PM.WithoutRed.Good _› (k := .cls (.ind .ind)) κ h
  have im := fun z : Clsᵢ => class% fun u => ∃ x, x ∈ᵢ z ∧ T⟪u, x⟫ᵢ
  have mi := fun z : Clsᵢ => class% fun u => ∃ x, x ∈ᵢ z ∧ T⟪x, u⟫ᵢ
  facts
  intro ⟨⟨⟨f, m⟩, d⟩, e⟩
  have i1 : ∀ c : Clsᵢ, (∀ u, u ∈ᵢ c → ∃ w, T⟪u, w⟫ᵢ) → ∀ u, (∃ x, (∃ y, y ∈ᵢ c ∧ T⟪y, x⟫ᵢ) ∧ T⟪u, x⟫ᵢ) ↔ u ∈ᵢ c := fun c d u => ⟨fun ⟨x, ⟨y, a, r⟩, q⟩ => mem c (f x y u r q) a, fun a => have ⟨w, r⟩ := d u a; ⟨w, ⟨u, a, r⟩, r⟩⟩
  have i2 : ∀ c : Clsᵢ, (∀ u, u ∈ᵢ c → ∃ w, T⟪w, u⟫ᵢ) → ∀ u, (∃ x, (∃ y, y ∈ᵢ c ∧ T⟪x, y⟫ᵢ) ∧ T⟪x, u⟫ᵢ) ↔ u ∈ᵢ c := fun c d u => ⟨fun ⟨x, ⟨y, a, r⟩, q⟩ => mem c (m x y u r q) a, fun a => have ⟨w, r⟩ := d u a; ⟨w, ⟨u, a, r⟩, r⟩⟩
  have ex : ∀ (κ lam : (PM.WithoutRed.ofLetters V ap1 ap2).den PM.Ty.ind.pred1.pred1), (∀ c, c ∈ᶜ lam → ∀ u, u ∈ᵢ c → ∃ w, T⟪w, u⟫ᵢ) → (∀ c : Clsᵢ, c ∈ᶜ κ ↔ ∃ x : Clsᵢ, x ∈ᶜ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪u, v⟫ᵢ) → ∀ c : Clsᵢ, c ∈ᶜ lam ↔ ∃ x : Clsᵢ, x ∈ᶜ κ ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪v, u⟫ᵢ :=
    fun κ lam d h c => ⟨fun l => have ⟨x, hx⟩ := im c; ⟨x, (h x).2 ⟨c, l, hx⟩, fun u => (i2 c (d c l) u).symm.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (hx v).2 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (hx v).1 a, t⟩⟩⟩,
      fun ⟨x, k, e⟩ => have ⟨y, l, e'⟩ := (h x).1 k; (ic lam c y fun u => (e u).trans (Iff.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (e' v).1 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (e' v).2 a, t⟩⟩ (i2 y (d y l) u))).2 l⟩
  have ex2 : ∀ (κ lam : (PM.WithoutRed.ofLetters V ap1 ap2).den PM.Ty.ind.pred1.pred1), (∀ c, c ∈ᶜ lam → ∀ u, u ∈ᵢ c → ∃ w, T⟪u, w⟫ᵢ) → (∀ c : Clsᵢ, c ∈ᶜ κ ↔ ∃ x : Clsᵢ, x ∈ᶜ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪v, u⟫ᵢ) → ∀ c : Clsᵢ, c ∈ᶜ lam ↔ ∃ x : Clsᵢ, x ∈ᶜ κ ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪u, v⟫ᵢ :=
    fun κ lam d h c => ⟨fun l => have ⟨x, hx⟩ := mi c; ⟨x, (h x).2 ⟨c, l, hx⟩, fun u => (i1 c (d c l) u).symm.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (hx v).2 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (hx v).1 a, t⟩⟩⟩,
      fun ⟨x, k, e⟩ => have ⟨y, l, e'⟩ := (h x).1 k; (ic lam c y fun u => (e u).trans (Iff.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (e' v).1 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (e' v).2 a, t⟩⟩ (i1 y (d y l) u))).2 l⟩
  exact ⟨ex κ lam d, ex2 lam κ e⟩) by (
  have ic := fun (κ : (PM.WithoutRed.ofLetters V ap1 ap2).den PM.Ty.ind.pred1.pred1) (c d : Clsᵢ) (h : ∀ u, u ∈ᵢ c ↔ u ∈ᵢ d) => PM.WithoutRed.Sem.in_congr ‹PM.WithoutRed.Good _› (k := .cls (.ind .ind)) κ h
  have im := fun z : Clsᵢ => class% fun u => ∃ x, x ∈ᵢ z ∧ T⟪u, x⟫ᵢ
  have mi := fun z : Clsᵢ => class% fun u => ∃ x, x ∈ᵢ z ∧ T⟪x, u⟫ᵢ
  facts
  intro ⟨⟨⟨f, m⟩, d⟩, e⟩
  have i1 : ∀ c : Clsᵢ, (∀ u, u ∈ᵢ c → ∃ w, T⟪u, w⟫ᵢ) → ∀ u, (∃ x, (∃ y, y ∈ᵢ c ∧ T⟪y, x⟫ᵢ) ∧ T⟪u, x⟫ᵢ) ↔ u ∈ᵢ c := fun c d u => ⟨fun ⟨x, ⟨y, a, r⟩, q⟩ => (f x y r).elim, fun a => have ⟨w, r⟩ := d u a; ⟨w, ⟨u, a, r⟩, r⟩⟩
  have i2 : ∀ c : Clsᵢ, (∀ u, u ∈ᵢ c → ∃ w, T⟪w, u⟫ᵢ) → ∀ u, (∃ x, (∃ y, y ∈ᵢ c ∧ T⟪x, y⟫ᵢ) ∧ T⟪x, u⟫ᵢ) ↔ u ∈ᵢ c := fun c d u => ⟨fun ⟨x, ⟨y, a, r⟩, q⟩ => (m x y r).elim, fun a => have ⟨w, r⟩ := d u a; ⟨w, ⟨u, a, r⟩, r⟩⟩
  have ex : ∀ (κ lam : (PM.WithoutRed.ofLetters V ap1 ap2).den PM.Ty.ind.pred1.pred1), (∀ c, c ∈ᶜ lam → ∀ u, u ∈ᵢ c → ∃ w, T⟪w, u⟫ᵢ) → (∀ c : Clsᵢ, c ∈ᶜ κ ↔ ∃ x : Clsᵢ, x ∈ᶜ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪u, v⟫ᵢ) → ∀ c : Clsᵢ, c ∈ᶜ lam ↔ ∃ x : Clsᵢ, x ∈ᶜ κ ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪v, u⟫ᵢ :=
    fun κ lam d h c => ⟨fun l => have ⟨x, hx⟩ := im c; ⟨x, (h x).2 ⟨c, l, hx⟩, fun u => (i2 c (d c l) u).symm.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (hx v).2 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (hx v).1 a, t⟩⟩⟩,
      fun ⟨x, k, e⟩ => have ⟨y, l, e'⟩ := (h x).1 k; (ic lam c y fun u => (e u).trans (Iff.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (e' v).1 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (e' v).2 a, t⟩⟩ (i2 y (d y l) u))).2 l⟩
  have ex2 : ∀ (κ lam : (PM.WithoutRed.ofLetters V ap1 ap2).den PM.Ty.ind.pred1.pred1), (∀ c, c ∈ᶜ lam → ∀ u, u ∈ᵢ c → ∃ w, T⟪u, w⟫ᵢ) → (∀ c : Clsᵢ, c ∈ᶜ κ ↔ ∃ x : Clsᵢ, x ∈ᶜ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪v, u⟫ᵢ) → ∀ c : Clsᵢ, c ∈ᶜ lam ↔ ∃ x : Clsᵢ, x ∈ᶜ κ ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪u, v⟫ᵢ :=
    fun κ lam d h c => ⟨fun l => have ⟨x, hx⟩ := mi c; ⟨x, (h x).2 ⟨c, l, hx⟩, fun u => (i1 c (d c l) u).symm.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (hx v).2 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (hx v).1 a, t⟩⟩⟩,
      fun ⟨x, k, e⟩ => have ⟨y, l, e'⟩ := (h x).1 k; (ic lam c y fun u => (e u).trans (Iff.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (e' v).1 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (e' v).2 a, t⟩⟩ (i1 y (d y l) u))).2 l⟩
  exact ⟨ex κ lam d, ex2 lam κ e⟩)
granted q74_61 by (
  have ic := fun (κ : (PM.WithoutRed.ofLetters V ap1 ap2).den PM.Ty.ind.pred1.pred1) (c d : Clsᵢ) (h : ∀ u, u ∈ᵢ c ↔ u ∈ᵢ d) => PM.WithoutRed.Sem.in_congr ‹PM.WithoutRed.Good _› (k := .cls (.ind .ind)) κ h
  have im := fun z : Clsᵢ => class% fun u => ∃ x, x ∈ᵢ z ∧ T⟪u, x⟫ᵢ
  have mi := fun z : Clsᵢ => class% fun u => ∃ x, x ∈ᵢ z ∧ T⟪x, u⟫ᵢ
  facts
  intro ⟨f, m⟩
  have i1 : ∀ c : Clsᵢ, (∀ u, u ∈ᵢ c → ∃ w, T⟪u, w⟫ᵢ) → ∀ u, (∃ x, (∃ y, y ∈ᵢ c ∧ T⟪y, x⟫ᵢ) ∧ T⟪u, x⟫ᵢ) ↔ u ∈ᵢ c := fun c d u => ⟨fun ⟨x, ⟨y, a, r⟩, q⟩ => mem c (f x y u r q) a, fun a => have ⟨w, r⟩ := d u a; ⟨w, ⟨u, a, r⟩, r⟩⟩
  have i2 : ∀ c : Clsᵢ, (∀ u, u ∈ᵢ c → ∃ w, T⟪w, u⟫ᵢ) → ∀ u, (∃ x, (∃ y, y ∈ᵢ c ∧ T⟪x, y⟫ᵢ) ∧ T⟪x, u⟫ᵢ) ↔ u ∈ᵢ c := fun c d u => ⟨fun ⟨x, ⟨y, a, r⟩, q⟩ => mem c (m x y u r q) a, fun a => have ⟨w, r⟩ := d u a; ⟨w, ⟨u, a, r⟩, r⟩⟩
  have ex : ∀ (κ lam : (PM.WithoutRed.ofLetters V ap1 ap2).den PM.Ty.ind.pred1.pred1), (∀ c, c ∈ᶜ lam → ∀ u, u ∈ᵢ c → ∃ w, T⟪w, u⟫ᵢ) → (∀ c : Clsᵢ, c ∈ᶜ κ ↔ ∃ x : Clsᵢ, x ∈ᶜ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪u, v⟫ᵢ) → ∀ c : Clsᵢ, c ∈ᶜ lam ↔ ∃ x : Clsᵢ, x ∈ᶜ κ ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪v, u⟫ᵢ :=
    fun κ lam d h c => ⟨fun l => have ⟨x, hx⟩ := im c; ⟨x, (h x).2 ⟨c, l, hx⟩, fun u => (i2 c (d c l) u).symm.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (hx v).2 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (hx v).1 a, t⟩⟩⟩,
      fun ⟨x, k, e⟩ => have ⟨y, l, e'⟩ := (h x).1 k; (ic lam c y fun u => (e u).trans (Iff.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (e' v).1 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (e' v).2 a, t⟩⟩ (i2 y (d y l) u))).2 l⟩
  have ex2 : ∀ (κ lam : (PM.WithoutRed.ofLetters V ap1 ap2).den PM.Ty.ind.pred1.pred1), (∀ c, c ∈ᶜ lam → ∀ u, u ∈ᵢ c → ∃ w, T⟪u, w⟫ᵢ) → (∀ c : Clsᵢ, c ∈ᶜ κ ↔ ∃ x : Clsᵢ, x ∈ᶜ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪v, u⟫ᵢ) → ∀ c : Clsᵢ, c ∈ᶜ lam ↔ ∃ x : Clsᵢ, x ∈ᶜ κ ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪u, v⟫ᵢ :=
    fun κ lam d h c => ⟨fun l => have ⟨x, hx⟩ := mi c; ⟨x, (h x).2 ⟨c, l, hx⟩, fun u => (i1 c (d c l) u).symm.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (hx v).2 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (hx v).1 a, t⟩⟩⟩,
      fun ⟨x, k, e⟩ => have ⟨y, l, e'⟩ := (h x).1 k; (ic lam c y fun u => (e u).trans (Iff.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (e' v).1 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (e' v).2 a, t⟩⟩ (i1 y (d y l) u))).2 l⟩
  exact ⟨fun ⟨d, e⟩ => ⟨fun c k u a => have ⟨x, _, h⟩ := (e c).1 k; have ⟨w, _, t⟩ := (h u).1 a; ⟨w, t⟩, ex κ lam d e⟩, fun ⟨d, e⟩ => ⟨fun c k u a => have ⟨x, _, h⟩ := (e c).1 k; have ⟨w, _, t⟩ := (h u).1 a; ⟨w, t⟩, ex2 lam κ d e⟩⟩) by (
  have ic := fun (κ : (PM.WithoutRed.ofLetters V ap1 ap2).den PM.Ty.ind.pred1.pred1) (c d : Clsᵢ) (h : ∀ u, u ∈ᵢ c ↔ u ∈ᵢ d) => PM.WithoutRed.Sem.in_congr ‹PM.WithoutRed.Good _› (k := .cls (.ind .ind)) κ h
  have im := fun z : Clsᵢ => class% fun u => ∃ x, x ∈ᵢ z ∧ T⟪u, x⟫ᵢ
  have mi := fun z : Clsᵢ => class% fun u => ∃ x, x ∈ᵢ z ∧ T⟪x, u⟫ᵢ
  facts
  intro ⟨f, m⟩
  have i1 : ∀ c : Clsᵢ, (∀ u, u ∈ᵢ c → ∃ w, T⟪u, w⟫ᵢ) → ∀ u, (∃ x, (∃ y, y ∈ᵢ c ∧ T⟪y, x⟫ᵢ) ∧ T⟪u, x⟫ᵢ) ↔ u ∈ᵢ c := fun c d u => ⟨fun ⟨x, ⟨y, a, r⟩, q⟩ => (f x y r).elim, fun a => have ⟨w, r⟩ := d u a; ⟨w, ⟨u, a, r⟩, r⟩⟩
  have i2 : ∀ c : Clsᵢ, (∀ u, u ∈ᵢ c → ∃ w, T⟪w, u⟫ᵢ) → ∀ u, (∃ x, (∃ y, y ∈ᵢ c ∧ T⟪x, y⟫ᵢ) ∧ T⟪x, u⟫ᵢ) ↔ u ∈ᵢ c := fun c d u => ⟨fun ⟨x, ⟨y, a, r⟩, q⟩ => (m x y r).elim, fun a => have ⟨w, r⟩ := d u a; ⟨w, ⟨u, a, r⟩, r⟩⟩
  have ex : ∀ (κ lam : (PM.WithoutRed.ofLetters V ap1 ap2).den PM.Ty.ind.pred1.pred1), (∀ c, c ∈ᶜ lam → ∀ u, u ∈ᵢ c → ∃ w, T⟪w, u⟫ᵢ) → (∀ c : Clsᵢ, c ∈ᶜ κ ↔ ∃ x : Clsᵢ, x ∈ᶜ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪u, v⟫ᵢ) → ∀ c : Clsᵢ, c ∈ᶜ lam ↔ ∃ x : Clsᵢ, x ∈ᶜ κ ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪v, u⟫ᵢ :=
    fun κ lam d h c => ⟨fun l => have ⟨x, hx⟩ := im c; ⟨x, (h x).2 ⟨c, l, hx⟩, fun u => (i2 c (d c l) u).symm.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (hx v).2 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (hx v).1 a, t⟩⟩⟩,
      fun ⟨x, k, e⟩ => have ⟨y, l, e'⟩ := (h x).1 k; (ic lam c y fun u => (e u).trans (Iff.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (e' v).1 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (e' v).2 a, t⟩⟩ (i2 y (d y l) u))).2 l⟩
  have ex2 : ∀ (κ lam : (PM.WithoutRed.ofLetters V ap1 ap2).den PM.Ty.ind.pred1.pred1), (∀ c, c ∈ᶜ lam → ∀ u, u ∈ᵢ c → ∃ w, T⟪u, w⟫ᵢ) → (∀ c : Clsᵢ, c ∈ᶜ κ ↔ ∃ x : Clsᵢ, x ∈ᶜ lam ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪v, u⟫ᵢ) → ∀ c : Clsᵢ, c ∈ᶜ lam ↔ ∃ x : Clsᵢ, x ∈ᶜ κ ∧ ∀ u, u ∈ᵢ c ↔ ∃ v, v ∈ᵢ x ∧ T⟪u, v⟫ᵢ :=
    fun κ lam d h c => ⟨fun l => have ⟨x, hx⟩ := mi c; ⟨x, (h x).2 ⟨c, l, hx⟩, fun u => (i1 c (d c l) u).symm.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (hx v).2 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (hx v).1 a, t⟩⟩⟩,
      fun ⟨x, k, e⟩ => have ⟨y, l, e'⟩ := (h x).1 k; (ic lam c y fun u => (e u).trans (Iff.trans ⟨fun ⟨v, a, t⟩ => ⟨v, (e' v).1 a, t⟩, fun ⟨v, a, t⟩ => ⟨v, (e' v).2 a, t⟩⟩ (i1 y (d y l) u))).2 l⟩
  exact ⟨fun ⟨d, e⟩ => ⟨fun c k u a => have ⟨x, _, h⟩ := (e c).1 k; have ⟨w, _, t⟩ := (h u).1 a; ⟨w, t⟩, ex κ lam d e⟩, fun ⟨d, e⟩ => ⟨fun c k u a => have ⟨x, _, h⟩ := (e c).1 k; have ⟨w, _, t⟩ := (h u).1 a; ⟨w, t⟩, ex2 lam κ d e⟩⟩)
granted q74_7 by (
  facts
  intro ⟨f, h⟩ u v
  exact ⟨fun ⟨p, x, q⟩ => have ⟨w, p', q'⟩ := (h u x).1 ⟨v, p, q⟩; ⟨hor u P' (f x w v q' q) p', x, q⟩, fun ⟨p, x, q⟩ => have ⟨w, p', q'⟩ := (h u x).2 ⟨v, p, q⟩; ⟨hor u P (f x w v q' q) p', x, q⟩⟩) by (
  exact fun ⟨f, _⟩ u v => ⟨fun ⟨_, x, q⟩ => (f x v q).elim, fun ⟨_, x, q⟩ => (f x v q).elim⟩)
granted q74_71 by (
  facts
  intro ⟨⟨f, d⟩, d'⟩
  exact ⟨fun h u v => ⟨fun p => have ⟨x, q⟩ := d v ⟨u, p⟩; have ⟨w, p', q'⟩ := (h u x).1 ⟨v, p, q⟩; hor u P' (f x w v q' q) p', fun p => have ⟨x, q⟩ := d' v ⟨u, p⟩; have ⟨w, p', q'⟩ := (h u x).2 ⟨v, p, q⟩; hor u P (f x w v q' q) p'⟩,
    fun e u v => ⟨fun ⟨w, p, q⟩ => ⟨w, (e u w).1 p, q⟩, fun ⟨w, p, q⟩ => ⟨w, (e u w).2 p, q⟩⟩⟩) by (
  exact fun ⟨⟨f, d⟩, d'⟩ => ⟨fun _ u v => ⟨fun p => have ⟨x, q⟩ := d v ⟨u, p⟩; (f x v q).elim, fun p => have ⟨x, q⟩ := d' v ⟨u, p⟩; (f x v q).elim⟩, fun e u v => ⟨fun ⟨w, p, q⟩ => ⟨w, (e u w).1 p, q⟩, fun ⟨w, p, q⟩ => ⟨w, (e u w).2 p, q⟩⟩⟩)
granted q74_711 by (
  facts
  intro ⟨⟨m, d⟩, d'⟩
  exact ⟨fun h x v => ⟨fun p => have ⟨w, q⟩ := d x ⟨v, p⟩; have ⟨t, q', p'⟩ := (h w v).1 ⟨x, q, p⟩; hol v P' (m w t x q' q) p', fun p => have ⟨w, q⟩ := d' x ⟨v, p⟩; have ⟨t, q', p'⟩ := (h w v).2 ⟨x, q, p⟩; hol v P (m w t x q' q) p'⟩,
    fun e u v => ⟨fun ⟨w, q, p⟩ => ⟨w, q, (e w v).1 p⟩, fun ⟨w, q, p⟩ => ⟨w, q, (e w v).2 p⟩⟩⟩) by (
  exact fun ⟨⟨m, d⟩, d'⟩ => ⟨fun _ x v => ⟨fun p => have ⟨w, q⟩ := d x ⟨v, p⟩; (m w x q).elim, fun p => have ⟨w, q⟩ := d' x ⟨v, p⟩; (m w x q).elim⟩, fun e u v => ⟨fun ⟨w, q, p⟩ => ⟨w, q, (e w v).1 p⟩, fun ⟨w, q, p⟩ => ⟨w, q, (e w v).2 p⟩⟩⟩)

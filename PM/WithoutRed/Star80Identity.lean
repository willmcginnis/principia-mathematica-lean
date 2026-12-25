import PM.WithoutRed.Principles
import PM.Star80
/-!
  # ✱80 without the axiom of reducibility: what turns on identity between individuals

  For each proposition c of ✱80 named here, for individuals and with predicative letters: `identity_c`, that c follows if identity between individuals is predicative; `needs_c`, that identity between
  individuals is predicative if c holds for all letters; and `fails_c`, that no system within the bounds of the third reading proves c. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

identical q80_43
needs q80_43 by (
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  facts
  obtain ⟨y, z, n⟩ := apart
  exact (hO z y).1 (h O z y))
identical q80_44 by (
  facts
  have col : ∀ (X : Relᵢ) x y, (∀ a, X⟪a, y⟫ᵢ → a ≈ᵢ x) → X⟪x, y⟫ᵢ → ∀ a, X⟪a, y⟫ᵢ ↔ a ≈ᵢ x := fun X x y h p a => ⟨h a, fun s => hol y X (sy s) p⟩
  intro ⟨⟨f, s⟩, k⟩
  obtain ⟨z, r⟩ := (k y).1 (re y)
  exact ⟨z, col R z y (fun a q => f y a z q r) r, fun u v => ⟨fun p => have e := (k v).2 ⟨u, p⟩; ⟨f y u z (hor u R e p) r, e⟩, fun ⟨e, e'⟩ => hol v R (sy e) (hor z R (sy e') r)⟩⟩)
needs q80_44 by (
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  facts
  obtain ⟨y, z, n⟩ := apart
  obtain ⟨x, k, _⟩ := h O O y ⟨⟨fun _ _ p => (hO _ _).1 p, fun _ _ p => ((hO _ _).1 p).elim⟩, fun _ ⟨_, p⟩ => (hO _ _).1 p⟩
  exact (hO _ _).1 ((k x).2 (re x)))
identical q80_45
needs q80_45
identical q80_46 by (
  have pt := fun x => rel% fun u v => u ≈ᵢ x ∧ v ≈ᵢ y
  facts
  exact ⟨fun ⟨S, ⟨_, s⟩, k⟩ => have ⟨x, p⟩ := (k y).1 (re y); ⟨x, s x y p⟩, fun ⟨x, p⟩ => have ⟨S, hS⟩ := pt x; ⟨S, ⟨fun z a b q r => tr ((hS a z).1 q).1 (sy ((hS b z).1 r).1), fun a b q => have ⟨e, e'⟩ := (hS a b).1 q; hol b P (sy e) (hor x P (sy e') p)⟩,
    fun u => ⟨fun e => ⟨x, (hS x u).2 ⟨re x, e⟩⟩, fun ⟨a, q⟩ => ((hS a u).1 q).2⟩⟩⟩)
needs q80_46 by (
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  facts
  obtain ⟨y, z, n⟩ := apart
  obtain ⟨x, k⟩ := (h O y).1 ⟨O, ⟨⟨fun _ _ p => (hO _ _).1 p, fun _ _ p => ((hO _ _).1 p).elim⟩, fun _ ⟨_, p⟩ => (hO _ _).1 p⟩⟩
  exact (hO _ _).1 k)
identical q80_9
needs q80_9 by (
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  facts
  obtain ⟨y, z, n⟩ := apart
  obtain ⟨x, _, k, _⟩ := (h O O y z n).1 ⟨⟨fun _ _ p => (hO _ _).1 p, fun _ _ p => ((hO _ _).1 p).elim⟩, fun _ ⟨_, p⟩ => (hO _ _).1 p⟩
  exact (hO _ _).1 k.1)
identical q80_91 by (
  facts
  have col : ∀ (X : Relᵢ) x y, (∀ a, X⟪a, y⟫ᵢ → a ≈ᵢ x) → X⟪x, y⟫ᵢ → ∀ a, X⟪a, y⟫ᵢ ↔ a ≈ᵢ x := fun X x y h p a => ⟨h a, fun s => hol y X (sy s) p⟩
  intro ⟨⟨f, s⟩, k⟩
  obtain ⟨a, p⟩ := (k y).1 (Or.inl (re y))
  obtain ⟨b, q⟩ := (k z).1 (Or.inr (re z))
  exact ⟨a, col M a y (fun c r => f y c a r p) p, b, col M b z (fun c r => f z c b r q) q, fun u v => ⟨fun r => ((k v).2 ⟨u, r⟩).imp (fun e => ⟨f y u a (hor u M e r) p, e⟩) (fun e => ⟨f z u b (hor u M e r) q, e⟩),
    fun h => h.elim (fun ⟨e, e'⟩ => hol v M (sy e) (hor a M (sy e') p)) (fun ⟨e, e'⟩ => hol v M (sy e) (hor b M (sy e') q))⟩⟩)
needs q80_91 by (
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  facts
  obtain ⟨y, z, n⟩ := apart
  obtain ⟨x, k, _⟩ := h O O y z ⟨⟨fun _ _ p => (hO _ _).1 p, fun _ _ p => ((hO _ _).1 p).elim⟩, fun _ ⟨_, p⟩ => (hO _ _).1 p⟩
  exact (hO _ _).1 ((k x).2 (re x)))
identical q80_92 by (
  have pr := fun x x' => rel% fun u v => (u ≈ᵢ x ∧ v ≈ᵢ y) ∨ (u ≈ᵢ x' ∧ v ≈ᵢ z)
  facts
  have mk : ∀ x x', P⟪x, y⟫ᵢ → P⟪x', z⟫ᵢ → (y ≈ᵢ z → x ≈ᵢ x') → ∀ S : Relᵢ, (∀ u v, S⟪u, v⟫ᵢ ↔ (u ≈ᵢ x ∧ v ≈ᵢ y) ∨ (u ≈ᵢ x' ∧ v ≈ᵢ z)) → (((∀ w a b, S⟪a, w⟫ᵢ → S⟪b, w⟫ᵢ → a ≈ᵢ b) ∧ ∀ a b, S⟪a, b⟫ᵢ → P⟪a, b⟫ᵢ) ∧ ∀ u, u ≈ᵢ y ∨ u ≈ᵢ z ↔ ∃ a, S⟪a, u⟫ᵢ) :=
    fun x x' p p' c S hS => ⟨⟨fun w a b q r => ((hS a w).1 q).elim (fun q => ((hS b w).1 r).elim (fun r => tr q.1 (sy r.1)) (fun r => tr q.1 (tr (c (tr (sy q.2) r.2)) (sy r.1)))) (fun q => ((hS b w).1 r).elim (fun r => tr q.1 (tr (sy (c (tr (sy r.2) q.2))) (sy r.1))) (fun r => tr q.1 (sy r.1))),
      fun a b q => ((hS a b).1 q).elim (fun ⟨e, e'⟩ => hol b P (sy e) (hor x P (sy e') p)) (fun ⟨e, e'⟩ => hol b P (sy e) (hor x' P (sy e') p'))⟩,
      fun u => ⟨fun h => h.elim (fun e => ⟨x, (hS x u).2 (Or.inl ⟨re x, e⟩)⟩) (fun e => ⟨x', (hS x' u).2 (Or.inr ⟨re x', e⟩)⟩), fun ⟨a, q⟩ => ((hS a u).1 q).imp (·.2) (·.2)⟩⟩
  intro n c
  constructor
  · intro ⟨S, ⟨⟨f, s⟩, k⟩, m⟩
    obtain ⟨a, p⟩ := (k y).1 (Or.inl (re y))
    obtain ⟨b, q⟩ := (k z).1 (Or.inr (re z))
    exact ⟨a, b, ⟨s a y p, s b z q⟩, fun u => (m u).trans ⟨fun ⟨v, r⟩ => ((k v).2 ⟨u, r⟩).imp (fun e => f y u a (hor u S e r) p) (fun e => f z u b (hor u S e r) q), fun h => h.elim (fun e => ⟨y, hol y S (sy e) p⟩) (fun e => ⟨z, hol z S (sy e) q⟩)⟩⟩
  · intro ⟨x, x', ⟨p, p'⟩, m⟩
    obtain ⟨S, hS⟩ := pr x x'
    exact ⟨S, mk x x' p p' (fun e => (n e).elim) S hS, fun u => (m u).trans ⟨fun h => h.elim (fun e => ⟨y, (hS u y).2 (Or.inl ⟨e, re y⟩)⟩) (fun e => ⟨z, (hS u z).2 (Or.inr ⟨e, re z⟩)⟩), fun ⟨v, q⟩ => ((hS u v).1 q).imp (·.1) (·.1)⟩⟩)
needs q80_92 by (
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  facts
  obtain ⟨y, z, n⟩ := apart
  obtain ⟨x, _, k, _⟩ := (h O y z n N).1 ⟨O, ⟨⟨fun _ _ p => (hO _ _).1 p, fun _ _ p => ((hO _ _).1 p).elim⟩, fun _ ⟨_, p⟩ => (hO _ _).1 p⟩, fun u => ⟨fun a => ((hN u).1 a).elim, fun ⟨_, p⟩ => ((hO _ _).1 p).elim⟩⟩
  exact (hO _ _).1 k.1)
identical q80_93 by (
  have pr := fun x x' => rel% fun u v => (u ≈ᵢ x ∧ v ≈ᵢ y) ∨ (u ≈ᵢ x' ∧ v ≈ᵢ z)
  facts
  have mk : ∀ x x', P⟪x, y⟫ᵢ → P⟪x', z⟫ᵢ → (y ≈ᵢ z → x ≈ᵢ x') → ∀ S : Relᵢ, (∀ u v, S⟪u, v⟫ᵢ ↔ (u ≈ᵢ x ∧ v ≈ᵢ y) ∨ (u ≈ᵢ x' ∧ v ≈ᵢ z)) → (((∀ w a b, S⟪a, w⟫ᵢ → S⟪b, w⟫ᵢ → a ≈ᵢ b) ∧ ∀ a b, S⟪a, b⟫ᵢ → P⟪a, b⟫ᵢ) ∧ ∀ u, u ≈ᵢ y ∨ u ≈ᵢ z ↔ ∃ a, S⟪a, u⟫ᵢ) :=
    fun x x' p p' c S hS => ⟨⟨fun w a b q r => ((hS a w).1 q).elim (fun q => ((hS b w).1 r).elim (fun r => tr q.1 (sy r.1)) (fun r => tr q.1 (tr (c (tr (sy q.2) r.2)) (sy r.1)))) (fun q => ((hS b w).1 r).elim (fun r => tr q.1 (tr (sy (c (tr (sy r.2) q.2))) (sy r.1))) (fun r => tr q.1 (sy r.1))),
      fun a b q => ((hS a b).1 q).elim (fun ⟨e, e'⟩ => hol b P (sy e) (hor x P (sy e') p)) (fun ⟨e, e'⟩ => hol b P (sy e) (hor x' P (sy e') p'))⟩,
      fun u => ⟨fun h => h.elim (fun e => ⟨x, (hS x u).2 (Or.inl ⟨re x, e⟩)⟩) (fun e => ⟨x', (hS x' u).2 (Or.inr ⟨re x', e⟩)⟩), fun ⟨a, q⟩ => ((hS a u).1 q).imp (·.2) (·.2)⟩⟩
  constructor
  · intro ⟨S, ⟨f, s⟩, k⟩
    exact ⟨have ⟨a, p⟩ := (k y).1 (Or.inl (re y)); ⟨a, s a y p⟩, have ⟨b, q⟩ := (k z).1 (Or.inr (re z)); ⟨b, s b z q⟩⟩
  · intro ⟨⟨x, p⟩, x', p'⟩
    by_cases e : y ≈ᵢ z
    · obtain ⟨S, hS⟩ := pr x x
      exact ⟨S, mk x x p (hor x P e p) (fun _ => re x) S hS⟩
    · obtain ⟨S, hS⟩ := pr x x'
      exact ⟨S, mk x x' p p' (fun h => (e h).elim) S hS⟩)
needs q80_93 by (
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  facts
  obtain ⟨y, z, n⟩ := apart
  obtain ⟨⟨x, k⟩, _⟩ := (h O y z).1 ⟨O, ⟨⟨fun _ _ p => (hO _ _).1 p, fun _ _ p => ((hO _ _).1 p).elim⟩, fun _ ⟨_, p⟩ => (hO _ _).1 p⟩⟩
  exact (hO _ _).1 k)
identical q80_94 by (
  have cut := fun X : Relᵢ => rel% fun u v => X⟪u, v⟫ᵢ ∧ v ∈ᵢ β
  have jn := fun (X : Relᵢ) x => rel% fun u v => X⟪u, v⟫ᵢ ∨ (u ≈ᵢ x ∧ v ≈ᵢ z)
  facts
  constructor
  · intro ⟨S, ⟨f, s⟩, k⟩
    obtain ⟨Y, hY⟩ := cut S
    exact ⟨⟨Y, ⟨fun w a b p q => f w a b ((hY a w).1 p).1 ((hY b w).1 q).1, fun a b p => s a b ((hY a b).1 p).1⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inl a); ⟨x, (hY x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((hY x u).1 p).2⟩⟩, have ⟨x, p⟩ := (k z).1 (Or.inr (re z)); ⟨x, s x z p⟩⟩
  · intro ⟨⟨S, ⟨f, s⟩, k⟩, x, p⟩
    by_cases a : z ∈ᵢ β
    · exact ⟨S, ⟨f, s⟩, fun u => ⟨fun h => h.elim (k u).1 (fun e => (k u).1 (mem β (sy e) a)), fun h => Or.inl ((k u).2 h)⟩⟩
    · obtain ⟨Y, hY⟩ := jn S x
      have no : ∀ b w, S⟪b, w⟫ᵢ → ¬ w ≈ᵢ z := fun b w q e => a (mem β e ((k w).2 ⟨b, q⟩))
      exact ⟨Y, ⟨fun w b c q r => ((hY b w).1 q).elim (fun q => ((hY c w).1 r).elim (f w b c q) (fun r => (no b w q r.2).elim)) (fun q => ((hY c w).1 r).elim (fun r => (no c w r q.2).elim) (fun r => tr q.1 (sy r.1))),
        fun b c q => ((hY b c).1 q).elim (s b c) (fun ⟨e, e'⟩ => hol c P (sy e) (hor x P (sy e') p))⟩,
        fun u => ⟨fun h => h.elim (fun a => have ⟨b, q⟩ := (k u).1 a; ⟨b, (hY b u).2 (Or.inl q)⟩) (fun e => ⟨x, (hY x u).2 (Or.inr ⟨re x, e⟩)⟩), fun ⟨b, q⟩ => ((hY b u).1 q).imp (fun q => (k u).2 ⟨b, q⟩) (·.2)⟩⟩)
needs q80_94 by (
  obtain ⟨O, hO⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  facts
  obtain ⟨y, z, n⟩ := apart
  obtain ⟨_, x, k⟩ := (h O z N).1 ⟨O, ⟨fun _ _ p => (hO _ _).1 p, fun _ _ p => ((hO _ _).1 p).elim⟩, fun u => ⟨fun a => ((hN u).1 a).elim, fun ⟨_, p⟩ => ((hO _ _).1 p).elim⟩⟩
  exact (hO _ _).1 k)

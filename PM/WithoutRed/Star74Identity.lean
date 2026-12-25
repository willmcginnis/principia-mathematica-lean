import PM.WithoutRed.Principles
import PM.Star74
/-!
  # ✱74 without the axiom of reducibility: what turns on identity between individuals

  For each proposition c of ✱74 named here, for individuals and with predicative letters: `identity_c`, that c follows if identity between individuals is predicative; `needs_c`, that identity between
  individuals is predicative if c holds for all letters; and `fails_c`, that no system within the bounds of the third reading proves c.
  ✱74·11, ·12 and ·62 give the converse only where some class of one individual is given: `with_unit_c` and `gives_unit_c`, that such a c holds for all letters if and only if identity is predicative wherever
  some class of one individual is given (`UnitIdentity`); in `needs_c` the premiss is that there are two such classes. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

identical q74_11 by (
  facts
  have col : ∀ (X : Relᵢ) x y, (∀ a, X⟪a, y⟫ᵢ → a ≈ᵢ x) → X⟪x, y⟫ᵢ → ∀ a, X⟪a, y⟫ᵢ ↔ a ≈ᵢ x := fun X x y h p a => ⟨h a, fun s => hol y X (sy s) p⟩
  exact ⟨fun ⟨f, d⟩ y b => have ⟨x, p⟩ := d y b; ⟨x, col R x y (fun a q => f y a x ⟨q, b⟩ ⟨p, b⟩) p⟩, fun h => ⟨fun z x y ⟨p, b⟩ ⟨q, _⟩ => have ⟨w, k⟩ := h z b; tr ((k x).1 p) (sy ((k y).1 q)), fun x b => have ⟨w, k⟩ := h x b; ⟨w, (k w).2 (re w)⟩⟩⟩)
needs_units q74_11 by (
  obtain ⟨a, b, hab, ⟨s, hs⟩, _⟩ := more
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  have m := (hs a).2 (re a)
  exact ((h R s).2 fun x b => ⟨a, fun u => (hR u x).trans ⟨fun p => (hs u).1 p.1, fun e => ⟨(hs u).2 e, b⟩⟩⟩).1 a a ⟨(hR a a).2 ⟨m, m⟩, m⟩)
with_unit q74_11 by (
  facts
  have col : ∀ (X : Relᵢ) x y, (∀ a, X⟪a, y⟫ᵢ → a ≈ᵢ x) → X⟪x, y⟫ᵢ → ∀ a, X⟪a, y⟫ᵢ ↔ a ≈ᵢ x := fun X x y h p a => ⟨h a, fun s => hol y X (sy s) p⟩
  exact ⟨fun ⟨f, d⟩ y b => have ⟨x, p⟩ := d y b; ⟨x, col R x y (fun a q => f y a x ⟨q, b⟩ ⟨p, b⟩) p⟩, fun h => ⟨fun z x y ⟨p, b⟩ ⟨q, _⟩ => have ⟨w, k⟩ := h z b; tr ((k x).1 p) (sy ((k y).1 q)), fun x b => have ⟨w, k⟩ := h x b; ⟨w, (k w).2 (re w)⟩⟩⟩) by (
  have un := fun x : (PM.WithoutRed.ofLetters V @ap1 @ap2).den PM.Ty.ind => class% fun u => R⟪u, x⟫ᵢ
  have nu : ∀ x a, ¬ ∀ u, (R⟪u, x⟫ᵢ) ↔ u ≈ᵢ a := fun x a h => ‹¬ PM.WithoutRed.Sem.Idt _› (s (have ⟨c, k⟩ := un x; ⟨a, c, fun u => (k u).trans (h u)⟩))
  exact ⟨fun ⟨f, d⟩ x b => have ⟨w, p⟩ := d x b; (f x w ⟨p, b⟩).elim, fun h => ⟨fun z u ⟨p, b⟩ => have ⟨w, k⟩ := h z b; nu z w k, fun x b => have ⟨w, k⟩ := h x b; (nu x w k).elim⟩⟩)
gives_unit q74_11 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  have m := (hs a).2 (re a)
  exact ((h R s).2 fun x b => ⟨a, fun u => (hR u x).trans ⟨fun p => (hs u).1 p.1, fun e => ⟨(hs u).2 e, b⟩⟩⟩).1 a a ⟨(hR a a).2 ⟨m, m⟩, m⟩)
identical q74_12 by (
  facts
  have col : ∀ (X : Relᵢ) x y, (∀ a, X⟪a, y⟫ᵢ → a ≈ᵢ x) → X⟪x, y⟫ᵢ → ∀ a, X⟪a, y⟫ᵢ ↔ a ≈ᵢ x := fun X x y h p a => ⟨h a, fun s => hol y X (sy s) p⟩
  constructor
  · intro ⟨⟨f, g⟩, d⟩ x x' ⟨a, b⟩
    refine ⟨fun ⟨z, k, l⟩ => g z x x' ⟨(k z).2 (re z), a⟩ ⟨(l z).2 (re z), b⟩, fun e => ?_⟩
    obtain ⟨w, p⟩ := d x a
    have k := col R w x (fun v q => f x v w ⟨q, a⟩ ⟨p, a⟩) p
    exact ⟨w, k, fun v => ⟨fun q => (k v).1 (hor v R (sy e) q), fun q => hor v R e ((k v).2 q)⟩⟩
  · intro h
    have one := fun x a => (h x x ⟨a, a⟩).2 (re x)
    refine ⟨⟨fun z x y ⟨p, b⟩ ⟨q, _⟩ => have ⟨w, k, _⟩ := one z b; tr ((k x).1 p) (sy ((k y).1 q)), fun z x y ⟨p, a⟩ ⟨q, b⟩ => ?_⟩, fun x a => have ⟨w, k, _⟩ := one x a; ⟨w, (k w).2 (re w)⟩⟩
    obtain ⟨w, k, _⟩ := one x a
    obtain ⟨w', l, _⟩ := one y b
    have e := (k z).1 p
    have e' := (l z).1 q
    exact (h x y ⟨a, b⟩).1 ⟨w, k, fun v => (l v).trans ⟨fun r => tr r (tr (sy e') e), fun r => tr r (tr (sy e) e')⟩⟩)
needs_units q74_12 by (
  obtain ⟨a, b, hab, ⟨s, hs⟩, _⟩ := more
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  have m := (hs a).2 (re a)
  have c := fun x (b : x ∈ᵢ s) u => (hR u x).trans (⟨fun p => (hs u).1 p.1, fun e => ⟨(hs u).2 e, b⟩⟩ : _ ↔ u ≈ᵢ a)
  exact ((h R s).2 fun x x' ⟨b, b'⟩ => ⟨fun _ => tr ((hs x).1 b) (sy ((hs x').1 b')), fun _ => ⟨a, c x b, c x' b'⟩⟩).1.1 a a ⟨(hR a a).2 ⟨m, m⟩, m⟩)
with_unit q74_12 by (
  facts
  have col : ∀ (X : Relᵢ) x y, (∀ a, X⟪a, y⟫ᵢ → a ≈ᵢ x) → X⟪x, y⟫ᵢ → ∀ a, X⟪a, y⟫ᵢ ↔ a ≈ᵢ x := fun X x y h p a => ⟨h a, fun s => hol y X (sy s) p⟩
  constructor
  · intro ⟨⟨f, g⟩, d⟩ x x' ⟨a, b⟩
    refine ⟨fun ⟨z, k, l⟩ => g z x x' ⟨(k z).2 (re z), a⟩ ⟨(l z).2 (re z), b⟩, fun e => ?_⟩
    obtain ⟨w, p⟩ := d x a
    have k := col R w x (fun v q => f x v w ⟨q, a⟩ ⟨p, a⟩) p
    exact ⟨w, k, fun v => ⟨fun q => (k v).1 (hor v R (sy e) q), fun q => hor v R e ((k v).2 q)⟩⟩
  · intro h
    have one := fun x a => (h x x ⟨a, a⟩).2 (re x)
    refine ⟨⟨fun z x y ⟨p, b⟩ ⟨q, _⟩ => have ⟨w, k, _⟩ := one z b; tr ((k x).1 p) (sy ((k y).1 q)), fun z x y ⟨p, a⟩ ⟨q, b⟩ => ?_⟩, fun x a => have ⟨w, k, _⟩ := one x a; ⟨w, (k w).2 (re w)⟩⟩
    obtain ⟨w, k, _⟩ := one x a
    obtain ⟨w', l, _⟩ := one y b
    have e := (k z).1 p
    have e' := (l z).1 q
    exact (h x y ⟨a, b⟩).1 ⟨w, k, fun v => (l v).trans ⟨fun r => tr r (tr (sy e') e), fun r => tr r (tr (sy e) e')⟩⟩) by (
  have un := fun x : (PM.WithoutRed.ofLetters V @ap1 @ap2).den PM.Ty.ind => class% fun u => R⟪u, x⟫ᵢ
  have nu : ∀ x a, ¬ ∀ u, (R⟪u, x⟫ᵢ) ↔ u ≈ᵢ a := fun x a h => ‹¬ PM.WithoutRed.Sem.Idt _› (s (have ⟨c, k⟩ := un x; ⟨a, c, fun u => (k u).trans (h u)⟩))
  facts
  refine ⟨fun ⟨⟨f, _⟩, d⟩ x x' ⟨b, _⟩ => have ⟨w, p⟩ := d x b; (f x w ⟨p, b⟩).elim, fun h => ?_⟩
  have no : ∀ x, ¬ x ∈ᵢ β := fun x b => have ⟨w, k, _⟩ := (h x x ⟨b, b⟩).2 (re x); nu x w k
  exact ⟨⟨fun z u ⟨_, b⟩ => no z b, fun z u ⟨_, b⟩ => no u b⟩, fun x b => (no x b).elim⟩)
gives_unit q74_12 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  have m := (hs a).2 (re a)
  have c := fun x (b : x ∈ᵢ s) u => (hR u x).trans (⟨fun p => (hs u).1 p.1, fun e => ⟨(hs u).2 e, b⟩⟩ : _ ↔ u ≈ᵢ a)
  exact ((h R s).2 fun x x' ⟨b, b'⟩ => ⟨fun _ => tr ((hs x).1 b) (sy ((hs x').1 b')), fun _ => ⟨a, c x b, c x' b'⟩⟩).1.1 a a ⟨(hR a a).2 ⟨m, m⟩, m⟩)
identical q74_62
needs_units q74_62 by (
  obtain ⟨a, b, hab, ⟨s, hs⟩, _⟩ := more
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  have m := (hs a).2 (re a)
  exact (h R s).1 (fun x x' ⟨⟨b, b'⟩, n⟩ _ _ => n (tr ((hs x).1 b) (sy ((hs x').1 b')))) a a ⟨(hR a a).2 ⟨m, m⟩, m⟩)
with_unit q74_62 by (
  fo?) by (
  have un := fun x : (PM.WithoutRed.ofLetters V @ap1 @ap2).den PM.Ty.ind => class% fun u => T⟪x, u⟫ᵢ ∧ u ∈ᵢ β
  have nu : ∀ x a, ¬ ∀ u, (T⟪x, u⟫ᵢ ∧ u ∈ᵢ β) ↔ u ≈ᵢ a := fun x a h => ‹¬ PM.WithoutRed.Sem.Idt _› (s (have ⟨c, k⟩ := un x; ⟨a, c, fun u => (k u).trans (h u)⟩))
  facts
  refine ⟨fun h z u ⟨p, b⟩ => nu z u fun v => ⟨fun ⟨q, b'⟩ => Classical.byContradiction fun n => h v u ⟨⟨b', b⟩, n⟩ z ⟨q, p⟩, fun e => ⟨hor z T (sy e) p, mem β (sy e) b⟩⟩, fun h x x' ⟨⟨b, _⟩, _⟩ u ⟨p, _⟩ => h u x ⟨p, b⟩⟩)
gives_unit q74_62 by (
  exact fun _ => ⟨i, hi⟩) by (
  intro ⟨a, s, hs⟩
  refine False.elim ?_
  obtain ⟨R, hR⟩ := rel% fun u v => u ∈ᵢ s ∧ v ∈ᵢ s
  facts
  have m := (hs a).2 (re a)
  exact (h R s).1 (fun x x' ⟨⟨b, b'⟩, n⟩ _ _ => n (tr ((hs x).1 b) (sy ((hs x').1 b')))) a a ⟨(hR a a).2 ⟨m, m⟩, m⟩)

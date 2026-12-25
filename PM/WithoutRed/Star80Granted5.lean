import PM.WithoutRed.Principles
import PM.Star80
/-!
  # ✱80 without the axiom of reducibility: what is granted: ✱80·51 to ✱80·54

  Each proposition of ✱80 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_80_n`. No premiss on identity, on sums or on
  products is made. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q80_51 q80_511 q80_52
granted q80_53 by (
  obtain ⟨A, hA⟩ := rel% fun u v => M⟪u, v⟫ᵢ ∧ v ∈ᵢ κ
  obtain ⟨B, hB⟩ := rel% fun u v => M⟪u, v⟫ᵢ ∧ v ∈ᵢ lam
  facts
  intro ⟨n1, n2⟩
  constructor
  · intro ⟨⟨f, s⟩, k⟩
    refine ⟨A, B, ⟨⟨⟨fun z x y p q => f z x y ((hA x z).1 p).1 ((hA y z).1 q).1, fun u v p => ?_⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inl a); ⟨x, (hA x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((hA x u).1 p).2⟩⟩, ⟨fun z x y p q => f z x y ((hB x z).1 p).1 ((hB y z).1 q).1, fun u v p => ?_⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inr a); ⟨x, (hB x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((hB x u).1 p).2⟩⟩,
      fun u v => ⟨fun p => ((k v).2 ⟨u, p⟩).imp (fun a => (hA u v).2 ⟨p, a⟩) (fun a => (hB u v).2 ⟨p, a⟩), fun h => h.elim (fun h => ((hA u v).1 h).1) (fun h => ((hB u v).1 h).1)⟩⟩
    · have ⟨p, a⟩ := (hA u v).1 p
      exact (s u v p).elim (fun h => h) (fun q => (n1 v ⟨a, u, q⟩).elim)
    · have ⟨p, a⟩ := (hB u v).1 p
      exact (s u v p).elim (fun q => (n2 v ⟨a, u, q⟩).elim) (fun h => h)
  · intro ⟨A, B, ⟨⟨⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩, e⟩
    exact ⟨⟨fun z x y p q => ((e x z).1 p).elim (fun p => ((e y z).1 q).elim (f z x y p) (fun q => (n2 z ⟨(l z).2 ⟨y, q⟩, x, s x z p⟩).elim)) (fun p => ((e y z).1 q).elim (fun q => (n2 z ⟨(l z).2 ⟨x, p⟩, y, s y z q⟩).elim) (g z x y p)), fun u v p => ((e u v).1 p).imp (s u v) (t u v)⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, (e x u).2 (Or.inl p)⟩) (fun a => have ⟨x, p⟩ := (l u).1 a; ⟨x, (e x u).2 (Or.inr p)⟩), fun ⟨x, p⟩ => ((e x u).1 p).imp (fun p => (k u).2 ⟨x, p⟩) (fun p => (l u).2 ⟨x, p⟩)⟩⟩) by (
  obtain ⟨A, hA⟩ := rel% fun u v => M⟪u, v⟫ᵢ ∧ v ∈ᵢ κ
  obtain ⟨B, hB⟩ := rel% fun u v => M⟪u, v⟫ᵢ ∧ v ∈ᵢ lam
  facts
  intro ⟨n1, n2⟩
  constructor
  · intro ⟨⟨f, s⟩, k⟩
    refine ⟨A, B, ⟨⟨⟨fun z x p => f z x ((hA x z).1 p).1, fun u v p => ?_⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inl a); ⟨x, (hA x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((hA x u).1 p).2⟩⟩, ⟨fun z x p => f z x ((hB x z).1 p).1, fun u v p => ?_⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inr a); ⟨x, (hB x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((hB x u).1 p).2⟩⟩,
      fun u v => ⟨fun p => ((k v).2 ⟨u, p⟩).imp (fun a => (hA u v).2 ⟨p, a⟩) (fun a => (hB u v).2 ⟨p, a⟩), fun h => h.elim (fun h => ((hA u v).1 h).1) (fun h => ((hB u v).1 h).1)⟩⟩
    · have ⟨p, a⟩ := (hA u v).1 p
      exact (s u v p).elim (fun h => h) (fun q => (n1 v ⟨a, u, q⟩).elim)
    · have ⟨p, a⟩ := (hB u v).1 p
      exact (s u v p).elim (fun q => (n2 v ⟨a, u, q⟩).elim) (fun h => h)
  · intro ⟨A, B, ⟨⟨⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩, e⟩
    exact ⟨⟨fun z x p => ((e x z).1 p).elim (f z x) (g z x), fun u v p => ((e u v).1 p).imp (s u v) (t u v)⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, (e x u).2 (Or.inl p)⟩) (fun a => have ⟨x, p⟩ := (l u).1 a; ⟨x, (e x u).2 (Or.inr p)⟩), fun ⟨x, p⟩ => ((e x u).1 p).imp (fun p => (k u).2 ⟨x, p⟩) (fun p => (l u).2 ⟨x, p⟩)⟩⟩)
granted q80_54 by (
  obtain ⟨U, hU⟩ := rel% fun u v => R⟪u, v⟫ᵢ ∨ T⟪u, v⟫ᵢ
  intro ⟨n1, n2⟩
  constructor
  · intro ⟨⟨⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩
    have n : ∀ z, ¬ (z ∈ᵢ κ ∧ z ∈ᵢ lam) := fun z ⟨a, b⟩ => have ⟨y, q⟩ := (l z).1 b; n1 z ⟨a, y, t y z q⟩
    exact ⟨U, ⟨⟨⟨fun z x y p q => ((hU x z).1 p).elim (fun p => ((hU y z).1 q).elim (f z x y p) (fun q => (n z ⟨(k z).2 ⟨x, p⟩, (l z).2 ⟨y, q⟩⟩).elim)) (fun p => ((hU y z).1 q).elim (fun q => (n z ⟨(k z).2 ⟨y, q⟩, (l z).2 ⟨x, p⟩⟩).elim) (g z x y p)), fun u v p => ((hU u v).1 p).imp (s u v) (t u v)⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, (hU x u).2 (Or.inl p)⟩) (fun a => have ⟨x, p⟩ := (l u).1 a; ⟨x, (hU x u).2 (Or.inr p)⟩), fun ⟨x, p⟩ => ((hU x u).1 p).imp (fun p => (k u).2 ⟨x, p⟩) (fun p => (l u).2 ⟨x, p⟩)⟩⟩,
      fun u v => ⟨fun p => ⟨(hU u v).2 (Or.inl p), (k v).2 ⟨u, p⟩⟩, fun ⟨p, a⟩ => ((hU u v).1 p).elim (fun p => p) (fun q => (n v ⟨a, (l v).2 ⟨u, q⟩⟩).elim)⟩⟩,
      fun u v => ⟨fun p => ⟨(hU u v).2 (Or.inr p), (l v).2 ⟨u, p⟩⟩, fun ⟨p, a⟩ => ((hU u v).1 p).elim (fun q => (n v ⟨(k v).2 ⟨u, q⟩, a⟩).elim) (fun p => p)⟩⟩
  · intro ⟨X, ⟨⟨⟨f, s⟩, c⟩, e⟩, e'⟩
    exact ⟨⟨⟨fun z x y p q => f z x y ((e x z).1 p).1 ((e y z).1 q).1, fun u v p => have ⟨p, a⟩ := (e u v).1 p; (s u v p).elim (fun p => p) (fun q => (n1 v ⟨a, u, q⟩).elim)⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (c u).1 (Or.inl a); ⟨x, (e x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((e x u).1 p).2⟩⟩,
      ⟨fun z x y p q => f z x y ((e' x z).1 p).1 ((e' y z).1 q).1, fun u v p => have ⟨p, a⟩ := (e' u v).1 p; (s u v p).elim (fun q => (n2 v ⟨a, u, q⟩).elim) (fun p => p)⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (c u).1 (Or.inr a); ⟨x, (e' x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((e' x u).1 p).2⟩⟩) by (
  obtain ⟨U, hU⟩ := rel% fun u v => R⟪u, v⟫ᵢ ∨ T⟪u, v⟫ᵢ
  intro ⟨n1, n2⟩
  constructor
  · intro ⟨⟨⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩
    have n : ∀ z, ¬ (z ∈ᵢ κ ∧ z ∈ᵢ lam) := fun z ⟨a, b⟩ => have ⟨y, q⟩ := (l z).1 b; n1 z ⟨a, y, t y z q⟩
    exact ⟨U, ⟨⟨⟨fun z x p => ((hU x z).1 p).elim (f z x) (g z x), fun u v p => ((hU u v).1 p).imp (s u v) (t u v)⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, (hU x u).2 (Or.inl p)⟩) (fun a => have ⟨x, p⟩ := (l u).1 a; ⟨x, (hU x u).2 (Or.inr p)⟩), fun ⟨x, p⟩ => ((hU x u).1 p).imp (fun p => (k u).2 ⟨x, p⟩) (fun p => (l u).2 ⟨x, p⟩)⟩⟩,
      fun u v => ⟨fun p => ⟨(hU u v).2 (Or.inl p), (k v).2 ⟨u, p⟩⟩, fun ⟨p, a⟩ => ((hU u v).1 p).elim (fun p => p) (fun q => (n v ⟨a, (l v).2 ⟨u, q⟩⟩).elim)⟩⟩,
      fun u v => ⟨fun p => ⟨(hU u v).2 (Or.inr p), (l v).2 ⟨u, p⟩⟩, fun ⟨p, a⟩ => ((hU u v).1 p).elim (fun q => (n v ⟨(k v).2 ⟨u, q⟩, a⟩).elim) (fun p => p)⟩⟩
  · intro ⟨X, ⟨⟨⟨f, s⟩, c⟩, e⟩, e'⟩
    exact ⟨⟨⟨fun z x p => f z x ((e x z).1 p).1, fun u v p => have ⟨p, a⟩ := (e u v).1 p; (s u v p).elim (fun p => p) (fun q => (n1 v ⟨a, u, q⟩).elim)⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (c u).1 (Or.inl a); ⟨x, (e x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((e x u).1 p).2⟩⟩,
      ⟨fun z x p => f z x ((e' x z).1 p).1, fun u v p => have ⟨p, a⟩ := (e' u v).1 p; (s u v p).elim (fun q => (n2 v ⟨a, u, q⟩).elim) (fun p => p)⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (c u).1 (Or.inr a); ⟨x, (e' x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((e' x u).1 p).2⟩⟩)

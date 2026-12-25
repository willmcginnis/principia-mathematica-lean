import PM.WithoutRed.Principles
import PM.Star80
/-!
  # ✱80 without the axiom of reducibility: what is granted: ✱80·64 to ✱80·67

  Each proposition of ✱80 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_80_n`. No premiss on identity, on sums or on
  products is made. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q80_64 q80_651 q80_661
granted q80_65 by (
  exact fun ⟨⟨n, ⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩ => ⟨⟨fun z x y p q => p.elim (fun p => q.elim (f z x y p) (fun q => (n z ⟨(k z).2 ⟨x, p⟩, (l z).2 ⟨y, q⟩⟩).elim)) (fun p => q.elim (fun q => (n z ⟨(k z).2 ⟨y, q⟩, (l z).2 ⟨x, p⟩⟩).elim) (g z x y p)), fun u v p => p.elim (s u v) (t u v)⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, Or.inl p⟩) (fun a => have ⟨x, p⟩ := (l u).1 a; ⟨x, Or.inr p⟩), fun ⟨x, p⟩ => p.imp (fun p => (k u).2 ⟨x, p⟩) (fun p => (l u).2 ⟨x, p⟩)⟩⟩) by (
  exact fun ⟨⟨n, ⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩ => ⟨⟨fun z x p => p.elim (f z x) (g z x), fun u v p => p.elim (s u v) (t u v)⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, Or.inl p⟩) (fun a => have ⟨x, p⟩ := (l u).1 a; ⟨x, Or.inr p⟩), fun ⟨x, p⟩ => p.imp (fun p => (k u).2 ⟨x, p⟩) (fun p => (l u).2 ⟨x, p⟩)⟩⟩)
granted q80_66 by (
  obtain ⟨A, hA⟩ := rel% fun u v => M⟪u, v⟫ᵢ ∧ v ∈ᵢ κ
  obtain ⟨B, hB⟩ := rel% fun u v => M⟪u, v⟫ᵢ ∧ v ∈ᵢ lam
  intro n
  constructor
  · intro ⟨⟨f, s⟩, k⟩
    exact ⟨A, B, ⟨⟨⟨fun z x y p q => f z x y ((hA x z).1 p).1 ((hA y z).1 q).1, fun u v p => s u v ((hA u v).1 p).1⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inl a); ⟨x, (hA x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((hA x u).1 p).2⟩⟩, ⟨fun z x y p q => f z x y ((hB x z).1 p).1 ((hB y z).1 q).1, fun u v p => s u v ((hB u v).1 p).1⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inr a); ⟨x, (hB x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((hB x u).1 p).2⟩⟩,
      fun u v => ⟨fun p => ((k v).2 ⟨u, p⟩).imp (fun a => (hA u v).2 ⟨p, a⟩) (fun a => (hB u v).2 ⟨p, a⟩), fun h => h.elim (fun h => ((hA u v).1 h).1) (fun h => ((hB u v).1 h).1)⟩⟩
  · intro ⟨A, B, ⟨⟨⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩, e⟩
    exact ⟨⟨fun z x y p q => ((e x z).1 p).elim (fun p => ((e y z).1 q).elim (f z x y p) (fun q => (n z ⟨(k z).2 ⟨x, p⟩, (l z).2 ⟨y, q⟩⟩).elim)) (fun p => ((e y z).1 q).elim (fun q => (n z ⟨(k z).2 ⟨y, q⟩, (l z).2 ⟨x, p⟩⟩).elim) (g z x y p)), fun u v p => ((e u v).1 p).elim (s u v) (t u v)⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, (e x u).2 (Or.inl p)⟩) (fun a => have ⟨x, p⟩ := (l u).1 a; ⟨x, (e x u).2 (Or.inr p)⟩), fun ⟨x, p⟩ => ((e x u).1 p).imp (fun p => (k u).2 ⟨x, p⟩) (fun p => (l u).2 ⟨x, p⟩)⟩⟩) by (
  obtain ⟨A, hA⟩ := rel% fun u v => M⟪u, v⟫ᵢ ∧ v ∈ᵢ κ
  obtain ⟨B, hB⟩ := rel% fun u v => M⟪u, v⟫ᵢ ∧ v ∈ᵢ lam
  intro n
  constructor
  · intro ⟨⟨f, s⟩, k⟩
    exact ⟨A, B, ⟨⟨⟨fun z x p => f z x ((hA x z).1 p).1, fun u v p => s u v ((hA u v).1 p).1⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inl a); ⟨x, (hA x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((hA x u).1 p).2⟩⟩, ⟨fun z x p => f z x ((hB x z).1 p).1, fun u v p => s u v ((hB u v).1 p).1⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inr a); ⟨x, (hB x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((hB x u).1 p).2⟩⟩,
      fun u v => ⟨fun p => ((k v).2 ⟨u, p⟩).imp (fun a => (hA u v).2 ⟨p, a⟩) (fun a => (hB u v).2 ⟨p, a⟩), fun h => h.elim (fun h => ((hA u v).1 h).1) (fun h => ((hB u v).1 h).1)⟩⟩
  · intro ⟨A, B, ⟨⟨⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩, e⟩
    exact ⟨⟨fun z x p => ((e x z).1 p).elim (f z x) (g z x), fun u v p => ((e u v).1 p).elim (s u v) (t u v)⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, (e x u).2 (Or.inl p)⟩) (fun a => have ⟨x, p⟩ := (l u).1 a; ⟨x, (e x u).2 (Or.inr p)⟩), fun ⟨x, p⟩ => ((e x u).1 p).imp (fun p => (k u).2 ⟨x, p⟩) (fun p => (l u).2 ⟨x, p⟩)⟩⟩)
granted q80_67 by (
  obtain ⟨U, hU⟩ := rel% fun u v => R⟪u, v⟫ᵢ ∨ T⟪u, v⟫ᵢ
  intro n
  constructor
  · intro ⟨⟨⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩
    exact ⟨U, ⟨⟨⟨fun z x y p q => ((hU x z).1 p).elim (fun p => ((hU y z).1 q).elim (f z x y p) (fun q => (n z ⟨(k z).2 ⟨x, p⟩, (l z).2 ⟨y, q⟩⟩).elim)) (fun p => ((hU y z).1 q).elim (fun q => (n z ⟨(k z).2 ⟨y, q⟩, (l z).2 ⟨x, p⟩⟩).elim) (g z x y p)), fun u v p => ((hU u v).1 p).elim (s u v) (t u v)⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, (hU x u).2 (Or.inl p)⟩) (fun a => have ⟨x, p⟩ := (l u).1 a; ⟨x, (hU x u).2 (Or.inr p)⟩), fun ⟨x, p⟩ => ((hU x u).1 p).imp (fun p => (k u).2 ⟨x, p⟩) (fun p => (l u).2 ⟨x, p⟩)⟩⟩,
      fun u v => ⟨fun p => ⟨(hU u v).2 (Or.inl p), (k v).2 ⟨u, p⟩⟩, fun ⟨p, a⟩ => ((hU u v).1 p).elim (fun p => p) (fun q => (n v ⟨a, (l v).2 ⟨u, q⟩⟩).elim)⟩⟩,
      fun u v => ⟨fun p => ⟨(hU u v).2 (Or.inr p), (l v).2 ⟨u, p⟩⟩, fun ⟨p, a⟩ => ((hU u v).1 p).elim (fun q => (n v ⟨(k v).2 ⟨u, q⟩, a⟩).elim) (fun p => p)⟩⟩
  · intro ⟨X, ⟨⟨⟨f, s⟩, c⟩, e⟩, e'⟩
    exact ⟨⟨⟨fun z x y p q => f z x y ((e x z).1 p).1 ((e y z).1 q).1, fun u v p => s u v ((e u v).1 p).1⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (c u).1 (Or.inl a); ⟨x, (e x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((e x u).1 p).2⟩⟩,
      ⟨fun z x y p q => f z x y ((e' x z).1 p).1 ((e' y z).1 q).1, fun u v p => s u v ((e' u v).1 p).1⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (c u).1 (Or.inr a); ⟨x, (e' x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((e' x u).1 p).2⟩⟩) by (
  obtain ⟨U, hU⟩ := rel% fun u v => R⟪u, v⟫ᵢ ∨ T⟪u, v⟫ᵢ
  intro n
  constructor
  · intro ⟨⟨⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩
    exact ⟨U, ⟨⟨⟨fun z x p => ((hU x z).1 p).elim (f z x) (g z x), fun u v p => ((hU u v).1 p).elim (s u v) (t u v)⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, (hU x u).2 (Or.inl p)⟩) (fun a => have ⟨x, p⟩ := (l u).1 a; ⟨x, (hU x u).2 (Or.inr p)⟩), fun ⟨x, p⟩ => ((hU x u).1 p).imp (fun p => (k u).2 ⟨x, p⟩) (fun p => (l u).2 ⟨x, p⟩)⟩⟩,
      fun u v => ⟨fun p => ⟨(hU u v).2 (Or.inl p), (k v).2 ⟨u, p⟩⟩, fun ⟨p, a⟩ => ((hU u v).1 p).elim (fun p => p) (fun q => (n v ⟨a, (l v).2 ⟨u, q⟩⟩).elim)⟩⟩,
      fun u v => ⟨fun p => ⟨(hU u v).2 (Or.inr p), (l v).2 ⟨u, p⟩⟩, fun ⟨p, a⟩ => ((hU u v).1 p).elim (fun q => (n v ⟨(k v).2 ⟨u, q⟩, a⟩).elim) (fun p => p)⟩⟩
  · intro ⟨X, ⟨⟨⟨f, s⟩, c⟩, e⟩, e'⟩
    exact ⟨⟨⟨fun z x p => f z x ((e x z).1 p).1, fun u v p => s u v ((e u v).1 p).1⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (c u).1 (Or.inl a); ⟨x, (e x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((e x u).1 p).2⟩⟩,
      ⟨fun z x p => f z x ((e' x z).1 p).1, fun u v p => s u v ((e' u v).1 p).1⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (c u).1 (Or.inr a); ⟨x, (e' x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((e' x u).1 p).2⟩⟩)

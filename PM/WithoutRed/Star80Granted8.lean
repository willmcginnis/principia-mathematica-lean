import PM.WithoutRed.Principles
import PM.Star80
/-!
  # ✱80 without the axiom of reducibility: what is granted: ✱80·68 to ✱80·732

  Each proposition of ✱80 named here, for individuals and with predicative letters, is a theorem of every system that grants what the third reading grants: `pred_80_n`. No premiss on identity, on sums or on
  products is made. The statement is the library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

granted q80_68 q80_7 q80_73 q80_731 q80_732
granted q80_69 by (
  have cut := fun (X : Relᵢ) (c : Clsᵢ) => rel% fun u v => X⟪u, v⟫ᵢ ∧ v ∈ᵢ c
  have jn := fun (X Y : Relᵢ) => rel% fun u v => X⟪u, v⟫ᵢ ∨ (Y⟪u, v⟫ᵢ ∧ ¬ v ∈ᵢ κ)
  constructor
  · intro ⟨X, ⟨f, s⟩, k⟩
    exact ⟨have ⟨A, hA⟩ := cut X κ; ⟨A, ⟨fun z x y p q => f z x y ((hA x z).1 p).1 ((hA y z).1 q).1, fun u v p => s u v ((hA u v).1 p).1⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inl a); ⟨x, (hA x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((hA x u).1 p).2⟩⟩, have ⟨A, hA⟩ := cut X lam; ⟨A, ⟨fun z x y p q => f z x y ((hA x z).1 p).1 ((hA y z).1 q).1, fun u v p => s u v ((hA u v).1 p).1⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inr a); ⟨x, (hA x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((hA x u).1 p).2⟩⟩⟩
  · intro ⟨⟨X, ⟨f, s⟩, k⟩, Y, ⟨g, t⟩, l⟩
    obtain ⟨U, hU⟩ := jn X Y
    exact ⟨U, ⟨fun z x y p q => ((hU x z).1 p).elim (fun p => ((hU y z).1 q).elim (f z x y p) (fun q => (q.2 ((k z).2 ⟨x, p⟩)).elim)) (fun p => ((hU y z).1 q).elim (fun q => (p.2 ((k z).2 ⟨y, q⟩)).elim) (fun q => g z x y p.1 q.1)), fun u v p => ((hU u v).1 p).elim (s u v) (fun p => t u v p.1)⟩, fun u => ⟨fun h => (Classical.em (u ∈ᵢ κ)).elim (fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, (hU x u).2 (Or.inl p)⟩) (fun n => have ⟨x, p⟩ := (l u).1 (h.resolve_left n); ⟨x, (hU x u).2 (Or.inr ⟨p, n⟩)⟩), fun ⟨x, p⟩ => ((hU x u).1 p).imp (fun p => (k u).2 ⟨x, p⟩) (fun p => (l u).2 ⟨x, p.1⟩)⟩⟩) by (
  have cut := fun (X : Relᵢ) (c : Clsᵢ) => rel% fun u v => X⟪u, v⟫ᵢ ∧ v ∈ᵢ c
  have jn := fun (X Y : Relᵢ) => rel% fun u v => X⟪u, v⟫ᵢ ∨ (Y⟪u, v⟫ᵢ ∧ ¬ v ∈ᵢ κ)
  constructor
  · intro ⟨X, ⟨f, s⟩, k⟩
    exact ⟨have ⟨A, hA⟩ := cut X κ; ⟨A, ⟨fun z x p => f z x ((hA x z).1 p).1, fun u v p => s u v ((hA u v).1 p).1⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inl a); ⟨x, (hA x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((hA x u).1 p).2⟩⟩, have ⟨A, hA⟩ := cut X lam; ⟨A, ⟨fun z x p => f z x ((hA x z).1 p).1, fun u v p => s u v ((hA u v).1 p).1⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inr a); ⟨x, (hA x u).2 ⟨p, a⟩⟩, fun ⟨x, p⟩ => ((hA x u).1 p).2⟩⟩⟩
  · intro ⟨⟨X, ⟨f, s⟩, k⟩, Y, ⟨g, t⟩, l⟩
    obtain ⟨U, hU⟩ := jn X Y
    exact ⟨U, ⟨fun z x p => ((hU x z).1 p).elim (f z x) (fun p => g z x p.1), fun u v p => ((hU u v).1 p).elim (s u v) (fun p => t u v p.1)⟩, fun u => ⟨fun h => (Classical.em (u ∈ᵢ κ)).elim (fun a => have ⟨x, p⟩ := (k u).1 a; ⟨x, (hU x u).2 (Or.inl p)⟩) (fun n => have ⟨x, p⟩ := (l u).1 (h.resolve_left n); ⟨x, (hU x u).2 (Or.inr ⟨p, n⟩)⟩), fun ⟨x, p⟩ => ((hU x u).1 p).imp (fun p => (k u).2 ⟨x, p⟩) (fun p => (l u).2 ⟨x, p.1⟩)⟩⟩)
granted q80_71 by (
  intro ⟨⟨n, ⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩
  exact ⟨⟨fun z x y p q => (Classical.em (Q⟪x, z⟫ᵢ)).elim
      (fun h => g z x y ⟨p, fun r => n z ⟨⟨x, r⟩, x, h⟩⟩ ⟨q, fun r => n z ⟨⟨y, r⟩, x, h⟩⟩)
      (fun h => have h' : ¬ Q⟪y, z⟫ᵢ := fun r => n z ⟨⟨x, s x z ⟨p, h⟩⟩, y, r⟩; f z x y ⟨p, h⟩ ⟨q, h'⟩), fun x u p => (Classical.em (Q⟪x, u⟫ᵢ)).elim Or.inr (fun h => Or.inl (s x u ⟨p, h⟩))⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p, _⟩ := (k u).1 a; ⟨x, p⟩) (fun a => have ⟨x, p, _⟩ := (l u).1 a; ⟨x, p⟩), fun ⟨x, p⟩ => (Classical.em (Q⟪x, u⟫ᵢ)).elim (fun q => Or.inr ((l u).2 ⟨x, p, fun r => n u ⟨⟨x, r⟩, x, q⟩⟩)) (fun h => Or.inl ((k u).2 ⟨x, p, h⟩))⟩⟩) by (
  intro ⟨⟨n, ⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩
  exact ⟨⟨fun z x p => (Classical.em (Q⟪x, z⟫ᵢ)).elim (fun h => g z x ⟨p, fun r => n z ⟨⟨x, r⟩, x, h⟩⟩) (fun h => f z x ⟨p, h⟩), fun x u p => (Classical.em (Q⟪x, u⟫ᵢ)).elim Or.inr (fun h => Or.inl (s x u ⟨p, h⟩))⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p, _⟩ := (k u).1 a; ⟨x, p⟩) (fun a => have ⟨x, p, _⟩ := (l u).1 a; ⟨x, p⟩), fun ⟨x, p⟩ => (Classical.em (Q⟪x, u⟫ᵢ)).elim (fun q => Or.inr ((l u).2 ⟨x, p, fun r => n u ⟨⟨x, r⟩, x, q⟩⟩)) (fun h => Or.inl ((k u).2 ⟨x, p, h⟩))⟩⟩)
granted q80_72 by (
  intro ⟨⟨n, c⟩, d⟩
  constructor
  · intro ⟨⟨f, s⟩, k⟩
    exact ⟨⟨⟨fun z x y p q => f z x y p.1 q.1, fun x u p => (s x u p.1).resolve_right p.2⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inl a); ⟨x, p, fun q => n u ⟨c u a, x, q⟩⟩, fun ⟨x, p, h⟩ => ((k u).2 ⟨x, p⟩).resolve_right fun a => n u ⟨⟨x, (s x u p).resolve_right h⟩, d u a⟩⟩⟩,
      ⟨fun z x y p q => f z x y p.1 q.1, fun x u p => (s x u p.1).resolve_left p.2⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inr a); ⟨x, p, fun q => n u ⟨⟨x, q⟩, d u a⟩⟩, fun ⟨x, p, h⟩ => ((k u).2 ⟨x, p⟩).resolve_left fun a => n u ⟨c u a, x, (s x u p).resolve_left h⟩⟩⟩
  · intro ⟨⟨⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩
    exact ⟨⟨fun z x y p q => (Classical.em (Q⟪x, z⟫ᵢ)).elim
      (fun h => g z x y ⟨p, fun r => n z ⟨⟨x, r⟩, x, h⟩⟩ ⟨q, fun r => n z ⟨⟨y, r⟩, x, h⟩⟩)
      (fun h => have h' : ¬ Q⟪y, z⟫ᵢ := fun r => n z ⟨⟨x, s x z ⟨p, h⟩⟩, y, r⟩; f z x y ⟨p, h⟩ ⟨q, h'⟩), fun x u p => (Classical.em (Q⟪x, u⟫ᵢ)).elim Or.inr (fun h => Or.inl (s x u ⟨p, h⟩))⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p, _⟩ := (k u).1 a; ⟨x, p⟩) (fun a => have ⟨x, p, _⟩ := (l u).1 a; ⟨x, p⟩), fun ⟨x, p⟩ => (Classical.em (Q⟪x, u⟫ᵢ)).elim (fun q => Or.inr ((l u).2 ⟨x, p, fun r => n u ⟨⟨x, r⟩, x, q⟩⟩)) (fun h => Or.inl ((k u).2 ⟨x, p, h⟩))⟩⟩) by (
  intro ⟨⟨n, c⟩, d⟩
  constructor
  · intro ⟨⟨f, s⟩, k⟩
    exact ⟨⟨⟨fun z x p => f z x p.1, fun x u p => (s x u p.1).resolve_right p.2⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inl a); ⟨x, p, fun q => n u ⟨c u a, x, q⟩⟩, fun ⟨x, p, h⟩ => ((k u).2 ⟨x, p⟩).resolve_right fun a => n u ⟨⟨x, (s x u p).resolve_right h⟩, d u a⟩⟩⟩,
      ⟨fun z x p => f z x p.1, fun x u p => (s x u p.1).resolve_left p.2⟩, fun u => ⟨fun a => have ⟨x, p⟩ := (k u).1 (Or.inr a); ⟨x, p, fun q => n u ⟨⟨x, q⟩, d u a⟩⟩, fun ⟨x, p, h⟩ => ((k u).2 ⟨x, p⟩).resolve_left fun a => n u ⟨c u a, x, (s x u p).resolve_left h⟩⟩⟩
  · intro ⟨⟨⟨f, s⟩, k⟩, ⟨g, t⟩, l⟩
    exact ⟨⟨fun z x p => (Classical.em (Q⟪x, z⟫ᵢ)).elim (fun h => g z x ⟨p, fun r => n z ⟨⟨x, r⟩, x, h⟩⟩) (fun h => f z x ⟨p, h⟩), fun x u p => (Classical.em (Q⟪x, u⟫ᵢ)).elim Or.inr (fun h => Or.inl (s x u ⟨p, h⟩))⟩, fun u => ⟨fun h => h.elim (fun a => have ⟨x, p, _⟩ := (k u).1 a; ⟨x, p⟩) (fun a => have ⟨x, p, _⟩ := (l u).1 a; ⟨x, p⟩), fun ⟨x, p⟩ => (Classical.em (Q⟪x, u⟫ᵢ)).elim (fun q => Or.inr ((l u).2 ⟨x, p, fun r => n u ⟨⟨x, r⟩, x, q⟩⟩)) (fun h => Or.inl ((k u).2 ⟨x, p, h⟩))⟩⟩)

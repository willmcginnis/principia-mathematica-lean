import PM.WithoutRed.Principles
import PM.Star74
/-!
  # ✱74 without the axiom of reducibility: a relation limited to a sum

  For each proposition c named here, for individuals and with predicative letters: `with_sums_c`, that c follows if every class of classes has a sum (`SumsGiven`); `gives_sums_c`, that this is so if c
  holds for all letters; and `fails_c`, that no system within the bounds of the third reading proves c, not even from the premiss that identity between individuals is predicative. The statement is the
  library's own, at these letters.
-/
set_option pm.readTables true
open PM PM.WithoutRed PM.WithoutRed.Sem

with_sums q74_81 by (
  obtain ⟨W, hW⟩ := s κ
  have sg := s κ
  obtain ⟨Z, hZ⟩ := rel% fun u v => R⟪u, v⟫ᵢ ∧ v ∈ᵢ W
  factsK
  constructor
  · intro ⟨_, f⟩
    exact fun c k => fun w x y ⟨p, a⟩ ⟨q, _⟩ => f w x y ⟨p, ⟨sg, c, k, a⟩⟩ ⟨q, ⟨sg, c, k, a⟩⟩
  · intro h
    exact ⟨⟨Z, fun u v => (hZ u v).trans (and_congr_right fun _ => (hW v).trans ⟨fun e => ⟨sg, e⟩, (·.2)⟩)⟩, fun w x y ⟨p, ⟨_, c, k, a⟩⟩ ⟨q, _⟩ => (h c k) w x y ⟨p, a⟩ ⟨q, a⟩⟩) by (
  obtain ⟨W, hW⟩ := s κ
  have sg := s κ
  obtain ⟨Z, hZ⟩ := rel% fun u v => R⟪u, v⟫ᵢ ∧ v ∈ᵢ W

  constructor
  · intro ⟨_, f⟩
    exact fun c k => fun w x ⟨p, a⟩ => f w x ⟨p, ⟨sg, c, k, a⟩⟩
  · intro h
    exact ⟨⟨Z, fun u v => (hZ u v).trans (and_congr_right fun _ => (hW v).trans ⟨fun e => ⟨sg, e⟩, (·.2)⟩)⟩, fun w x ⟨p, ⟨_, c, k, a⟩⟩ => (h c k) w x ⟨p, a⟩⟩)
gives_sums q74_81 by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨U, hU⟩ := rel% fun _ _ => True
  obtain ⟨E, hE⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  factsK
  have t := fun u v => (hU u v).2 trivial
  have k := (h U κ).1 ⟨⟨E, fun u v => ⟨fun e => ((hE u v).1 e).elim, fun p => (n p.2.1).elim⟩⟩, fun _ _ _ p => (n p.2.1).elim⟩
  by_cases e : ∃ c, c ∈ᶜ κ ∧ ∃ w, w ∈ᵢ c
  · obtain ⟨c, l, w, b⟩ := e
    exact n ⟨c, fun u => ⟨fun a => ⟨c, l, a⟩, fun _ => mem c ((k c l) w w u ⟨(t _ _), b⟩ ⟨(t _ _), b⟩) b⟩⟩
  · exact n ⟨N, fun u => ⟨fun e => ((hN u).1 e).elim, fun ⟨c, l, a⟩ => (e ⟨c, l, u, a⟩).elim⟩⟩) by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨U, hU⟩ := rel% fun _ _ => True
  obtain ⟨E, hE⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False

  have t := fun u v => (hU u v).2 trivial
  have k := (h U κ).1 ⟨⟨E, fun u v => ⟨fun e => ((hE u v).1 e).elim, fun p => (n p.2.1).elim⟩⟩, fun _ _ p => n p.2.1⟩
  exact n ⟨N, fun u => ⟨fun e => ((hN u).1 e).elim, fun ⟨c, l, a⟩ => ((k c l) u u ⟨(t u u), a⟩).elim⟩⟩)
with_sums q74_811 by (
  obtain ⟨W, hW⟩ := s κ
  have sg := s κ
  obtain ⟨Z, hZ⟩ := rel% fun u v => u ∈ᵢ W ∧ R⟪u, v⟫ᵢ
  factsK
  constructor
  · intro ⟨_, f⟩
    exact fun c k => fun w x y ⟨a, p⟩ ⟨_, q⟩ => f w x y ⟨⟨sg, c, k, a⟩, p⟩ ⟨⟨sg, c, k, a⟩, q⟩
  · intro h
    exact ⟨⟨Z, fun u v => (hZ u v).trans (and_congr_left fun _ => (hW u).trans ⟨fun e => ⟨sg, e⟩, (·.2)⟩)⟩, fun w x y ⟨⟨_, c, k, a⟩, p⟩ ⟨_, q⟩ => (h c k) w x y ⟨a, p⟩ ⟨a, q⟩⟩) by (
  obtain ⟨W, hW⟩ := s κ
  have sg := s κ
  obtain ⟨Z, hZ⟩ := rel% fun u v => u ∈ᵢ W ∧ R⟪u, v⟫ᵢ

  constructor
  · intro ⟨_, f⟩
    exact fun c k => fun w x ⟨a, p⟩ => f w x ⟨⟨sg, c, k, a⟩, p⟩
  · intro h
    exact ⟨⟨Z, fun u v => (hZ u v).trans (and_congr_left fun _ => (hW u).trans ⟨fun e => ⟨sg, e⟩, (·.2)⟩)⟩, fun w x ⟨⟨_, c, k, a⟩, p⟩ => (h c k) w x ⟨a, p⟩⟩)
gives_sums q74_811 by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨U, hU⟩ := rel% fun _ _ => True
  obtain ⟨E, hE⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  factsK
  have t := fun u v => (hU u v).2 trivial
  have k := (h U κ).1 ⟨⟨E, fun u v => ⟨fun e => ((hE u v).1 e).elim, fun p => (n p.1.1).elim⟩⟩, fun _ _ _ p => (n p.1.1).elim⟩
  by_cases e : ∃ c, c ∈ᶜ κ ∧ ∃ w, w ∈ᵢ c
  · obtain ⟨c, l, w, b⟩ := e
    exact n ⟨c, fun u => ⟨fun a => ⟨c, l, a⟩, fun _ => mem c ((k c l) w w u ⟨b, (t _ _)⟩ ⟨b, (t _ _)⟩) b⟩⟩
  · exact n ⟨N, fun u => ⟨fun e => ((hN u).1 e).elim, fun ⟨c, l, a⟩ => (e ⟨c, l, u, a⟩).elim⟩⟩) by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨U, hU⟩ := rel% fun _ _ => True
  obtain ⟨E, hE⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False

  have t := fun u v => (hU u v).2 trivial
  have k := (h U κ).1 ⟨⟨E, fun u v => ⟨fun e => ((hE u v).1 e).elim, fun p => (n p.1.1).elim⟩⟩, fun _ _ p => n p.1.1⟩
  exact n ⟨N, fun u => ⟨fun e => ((hN u).1 e).elim, fun ⟨c, l, a⟩ => ((k c l) u u ⟨a, (t u u)⟩).elim⟩⟩)
with_sums q74_84 by (
  obtain ⟨W, hW⟩ := s κ
  have sg := s κ
  obtain ⟨Z, hZ⟩ := rel% fun u v => u ∈ᵢ W ∧ R⟪u, v⟫ᵢ
  factsK
  constructor
  · intro ⟨_, f⟩
    exact ⟨fun c k => fun w x y ⟨a, p⟩ ⟨b, q⟩ => f w x y ⟨⟨sg, c, k, a⟩, p⟩ ⟨⟨sg, c, k, b⟩, q⟩, fun c d ⟨k, l⟩ w ⟨⟨x, ⟨a, n⟩, p⟩, y, b, q⟩ => n (mem d (sy (f w x y ⟨⟨sg, c, k, a⟩, p⟩ ⟨⟨sg, d, l, b⟩, q⟩)) b)⟩
  · intro ⟨h, D⟩
    exact ⟨⟨Z, fun u v => (hZ u v).trans (and_congr_left fun _ => (hW u).trans ⟨fun e => ⟨sg, e⟩, (·.2)⟩)⟩, fun w x y ⟨⟨_, c, k, a⟩, p⟩ ⟨⟨_, d, l, b⟩, q⟩ => (Classical.em (y ∈ᵢ c)).elim (fun b' => (h c k) w x y ⟨a, p⟩ ⟨b', q⟩) (fun n => (D d c ⟨l, k⟩ w ⟨⟨y, ⟨b, n⟩, q⟩, x, a, p⟩).elim)⟩) by (
  obtain ⟨W, hW⟩ := s κ
  have sg := s κ
  obtain ⟨Z, hZ⟩ := rel% fun u v => u ∈ᵢ W ∧ R⟪u, v⟫ᵢ

  constructor
  · intro ⟨_, f⟩
    exact ⟨fun c k => fun w x ⟨a, p⟩ => f w x ⟨⟨sg, c, k, a⟩, p⟩, fun c d ⟨k, l⟩ w ⟨⟨x, ⟨a, _⟩, p⟩, _⟩ => f w x ⟨⟨sg, c, k, a⟩, p⟩⟩
  · intro ⟨h, D⟩
    exact ⟨⟨Z, fun u v => (hZ u v).trans (and_congr_left fun _ => (hW u).trans ⟨fun e => ⟨sg, e⟩, (·.2)⟩)⟩, fun w x ⟨⟨_, c, k, a⟩, p⟩ => (h c k) w x ⟨a, p⟩⟩)
gives_sums q74_84 by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨U, hU⟩ := rel% fun _ _ => True
  obtain ⟨E, hE⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  factsK
  have t := fun u v => (hU u v).2 trivial
  have k := (h U κ).1 ⟨⟨E, fun u v => ⟨fun e => ((hE u v).1 e).elim, fun p => (n p.1.1).elim⟩⟩, fun _ _ _ p => (n p.1.1).elim⟩
  by_cases e : ∃ c, c ∈ᶜ κ ∧ ∃ w, w ∈ᵢ c
  · obtain ⟨c, l, w, b⟩ := e
    exact n ⟨c, fun u => ⟨fun a => ⟨c, l, a⟩, fun ⟨d, l', a⟩ => Classical.byContradiction fun m => k.2 d c ⟨l', l⟩ w ⟨⟨u, ⟨a, m⟩, t _ _⟩, w, b, t _ _⟩⟩⟩
  · exact n ⟨N, fun u => ⟨fun e => ((hN u).1 e).elim, fun ⟨c, l, a⟩ => (e ⟨c, l, u, a⟩).elim⟩⟩) by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨U, hU⟩ := rel% fun _ _ => True
  obtain ⟨E, hE⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False

  have t := fun u v => (hU u v).2 trivial
  have k := (h U κ).1 ⟨⟨E, fun u v => ⟨fun e => ((hE u v).1 e).elim, fun p => (n p.1.1).elim⟩⟩, fun _ _ p => n p.1.1⟩
  exact n ⟨N, fun u => ⟨fun e => ((hN u).1 e).elim, fun ⟨c, l, a⟩ => ((k.1 c l) u u ⟨a, (t u u)⟩).elim⟩⟩)
with_sums q74_841 by (
  obtain ⟨W, hW⟩ := s κ
  have sg := s κ
  obtain ⟨Z, hZ⟩ := rel% fun u v => R⟪u, v⟫ᵢ ∧ v ∈ᵢ W
  factsK
  constructor
  · intro ⟨_, f⟩
    exact ⟨fun c k => fun w x y ⟨p, a⟩ ⟨q, b⟩ => f w x y ⟨p, ⟨sg, c, k, a⟩⟩ ⟨q, ⟨sg, c, k, b⟩⟩, fun c d ⟨k, l⟩ w ⟨⟨x, ⟨a, n⟩, p⟩, y, b, q⟩ => n (mem d (sy (f w x y ⟨p, ⟨sg, c, k, a⟩⟩ ⟨q, ⟨sg, d, l, b⟩⟩)) b)⟩
  · intro ⟨h, D⟩
    exact ⟨⟨Z, fun u v => (hZ u v).trans (and_congr_right fun _ => (hW v).trans ⟨fun e => ⟨sg, e⟩, (·.2)⟩)⟩, fun w x y ⟨p, ⟨_, c, k, a⟩⟩ ⟨q, ⟨_, d, l, b⟩⟩ => (Classical.em (y ∈ᵢ c)).elim (fun b' => (h c k) w x y ⟨p, a⟩ ⟨q, b'⟩) (fun n => (D d c ⟨l, k⟩ w ⟨⟨y, ⟨b, n⟩, q⟩, x, a, p⟩).elim)⟩) by (
  obtain ⟨W, hW⟩ := s κ
  have sg := s κ
  obtain ⟨Z, hZ⟩ := rel% fun u v => R⟪u, v⟫ᵢ ∧ v ∈ᵢ W

  constructor
  · intro ⟨_, f⟩
    exact ⟨fun c k => fun w x ⟨p, a⟩ => f w x ⟨p, ⟨sg, c, k, a⟩⟩, fun c d ⟨k, l⟩ w ⟨⟨x, ⟨a, _⟩, p⟩, _⟩ => f w x ⟨p, ⟨sg, c, k, a⟩⟩⟩
  · intro ⟨h, D⟩
    exact ⟨⟨Z, fun u v => (hZ u v).trans (and_congr_right fun _ => (hW v).trans ⟨fun e => ⟨sg, e⟩, (·.2)⟩)⟩, fun w x ⟨p, ⟨_, c, k, a⟩⟩ => (h c k) w x ⟨p, a⟩⟩)
gives_sums q74_841 by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨U, hU⟩ := rel% fun _ _ => True
  obtain ⟨E, hE⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  factsK
  have t := fun u v => (hU u v).2 trivial
  have k := (h U κ).1 ⟨⟨E, fun u v => ⟨fun e => ((hE u v).1 e).elim, fun p => (n p.2.1).elim⟩⟩, fun _ _ _ p => (n p.2.1).elim⟩
  by_cases e : ∃ c, c ∈ᶜ κ ∧ ∃ w, w ∈ᵢ c
  · obtain ⟨c, l, w, b⟩ := e
    exact n ⟨c, fun u => ⟨fun a => ⟨c, l, a⟩, fun ⟨d, l', a⟩ => Classical.byContradiction fun m => k.2 d c ⟨l', l⟩ w ⟨⟨u, ⟨a, m⟩, t _ _⟩, w, b, t _ _⟩⟩⟩
  · exact n ⟨N, fun u => ⟨fun e => ((hN u).1 e).elim, fun ⟨c, l, a⟩ => (e ⟨c, l, u, a⟩).elim⟩⟩) by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨U, hU⟩ := rel% fun _ _ => True
  obtain ⟨E, hE⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False

  have t := fun u v => (hU u v).2 trivial
  have k := (h U κ).1 ⟨⟨E, fun u v => ⟨fun e => ((hE u v).1 e).elim, fun p => (n p.2.1).elim⟩⟩, fun _ _ p => n p.2.1⟩
  exact n ⟨N, fun u => ⟨fun e => ((hN u).1 e).elim, fun ⟨c, l, a⟩ => ((k.1 c l) u u ⟨(t u u), a⟩).elim⟩⟩)
with_sums q74_842 by (
  obtain ⟨W, hW⟩ := s κ
  have sg := s κ
  obtain ⟨Z, hZ⟩ := rel% fun u v => u ∈ᵢ W ∧ R⟪u, v⟫ᵢ
  factsK
  constructor
  · intro ⟨_, ⟨f, g⟩⟩
    exact ⟨fun c k => ⟨fun w x y ⟨a, p⟩ ⟨b, q⟩ => f w x y ⟨⟨sg, c, k, a⟩, p⟩ ⟨⟨sg, c, k, b⟩, q⟩, fun w x y ⟨a, p⟩ ⟨_, q⟩ => g w x y ⟨⟨sg, c, k, a⟩, p⟩ ⟨⟨sg, c, k, a⟩, q⟩⟩, fun c d ⟨k, l⟩ w ⟨⟨x, ⟨a, n⟩, p⟩, y, b, q⟩ => n (mem d (sy (f w x y ⟨⟨sg, c, k, a⟩, p⟩ ⟨⟨sg, d, l, b⟩, q⟩)) b)⟩
  · intro ⟨h, D⟩
    exact ⟨⟨Z, fun u v => (hZ u v).trans (and_congr_left fun _ => (hW u).trans ⟨fun e => ⟨sg, e⟩, (·.2)⟩)⟩, ⟨fun w x y ⟨⟨_, c, k, a⟩, p⟩ ⟨⟨_, d, l, b⟩, q⟩ => (Classical.em (y ∈ᵢ c)).elim (fun b' => (h c k).1 w x y ⟨a, p⟩ ⟨b', q⟩) (fun n => (D d c ⟨l, k⟩ w ⟨⟨y, ⟨b, n⟩, q⟩, x, a, p⟩).elim), fun w x y ⟨⟨_, c, k, a⟩, p⟩ ⟨_, q⟩ => (h c k).2 w x y ⟨a, p⟩ ⟨a, q⟩⟩⟩) by (
  obtain ⟨W, hW⟩ := s κ
  have sg := s κ
  obtain ⟨Z, hZ⟩ := rel% fun u v => u ∈ᵢ W ∧ R⟪u, v⟫ᵢ

  constructor
  · intro ⟨_, ⟨f, g⟩⟩
    exact ⟨fun c k => ⟨fun w x ⟨a, p⟩ => f w x ⟨⟨sg, c, k, a⟩, p⟩, fun w x ⟨a, p⟩ => g w x ⟨⟨sg, c, k, a⟩, p⟩⟩, fun c d ⟨k, l⟩ w ⟨⟨x, ⟨a, _⟩, p⟩, _⟩ => f w x ⟨⟨sg, c, k, a⟩, p⟩⟩
  · intro ⟨h, D⟩
    exact ⟨⟨Z, fun u v => (hZ u v).trans (and_congr_left fun _ => (hW u).trans ⟨fun e => ⟨sg, e⟩, (·.2)⟩)⟩, ⟨fun w x ⟨⟨_, c, k, a⟩, p⟩ => (h c k).1 w x ⟨a, p⟩, fun w x ⟨⟨_, c, k, a⟩, p⟩ => (h c k).2 w x ⟨a, p⟩⟩⟩)
gives_sums q74_842 by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨U, hU⟩ := rel% fun _ _ => True
  obtain ⟨E, hE⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  factsK
  have t := fun u v => (hU u v).2 trivial
  have k := (h U κ).1 ⟨⟨E, fun u v => ⟨fun e => ((hE u v).1 e).elim, fun p => (n p.1.1).elim⟩⟩, ⟨fun _ _ _ p => (n p.1.1).elim, fun _ _ _ p => (n p.1.1).elim⟩⟩
  by_cases e : ∃ c, c ∈ᶜ κ ∧ ∃ w, w ∈ᵢ c
  · obtain ⟨c, l, w, b⟩ := e
    exact n ⟨c, fun u => ⟨fun a => ⟨c, l, a⟩, fun ⟨d, l', a⟩ => Classical.byContradiction fun m => k.2 d c ⟨l', l⟩ w ⟨⟨u, ⟨a, m⟩, t _ _⟩, w, b, t _ _⟩⟩⟩
  · exact n ⟨N, fun u => ⟨fun e => ((hN u).1 e).elim, fun ⟨c, l, a⟩ => (e ⟨c, l, u, a⟩).elim⟩⟩) by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨U, hU⟩ := rel% fun _ _ => True
  obtain ⟨E, hE⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False

  have t := fun u v => (hU u v).2 trivial
  have k := (h U κ).1 ⟨⟨E, fun u v => ⟨fun e => ((hE u v).1 e).elim, fun p => (n p.1.1).elim⟩⟩, ⟨fun _ _ p => n p.1.1, fun _ _ p => n p.1.1⟩⟩
  exact n ⟨N, fun u => ⟨fun e => ((hN u).1 e).elim, fun ⟨c, l, a⟩ => ((k.1 c l).1 u u ⟨a, (t u u)⟩).elim⟩⟩)
with_sums q74_843 by (
  obtain ⟨W, hW⟩ := s κ
  have sg := s κ
  obtain ⟨Z, hZ⟩ := rel% fun u v => R⟪u, v⟫ᵢ ∧ v ∈ᵢ W
  factsK
  constructor
  · intro ⟨_, ⟨f, g⟩⟩
    exact ⟨fun c k => ⟨fun w x y ⟨p, a⟩ ⟨q, _⟩ => f w x y ⟨p, ⟨sg, c, k, a⟩⟩ ⟨q, ⟨sg, c, k, a⟩⟩, fun w x y ⟨p, a⟩ ⟨q, b⟩ => g w x y ⟨p, ⟨sg, c, k, a⟩⟩ ⟨q, ⟨sg, c, k, b⟩⟩⟩, fun c d ⟨k, l⟩ w ⟨⟨x, ⟨a, n⟩, p⟩, y, b, q⟩ => n (mem d (sy (g w x y ⟨p, ⟨sg, c, k, a⟩⟩ ⟨q, ⟨sg, d, l, b⟩⟩)) b)⟩
  · intro ⟨h, D⟩
    exact ⟨⟨Z, fun u v => (hZ u v).trans (and_congr_right fun _ => (hW v).trans ⟨fun e => ⟨sg, e⟩, (·.2)⟩)⟩, ⟨fun w x y ⟨p, ⟨_, c, k, a⟩⟩ ⟨q, _⟩ => (h c k).1 w x y ⟨p, a⟩ ⟨q, a⟩, fun w x y ⟨p, ⟨_, c, k, a⟩⟩ ⟨q, ⟨_, d, l, b⟩⟩ => (Classical.em (y ∈ᵢ c)).elim (fun b' => (h c k).2 w x y ⟨p, a⟩ ⟨q, b'⟩) (fun n => (D d c ⟨l, k⟩ w ⟨⟨y, ⟨b, n⟩, q⟩, x, a, p⟩).elim)⟩⟩) by (
  obtain ⟨W, hW⟩ := s κ
  have sg := s κ
  obtain ⟨Z, hZ⟩ := rel% fun u v => R⟪u, v⟫ᵢ ∧ v ∈ᵢ W

  constructor
  · intro ⟨_, ⟨f, g⟩⟩
    exact ⟨fun c k => ⟨fun w x ⟨p, a⟩ => f w x ⟨p, ⟨sg, c, k, a⟩⟩, fun w x ⟨p, a⟩ => g w x ⟨p, ⟨sg, c, k, a⟩⟩⟩, fun c d ⟨k, l⟩ w ⟨⟨x, ⟨a, _⟩, p⟩, _⟩ => g w x ⟨p, ⟨sg, c, k, a⟩⟩⟩
  · intro ⟨h, D⟩
    exact ⟨⟨Z, fun u v => (hZ u v).trans (and_congr_right fun _ => (hW v).trans ⟨fun e => ⟨sg, e⟩, (·.2)⟩)⟩, ⟨fun w x ⟨p, ⟨_, c, k, a⟩⟩ => (h c k).1 w x ⟨p, a⟩, fun w x ⟨p, ⟨_, c, k, a⟩⟩ => (h c k).2 w x ⟨p, a⟩⟩⟩)
gives_sums q74_843 by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨U, hU⟩ := rel% fun _ _ => True
  obtain ⟨E, hE⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False
  factsK
  have t := fun u v => (hU u v).2 trivial
  have k := (h U κ).1 ⟨⟨E, fun u v => ⟨fun e => ((hE u v).1 e).elim, fun p => (n p.2.1).elim⟩⟩, ⟨fun _ _ _ p => (n p.2.1).elim, fun _ _ _ p => (n p.2.1).elim⟩⟩
  by_cases e : ∃ c, c ∈ᶜ κ ∧ ∃ w, w ∈ᵢ c
  · obtain ⟨c, l, w, b⟩ := e
    exact n ⟨c, fun u => ⟨fun a => ⟨c, l, a⟩, fun ⟨d, l', a⟩ => Classical.byContradiction fun m => k.2 d c ⟨l', l⟩ w ⟨⟨u, ⟨a, m⟩, t _ _⟩, w, b, t _ _⟩⟩⟩
  · exact n ⟨N, fun u => ⟨fun e => ((hN u).1 e).elim, fun ⟨c, l, a⟩ => (e ⟨c, l, u, a⟩).elim⟩⟩) by (
  intro κ
  refine Classical.byContradiction fun n => ?_
  obtain ⟨U, hU⟩ := rel% fun _ _ => True
  obtain ⟨E, hE⟩ := rel% fun _ _ => False
  obtain ⟨N, hN⟩ := class% fun _ => False

  have t := fun u v => (hU u v).2 trivial
  have k := (h U κ).1 ⟨⟨E, fun u v => ⟨fun e => ((hE u v).1 e).elim, fun p => (n p.2.1).elim⟩⟩, ⟨fun _ _ p => n p.2.1, fun _ _ p => n p.2.1⟩⟩
  exact n ⟨N, fun u => ⟨fun e => ((hN u).1 e).elim, fun ⟨c, l, a⟩ => ((k.1 c l).2 u u ⟨(t u u), a⟩).elim⟩⟩)

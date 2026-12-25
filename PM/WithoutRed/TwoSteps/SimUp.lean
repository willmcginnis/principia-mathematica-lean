import PM.WithoutRed.TwoSteps.Match
/-!
  "sm" one type up, on the wording of p. 57, with functions of one and two arguments: between a class of classes of individuals, or of relations between individuals, and a class of individuals
  (`SimCF`, `SimLF` of Match.lean). PM/WithoutRed/SimilarMarked.lean has the first case in the calculus itself, and the idea is from there: a function of one class Z may have an apparent
  correlator, if a second argument, on which it does not depend, is such a relation; so A and H are put into one class Z, from which both can be read.

  P and its complement make a pair; one of the two, the high one, holds of a fixed individual o (is said of o and o). A is sorted (`Srt`): where the high one of a pair is in A and the other is not, they
  change places. So no pair of the sorted class has the high one alone. H is written as one thing cH of the kind of the members of A, and in Z the pair of cH has the high one alone (`Put`). So this
  pair can be found (`Mk`), and H read from it, if it is known whether cH is the high one; and the sorted class, if it is known which of the pair were in it. These three things are q, q₁ and q₀, and there
  are eight cases. A correlator of A with H, and one of the sorted class with H, come of each other: each class or relation is put for its place in the sorted class, and the individuals are not touched.
  (That ✱71·03 says of the row of a class only that it is a unit class if it is given does no harm, since the rows stay the same.)

  `Kit` is what is used of the kind of the members, with the functions that p. 57 must grant; `kitC` and `kitL` supply it for classes and for relations.
-/
namespace PM.WithoutRed.Sem
variable {M : PStruct}
section
variable {k : PM.Arg}
/-- P is high; and what is asked of them -/
@[reducible] def Pairs (M : PStruct) (k : PM.Arg) (o : M.den .ind) (hi : M.den k.ty → Prop) (co : M.den k.ty → M.den k.ty → Prop) (cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop) (at_ : M.den k.ty → M.den .ind → Prop) : Prop :=
  (∀ {P Q}, Same k P Q → (hi P ↔ hi Q)) ∧
  (∀ P, ∃ Q, co P Q) ∧
  (∀ {P Q}, co P Q → co Q P) ∧
  (∀ {P Q Q'}, co P Q → co P Q' → Same k Q Q') ∧
  (∀ {P Q Q'}, co P Q → Same k Q Q' → co P Q') ∧
  (∀ {P Q}, co P Q → (hi P ↔ ¬ hi Q)) ∧
  (∀ H, ∃ P, cy P H) ∧
  (∀ {P Q H}, cy P H → cy Q H → Same k P Q) ∧
  (∀ {P Q H}, cy P H → Same k P Q → cy Q H) ∧
  (∀ {P H}, cy P H → (hi P ↔ o ε H)) ∧
  (∀ {P H}, cy P H → ∀ t, at_ P t ↔ t ε H) ∧
  (∀ {P Q}, Same k P Q → ∀ t, at_ P t ↔ at_ Q t)
theorem Pairs.hi_same {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Pairs M k o hi co cy at_) : ∀ {P Q}, Same k P Q → (hi P ↔ hi Q) := K.1
theorem Pairs.co_ex {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Pairs M k o hi co cy at_) : ∀ P, ∃ Q, co P Q := K.2.1
theorem Pairs.co_symm {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Pairs M k o hi co cy at_) : ∀ {P Q}, co P Q → co Q P := K.2.2.1
theorem Pairs.co_one {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Pairs M k o hi co cy at_) : ∀ {P Q Q'}, co P Q → co P Q' → Same k Q Q' := K.2.2.2.1
theorem Pairs.co_same {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Pairs M k o hi co cy at_) : ∀ {P Q Q'}, co P Q → Same k Q Q' → co P Q' := K.2.2.2.2.1
theorem Pairs.co_hi {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Pairs M k o hi co cy at_) : ∀ {P Q}, co P Q → (hi P ↔ ¬ hi Q) := K.2.2.2.2.2.1
theorem Pairs.cy_ex {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Pairs M k o hi co cy at_) : ∀ H, ∃ P, cy P H := K.2.2.2.2.2.2.1
theorem Pairs.cy_one {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Pairs M k o hi co cy at_) : ∀ {P Q H}, cy P H → cy Q H → Same k P Q := K.2.2.2.2.2.2.2.1
theorem Pairs.cy_same {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Pairs M k o hi co cy at_) : ∀ {P Q H}, cy P H → Same k P Q → cy Q H := K.2.2.2.2.2.2.2.2.1
theorem Pairs.cy_hi {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Pairs M k o hi co cy at_) : ∀ {P H}, cy P H → (hi P ↔ o ε H) := K.2.2.2.2.2.2.2.2.2.1
theorem Pairs.cy_at {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Pairs M k o hi co cy at_) : ∀ {P H}, cy P H → ∀ t, at_ P t ↔ t ε H := K.2.2.2.2.2.2.2.2.2.2.1
theorem Pairs.at_same {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Pairs M k o hi co cy at_) : ∀ {P Q}, Same k P Q → ∀ t, at_ P t ↔ at_ Q t := K.2.2.2.2.2.2.2.2.2.2.2
variable (hi : M.den k.ty → Prop) (co : M.den k.ty → M.den k.ty → Prop) (cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop) (at_ : M.den k.ty → M.den .ind → Prop)
/-- the complement of P is in a -/
@[reducible] def Oth (a : M.den k.ty → Prop) (P : M.den k.ty) : Prop := ∃ Q, co P Q ∧ a Q
/-- of the pair of P the high one alone is in a -/
@[reducible] def Mk (a : M.den k.ty → Prop) (P : M.den k.ty) : Prop := (hi P ∧ a P ∧ ¬ Oth co a P) ∨ (¬ hi P ∧ ¬ a P ∧ Oth co a P)
@[reducible] def Srt (a : M.den k.ty → Prop) (P : M.den k.ty) : Prop := (hi P ∧ a P ∧ Oth co a P) ∨ (¬ hi P ∧ (a P ∨ Oth co a P))
/-- the place of P in the sorted class -/
@[reducible] def Sw (a : M.den k.ty → Prop) (P Q : M.den k.ty) : Prop := (Mk hi co a P ∧ co P Q) ∨ (¬ Mk hi co a P ∧ Same k P Q)
/-- P is H, or the complement of H -/
@[reducible] def Pr (H : M.den (Ty.pred1 .ind)) (P : M.den k.ty) : Prop := cy P H ∨ ∃ Q, co P Q ∧ cy Q H
@[reducible] def Put (a : M.den k.ty → Prop) (H : M.den (Ty.pred1 .ind)) (P : M.den k.ty) : Prop := (Pr co cy H P ∧ hi P) ∨ (¬ Pr co cy H P ∧ Srt hi co a P)
/-- the sorted class, read from Z; and H -/
@[reducible] def Dec (q₀ q₁ : Prop) (z : M.den k.ty → Prop) (P : M.den k.ty) : Prop := (Mk hi co z P ∧ ((hi P ∧ q₁) ∨ (¬ hi P ∧ q₀))) ∨ (¬ Mk hi co z P ∧ z P)
@[reducible] def Deh (q : Prop) (z : M.den k.ty → Prop) (t : M.den .ind) : Prop := ∃ P, (Mk hi co z P ∧ (hi P ↔ q)) ∧ at_ P t
@[reducible] def Cs (o : M.den .ind) (q q₀ q₁ : Prop) (a : M.den k.ty → Prop) (H : M.den (Ty.pred1 .ind)) : Prop :=
  (o ε H ↔ q) ∧ ∀ P, Pr co cy H P → ((hi P → (Srt hi co a P ↔ q₁)) ∧ (¬ hi P → (Srt hi co a P ↔ q₀)))
end
section
variable {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop}
  (g : Good M) (K : Pairs M k o hi co cy at_) {a : M.den k.ty → Prop} (ha : ∀ P Q, Same k P Q → (a P ↔ a Q))
include g K
omit g in
theorem oth_iff {a : M.den k.ty → Prop} (ha : ∀ P Q, Same k P Q → (a P ↔ a Q)) {P Q : M.den k.ty} (c : co P Q) : Oth co a P ↔ a Q :=
  ⟨fun ⟨_, d, h⟩ => (ha _ _ (K.co_one d c)).mp h, fun h => ⟨Q, c, h⟩⟩
omit g in
theorem oth_back {a : M.den k.ty → Prop} (ha : ∀ P Q, Same k P Q → (a P ↔ a Q)) {P Q : M.den k.ty} (c : co P Q) : Oth co a Q ↔ a P := oth_iff K ha (K.co_symm c)
include ha
omit g in
theorem mk_co {P Q : M.den k.ty} (c : co P Q) : Mk hi co a P ↔ Mk hi co a Q := by
  have h1 := oth_iff K ha c; have h2 := oth_back K ha c; have h3 := K.co_hi c
  constructor <;> intro h <;> rcases h with ⟨x, y, z⟩ | ⟨x, y, z⟩
  · exact .inr ⟨h3.mp x, fun w => z (h1.mpr w), h2.mpr y⟩
  · exact .inl ⟨Classical.byContradiction fun n => x (h3.mpr n), h1.mp z, fun w => y (h2.mp w)⟩
  · exact .inr ⟨fun w => h3.mp w x, fun w => z (h2.mpr w), h1.mpr y⟩
  · exact .inl ⟨h3.mpr x, h2.mp z, fun w => y (h1.mp w)⟩
omit g in
theorem mk_same {P Q : M.den k.ty} (s : Same k P Q) : Mk hi co a P ↔ Mk hi co a Q :=
  have ⟨_, c⟩ := K.co_ex P
  (mk_co K ha c).trans (mk_co K ha (K.co_symm (K.co_same (K.co_symm c) s))).symm
theorem sw_symm {P Q : M.den k.ty} : Sw hi co a P Q → Sw hi co a Q P := fun h => h.elim (fun h => .inl ⟨(mk_co K ha h.2).mp h.1, K.co_symm h.2⟩) fun h => .inr ⟨fun m => h.1 ((mk_same K ha h.2).mpr m), same_symm g h.2⟩
omit g ha in
theorem sw_ex (P : M.den k.ty) : ∃ Q, Sw hi co a P Q := by
  by_cases m : Mk hi co a P
  · have ⟨Q, c⟩ := K.co_ex P; exact ⟨Q, .inl ⟨m, c⟩⟩
  · exact ⟨P, .inr ⟨m, same_refl _ _⟩⟩
omit ha in
theorem sw_one {P Q Q' : M.den k.ty} : Sw hi co a P Q → Sw hi co a P Q' → Same k Q Q' := fun h h' => h.elim (fun h => h'.elim (fun h' => K.co_one h.2 h'.2) fun h' => absurd h.1 h'.1)
  fun h => h'.elim (fun h' => absurd h'.1 h.1) fun h' => same_trans (same_symm g h.2) h'.2
omit g ha in
theorem sw_same {P Q Q' : M.den k.ty} (h : Sw hi co a P Q) (s : Same k Q Q') : Sw hi co a P Q' := h.imp (fun h => ⟨h.1, K.co_same h.2 s⟩) fun h => ⟨h.1, same_trans h.2 s⟩
omit g in
theorem srt_iff (P : M.den k.ty) : Srt hi co a P ↔ ∃ Q, Sw hi co a P Q ∧ a Q := by
  have ⟨Q, c⟩ := K.co_ex P
  have h1 := oth_iff K ha c
  constructor
  · intro h
    by_cases m : Mk hi co a P
    · refine ⟨Q, .inl ⟨m, c⟩, ?_⟩
      rcases h with ⟨_, _, z⟩ | ⟨x, z⟩
      · exact h1.mp z
      · exact m.elim (fun m => absurd m.1 x) fun m => h1.mp m.2.2
    · refine ⟨P, .inr ⟨m, same_refl _ _⟩, ?_⟩
      rcases h with ⟨_, z, _⟩ | ⟨x, z⟩
      · exact z
      · exact Classical.byContradiction fun n => m (.inr ⟨x, n, z.elim (fun z => absurd z n) id⟩)
  · rintro ⟨Q', ⟨m, c'⟩ | ⟨m, s⟩, h⟩
    · have h := h1.mpr ((ha _ _ (K.co_one c' c)).mp h)
      exact m.elim (fun m => absurd h m.2.2) fun m => .inr ⟨m.1, .inr h⟩
    · have h := (ha _ _ s).mpr h
      by_cases x : hi P
      · exact .inl ⟨x, h, Classical.byContradiction fun n => m (.inl ⟨x, h, n⟩)⟩
      · exact .inr ⟨x, .inl h⟩
theorem srt_same (P Q : M.den k.ty) (s : Same k P Q) : Srt hi co a P ↔ Srt hi co a Q :=
  have o : Oth co a P ↔ Oth co a Q := exists_congr fun R => and_congr ⟨fun c => K.co_symm (K.co_same (K.co_symm c) s), fun c => K.co_symm (K.co_same (K.co_symm c) (same_symm g s))⟩ Iff.rfl
  or_congr (and_congr (K.hi_same s) (and_congr (ha _ _ s) o)) (and_congr (not_congr (K.hi_same s)) (or_congr (ha _ _ s) o))
theorem back_iff (P : M.den k.ty) : a P ↔ ∃ Q, Sw hi co a P Q ∧ Srt hi co a Q :=
  ⟨fun h => have ⟨Q, s⟩ := sw_ex K (a := a) P; ⟨Q, s, (srt_iff K ha Q).mpr ⟨P, sw_symm g K ha s, h⟩⟩,
   fun ⟨_, s, h⟩ => have ⟨_, s', h⟩ := (srt_iff K ha _).mp h; (ha _ _ (sw_one g K s' (sw_symm g K ha s))).mp h⟩
/-- no pair of a sorted class has the high one alone -/
theorem srt_mk (P : M.den k.ty) : ¬ Mk hi co (Srt hi co a) P := fun h => by
  have ⟨Q, c⟩ := K.co_ex P
  have h1 := oth_iff K ha c; have h2 := oth_back K ha c; have h3 := K.co_hi c
  rcases h with ⟨x, y, z⟩ | ⟨x, y, R, c', z⟩
  · refine z ⟨Q, c, .inr ⟨h3.mp x, ?_⟩⟩
    exact y.elim (fun y => .inr (h2.mpr y.2.1)) fun y => absurd x y.1
  · refine y (.inr ⟨x, ?_⟩)
    have z := (srt_same g K ha _ _ (K.co_one c' c)).mp z
    exact z.elim (fun z => .inr (h1.mpr z.2.1)) fun z => absurd (h3.mpr z.1) x
omit g ha in
theorem pr_co {H : M.den (Ty.pred1 .ind)} {P Q : M.den k.ty} (c : co P Q) : Pr co cy H P → Pr co cy H Q := fun h => h.elim (fun h => .inr ⟨P, K.co_symm c, h⟩) fun ⟨_, d, h⟩ => by
  exact .inl (K.cy_same h (K.co_one d c))
theorem put_mk (H : M.den (Ty.pred1 .ind)) (P : M.den k.ty) : Mk hi co (Put hi co cy a H) P ↔ Pr co cy H P := by
  have ⟨Q, c⟩ := K.co_ex P
  have h3 := K.co_hi c
  have pq : Pr co cy H P ↔ Pr co cy H Q := ⟨pr_co K c, pr_co K (K.co_symm c)⟩
  by_cases p : Pr co cy H P
  · refine ⟨fun _ => p, fun _ => ?_⟩
    by_cases x : hi P
    · exact .inl ⟨x, .inl ⟨p, x⟩, fun ⟨R, d, h⟩ => h.elim (fun h => (K.co_hi d).mp x h.2) fun h => h.1 (pr_co K d p)⟩
    · exact .inr ⟨x, fun h => h.elim (fun h => x h.2) fun h => h.1 p, Q, c, .inl ⟨pq.mp p, Classical.byContradiction fun n => x (h3.mpr n)⟩⟩
  · refine ⟨fun m => absurd ?_ (srt_mk g K ha P), fun h => absurd h p⟩
    have e {R : M.den k.ty} (n : ¬ Pr co cy H R) : Put hi co cy a H R ↔ Srt hi co a R := ⟨fun h => h.elim (fun h => absurd h.1 n) (·.2), fun h => .inr ⟨n, h⟩⟩
    have e' : Oth co (Put hi co cy a H) P ↔ Oth co (Srt hi co a) P := exists_congr fun R => and_congr_right fun d => e fun q => p (pr_co K (K.co_symm d) q)
    exact m.imp (fun m => ⟨m.1, (e p).mp m.2.1, fun h => m.2.2 (e'.mpr h)⟩) fun m => ⟨m.1, fun h => m.2.1 ((e p).mpr h), e'.mp m.2.2⟩
theorem dec_iff {q q₀ q₁ : Prop} {H : M.den (Ty.pred1 .ind)} (c : Cs hi co cy o q q₀ q₁ a H) (P : M.den k.ty) : Dec hi co q₀ q₁ (Put hi co cy a H) P ↔ Srt hi co a P := by
  have m := put_mk g K ha H P
  by_cases p : Pr co cy H P
  · have ⟨c1, c0⟩ := c.2 P p
    refine ⟨fun h => h.elim (fun h => h.2.elim (fun h => (c1 h.1).mpr h.2) fun h => (c0 h.1).mpr h.2) fun h => absurd (m.mpr p) h.1, fun h => .inl ⟨m.mpr p, ?_⟩⟩
    by_cases x : hi P
    · exact .inl ⟨x, (c1 x).mp h⟩
    · exact .inr ⟨x, (c0 x).mp h⟩
  · exact ⟨fun h => h.elim (fun h => absurd (m.mp h.1) p) fun h => h.2.elim (fun h => absurd h.1 p) (·.2), fun h => .inr ⟨fun n => p (m.mp n), .inr ⟨p, h⟩⟩⟩
theorem deh_iff {q q₀ q₁ : Prop} {H : M.den (Ty.pred1 .ind)} (c : Cs hi co cy o q q₀ q₁ a H) (t : M.den .ind) : Deh hi co at_ q (Put hi co cy a H) t ↔ t ε H := by
  refine ⟨fun ⟨P, ⟨m, x⟩, l⟩ => ?_, fun h => ?_⟩
  · rcases (put_mk g K ha H P).mp m with p | ⟨Q, d, p⟩
    · exact (K.cy_at p t).mp l
    · exact absurd ((K.co_hi d).trans (not_congr ((K.cy_hi p).trans c.1))) fun e => by
        by_cases y : q
        · exact e.mp (x.mpr y) y
        · exact y (x.mp (e.mpr y))
  · have ⟨P, p⟩ := K.cy_ex H
    exact ⟨P, ⟨(put_mk g K ha H P).mpr (.inl p), (K.cy_hi p).trans c.1⟩, (K.cy_at p t).mpr h⟩
omit g ha in
/-- the two of a pair are one high and one low -/
theorem pr_one {H : M.den (Ty.pred1 .ind)} {P Q : M.den k.ty} (p : Pr co cy H P) (q : Pr co cy H Q) (e : hi P ↔ hi Q) : Same k P Q := by
  rcases p with p | ⟨P', c, p⟩ <;> rcases q with q | ⟨Q', d, q⟩
  · exact K.cy_one p q
  · exact absurd (e.trans (K.co_hi d)) fun f => by
      have h := K.hi_same (K.cy_one p q)
      by_cases x : hi P
      · exact f.mp x (h.mp x)
      · exact x (f.mpr fun y => x (h.mpr y))
  · exact absurd (e.symm.trans (K.co_hi c)) fun f => by
      have h := K.hi_same (K.cy_one q p)
      by_cases x : hi Q
      · exact f.mp x (h.mp x)
      · exact x (f.mpr fun y => x (h.mpr y))
  · exact K.co_one (K.co_symm c) (K.co_symm (K.co_same d (K.cy_one q p)))
theorem sw_left {P P' Q : M.den k.ty} (s : Same k P P') : Sw hi co a P Q ↔ Sw hi co a P' Q :=
  ⟨fun h => sw_symm g K ha (sw_same K (sw_symm g K ha h) s), fun h => sw_symm g K ha (sw_same K (sw_symm g K ha h) (same_symm g s))⟩
theorem put_same (H : M.den (Ty.pred1 .ind)) (P Q : M.den k.ty) (s : Same k P Q) : Put hi co cy a H P ↔ Put hi co cy a H Q :=
  have c {P Q : M.den k.ty} (s : Same k P Q) : Pr co cy H P → Pr co cy H Q := fun h => h.elim (fun h => .inl (K.cy_same h s)) fun ⟨R, c, h⟩ => .inr ⟨R, K.co_symm (K.co_same (K.co_symm c) s), h⟩
  have p : Pr co cy H P ↔ Pr co cy H Q := ⟨c s, c (same_symm g s)⟩
  or_congr (and_congr p (K.hi_same s)) (and_congr (not_congr p) (srt_same g K ha _ _ s))
/-- a correlator with things put for their places -/
theorem match_move {a₁ a₂ : M.den k.ty → Prop} {B : M.den .ind → Prop} (h2 : ∀ P, a₂ P ↔ ∃ Q, Sw hi co a P Q ∧ a₁ Q)
    (ho : ∀ (T : M.den (Ty.pred2 k.ty .ind)) {P Q}, Same k P Q → ∀ t, Ho k kI T P t ↔ Ho k kI T Q t)
    (tT : ∀ T : M.den (Ty.pred2 k.ty .ind), ∃ T' : M.den (Ty.pred2 k.ty .ind), ∀ P t, Ho k kI T' P t ↔ ∃ Q, Sw hi co a P Q ∧ Ho k kI T Q t) : MatchK k a₁ B → MatchK k a₂ B := fun ⟨T, ⟨⟨⟨⟨z, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩ => by
  obtain ⟨T', hT⟩ := tT T
  have row {P Q : M.den k.ty} (s : Sw hi co a P Q) (t : M.den .ind) : Ho k kI T' P t ↔ Ho k kI T Q t := (hT P t).trans ⟨fun ⟨_, s', h⟩ => (ho T (sw_one g K s' s) t).mp h, fun h => ⟨Q, s, h⟩⟩
  have ran (t : M.den .ind) : (∃ P, Ho k kI T P t) ↔ ∃ P, Ho k kI T' P t := ⟨fun ⟨Q, h⟩ => have ⟨P, s⟩ := sw_ex K (a := a) Q; ⟨P, (row (sw_symm g K ha s) t).mpr h⟩,
    fun ⟨P, h⟩ => have ⟨Q, s⟩ := sw_ex K (a := a) P; ⟨Q, (row s t).mp h⟩⟩
  refine ⟨T', ⟨⟨⟨⟨z, fun u => (c1 u).trans (ran u)⟩, fun w h => ?_⟩, fun w γ ⟨⟨v, h⟩, hγ⟩ => ?_⟩, fun P => (h2 P).trans ⟨fun ⟨Q, s, h⟩ => ?_, fun ⟨v, h⟩ => ?_⟩⟩, fun u => (c5 u).trans (ran u)⟩
  · obtain ⟨Q, hQ⟩ := c2 w ((ran w).mpr h)
    obtain ⟨P, s⟩ := sw_ex K (a := a) Q
    refine ⟨P, fun d => ?_⟩
    obtain ⟨R, r⟩ := sw_ex K (a := a) d
    refine (row r w).trans ((hQ R).trans ⟨fun e => sw_one g K (sw_symm g K ha (sw_same K r e)) s, fun e => sw_one g K r (sw_symm g K ha (sw_same K s (same_symm g e)))⟩)
  · obtain ⟨Q, s⟩ := sw_ex K (a := a) w
    exact c3 Q γ ⟨⟨v, (row s v).mp h⟩, fun u => (hγ u).trans (row s u)⟩
  · have ⟨v, h⟩ := (c4 Q).mp h; exact ⟨v, (row s v).mpr h⟩
  · have ⟨Q, s⟩ := sw_ex K (a := a) P; exact ⟨Q, s, (c4 Q).mpr ⟨v, (row s v).mp h⟩⟩
end
section
theorem mk_congr {k : PM.Arg} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {a a' : M.den k.ty → Prop} (h : ∀ P, a P ↔ a' P) (P : M.den k.ty) : Mk hi co a P ↔ Mk hi co a' P :=
  have o : Oth co a P ↔ Oth co a' P := exists_congr fun Q => and_congr Iff.rfl (h Q)
  or_congr (and_congr Iff.rfl (and_congr (h P) (not_congr o))) (and_congr Iff.rfl (and_congr (not_congr (h P)) o))
theorem dec_congr {k : PM.Arg} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {q₀ q₁ : Prop} {a a' : M.den k.ty → Prop} (h : ∀ P, a P ↔ a' P) (P : M.den k.ty) :
    Dec hi co q₀ q₁ a P ↔ Dec hi co q₀ q₁ a' P := or_congr (and_congr (mk_congr h P) Iff.rfl) (and_congr (not_congr (mk_congr h P)) (h P))
theorem deh_congr {k : PM.Arg} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {at_ : M.den k.ty → M.den .ind → Prop} {q : Prop} {a a' : M.den k.ty → Prop} (h : ∀ P, a P ↔ a' P) (t : M.den .ind) :
    Deh hi co at_ q a t ↔ Deh hi co at_ q a' t := exists_congr fun P => and_congr (and_congr (mk_congr h P) Iff.rfl) Iff.rfl
/-- the functions that p. 57 must grant -/
@[reducible] def Grants (M : PStruct) (k : PM.Arg) (o : M.den .ind) (hi : M.den k.ty → Prop) (co : M.den k.ty → M.den k.ty → Prop) (cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop) (at_ : M.den k.ty → M.den .ind → Prop) : Prop :=
  (∀ (T : M.den (Ty.pred2 k.ty .ind)) {P Q}, Same k P Q → ∀ t, Ho k kI T P t ↔ Ho k kI T Q t) ∧
  (∀ (A : M.den (Ty.pred1 k.ty)) (T : M.den (Ty.pred2 k.ty .ind)), ∃ T' : M.den (Ty.pred2 k.ty .ind), ∀ P t, Ho k kI T' P t ↔ ∃ Q, Sw hi co (In k A) P Q ∧ Ho k kI T Q t) ∧
  (∀ (A : M.den (Ty.pred1 k.ty)) (H : M.den (Ty.pred1 .ind)), ∃ Z : M.den (Ty.pred1 k.ty), ∀ P, In k Z P ↔ Put hi co cy (In k A) H P) ∧
  (∀ q q₀ q₁ : M.den (Ty.pred1 .ind), ∃ κ : M.den (Ty.pred1 (Ty.pred1 k.ty)), ∀ Z, M.ap1 κ Z ↔ MatchK k (Dec hi co (o ε q₀) (o ε q₁) (In k Z)) (Deh hi co at_ (o ε q) (In k Z))) ∧
  (∀ (q q₀ q₁ : M.den (Ty.pred1 .ind)) (κ : M.den (Ty.pred1 (Ty.pred1 k.ty))), ∃ z : M.den (Ty.pred2 (Ty.pred1 k.ty) (Ty.pred1 .ind)), ∀ A H, M.ap2 z A H ↔
    (Cs hi co cy o (o ε q) (o ε q₀) (o ε q₁) (In k A) H ∧ ∃ Z : M.den (Ty.pred1 k.ty), (∀ P, In k Z P ↔ Put hi co cy (In k A) H P) ∧ M.ap1 κ Z)) ∧
  (∀ z z' : M.den (Ty.pred2 (Ty.pred1 k.ty) (Ty.pred1 .ind)), ∃ z'' : M.den (Ty.pred2 (Ty.pred1 k.ty) (Ty.pred1 .ind)), ∀ A H, M.ap2 z'' A H ↔ (M.ap2 z A H ∨ M.ap2 z' A H))
theorem Grants.ho {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Grants M k o hi co cy at_) : ∀ (T : M.den (Ty.pred2 k.ty .ind)) {P Q}, Same k P Q → ∀ t, Ho k kI T P t ↔ Ho k kI T Q t := K.1
theorem Grants.tT {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Grants M k o hi co cy at_) : ∀ (A : M.den (Ty.pred1 k.ty)) (T : M.den (Ty.pred2 k.ty .ind)), ∃ T' : M.den (Ty.pred2 k.ty .ind), ∀ P t, Ho k kI T' P t ↔ ∃ Q, Sw hi co (In k A) P Q ∧ Ho k kI T Q t := K.2.1
theorem Grants.tZ {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Grants M k o hi co cy at_) : ∀ (A : M.den (Ty.pred1 k.ty)) (H : M.den (Ty.pred1 .ind)), ∃ Z : M.den (Ty.pred1 k.ty), ∀ P, In k Z P ↔ Put hi co cy (In k A) H P := K.2.2.1
theorem Grants.tK {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Grants M k o hi co cy at_) : ∀ q q₀ q₁ : M.den (Ty.pred1 .ind), ∃ κ : M.den (Ty.pred1 (Ty.pred1 k.ty)), ∀ Z, M.ap1 κ Z ↔ MatchK k (Dec hi co (o ε q₀) (o ε q₁) (In k Z)) (Deh hi co at_ (o ε q) (In k Z)) := K.2.2.2.1
theorem Grants.tz {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Grants M k o hi co cy at_) : ∀ (q q₀ q₁ : M.den (Ty.pred1 .ind)) (κ : M.den (Ty.pred1 (Ty.pred1 k.ty))), ∃ z : M.den (Ty.pred2 (Ty.pred1 k.ty) (Ty.pred1 .ind)), ∀ A H, M.ap2 z A H ↔
    (Cs hi co cy o (o ε q) (o ε q₀) (o ε q₁) (In k A) H ∧ ∃ Z : M.den (Ty.pred1 k.ty), (∀ P, In k Z P ↔ Put hi co cy (In k A) H P) ∧ M.ap1 κ Z) := K.2.2.2.2.1
theorem Grants.tor {M : PStruct} {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop} (K : Grants M k o hi co cy at_) : ∀ z z' : M.den (Ty.pred2 (Ty.pred1 k.ty) (Ty.pred1 .ind)), ∃ z'' : M.den (Ty.pred2 (Ty.pred1 k.ty) (Ty.pred1 .ind)), ∀ A H, M.ap2 z'' A H ↔ (M.ap2 z A H ∨ M.ap2 z' A H) := K.2.2.2.2.2
variable {k : PM.Arg} {o : M.den .ind} {hi : M.den k.ty → Prop} {co : M.den k.ty → M.den k.ty → Prop} {cy : M.den k.ty → M.den (Ty.pred1 .ind) → Prop} {at_ : M.den k.ty → M.den .ind → Prop}
/-- "sm" between a class of things of the kind k and a class of individuals is given. -/
theorem sm_up (g : Good M) (K : Pairs M k o hi co cy at_) (G : Grants M k o hi co cy at_) : simKR k M := by
  have ia (A : M.den (Ty.pred1 k.ty)) (P Q : M.den k.ty) (s : Same k P Q) : In k A P ↔ In k A Q := in_congr g A s
  have base (q q₀ q₁ : M.den (Ty.pred1 .ind)) : ∃ z : M.den (Ty.pred2 (Ty.pred1 k.ty) (Ty.pred1 .ind)), ∀ A H, M.ap2 z A H ↔
      (Cs hi co cy o (o ε q) (o ε q₀) (o ε q₁) (In k A) H ∧ MatchK k (In k A) (fun u : M.den .ind => u ε H)) := by
    obtain ⟨κ, hκ⟩ := G.tK q q₀ q₁
    obtain ⟨z, hz⟩ := G.tz q q₀ q₁ κ
    refine ⟨z, fun A H => (hz A H).trans (and_congr_right fun c => ?_)⟩
    have key (Z : M.den (Ty.pred1 k.ty)) (hZ : ∀ P, In k Z P ↔ Put hi co cy (In k A) H P) : M.ap1 κ Z ↔ MatchK k (In k A) (fun u : M.den .ind => u ε H) := by
      have d (P : M.den k.ty) := (dec_congr hZ P).trans (dec_iff g K (ia A) c P)
      have e (t : M.den .ind) := (deh_congr hZ t).trans (deh_iff g K (ia A) c t)
      exact (hκ Z).trans ⟨fun m => match_move g K (ia A) (back_iff g K (ia A)) G.ho (G.tT A) (MatchK.congr d e m),
        fun m => MatchK.congr (fun P => (d P).symm) (fun t => (e t).symm) (match_move g K (ia A) (srt_iff K (ia A)) G.ho (G.tT A) m)⟩
    exact ⟨fun ⟨Z, hZ, h⟩ => (key Z hZ).mp h, fun m => have ⟨Z, hZ⟩ := G.tZ A H; ⟨Z, hZ, (key Z hZ).mpr m⟩⟩
  obtain ⟨t, ht⟩ := class% fun _ => ¬ False
  obtain ⟨f, hf⟩ := class% fun _ => False
  have ht : o ε t := (ht o).mpr id
  have hf : ¬ o ε f := (hf o).mp
  have two {P : M.den (Ty.pred1 .ind) → M.den (Ty.pred1 k.ty) → M.den (Ty.pred1 .ind) → Prop} (h : ∀ q, ∃ z : M.den (Ty.pred2 (Ty.pred1 k.ty) (Ty.pred1 .ind)), ∀ A H, M.ap2 z A H ↔ P q A H) :
      ∃ z : M.den (Ty.pred2 (Ty.pred1 k.ty) (Ty.pred1 .ind)), ∀ A H, M.ap2 z A H ↔ (P t A H ∨ P f A H) := by
    obtain ⟨z, hz⟩ := h t; obtain ⟨z', hz'⟩ := h f; obtain ⟨w, hw⟩ := G.tor z z'
    exact ⟨w, fun A H => (hw A H).trans (or_congr (hz A H) (hz' A H))⟩
  obtain ⟨z, hz⟩ := two fun q => two fun q₀ => two fun q₁ => base q q₀ q₁
  refine ⟨z, fun A H => matchI_iff.trans (Iff.trans ⟨fun m => ?_, fun h => ?_⟩ (hz A H).symm)⟩
  · have cs (q q₀ q₁ : M.den (Ty.pred1 .ind)) (h : o ε H ↔ o ε q) (h₀ : (∃ P, (Pr co cy H P ∧ ¬ hi P) ∧ Srt hi co (In k A) P) ↔ o ε q₀) (h₁ : (∃ P, (Pr co cy H P ∧ hi P) ∧ Srt hi co (In k A) P) ↔ o ε q₁) :
        Cs hi co cy o (o ε q) (o ε q₀) (o ε q₁) (In k A) H := ⟨h, fun P p =>
      ⟨fun x => ⟨fun s => h₁.mp ⟨P, ⟨p, x⟩, s⟩, fun y => have ⟨Q, ⟨p', x'⟩, s⟩ := h₁.mpr y; (srt_same g K (ia A) _ _ (pr_one K p' p ⟨fun _ => x, fun _ => x'⟩)).mp s⟩,
       fun x => ⟨fun s => h₀.mp ⟨P, ⟨p, x⟩, s⟩, fun y => have ⟨Q, ⟨p', x'⟩, s⟩ := h₀.mpr y; (srt_same g K (ia A) _ _ (pr_one K p' p ⟨fun y => absurd y x', fun y => absurd y x⟩)).mp s⟩⟩⟩
    have y {p : Prop} (h : p) : p ↔ o ε t := ⟨fun _ => ht, fun _ => h⟩
    have n {p : Prop} (h : ¬ p) : p ↔ o ε f := ⟨fun x => absurd x h, fun x => absurd x hf⟩
    by_cases h : o ε H <;> by_cases h₀ : (∃ P, (Pr co cy H P ∧ ¬ hi P) ∧ Srt hi co (In k A) P) <;> by_cases h₁ : (∃ P, (Pr co cy H P ∧ hi P) ∧ Srt hi co (In k A) P)
    · exact .inl (.inl (.inl ⟨cs _ _ _ (y h) (y h₀) (y h₁), m⟩))
    · exact .inl (.inl (.inr ⟨cs _ _ _ (y h) (y h₀) (n h₁), m⟩))
    · exact .inl (.inr (.inl ⟨cs _ _ _ (y h) (n h₀) (y h₁), m⟩))
    · exact .inl (.inr (.inr ⟨cs _ _ _ (y h) (n h₀) (n h₁), m⟩))
    · exact .inr (.inl (.inl ⟨cs _ _ _ (n h) (y h₀) (y h₁), m⟩))
    · exact .inr (.inl (.inr ⟨cs _ _ _ (n h) (y h₀) (n h₁), m⟩))
    · exact .inr (.inr (.inl ⟨cs _ _ _ (n h) (n h₀) (y h₁), m⟩))
    · exact .inr (.inr (.inr ⟨cs _ _ _ (n h) (n h₀) (n h₁), m⟩))
  · rcases h with ((h | h) | (h | h)) | ((h | h) | (h | h)) <;> exact h.2
end
/-! ### Relations between individuals -/
section
variable (g : Good M) (o : M.den .ind)
include g in
theorem pairsL : Pairs M kL o (fun P : M.den (Rl .ind) => P⟪o, o⟫) (fun P Q => ∀ s t : M.den .ind, Q⟪s, t⟫ ↔ ¬ P⟪s, t⟫) (fun P H => ∀ s t : M.den .ind, P⟪s, t⟫ ↔ s ε H) (fun P t => P⟪t, o⟫) :=
  ⟨(fun s => s o o),
   (fun P => rel% fun s t => ¬ P⟪s, t⟫),
   (fun c s t => ⟨fun h n => (c s t).mp n h, fun h => Classical.byContradiction fun n => h ((c s t).mpr n)⟩),
   (fun c d s t => (c s t).trans (d s t).symm),
   (fun c e s t => (e s t).symm.trans (c s t)),
   (fun c => ⟨fun h n => (c o o).mp n h, fun h => Classical.byContradiction fun n => h ((c o o).mpr n)⟩),
   (fun H => rel% fun s _ => s ε H),
   (fun c d s t => (c s t).trans (d s t).symm),
   (fun c e s t => (e s t).symm.trans (c s t)),
   (fun c => c o o),
   (fun c t => c t o),
   (fun s t => s t o)⟩
end
end PM.WithoutRed.Sem
namespace FoSearch
open Lean
/-- a class of classes of relations, given as it stands -/
elab "rawFamL% " t:term : term => rawTerm (mkApp (mkConst ``PM.Arg.cls) (mkApp (mkConst ``PM.Arg.cls) kL)) t
elab "rawKL% " t:term : term => rawTerm (mkApp2 (mkConst ``PM.Arg.rel) (mkApp (mkConst ``PM.Arg.cls) kL) (mkApp2 (mkConst ``PM.Arg.rel) kL ind0)) t
end FoSearch
namespace PM.WithoutRed.Sem
variable {M : PStruct}
section
variable (g : Good M) (o : M.den .ind)
/-- the clauses of `MatchK`, with the classes written as fields of relations t̂{tPt}, since a class of relations does not bring classes -/
@[reducible] def MatchD (A : M.den (Rl .ind) → Prop) (B : M.den .ind → Prop) (x : M.den (Ty.pred2 (Rl .ind) .ind)) : Prop :=
  ((((∃ z : M.den (Rl .ind), ∀ u : M.den .ind, z⟪u, u⟫ ↔ ∃ c : M.den (Rl .ind), Ho kL kI x c u) ∧
    ∀ w : M.den .ind, (∃ c : M.den (Rl .ind), Ho kL kI x c w) → ∃ c : M.den (Rl .ind), ∀ d : M.den (Rl .ind), Ho kL kI x d w ↔ ∀ s t : M.den .ind, d⟪s, t⟫ ↔ c⟪s, t⟫) ∧
    ∀ w γ : M.den (Rl .ind), ((∃ v : M.den .ind, Ho kL kI x w v) ∧ ∀ u : M.den .ind, γ⟪u, u⟫ ↔ Ho kL kI x w u) → ∃ a : M.den .ind, ∀ u : M.den .ind, γ⟪u, u⟫ ↔ ∀ P : M.den (Rl .ind), P⟪u, u⟫ → P⟪a, a⟫) ∧
    ∀ c : M.den (Rl .ind), A c ↔ ∃ v : M.den .ind, Ho kL kI x c v) ∧ ∀ u : M.den .ind, B u ↔ ∃ c : M.den (Rl .ind), Ho kL kI x c u
include g
theorem same_diag (u a : M.den .ind) : u ≈ a ↔ ∀ P : M.den (Rl .ind), P⟪u, u⟫ → P⟪a, a⟫ := ⟨fun e P h => ho_subl g _ P e (ho_subr g _ P e h), fun h => same_of fun φ k => by
  obtain ⟨P, hP⟩ := rel% fun s _ => s ε φ
  exact (hP a a).mp (h P ((hP u u).mpr k))⟩
theorem matchD_iff {A : M.den (Rl .ind) → Prop} {B : M.den .ind → Prop} : MatchK kL A B ↔ ∃ x, MatchD A B x :=
  have cl (z : M.den (Rl .ind)) : ∃ c : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, u ε c ↔ z⟪u, u⟫ := class% fun u => z⟪u, u⟫
  have di (c : M.den (Ty.pred1 .ind)) : ∃ z : M.den (Rl .ind), ∀ s t : M.den .ind, z⟪s, t⟫ ↔ s ε c := rel% fun s _ => s ε c
  exists_congr fun x => and_congr (and_congr (and_congr (and_congr
    ⟨fun ⟨c, h⟩ => have ⟨z, hz⟩ := di c; ⟨z, fun u => (hz u u).trans (h u)⟩, fun ⟨z, h⟩ => have ⟨c, hc⟩ := cl z; ⟨c, fun u => (hc u).trans (h u)⟩⟩ Iff.rfl)
    ⟨fun f w γ h => have ⟨c, hc⟩ := cl γ; have ⟨a, ha⟩ := f w c ⟨h.1, fun u => (hc u).trans (h.2 u)⟩; ⟨a, fun u => (hc u).symm.trans ((ha u).trans (same_diag g u a))⟩,
     fun f w γ h => have ⟨z, hz⟩ := di γ; have ⟨a, ha⟩ := f w z ⟨h.1, fun u => (hz u u).trans (h.2 u)⟩; ⟨a, fun u => (hz u u).symm.trans ((ha u).trans (same_diag g u a).symm)⟩⟩) Iff.rfl) Iff.rfl
omit g in
theorem hoL {T : M.den (Ty.pred2 (Rl .ind) .ind)} {F : M.den (Rl .ind) → M.den .ind → Prop} (h : ∀ P t, M.ap2 T P t ↔ F P t) (r : ∀ P Q, Same kL P Q → ∀ t, F P t ↔ F Q t) (P : M.den (Rl .ind)) (t : M.den .ind) :
    Ho kL kI T P t ↔ F P t := ⟨fun ⟨Q, s, k⟩ => (r P Q s t).mpr ((h Q t).mp k), fun k => ⟨P, same_refl _ _, (h P t).mpr k⟩⟩
theorem grantsL : Grants M kL o (fun P : M.den (Rl .ind) => P⟪o, o⟫) (fun P Q => ∀ s t : M.den .ind, Q⟪s, t⟫ ↔ ¬ P⟪s, t⟫) (fun P H => ∀ s t : M.den .ind, P⟪s, t⟫ ↔ s ε H) (fun P t => P⟪t, o⟫) :=
  ⟨(fun _ _ _ s _ => ⟨fun ⟨z, r, h⟩ => ⟨z, fun a b => (s a b).symm.trans (r a b), h⟩, fun ⟨z, r, h⟩ => ⟨z, fun a b => (s a b).trans (r a b), h⟩⟩),
   (fun A T => by
    obtain ⟨T', h⟩ := rawRelInd% fun P t => ∃ Q : M.den (Rl .ind), Sw (k := kL) (fun P => P⟪o, o⟫) (fun P Q => ∀ s t : M.den .ind, Q⟪s, t⟫ ↔ ¬ P⟪s, t⟫) (In kL A) P Q ∧ Ho kL kI T Q t
    exact ⟨T', hoL h fun P Q s t => exists_congr fun R => and_congr (sw_left g (pairsL g o) (fun _ _ s => in_congr g A s) s) Iff.rfl⟩),
   (fun A H => by
    obtain ⟨Z, h⟩ := rawRels% fun P => Put (k := kL) (fun P => P⟪o, o⟫) (fun P Q => ∀ s t : M.den .ind, Q⟪s, t⟫ ↔ ¬ P⟪s, t⟫) (fun P H => ∀ s t : M.den .ind, P⟪s, t⟫ ↔ s ε H) (In kL A) H P
    exact ⟨Z, in_of_table kL h (put_same g (pairsL g o) (fun _ _ s => in_congr g A s) H)⟩),
   (fun q q₀ q₁ => by
    obtain ⟨z, hz⟩ := rawKL% fun Z S => ∃ x : M.den (Ty.pred2 (Rl .ind) .ind), MatchD (Dec (k := kL) (fun P => P⟪o, o⟫) (fun P Q => ∀ s t : M.den .ind, Q⟪s, t⟫ ↔ ¬ P⟪s, t⟫) (o ε q₀) (o ε q₁) (In kL Z))
      (Deh (k := kL) (fun P => P⟪o, o⟫) (fun P Q => ∀ s t : M.den .ind, Q⟪s, t⟫ ↔ ¬ P⟪s, t⟫) (fun P t => P⟪t, o⟫) (o ε q) (In kL Z)) x
    obtain ⟨S, _⟩ := relInd% fun _ _ => False
    obtain ⟨κ, hκ⟩ := rawFamL% fun Z => M.ap2 z Z S
    exact ⟨κ, fun Z => (hκ Z).trans ((hz Z S).trans (matchD_iff g).symm)⟩),
   (fun q q₀ q₁ κ => rawRelLC% fun A H => Cs (k := kL) (fun P => P⟪o, o⟫) (fun P Q => ∀ s t : M.den .ind, Q⟪s, t⟫ ↔ ¬ P⟪s, t⟫) (fun P H => ∀ s t : M.den .ind, P⟪s, t⟫ ↔ s ε H) o (o ε q) (o ε q₀) (o ε q₁) (In kL A) H ∧
    ∃ Z : M.den (Ty.pred1 (Rl .ind)), (∀ P : M.den (Rl .ind), In kL Z P ↔ Put (k := kL) (fun P => P⟪o, o⟫) (fun P Q => ∀ s t : M.den .ind, Q⟪s, t⟫ ↔ ¬ P⟪s, t⟫) (fun P H => ∀ s t : M.den .ind, P⟪s, t⟫ ↔ s ε H) (In kL A) H P) ∧ M.ap1 κ Z),
   (fun z z' => rawRelLC% fun A H => M.ap2 z A H ∨ M.ap2 z' A H)⟩
/-- where there is no individual, only a class without members has a correlator -/
theorem simLR_none (n : M.den .ind → False) : simLR M := by
  obtain ⟨z, hz⟩ : ∃ z : M.den (Ty.pred2 (Ty.pred1 (Rl .ind)) (Ty.pred1 .ind)), ∀ α β, M.ap2 z α β ↔ ((∀ c : M.den (Rl .ind), ¬ c ε₂ α) ∧ ∀ t : M.den .ind, t ε β → t ε β) :=
    rawRelLC% fun α β => (∀ c : M.den (Rl .ind), ¬ c ε₂ α) ∧ ∀ t : M.den .ind, t ε β → t ε β
  obtain ⟨x, _⟩ := relInd% fun _ _ => False
  obtain ⟨e, _⟩ := class% fun _ => False
  exact ⟨z, fun α β => Iff.trans ⟨fun ⟨_, ⟨_, a⟩, _⟩ => ⟨fun c m => have ⟨v, _⟩ := (a c).mp m; n v, fun _ => id⟩, fun ⟨h, _⟩ =>
    ⟨x, ⟨⟨⟨⟨e, fun u => (n u).elim⟩, fun u => (n u).elim⟩, fun _ _ ⟨⟨v, _⟩, _⟩ => (n v).elim⟩, fun c => ⟨fun m => absurd m (h c), fun ⟨v, _⟩ => (n v).elim⟩⟩, fun u => (n u).elim⟩⟩ (hz α β).symm⟩
theorem simLR_all : simLR M := by
  by_cases e : ∃ _ : M.den .ind, True
  · obtain ⟨o, _⟩ := e; exact sm_up g (pairsL g o) (grantsL g o)
  · exact simLR_none g fun x => e ⟨x, trivial⟩
end
end PM.WithoutRed.Sem
namespace PM.WithoutRed
/-- a premiss that says nothing, for the command `yields` -/
@[reducible] def NothingF (V : Ty → Type) : QF V := .all fun x : V .ind => QF.imp (QF.ident x x) (QF.ident x x)
end PM.WithoutRed
open PM PM.WithoutRed PM.WithoutRed.Sem
yields sim_up_rels : | NothingF ⊢ SimLF at simLR by (exact simLR_all ‹Good _›)
/-- "sm" is given between a class of relations between individuals and a class of individuals, on the wording of p. 57. -/
theorem PM.WithoutRed.simLF_given {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) : QThm S (SimLF V) := QThm.mp (q10_11 fun _ => QL.t2_08 _) (sim_up_rels hS)

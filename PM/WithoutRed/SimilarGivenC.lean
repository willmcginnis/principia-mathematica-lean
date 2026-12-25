import PM.WithoutRed.SimilarMarked
/-!
  "sm" between a class of classes and a class of individuals is given on the third reading of "predicative", and with it ✱73·51·511 hold (docs/REDUCIBILITY_MAP_RELATIONS.md). The argument is in PM/WithoutRed/SimilarMarked.lean.
-/
namespace PM.WithoutRed.Code
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {V : Ty → Type} {S : Sys V} {e : QF V}
/-- a letter for a relation between classes of classes and classes, applied -/
abbrev sCU (M : V (Arg.rel (.cls kC) kC).ty) (A : V (Arg.cls kC).ty) (H : V kC.ty) : QF V := Arg.app (.rel (.cls kC) kC) M (Arg.app (.cls kC) A) (Arg.app kC H)
/-- the case q₀, q₁, q₂ for A sorted and H -/
abbrev Case (o : V .ind) (q₀ q₁ q₂ : V kC.ty) (A : V (Arg.cls kC).ty) (H : V kC.ty) : QF V := ex fun D : V (Arg.cls kC).ty => QF.and (Eqv (Img (sw o (mC A)) (mC A)) (mC D)) (cond o q₀ q₁ q₂ (mC D) H)
/-- that there is a letter with the values W A H . A similar to H -/
abbrev Rep (W : V (Arg.cls kC).ty → V kC.ty → QF V) : QF V := ex fun M => .all fun A => .all fun H => iff (QF.and (W A H) (Ep (mC A) (.app1 H))) (sCU M A H)
section
variable (hS : Presupposes .presupposed S)
include hS
theorem rep_case (o : V .ind) (q₀ q₁ q₂ : V kC.ty) : QThm S (Rep (Case o q₀ q₁ q₂)) := by
  refine FollowsFrom.done ?_
  name K k := .of (granted% hS (.cls (.cls kC)) fun Z => Kc o q₀ q₁ q₂ (mC Z))
  name M m := .of (granted% hS (.rel (.cls kC) kC) fun A H => ex fun D : V (Arg.cls kC).ty => ex fun Z : V (Arg.cls kC).ty => QF.and (Eqv (Img (sw o (mC A)) (mC A)) (mC D))
    (QF.and (Eqv (zf o (mC D) H) (mC Z)) (QF.and (cond o q₀ q₁ q₂ (mC D) H) (Arg.app (.cls (.cls kC)) K (Arg.app (.cls kC) Z)))))
  refine .ex_i M (flipped2 (chained2 (flipped2 m) fun A H => ?_))
  have srt {e : QF V} {A D : V (Arg.cls kC).ty} (d : FollowsFrom S e (Eqv (Img (sw o (mC A)) (mC A)) (mC D))) : FollowsFrom S e (Sorted o (mC D)) := by
    take x y b h n
    exact (d.at_ y).to (sorted (mC_minds A) b ((d.at_ x).back h) n)
  refine .iff_i ?_ ?_
  · take u
    name D u := u
    name Z u := u
    have t := (decoded hS (srt u.l) u.r.l u.r.r.l).to ((k.at_ Z).back u.r.r.r)
    exact .and_i (.ex_i D (.and_i u.l u.r.r.l)) ((ep_sorted hS o A D u.l (.app1 H)).to t)
  · take u
    name D d := u.l
    name Z z := .of (granted% hS (.cls kC) (zf o (mC D) H))
    have t := (decoded hS (srt d.l) z d.r).back ((ep_sorted hS o A D d.l (.app1 H)).back u.r)
    exact .ex_i D (.ex_i Z (.and_i d.l (.and_i z (.and_i d.r ((k.at_ Z).to t)))))
/-- two cases together -/
theorem rep_or {W W' : V (Arg.cls kC).ty → V kC.ty → QF V} (h : FollowsFrom S e (Rep W)) (h' : FollowsFrom S e (Rep W')) : FollowsFrom S e (Rep fun A H => .or (W A H) (W' A H)) := by
  name M m := h
  name M' m' := h'
  name N n := .of (granted% hS (.rel (.cls kC) kC) fun A H => .or (sCU M A H) (sCU M' A H))
  refine .ex_i N (flipped2 (chained2 (flipped2 n) fun A H => ?_))
  refine .iff_i ?_ ?_
  · take u
    either u := u
    · have v := ((m.at_ A).at_ H).back u
      exact .and_i (.inl v.l) v.r
    · have v := ((m'.at_ A).at_ H).back u
      exact .and_i (.inr v.l) v.r
  · take u
    either v := u.l
    · exact .inl (((m.at_ A).at_ H).to (.and_i v u.r))
    · exact .inr (((m'.at_ A).at_ H).to (.and_i v u.r))
omit hS in
theorem both_yes {p q : QF V} (h : FollowsFrom S e p) (k : FollowsFrom S e q) : FollowsFrom S e (iff p q) := by
  refine .iff_i ?_ ?_
  · take u
    exact k
  · take u
    exact h
omit hS in
theorem both_no {p q : QF V} (h : FollowsFrom S e (.neg p)) (k : FollowsFrom S e (.neg q)) : FollowsFrom S e (iff p q) := by
  refine .iff_i ?_ ?_
  · take u
    exact .no h u
  · take u
    exact .no k u
section
variable {o : V .ind} {D : V kC.ty → QF V} {H f n : V kC.ty} (a : QThm S (Minds eC D))
omit hS in
theorem pair_low {x y : V kC.ty} (p : FollowsFrom S e (pr x y)) (b : FollowsFrom S e (.neg (bC o x))) (b' : FollowsFrom S e (.neg (bC o y))) : FollowsFrom S e (eC x y) := by
  either p := p
  · exact p
  · exact .no b' (b_other' p b)
omit hS in
theorem pair_high {x y : V kC.ty} (p : FollowsFrom S e (pr x y)) (b : FollowsFrom S e (bC o x)) (b' : FollowsFrom S e (bC o y)) : FollowsFrom S e (eC x y) := by
  either p := p
  · exact p
  · exact .no (b_other p b) b'
include a
omit hS
/-! Whether D has the one of H and its complement that has not b, and whether it has the other -/
theorem low (p : FollowsFrom S e (ex fun x => QF.and (pr x H) (QF.and (.neg (bC o x)) (D x)))) (k : FollowsFrom S e (ne f)) : FollowsFrom S e (.all fun x => imp (pr x H) (imp (.neg (bC o x)) (iff (D x) (ne f)))) := by
  name y p := p
  take x h b
  exact both_yes (in_same a (pair_low (pr_trans p.l (pr_sym h)) p.r.l b) p.r.r) k
omit a in
theorem low' (p : FollowsFrom S e (.neg (ex fun x => QF.and (pr x H) (QF.and (.neg (bC o x)) (D x))))) (k : FollowsFrom S e (.neg (ne n))) : FollowsFrom S e (.all fun x => imp (pr x H) (imp (.neg (bC o x)) (iff (D x) (ne n)))) := by
  take x h b
  refine both_no ?_ k
  take u
  exact .no p (.ex_i x (.and_i h (.and_i b u)))
theorem high (p : FollowsFrom S e (ex fun x => QF.and (pr x H) (QF.and (bC o x) (D x)))) (k : FollowsFrom S e (ne f)) : FollowsFrom S e (.all fun x => imp (pr x H) (imp (bC o x) (iff (D x) (ne f)))) := by
  name y p := p
  take x h b
  exact both_yes (in_same a (pair_high (pr_trans p.l (pr_sym h)) p.r.l b) p.r.r) k
omit a in
theorem high' (p : FollowsFrom S e (.neg (ex fun x => QF.and (pr x H) (QF.and (bC o x) (D x))))) (k : FollowsFrom S e (.neg (ne n))) : FollowsFrom S e (.all fun x => imp (pr x H) (imp (bC o x) (iff (D x) (ne n)))) := by
  take x h b
  refine both_no ?_ k
  take u
  exact .no p (.ex_i x (.and_i h (.and_i b u)))
end
/-- "sm" is given for them. -/
theorem similarCU : QThm S (ex fun M => .all fun A => .all fun H => iff (Ep (mC A) (.app1 H)) (sCU (V := V) M A H)) := by
  refine FollowsFrom.done ?_
  either i := FollowsFrom.em (ex fun _ : V .ind => T)
  · name o t := i
    name f f' := .of (granted% hS kC fun _ : V .ind => T)
    name n n' := .of (granted% hS kC fun _ : V .ind => .neg T)
    claim f' : ne f
    · exact .ex_i o ((f'.at_ o).to t)
    claim n' : .neg (ne n)
    · take u
      name z u := u
      exact .no ((n'.at_ z).back u) (.of T_thm)
    have two {e : QF V} (q₀ q₁ : V kC.ty) : FollowsFrom S e (Rep fun A H => .or (Case o q₀ q₁ f A H) (Case o q₀ q₁ n A H)) := rep_or hS (.of (rep_case hS o q₀ q₁ f)) (.of (rep_case hS o q₀ q₁ n))
    have four {e : QF V} (q₀ : V kC.ty) : FollowsFrom S e (Rep fun A H => .or (.or (Case o q₀ f f A H) (Case o q₀ f n A H)) (.or (Case o q₀ n f A H) (Case o q₀ n n A H))) := rep_or hS (two q₀ f) (two q₀ n)
    name M m := rep_or hS (four f) (four n)
    refine .ex_i M ?_
    take A H
    refine .iff_i ?_ ?_
    · take u
      refine ((m.at_ A).at_ H).to (.and_i ?_ u)
      name D d := .of (granted% hS (.cls kC) (Img (sw o (mC A)) (mC A)))
      either p₀ := FollowsFrom.em (ex fun x => QF.and (pr x H) (QF.and (.neg (bC o x)) (mC D x)))
      · claim c₀ : .all fun x => imp (pr x H) (imp (.neg (bC o x)) (iff (mC D x) (ne f)))
        · exact low (mC_minds D) p₀ f'
        either p₁ := FollowsFrom.em (ex fun x => QF.and (pr x H) (QF.and (bC o x) (mC D x)))
        · claim c₁ : .all fun x => imp (pr x H) (imp (bC o x) (iff (mC D x) (ne f)))
          · exact high (mC_minds D) p₁ f'
          either p₂ := FollowsFrom.em (bC o H)
          · claim c₂ : iff (bC o H) (ne f)
            · exact both_yes p₂ f'
            exact (.inl (.inl (.inl (.ex_i D (.and_i d (.and_i (.and_i c₀ c₁) c₂))))))
          · claim c₂ : iff (bC o H) (ne n)
            · exact both_no p₂ n'
            exact (.inl (.inl (.inr (.ex_i D (.and_i d (.and_i (.and_i c₀ c₁) c₂))))))
        · claim c₁ : .all fun x => imp (pr x H) (imp (bC o x) (iff (mC D x) (ne n)))
          · exact high' p₁ n'
          either p₂ := FollowsFrom.em (bC o H)
          · claim c₂ : iff (bC o H) (ne f)
            · exact both_yes p₂ f'
            exact (.inl (.inr (.inl (.ex_i D (.and_i d (.and_i (.and_i c₀ c₁) c₂))))))
          · claim c₂ : iff (bC o H) (ne n)
            · exact both_no p₂ n'
            exact (.inl (.inr (.inr (.ex_i D (.and_i d (.and_i (.and_i c₀ c₁) c₂))))))
      · claim c₀ : .all fun x => imp (pr x H) (imp (.neg (bC o x)) (iff (mC D x) (ne n)))
        · exact low' p₀ n'
        either p₁ := FollowsFrom.em (ex fun x => QF.and (pr x H) (QF.and (bC o x) (mC D x)))
        · claim c₁ : .all fun x => imp (pr x H) (imp (bC o x) (iff (mC D x) (ne f)))
          · exact high (mC_minds D) p₁ f'
          either p₂ := FollowsFrom.em (bC o H)
          · claim c₂ : iff (bC o H) (ne f)
            · exact both_yes p₂ f'
            exact (.inr (.inl (.inl (.ex_i D (.and_i d (.and_i (.and_i c₀ c₁) c₂))))))
          · claim c₂ : iff (bC o H) (ne n)
            · exact both_no p₂ n'
            exact (.inr (.inl (.inr (.ex_i D (.and_i d (.and_i (.and_i c₀ c₁) c₂))))))
        · claim c₁ : .all fun x => imp (pr x H) (imp (bC o x) (iff (mC D x) (ne n)))
          · exact high' p₁ n'
          either p₂ := FollowsFrom.em (bC o H)
          · claim c₂ : iff (bC o H) (ne f)
            · exact both_yes p₂ f'
            exact (.inr (.inr (.inl (.ex_i D (.and_i d (.and_i (.and_i c₀ c₁) c₂))))))
          · claim c₂ : iff (bC o H) (ne n)
            · exact both_no p₂ n'
            exact (.inr (.inr (.inr (.ex_i D (.and_i d (.and_i (.and_i c₀ c₁) c₂))))))
    · take u
      exact (((m.at_ A).at_ H).back u).r
  · name M m := .of (granted% hS (.rel (.cls kC) kC) fun A (_ : V kC.ty) => .neg (ex (mC A)))
    refine .ex_i M (flipped2 (chained2 (flipped2 m) fun A H => ?_))
    have no {e : QF V} {p : QF V} (i : FollowsFrom S e (.neg (ex fun _ : V .ind => T))) (t : V .ind) : FollowsFrom S e p := .no i (.ex_i t (.of T_thm))
    refine .iff_i ?_ ?_
    · take u
      name U w := .of (granted% hS (.rel kC kI) fun (_ : V kC.ty) (_ : V .ind) => .neg T)
      refine .ex_i U (.and_i (.and_i (.and_i ?_ ?_) ?_) ?_)
      · take t
        exact no i t
      · take κ v
        name x v := v
        name t v := v.l
        exact no i t
      · take x
        refine .iff_i ?_ ?_
        · take v
          exact .no u (.ex_i x v)
        · take v
          name t v := v
          exact no i t
      · take t
        exact no i t
    · take u v
      name T w := u
      name x v := v
      name t v := (w.l.r.at_ x).to v
      exact no i t
end
end PM.WithoutRed.Code

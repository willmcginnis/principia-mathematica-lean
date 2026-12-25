import PM.WithoutRed.HoldsSimilar
/-!
  "sm" between a class A of classes of individuals and a class H of individuals is given on the third reading of "predicative" (docs/REDUCIBILITY_MAP_RELATIONS.md). For ✱73·51·511.

  This case has a difficulty that the others have not. That a relation T between classes x and individuals t is one-one says, by ✱71·02·03, that for each x the class of the t to which x has T is a unit class if anything is in it; but
  only if this class is given, and on the wording of page 57 it need not be, since an individual presupposes no classes. So T may not be cut into parts, as it is in PM/WithoutRed/SimilarCoded.lean: of a class that is not given
  a part may be. What is allowed is to put for each x another class, one for one.

  Let o be an individual; b x says that o is a member of x. Of x and its complement one has b, the other has not. `srt A` is A with x and its complement exchanged wherever x has b and is in A and its complement is not. So no x
  has b and is in `srt A` without its complement. This leaves a mark free: `zf D H` is D, except that of the class H and its complement the one with b is put in and the other left out. So H and D can be found again from the one class
  `zf D H` of classes, if it is known whether H has b, and whether H and its complement were in D. A function of one class of classes may have an apparent correlator; and then the eight cases are taken together.
-/
namespace PM.WithoutRed.Code
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {V : Ty → Type} {S : Sys V} {e : QF V}
abbrev rCU (T : V (Arg.rel kC kI).ty) (x : V kC.ty) (t : V .ind) : QF V := Arg.app (.rel kC kI) T (Arg.app kC x) t
/-- κ is a unit class, as ✱52 has it where nothing is said of the identity of individuals -/
abbrev Unit1 (κ : V .ind → QF V) : QF V := .or (QF.and (ex fun u => κ u) (.all fun x => .all fun y => imp (κ x) (imp (κ y) (AnyKind.EqI x y)))) (QF.and (.neg (ex fun u => κ u)) (ex fun z => .neg (AnyKind.EqI z z)))
/-- If the class of what x has T to is given and not null, it is a unit class. -/
abbrev Rows1 (T : V kC.ty → V .ind → QF V) : QF V := .all fun κ : V kC.ty => imp (ex fun x => QF.and (ex fun t => T x t) (.all fun t => iff (.app1 κ t) (T x t))) (Unit1 fun t => .app1 κ t)
/-- T correlates A and H, in this sense. -/
abbrev Pc (T : V kC.ty → V .ind → QF V) (A : V kC.ty → QF V) (H : V .ind → QF V) : QF V :=
  QF.and (QF.and (QF.and (.all fun t => .all fun x => .all fun x' => imp (T x t) (imp (T x' t) (eC x x'))) (Rows1 T)) (Dom T A)) (Cdom T H)
abbrev Ep (A : V kC.ty → QF V) (H : V .ind → QF V) : QF V := ex fun T => Pc (rCU T) A H
section
variable {T U : V kC.ty → V .ind → QF V} {A B : V kC.ty → QF V} {H K : V .ind → QF V}
theorem pc_same (h : FollowsFrom S e (Pc T A H)) (t : FollowsFrom S e (Eqv2 T U)) (a : FollowsFrom S e (Eqv A B)) (b : FollowsFrom S e (Eqv H K)) : FollowsFrom S e (Pc U B K) := by
  refine .and_i (.and_i (.and_i ?_ ?_) ?_) ?_
  · take y x x' u u'
    exact (((h.l.l.l.at_ y).at_ x).at_ x').mp (((t.at_ x).at_ y).back u) |>.mp (((t.at_ x').at_ y).back u')
  · take κ u
    name x v := u
    refine (h.l.l.r.at_ κ).mp (.ex_i x (.and_i ?_ ?_))
    · name y w := v.l
      exact .ex_i y (((t.at_ x).at_ y).back w)
    · take y
      refine .iff_i ?_ ?_
      · take w
        exact ((t.at_ x).at_ y).back ((v.r.at_ y).to w)
      · take w
        exact (v.r.at_ y).back (((t.at_ x).at_ y).to w)
  · take x
    refine .iff_i ?_ ?_
    · take u
      name y k := (h.l.r.at_ x).to ((a.at_ x).back u)
      exact .ex_i y (((t.at_ x).at_ y).to k)
    · take u
      name y k := u
      exact (a.at_ x).to ((h.l.r.at_ x).back (.ex_i y (((t.at_ x).at_ y).back k)))
  · take y
    refine .iff_i ?_ ?_
    · take u
      name x k := (h.r.at_ y).to ((b.at_ y).back u)
      exact .ex_i x (((t.at_ x).at_ y).to k)
    · take u
      name x k := u
      exact (b.at_ y).to ((h.r.at_ y).back (.ex_i x (((t.at_ x).at_ y).back k)))
/-- For the classes correlated their images are put. -/
theorem pc_into {J : V kC.ty → V kC.ty → QF V} (j : FollowsFrom S e (Image eC eC J)) (h : FollowsFrom S e (Pc T A H)) (t : FollowsFrom S e (MindsL eC T)) : FollowsFrom S e (Pc (fun y z => ex fun x => QF.and (J x y) (T x z)) (Img J A) H) := by
  refine .and_i (.and_i (.and_i ?_ ?_) ?_) ?_
  · take z y y' u u'
    name x k := u
    name x' k' := u'
    exact image_one j k.l (image_same j ((((h.l.l.l.at_ z).at_ x').at_ x).mp k'.r |>.mp k.r) k'.l)
  · take κ u
    name y v := u
    name z w := v.l
    name x k := w
    -- what y has the new relation to is what x has T to
    refine (h.l.l.r.at_ κ).mp (.ex_i x (.and_i (.ex_i z k.r) ?_))
    take z'
    refine .iff_i ?_ ?_
    · take q
      name x' k' := (v.r.at_ z').to q
      exact (((t.at_ x').at_ x).at_ z').mp (of_one j k'.l k.l) |>.mp k'.r
    · take q
      exact (v.r.at_ z').back (.ex_i x (.and_i k.l q))
  · take y
    refine .iff_i ?_ ?_
    · take u
      name x k := u
      name z o := (h.l.r.at_ x).to k.r
      exact .ex_i z (.ex_i x (.and_i k.l o))
    · take u
      name z k := u
      name x o := k
      exact .ex_i x (.and_i o.l ((h.l.r.at_ x).back (.ex_i z o.r)))
  · take z
    refine .iff_i ?_ ?_
    · take u
      name x k := (h.r.at_ z).to u
      name y o := image j x
      exact .ex_i y (.ex_i x (.and_i o k))
    · take u
      name y k := u
      name x o := k
      exact (h.r.at_ z).back (.ex_i x o.r)
end
theorem ep_same {A B : V kC.ty → QF V} {H K : V .ind → QF V} (h : FollowsFrom S e (Ep A H)) (a : FollowsFrom S e (Eqv A B)) (b : FollowsFrom S e (Eqv H K)) : FollowsFrom S e (Ep B K) := by
  name T t := h
  exact .ex_i T (pc_same t (.of (q11_11 fun _ _ => iff_refl' _)) a b)
/-! ## Sorting -/
section
variable (o : V .ind) (A : V kC.ty → QF V)
abbrev nin (x : V kC.ty) : QF V := ex fun w => QF.and (nC x w) (A w)
/-- of x and its complement only the one with b is in A -/
abbrev bad (x : V kC.ty) : QF V := .or (QF.and (.neg (bC o x)) (QF.and (.neg (A x)) (nin A x))) (QF.and (bC o x) (QF.and (A x) (.neg (nin A x))))
/-- y is x, or, for a bad x, its complement -/
abbrev sw (x y : V kC.ty) : QF V := .or (QF.and (bad o A x) (nC x y)) (QF.and (.neg (bad o A x)) (eC x y))
end
theorem nC_sym {x y : V kC.ty} (h : FollowsFrom S e (nC x y)) : FollowsFrom S e (nC y x) := by
  have l (a b : QF V) : QThm S (imp (iff (.neg a) b) (iff (.neg b) a)) := byLogic% 1000
  take t
  exact .use (l _ _) (h.at_ t)
theorem eC_sym {x y : V kC.ty} (h : FollowsFrom S e (eC x y)) : FollowsFrom S e (eC y x) := eqv_symm (A := .app1 x) (B := .app1 y) h
theorem eC_trans {x y z : V kC.ty} (h : FollowsFrom S e (eC x y)) (k : FollowsFrom S e (eC y z)) : FollowsFrom S e (eC x z) := eqv_trans (A := .app1 x) (B := .app1 y) (C := .app1 z) h k
/-- the complement of what is the same, and what has the same complement -/
theorem nC_left {x x' y : V kC.ty} (h : FollowsFrom S e (nC x y)) (i : FollowsFrom S e (eC x x')) : FollowsFrom S e (nC x' y) := by
  take t
  exact .mp (.use (n_left _ _ _) (i.at_ t)) (h.at_ t)
theorem nC_right {x y y' : V kC.ty} (h : FollowsFrom S e (nC x y)) (i : FollowsFrom S e (eC y y')) : FollowsFrom S e (nC x y') := by
  take t
  exact .mp (.use (n_right _ _ _) (i.at_ t)) (h.at_ t)
theorem nC_one {x y y' : V kC.ty} (h : FollowsFrom S e (nC x y)) (k : FollowsFrom S e (nC x y')) : FollowsFrom S e (eC y y') := by
  take t
  exact .mp (.use (n_one _ _ _) (h.at_ t)) (k.at_ t)
section
variable {o : V .ind} {A : V kC.ty → QF V}
theorem b_other {x y : V kC.ty} (h : FollowsFrom S e (nC x y)) (k : FollowsFrom S e (bC o x)) : FollowsFrom S e (.neg (bC o y)) := ((((FollowsFrom.of (bC_other o)).at_ y).at_ x).mp (nC_sym h)).to k
theorem b_other' {x y : V kC.ty} (h : FollowsFrom S e (nC x y)) (k : FollowsFrom S e (.neg (bC o x))) : FollowsFrom S e (bC o y) := ((((FollowsFrom.of (bC_other o)).at_ x).at_ y).mp h).back k
theorem b_same {x y : V kC.ty} (h : FollowsFrom S e (eC x y)) (k : FollowsFrom S e (bC o x)) : FollowsFrom S e (bC o y) := (h.at_ o).to k
theorem b_same' {x y : V kC.ty} (h : FollowsFrom S e (eC x y)) (k : FollowsFrom S e (.neg (bC o x))) : FollowsFrom S e (.neg (bC o y)) := by
  take u
  exact .no k ((h.at_ o).back u)
variable (a : QThm S (Minds eC A))
include a
theorem in_same {x y : V kC.ty} (h : FollowsFrom S e (eC x y)) (k : FollowsFrom S e (A x)) : FollowsFrom S e (A y) := (((FollowsFrom.of a).at_ x).at_ y).mp h |>.mp k
omit a in
theorem nin_i {x y : V kC.ty} (h : FollowsFrom S e (nC x y)) (k : FollowsFrom S e (A y)) : FollowsFrom S e (nin A x) := .ex_i y (.and_i h k)
theorem nin_e {x y : V kC.ty} (h : FollowsFrom S e (nC x y)) (k : FollowsFrom S e (nin A x)) : FollowsFrom S e (A y) := by
  name w k := k
  exact in_same a (nC_one k.l h) k.r
omit a in
theorem nin_same {x y : V kC.ty} (h : FollowsFrom S e (eC x y)) (k : FollowsFrom S e (nin A x)) : FollowsFrom S e (nin A y) := by
  name w k := k
  exact .ex_i w (.and_i (nC_left k.l h) k.r)
theorem not_in_same {x y : V kC.ty} (h : FollowsFrom S e (eC x y)) (k : FollowsFrom S e (.neg (A x))) : FollowsFrom S e (.neg (A y)) := by
  take u
  exact .no k (in_same a (eC_sym h) u)
omit a in
theorem not_nin_same {x y : V kC.ty} (h : FollowsFrom S e (eC x y)) (k : FollowsFrom S e (.neg (nin A x))) : FollowsFrom S e (.neg (nin A y)) := by
  take u
  exact .no k (nin_same (eC_sym h) u)
theorem bad_same {x y : V kC.ty} (h : FollowsFrom S e (eC x y)) (k : FollowsFrom S e (bad o A x)) : FollowsFrom S e (bad o A y) := by
  either k := k
  · exact .inl (.and_i (b_same' h k.l) (.and_i (not_in_same a h k.r.l) (nin_same h k.r.r)))
  · exact .inr (.and_i (b_same h k.l) (.and_i (in_same a h k.r.l) (not_nin_same h k.r.r)))
theorem bad_other {x y : V kC.ty} (h : FollowsFrom S e (nC x y)) (k : FollowsFrom S e (bad o A x)) : FollowsFrom S e (bad o A y) := by
  either k := k
  · refine .inr (.and_i (b_other' h k.l) (.and_i (nin_e a h k.r.r) ?_))
    take u
    exact .no k.r.l (nin_e a (nC_sym h) u)
  · refine .inl (.and_i (b_other h k.l) (.and_i ?_ (nin_i (nC_sym h) k.r.l)))
    take u
    exact .no k.r.r (nin_i h u)
theorem not_bad_same {x y : V kC.ty} (h : FollowsFrom S e (eC x y)) (k : FollowsFrom S e (.neg (bad o A x))) : FollowsFrom S e (.neg (bad o A y)) := by
  take u
  exact .no k (bad_same a (eC_sym h) u)
theorem not_bad_other {x y : V kC.ty} (h : FollowsFrom S e (nC x y)) (k : FollowsFrom S e (.neg (bad o A x))) : FollowsFrom S e (.neg (bad o A y)) := by
  take u
  exact .no k (bad_other a (nC_sym h) u)
theorem sw_sym {x y : V kC.ty} (h : FollowsFrom S e (sw o A x y)) : FollowsFrom S e (sw o A y x) := by
  either h := h
  · exact .inl (.and_i (bad_other a h.r h.l) (nC_sym h.r))
  · exact .inr (.and_i (not_bad_same a h.r h.l) (eC_sym h.r))
omit a in
theorem sw_one {x y y' : V kC.ty} (h : FollowsFrom S e (sw o A x y)) (k : FollowsFrom S e (sw o A x y')) : FollowsFrom S e (eC y y') := by
  either h := h
  · either k := k
    · exact nC_one h.r k.r
    · exact .no k.l h.l
  · either k := k
    · exact .no h.l k.l
    · exact eC_trans (eC_sym h.r) k.r
omit a in
theorem sw_right {x y y' : V kC.ty} (h : FollowsFrom S e (eC y y')) (k : FollowsFrom S e (sw o A x y)) : FollowsFrom S e (sw o A x y') := by
  either k := k
  · exact .inl (.and_i k.l (nC_right k.r h))
  · exact .inr (.and_i k.l (eC_trans k.r h))
variable (hS : Presupposes .presupposed S)
include hS
theorem sw_image : QThm S (Image eC eC (sw o A)) := by
  refine FollowsFrom.done (.and_i (.and_i (.and_i (.and_i ?_ ?_) ?_) ?_) ?_)
  · take x
    either h := FollowsFrom.em (bad o A x)
    · name w k := .of (granted% hS kC fun t => .neg (.app1 x t))
      exact .ex_i w (.inl (.and_i h k))
    · exact .ex_i x (.inr (.and_i h (.of (q10_11 fun _ => iff_refl' _))))
  · take x y y' h k
    exact sw_one h k
  · take x x' y h k
    exact sw_one (sw_sym a h) (sw_sym a k)
  · take x x' y h k
    exact sw_sym a (sw_right h (sw_sym a k))
  · take x y y' h k
    exact sw_right h k
/-- Exchanged twice, all is as it was. -/
theorem sorted_twice : QThm S (Eqv (Img (sw o A) (Img (sw o A) A)) A) := by
  refine FollowsFrom.done ?_
  take x
  refine .iff_i ?_ ?_
  · take u
    name y u := u
    name z v := u.r
    exact in_same a (sw_one (sw_sym a v.l) u.l) v.r
  · take u
    name y k := image (.of (sw_image (o := o) a hS)) x
    exact .ex_i y (.and_i (sw_sym a k) (.ex_i x (.and_i k u)))
omit hS
/-- No x has b and is in the sorted class without its complement. -/
theorem sorted {x y : V kC.ty} (b : FollowsFrom S e (bC o x)) (h : FollowsFrom S e (Img (sw o A) A x)) (n : FollowsFrom S e (nC x y)) : FollowsFrom S e (Img (sw o A) A y) := by
  name z u := h
  either k := u.l
  · either l := k.l
    · exact .no l.r.l u.r
    · exact .no (b_other k.r l.l) b
  · claim m : A y
    · either q := FollowsFrom.em (nin A x)
      · exact nin_e a n q
      · exact .no (not_bad_same a k.r k.l) (.inr (.and_i b (.and_i (in_same a k.r u.r) q)))
    exact .ex_i y (.and_i (.inr (.and_i (not_bad_other a n (not_bad_same a k.r k.l)) (.of (q10_11 fun _ => iff_refl' _)))) m)
end
theorem img_same {σ τ : Ty} (J : V σ → V τ → QF V) {A B : V σ → QF V} (h : FollowsFrom S e (Eqv A B)) : FollowsFrom S e (Eqv (Img J A) (Img J B)) := by
  take y
  refine .iff_i ?_ ?_
  · take u
    name x u := u
    exact .ex_i x (.and_i u.l ((h.at_ x).to u.r))
  · take u
    name x u := u
    exact .ex_i x (.and_i u.l ((h.at_ x).back u.r))
/-- The classes similar to H are those that are so when sorted. -/
theorem ep_sorted (hS : Presupposes .presupposed S) (o : V .ind) (A : V (Arg.cls kC).ty) (D : V (Arg.cls kC).ty) (d : FollowsFrom S e (Eqv (Img (sw o (mC A)) (mC A)) (mC D))) (H : V .ind → QF V) : FollowsFrom S e (iff (Ep (mC D) H) (Ep (mC A) H)) := by
  have g (T : V (Arg.rel kC kI).ty) : QThm S (ex fun U => Eqv2 (fun y t => ex fun x => QF.and (sw o (mC A) x y) (rCU T x t)) (rCU U)) := granted% hS (.rel kC kI) fun y t => ex fun x => QF.and (sw o (mC A) x y) (rCU T x t)
  have m (T : V (Arg.rel kC kI).ty) : QThm S (MindsL eC (rCU T)) := q11_11 fun x x' => q10_11 fun y => QThm.mp (AnyKind.app2_un1 (S := S) (k := kC) (m := kI) T x x' y) (byLogic% 500)
  refine .iff_i ?_ ?_
  · take u
    name T t := u
    name U k := FollowsFrom.of (g T)
    refine .ex_i U (pc_same (pc_into (.of (sw_image (mC_minds A) hS)) t (.of (m T))) k ?_ (.of (q10_11 fun _ => iff_refl' _)))
    exact eqv_trans (img_same _ (eqv_symm d)) (.of (sorted_twice (mC_minds A) hS))
  · take u
    name T t := u
    name U k := FollowsFrom.of (g T)
    exact .ex_i U (pc_same (pc_into (.of (sw_image (mC_minds A) hS)) t (.of (m T))) k d (.of (q10_11 fun _ => iff_refl' _)))
/-! ## Marking -/
section
/-- x is y or its complement -/
abbrev pr (x y : V kC.ty) : QF V := .or (eC x y) (nC x y)
abbrev zf (o : V .ind) (D : V kC.ty → QF V) (H : V kC.ty) (x : V kC.ty) : QF V := .or (QF.and (pr x H) (bC o x)) (QF.and (.neg (pr x H)) (D x))
abbrev mark (o : V .ind) (Z : V kC.ty → QF V) (y : V kC.ty) : QF V := .all fun x => imp (pr x y) (iff (Z x) (bC o x))
/-- something is in q: so letters say which of the cases there is -/
abbrev ne (q : V kC.ty) : QF V := ex fun t => .app1 q t
abbrev dec (o : V .ind) (q₀ q₁ : V kC.ty) (Z : V kC.ty → QF V) (y x : V kC.ty) : QF V := .or (QF.and (pr x y) (.or (QF.and (.neg (bC o x)) (ne q₀)) (QF.and (bC o x) (ne q₁)))) (QF.and (.neg (pr x y)) (Z x))
abbrev Kc (o : V .ind) (q₀ q₁ q₂ : V kC.ty) (Z : V kC.ty → QF V) : QF V :=
  ex fun y : V kC.ty => ex fun T => QF.and (QF.and (mark o Z y) (iff (bC o y) (ne q₂))) (Pc (rCU T) (dec o q₀ q₁ Z y) (.app1 y))
/-- which case there is -/
abbrev cond (o : V .ind) (q₀ q₁ q₂ : V kC.ty) (D : V kC.ty → QF V) (H : V kC.ty) : QF V :=
  QF.and (QF.and (.all fun x => imp (pr x H) (imp (.neg (bC o x)) (iff (D x) (ne q₀)))) (.all fun x => imp (pr x H) (imp (bC o x) (iff (D x) (ne q₁))))) (iff (bC o H) (ne q₂))
end
theorem pr_sym {x y : V kC.ty} (h : FollowsFrom S e (pr x y)) : FollowsFrom S e (pr y x) := by
  either h := h
  · exact .inl (eC_sym h)
  · exact .inr (nC_sym h)
theorem pr_trans {x y z : V kC.ty} (h : FollowsFrom S e (pr x y)) (k : FollowsFrom S e (pr y z)) : FollowsFrom S e (pr x z) := by
  either h := h
  · either k := k
    · exact .inl (eC_trans h k)
    · exact .inr (nC_left k (eC_sym h))
  · either k := k
    · exact .inr (nC_right h k)
    · exact .inl (nC_one (nC_sym h) k)
section
variable {o : V .ind} {q₀ q₁ q₂ : V kC.ty} {D Z : V (Arg.cls kC).ty} {H : V kC.ty}
/-- what is found from the marked class is D -/
theorem dec_is (z : FollowsFrom S e (Eqv (zf o (mC D) H) (mC Z))) (c : FollowsFrom S e (cond o q₀ q₁ q₂ (mC D) H)) {y : V kC.ty} (i : FollowsFrom S e (eC y H)) : FollowsFrom S e (Eqv (dec o q₀ q₁ (mC Z) y) (mC D)) := by
  take x
  refine .iff_i ?_ ?_
  · take u
    either u := u
    · have p := pr_trans u.l (.inl i)
      either v := u.r
      · exact (((c.l.l.at_ x).mp p).mp v.l).back v.r
      · exact (((c.l.r.at_ x).mp p).mp v.l).back v.r
    · either v := (z.at_ x).back u.r
      · exact .no u.l (pr_trans v.l (.inl (eC_sym i)))
      · exact v.r
  · take u
    either p := FollowsFrom.em (pr x y)
    · refine .inl (.and_i p ?_)
      have p := pr_trans p (.inl i)
      either b := FollowsFrom.em (bC o x)
      · exact .inr (.and_i b ((((c.l.r.at_ x).mp p).mp b).to u))
      · exact .inl (.and_i b ((((c.l.l.at_ x).mp p).mp b).to u))
    · refine .inr (.and_i p ((z.at_ x).to (.inr (.and_i ?_ u))))
      take v
      exact .no p (pr_trans v (.inl (eC_sym i)))
abbrev Sorted (o : V .ind) (D : V kC.ty → QF V) : QF V := .all fun x => .all fun y => imp (bC o x) (imp (D x) (imp (nC x y) (D y)))
theorem marked (hS : Presupposes .presupposed S) (s : FollowsFrom S e (Sorted o (mC D))) (z : FollowsFrom S e (Eqv (zf o (mC D) H) (mC Z))) {y : V kC.ty} (m : FollowsFrom S e (mark o (mC Z) y)) : FollowsFrom S e (pr y H) := by
  either p := FollowsFrom.em (pr y H)
  · exact p
  · -- one of y and its complement, x, has b; the other, w, has not
    have k {e : QF V} {x w : V kC.ty} (s : FollowsFrom S e (Sorted o (mC D))) (z : FollowsFrom S e (Eqv (zf o (mC D) H) (mC Z))) (m : FollowsFrom S e (mark o (mC Z) y)) (p : FollowsFrom S e (.neg (pr y H)))
        (h : FollowsFrom S e (pr x y)) (n : FollowsFrom S e (nC x w)) (b : FollowsFrom S e (bC o x)) : FollowsFrom S e (pr y H) := by
      either v := (z.at_ x).back (((m.at_ x).mp h).back b)
      · exact .no p (pr_trans (pr_sym h) v.l)
      · have d := (((s.at_ x).at_ w).mp b).mp v.r |>.mp n
        have q := pr_trans (.inr (nC_sym n)) h
        refine .no (b_other n b) (((m.at_ w).mp q).to ((z.at_ w).to (.inr (.and_i ?_ d))))
        take u
        exact .no p (pr_trans (pr_sym q) u)
    name w n := .of (granted% hS kC fun t => .neg (.app1 y t))
    either b := FollowsFrom.em (bC o y)
    · exact k s z m p (.inl (.of (q10_11 fun _ => iff_refl' _))) n b
    · exact k s z m p (.inr (nC_sym n)) (nC_sym n) (b_other' n b)
/-- In each case, what is asked of the marked class is that D is similar to H. -/
theorem decoded (hS : Presupposes .presupposed S) (s : FollowsFrom S e (Sorted o (mC D))) (z : FollowsFrom S e (Eqv (zf o (mC D) H) (mC Z))) (c : FollowsFrom S e (cond o q₀ q₁ q₂ (mC D) H)) :
    FollowsFrom S e (iff (Kc o q₀ q₁ q₂ (mC Z)) (Ep (mC D) (.app1 H))) := by
  refine .iff_i ?_ ?_
  · take u
    name y u := u
    name T u := u
    claim i : eC y H
    · either p := marked hS s z u.l.l
      · exact p
      · either b := FollowsFrom.em (bC o y)
        · exact .no (b_other p b) (c.r.back (u.l.r.to b))
        · exact .no b (u.l.r.back (c.r.to (b_other' p b)))
    exact .ex_i T (pc_same u.r (.of (q11_11 fun _ _ => iff_refl' _)) (dec_is z c i) i)
  · take u
    name T t := u
    refine .ex_i H (.ex_i T (.and_i (.and_i ?_ c.r) (pc_same t (.of (q11_11 fun _ _ => iff_refl' _)) (eqv_symm (dec_is z c (.of (q10_11 fun _ => iff_refl' _)))) (.of (q10_11 fun _ => iff_refl' _)))))
    take x p
    refine .iff_i ?_ ?_
    · take v
      either v := (z.at_ x).back v
      · exact v.r
      · exact .no v.l p
    · take v
      exact (z.at_ x).to (.inl (.and_i p v))
end
end PM.WithoutRed.Code

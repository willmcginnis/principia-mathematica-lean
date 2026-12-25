import PM.WithoutRed.SimilarCoded
/-!
  "sm" is given on the third reading of "predicative" between classes of classes of individuals, between classes of relations of individuals, between a class of classes and a class of relations, and between a class of classes
  and a class of individuals (docs/REDUCIBILITY_MAP_RELATIONS.md). Between two classes of individuals it need not be given, in a calculus with functions of one and
  two arguments: PM/WithoutRed/SimilarNotGiven.lean.
-/
namespace PM.WithoutRed.Code
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev kI : Arg := .ind .ind
abbrev kC : Arg := .cls kI
abbrev kB : Arg := .rel kI kI
variable {V : Ty → Type} {S : Sys V} {e : QF V}
/-- letters for classes and relations, applied -/
abbrev mC (A : V (Arg.cls kC).ty) (x : V kC.ty) : QF V := Arg.app (.cls kC) A (Arg.app kC x)
abbrev rC (T : V (Arg.rel kC kC).ty) (x y : V kC.ty) : QF V := Arg.app (.rel kC kC) T (Arg.app kC x) (Arg.app kC y)
abbrev eC (x y : V kC.ty) : QF V := .all fun t => iff (.app1 x t) (.app1 y t)
abbrev nC (x y : V kC.ty) : QF V := .all fun t => iff (.neg (.app1 x t)) (.app1 y t)
abbrev rCB (T : V (Arg.rel kC kB).ty) (x : V kC.ty) (y : V kB.ty) : QF V := Arg.app (.rel kC kB) T (Arg.app kC x) (Arg.app kB y)
/-- the relation y holds of t and u when t is a member of the class x -/
abbrev jCB (x : V kC.ty) (y : V kB.ty) : QF V := .all fun t => .all fun u => iff (.app1 x t) (.app2 y t u)
abbrev mB (A : V (Arg.cls kB).ty) (x : V kB.ty) : QF V := Arg.app (.cls kB) A (Arg.app kB x)
abbrev rB (T : V (Arg.rel kB kB).ty) (x y : V kB.ty) : QF V := Arg.app (.rel kB kB) T (Arg.app kB x) (Arg.app kB y)
abbrev eB (x y : V kB.ty) : QF V := .all fun t => .all fun u => iff (.app2 x t u) (.app2 y t u)
abbrev nB (x y : V kB.ty) : QF V := .all fun t => .all fun u => iff (.neg (.app2 x t u)) (.app2 y t u)
theorem eC_ident : QThm S (Ident (eC (V := V))) := byLogic% 3000
theorem eB_ident : QThm S (Ident (eB (V := V))) := byLogic% 3000
theorem n_one (a b c : QF V) : QThm S (imp (iff (.neg a) b) (imp (iff (.neg a) c) (iff b c))) := byLogic% 1000
theorem n_two (a b c : QF V) : QThm S (imp (iff (.neg a) c) (imp (iff (.neg b) c) (iff a b))) := byLogic% 1000
theorem n_left (a b c : QF V) : QThm S (imp (iff a b) (imp (iff (.neg a) c) (iff (.neg b) c))) := byLogic% 1000
theorem n_right (a b c : QF V) : QThm S (imp (iff b c) (imp (iff (.neg a) b) (iff (.neg a) c))) := byLogic% 1000
theorem n_flip (a b : QF V) : QThm S (imp (iff (.neg a) b) (iff b (.neg a))) := byLogic% 1000
theorem flipped {κ : Ty} {φ ψ : V κ → QF V} (h : FollowsFrom S e (.all fun Z => iff (φ Z) (ψ Z))) : FollowsFrom S e (.all fun Z => iff (ψ Z) (φ Z)) := by
  take Z
  exact .iff_i (h.at_ Z).r (h.at_ Z).l
theorem flipped2 {κ κ' : Ty} {φ ψ : V κ → V κ' → QF V} (h : FollowsFrom S e (.all fun A => .all fun H => iff (φ A H) (ψ A H))) : FollowsFrom S e (.all fun A => .all fun H => iff (ψ A H) (φ A H)) := by
  take A H
  exact .iff_i ((h.at_ A).at_ H).r ((h.at_ A).at_ H).l
theorem chained2 {κ κ' : Ty} {φ ψ χ : V κ → V κ' → QF V} (h : FollowsFrom S e (.all fun A => .all fun H => iff (φ A H) (ψ A H))) (h' : ∀ A H, FollowsFrom S e (iff (ψ A H) (χ A H))) :
    FollowsFrom S e (.all fun A => .all fun H => iff (φ A H) (χ A H)) := by
  refine .all_i fun A => .all_i fun H => ?_
  have h1 := (h.at_ A).at_ H
  have h2 := h' A H
  refine .iff_i ?_ ?_
  · take u
    exact h2.to (h1.to u)
  · take u
    exact h1.back (h2.back u)
theorem ident_image {τ : Ty} {E : V τ → V τ → QF V} (i : QThm S (Ident E)) : QThm S (Image E E E) := by
  have i {e : QF V} : FollowsFrom S e (Ident E) := .of i
  refine FollowsFrom.done (.and_i (.and_i (.and_i (.and_i ?_ ?_) ?_) ?_) ?_)
  · take x
    exact .ex_i x (i.l.l.at_ x)
  · take x y y' h h'
    exact ((i.r.at_ y).at_ x).at_ y' |>.mp (((i.l.r.at_ x).at_ y).mp h) |>.mp h'
  · take x x' y h h'
    exact ((i.r.at_ x).at_ y).at_ x' |>.mp h |>.mp (((i.l.r.at_ x').at_ y).mp h')
  · take x x' y h h'
    exact ((i.r.at_ x').at_ x).at_ y |>.mp (((i.l.r.at_ x).at_ x').mp h) |>.mp h'
  · take x y y' h h'
    exact ((i.r.at_ x).at_ y).at_ y' |>.mp h' |>.mp h
theorem i_one (a b c : QF V) : QThm S (imp (iff a b) (imp (iff a c) (iff b c))) := byLogic% 1000
theorem i_two (a b c : QF V) : QThm S (imp (iff a c) (imp (iff b c) (iff a b))) := byLogic% 1000
theorem i_right (a b c : QF V) : QThm S (imp (iff b c) (imp (iff a b) (iff a c))) := byLogic% 1000
theorem i_flip (a b : QF V) : QThm S (imp (iff a b) (iff b a)) := byLogic% 1000
variable (hS : Presupposes .presupposed S)
include hS
theorem nC_image : QThm S (Image (eC (V := V)) eC nC) := by
  refine FollowsFrom.done (.and_i (.and_i (.and_i (.and_i (.of (q10_11 fun x => given% hS kC fun t => .neg (.app1 x t))) ?_) ?_) ?_) ?_)
  · take x y y' h h' t
    exact .mp (.use (n_one _ _ _) (h.at_ t)) (h'.at_ t)
  · take x x' y h h' t
    exact .mp (.use (n_two _ _ _) (h.at_ t)) (h'.at_ t)
  · take x x' y h h' t
    exact .mp (.use (n_left _ _ _) (h.at_ t)) (h'.at_ t)
  · take x y y' h h' t
    exact .mp (.use (n_right _ _ _) (h.at_ t)) (h'.at_ t)
theorem nB_image : QThm S (Image (eB (V := V)) eB nB) := by
  refine FollowsFrom.done (.and_i (.and_i (.and_i (.and_i (.of (q10_11 fun x => given% hS kB fun t u => .neg (.app2 x t u))) ?_) ?_) ?_) ?_)
  · take x y y' h h' t u
    exact .mp (.use (n_one _ _ _) ((h.at_ t).at_ u)) ((h'.at_ t).at_ u)
  · take x x' y h h' t u
    exact .mp (.use (n_two _ _ _) ((h.at_ t).at_ u)) ((h'.at_ t).at_ u)
  · take x x' y h h' t u
    exact .mp (.use (n_left _ _ _) ((h.at_ t).at_ u)) ((h'.at_ t).at_ u)
  · take x y y' h h' t u
    exact .mp (.use (n_right _ _ _) ((h.at_ t).at_ u)) ((h'.at_ t).at_ u)
omit hS in
theorem mC_minds (A : V (Arg.cls kC).ty) : QThm S (Minds eC (mC A)) := q11_11 fun x x' => QThm.mp (AnyKind.app_regards (S := S) (k := kC) A x x') (byLogic% 500)
omit hS in
theorem mB_minds (A : V (Arg.cls kB).ty) : QThm S (Minds eB (mB A)) := q11_11 fun x x' => QThm.mp (AnyKind.app_regards (S := S) (k := kB) A x x') (byLogic% 500)


theorem jCB_image : QThm S (Image (eC (V := V)) eB jCB) := by
  refine FollowsFrom.done (.and_i (.and_i (.and_i (.and_i (.of (q10_11 fun x => given% hS kB fun t _ => .app1 x t)) ?_) ?_) ?_) ?_)
  · take x y y' h h' t u
    exact .mp (.use (i_one _ _ _) ((h.at_ t).at_ u)) ((h'.at_ t).at_ u)
  · take x x' y h h' t
    exact .mp (.use (i_two _ _ _) ((h.at_ t).at_ t)) ((h'.at_ t).at_ t)
  · take x x' y h h' t u
    exact .mp (.use (i_one _ _ _) (h.at_ t)) ((h'.at_ t).at_ u)
  · take x y y' h h' t u
    exact .mp (.use (i_right _ _ _) ((h.at_ t).at_ u)) ((h'.at_ t).at_ u)
/-- o is a member of x; x holds of o and o -/
abbrev bC (o : V .ind) (x : V kC.ty) : QF V := .app1 x o
abbrev bB (o : V .ind) (x : V kB.ty) : QF V := .app2 x o o
omit hS in
theorem bC_minds (o : V .ind) : QThm S (Minds eC (bC o)) := by
  refine FollowsFrom.done ?_
  take x x' h
  exact .use (QL.t3_26 _ _) (h.at_ o)
omit hS in
theorem bC_other (o : V .ind) : QThm S (.all fun x => .all fun y => imp (nC x y) (iff (bC o y) (.neg (bC o x)))) := by
  refine FollowsFrom.done ?_
  take x y h
  exact .use (n_flip _ _) (h.at_ o)
omit hS in
theorem bB_minds (o : V .ind) : QThm S (Minds eB (bB o)) := by
  refine FollowsFrom.done ?_
  take x x' h
  exact .use (QL.t3_26 _ _) ((h.at_ o).at_ o)
omit hS in
theorem bB_other (o : V .ind) : QThm S (.all fun x => .all fun y => imp (nB x y) (iff (bB o y) (.neg (bB o x)))) := by
  refine FollowsFrom.done ?_
  take x y h
  exact .use (n_flip _ _) ((h.at_ o).at_ o)
/-! Where there is no individual, all classes are the same, and all relations. -/
omit hS in
theorem all_eC (h : FollowsFrom S e (.neg (ex fun _ : V .ind => T))) : FollowsFrom S e (.all fun x : V kC.ty => .all fun y : V kC.ty => eC x y) := by
  take x y t
  exact .no h (.ex_i t (.of T_thm))
omit hS in
theorem all_eB (h : FollowsFrom S e (.neg (ex fun _ : V .ind => T))) : FollowsFrom S e (.all fun x : V kB.ty => .all fun y : V kB.ty => eB x y) := by
  take x y t u
  exact .no h (.ex_i t (.of T_thm))
omit hS in
theorem all_same {σ τ ρ : Ty} {E : V σ → V σ → QF V} {F : V τ → V τ → QF V} {r : V ρ → V σ → V τ → QF V} {A : V σ → QF V} {H : V τ → QF V} (i : FollowsFrom S e (.all fun x => .all fun y => E x y))
    (j : FollowsFrom S e (.all fun x => .all fun y => F x y)) (g : QThm S (ex fun U => Eqv2 (fun x y => QF.and (A x) (H y)) (r U))) : FollowsFrom S e (iff (iff (ex A) (ex H)) (Er E F r A H)) := by
  refine .iff_i ?_ ?_
  · take u
    refine er_of (.and_i (.and_i (.and_i ?_ ?_) ?_) ?_) g
    · take y x x' v v'
      exact (i.at_ x).at_ x'
    · take x y y' v v'
      exact (j.at_ y).at_ y'
    · take x
      refine .iff_i ?_ ?_
      · take v
        name y v' := u.to (.ex_i x v)
        exact .ex_i y (.and_i v v')
      · take v
        name y v' := v
        exact v'.l
    · take y
      refine .iff_i ?_ ?_
      · take v
        name x v' := u.back (.ex_i y v)
        exact .ex_i x (.and_i v' v)
      · take v
        name x v' := v
        exact v'.r
  · take u
    name U w := u
    refine .iff_i ?_ ?_
    · take v
      name x v := v
      name y t := (domain w x).to v
      exact .ex_i y (right w t)
    · take v
      name y v := v
      name x t := (converseDomain w y).to v
      exact .ex_i x (left w t)

/-! ## Classes of classes and classes of classes -/
omit hS in
theorem rC_mindsL (T : V (Arg.rel kC kC).ty) : QThm S (MindsL eC (rC T)) := q11_11 fun x x' => q10_11 fun y => QThm.mp (AnyKind.app2_un1 (S := S) (k := kC) (m := kC) T x x' (Arg.app kC y)) (byLogic% 500)
omit hS in
theorem rC_mindsR (T : V (Arg.rel kC kC).ty) : QThm S (MindsL eC fun y x => rC T x y) := q11_11 fun y y' => q10_11 fun x => QThm.mp (AnyKind.app2_un2 (S := S) (k := kC) (l := kC) T (Arg.app kC x) y y') (byLogic% 500)
theorem kitCC : Kit S (mC (V := V)) mC rC eC eC nC nC eC where
  ident := eC_ident
  ident' := eC_ident
  minds := mC_minds
  minds' := mC_minds
  mindsL := rC_mindsL
  mindsR := rC_mindsR
  image := nC_image hS
  image' := nC_image hS
  imageJ := ident_image eC_ident
  sum T U := granted% hS (.rel kC kC) fun x y => .or (rC T x y) (rC U x y)
  via T := granted% hS (.rel kC kC) fun x y => ex fun w => QF.and (nC x w) (rC T w y)
  viaC T := granted% hS (.rel kC kC) fun x y => ex fun w => QF.and (nC w x) (rC T w y)
  via' T := granted% hS (.rel kC kC) fun x y => ex fun w => QF.and (nC y w) (rC T x w)
  viaC' T := granted% hS (.rel kC kC) fun x y => ex fun w => QF.and (nC w y) (rC T x w)
theorem halvesCC (o : V .ind) : Halves S (mC (V := V)) mC rC eC eC nC nC eC (bC o) (bC o) where
  minds := bC_minds o
  minds' := bC_minds o
  other := bC_other o
  other' := bC_other o
  same := by
    refine FollowsFrom.done ?_
    take x y h
    exact .use (i_flip _ _) (h.at_ o)
  lim T := granted% hS (.rel kC kC) fun x y => QF.and (rC T x y) (bC o x)
  rest T := granted% hS (.rel kC kC) fun x y => QF.and (rC T x y) (.neg (bC o x))
  lim' T := granted% hS (.rel kC kC) fun x y => QF.and (rC T x y) (bC o y)
  rest' T := granted% hS (.rel kC kC) fun x y => QF.and (rC T x y) (.neg (bC o y))
  reach T := granted% hS (.cls kC) fun y => ex fun x => QF.and (rC T x y) (bC o x)
  reach' T := granted% hS (.cls kC) fun x => ex fun y => QF.and (rC T x y) (bC o y)
  less H C := granted% hS (.cls kC) fun y => QF.and (mC H y) (.neg (mC C y))
  lessN A C := granted% hS (.cls kC) fun x => QF.and (QF.and (mC A x) (.neg (bC o x))) (.neg (mC C x))
  code A H := granted% hS (.cls kC) fun y => .or (Img eC (Rest (bC o) (mC A)) y) (QF.and (mC H y) (bC o y))
  img A := granted% hS (.cls kC) (Img nC (Half (bC o) (mC A)))
  imgN H := granted% hS (.cls kC) (Img nC (Rest (bC o) (mC H)))
/-- a letter for a relation between classes of the one and classes of the other, applied -/
abbrev sC (M : V (Arg.rel (.cls kC) (.cls kC)).ty) (A : V (Arg.cls kC).ty) (H : V (Arg.cls kC).ty) : QF V := Arg.app (.rel (.cls kC) (.cls kC)) M (Arg.app (.cls kC) A) (Arg.app (.cls kC) H)
/-- "sm" is given for them. -/
theorem similarCC : QThm S (ex fun M => .all fun A => .all fun H => iff (Er eC eC rC (mC A) (mC H)) (sC (V := V) M A H)) := by
  refine FollowsFrom.done ?_
  either o := FollowsFrom.em (ex fun _ : V .ind => T)
  · name i t := o
    have q := halvesCC hS i
    have k := kitCC (V := V) hS
    name K k1 := .of (granted% hS (.cls (.cls kC)) fun Z => Kf eC rC eC eC (bC i) (bC i) (mC Z))
    name M m1 := .of (granted% hS (.rel (.cls kC) (.cls kC)) fun A H => F1 mC mC eC (bC i) (bC i) (fun Z => Arg.app (.cls (.cls kC)) K (Arg.app (.cls kC) Z)) A H)
    name M' m1' := .of (granted% hS (.rel (.cls kC) (.cls kC)) fun A H => F1' mC nC (bC i) (sC M) A H)
    name M₂ m2 := .of (granted% hS (.rel (.cls kC) (.cls kC)) fun A H => F2 mC (bC i) (sC M) (sC M') A H)
    name M₃ m3 := .of (granted% hS (.rel (.cls kC) (.cls kC)) fun A H => F3 mC mC nC (bC i) (sC M₂) A H)
    have h1 := chained2 (flipped2 m1) (step1 k q (flipped k1))
    have h1' := chained2 (flipped2 m1') (step1' k q h1)
    have h2 := chained2 (flipped2 m2) (step2 k q h1 h1')
    exact .ex_i M₃ (flipped2 (chained2 (flipped2 m3) (step3 k q h2)))
  · -- there is no individual
    name M h := .of (granted% hS (.rel (.cls kC) (.cls kC)) fun A H => iff (ex (mC A)) (ex (mC H)))
    refine .ex_i M (flipped2 (chained2 (flipped2 h) fun A H => ?_))
    exact all_same (all_eC o) (all_eC o) (granted% hS (.rel kC kC) fun x y => QF.and (mC A x) (mC H y))

/-! ## Classes of relations and classes of relations -/
omit hS in
theorem rB_mindsL (T : V (Arg.rel kB kB).ty) : QThm S (MindsL eB (rB T)) := q11_11 fun x x' => q10_11 fun y => QThm.mp (AnyKind.app2_un1 (S := S) (k := kB) (m := kB) T x x' (Arg.app kB y)) (byLogic% 500)
omit hS in
theorem rB_mindsR (T : V (Arg.rel kB kB).ty) : QThm S (MindsL eB fun y x => rB T x y) := q11_11 fun y y' => q10_11 fun x => QThm.mp (AnyKind.app2_un2 (S := S) (k := kB) (l := kB) T (Arg.app kB x) y y') (byLogic% 500)
theorem kitBB : Kit S (mB (V := V)) mB rB eB eB nB nB eB where
  ident := eB_ident
  ident' := eB_ident
  minds := mB_minds
  minds' := mB_minds
  mindsL := rB_mindsL
  mindsR := rB_mindsR
  image := nB_image hS
  image' := nB_image hS
  imageJ := ident_image eB_ident
  sum T U := granted% hS (.rel kB kB) fun x y => .or (rB T x y) (rB U x y)
  via T := granted% hS (.rel kB kB) fun x y => ex fun w => QF.and (nB x w) (rB T w y)
  viaC T := granted% hS (.rel kB kB) fun x y => ex fun w => QF.and (nB w x) (rB T w y)
  via' T := granted% hS (.rel kB kB) fun x y => ex fun w => QF.and (nB y w) (rB T x w)
  viaC' T := granted% hS (.rel kB kB) fun x y => ex fun w => QF.and (nB w y) (rB T x w)
theorem halvesBB (o : V .ind) : Halves S (mB (V := V)) mB rB eB eB nB nB eB (bB o) (bB o) where
  minds := bB_minds o
  minds' := bB_minds o
  other := bB_other o
  other' := bB_other o
  same := by
    refine FollowsFrom.done ?_
    take x y h
    exact .use (i_flip _ _) ((h.at_ o).at_ o)
  lim T := granted% hS (.rel kB kB) fun x y => QF.and (rB T x y) (bB o x)
  rest T := granted% hS (.rel kB kB) fun x y => QF.and (rB T x y) (.neg (bB o x))
  lim' T := granted% hS (.rel kB kB) fun x y => QF.and (rB T x y) (bB o y)
  rest' T := granted% hS (.rel kB kB) fun x y => QF.and (rB T x y) (.neg (bB o y))
  reach T := granted% hS (.cls kB) fun y => ex fun x => QF.and (rB T x y) (bB o x)
  reach' T := granted% hS (.cls kB) fun x => ex fun y => QF.and (rB T x y) (bB o y)
  less H C := granted% hS (.cls kB) fun y => QF.and (mB H y) (.neg (mB C y))
  lessN A C := granted% hS (.cls kB) fun x => QF.and (QF.and (mB A x) (.neg (bB o x))) (.neg (mB C x))
  code A H := granted% hS (.cls kB) fun y => .or (Img eB (Rest (bB o) (mB A)) y) (QF.and (mB H y) (bB o y))
  img A := granted% hS (.cls kB) (Img nB (Half (bB o) (mB A)))
  imgN H := granted% hS (.cls kB) (Img nB (Rest (bB o) (mB H)))
/-- a letter for a relation between classes of the one and classes of the other, applied -/
abbrev sB (M : V (Arg.rel (.cls kB) (.cls kB)).ty) (A : V (Arg.cls kB).ty) (H : V (Arg.cls kB).ty) : QF V := Arg.app (.rel (.cls kB) (.cls kB)) M (Arg.app (.cls kB) A) (Arg.app (.cls kB) H)
/-- "sm" is given for them. -/
theorem similarBB : QThm S (ex fun M => .all fun A => .all fun H => iff (Er eB eB rB (mB A) (mB H)) (sB (V := V) M A H)) := by
  refine FollowsFrom.done ?_
  either o := FollowsFrom.em (ex fun _ : V .ind => T)
  · name i t := o
    have q := halvesBB hS i
    have k := kitBB (V := V) hS
    name K k1 := .of (granted% hS (.cls (.cls kB)) fun Z => Kf eB rB eB eB (bB i) (bB i) (mB Z))
    name M m1 := .of (granted% hS (.rel (.cls kB) (.cls kB)) fun A H => F1 mB mB eB (bB i) (bB i) (fun Z => Arg.app (.cls (.cls kB)) K (Arg.app (.cls kB) Z)) A H)
    name M' m1' := .of (granted% hS (.rel (.cls kB) (.cls kB)) fun A H => F1' mB nB (bB i) (sB M) A H)
    name M₂ m2 := .of (granted% hS (.rel (.cls kB) (.cls kB)) fun A H => F2 mB (bB i) (sB M) (sB M') A H)
    name M₃ m3 := .of (granted% hS (.rel (.cls kB) (.cls kB)) fun A H => F3 mB mB nB (bB i) (sB M₂) A H)
    have h1 := chained2 (flipped2 m1) (step1 k q (flipped k1))
    have h1' := chained2 (flipped2 m1') (step1' k q h1)
    have h2 := chained2 (flipped2 m2) (step2 k q h1 h1')
    exact .ex_i M₃ (flipped2 (chained2 (flipped2 m3) (step3 k q h2)))
  · -- there is no individual
    name M h := .of (granted% hS (.rel (.cls kB) (.cls kB)) fun A H => iff (ex (mB A)) (ex (mB H)))
    refine .ex_i M (flipped2 (chained2 (flipped2 h) fun A H => ?_))
    exact all_same (all_eB o) (all_eB o) (granted% hS (.rel kB kB) fun x y => QF.and (mB A x) (mB H y))

/-! ## Classes of classes and classes of relations -/
omit hS in
theorem rCB_mindsL (T : V (Arg.rel kC kB).ty) : QThm S (MindsL eC (rCB T)) := q11_11 fun x x' => q10_11 fun y => QThm.mp (AnyKind.app2_un1 (S := S) (k := kC) (m := kB) T x x' (Arg.app kB y)) (byLogic% 500)
omit hS in
theorem rCB_mindsR (T : V (Arg.rel kC kB).ty) : QThm S (MindsL eB fun y x => rCB T x y) := q11_11 fun y y' => q10_11 fun x => QThm.mp (AnyKind.app2_un2 (S := S) (k := kC) (l := kB) T (Arg.app kC x) y y') (byLogic% 500)
theorem kitCB : Kit S (mC (V := V)) mB rCB eC eB nC nB jCB where
  ident := eC_ident
  ident' := eB_ident
  minds := mC_minds
  minds' := mB_minds
  mindsL := rCB_mindsL
  mindsR := rCB_mindsR
  image := nC_image hS
  image' := nB_image hS
  imageJ := jCB_image hS
  sum T U := granted% hS (.rel kC kB) fun x y => .or (rCB T x y) (rCB U x y)
  via T := granted% hS (.rel kC kB) fun x y => ex fun w => QF.and (nC x w) (rCB T w y)
  viaC T := granted% hS (.rel kC kB) fun x y => ex fun w => QF.and (nC w x) (rCB T w y)
  via' T := granted% hS (.rel kC kB) fun x y => ex fun w => QF.and (nB y w) (rCB T x w)
  viaC' T := granted% hS (.rel kC kB) fun x y => ex fun w => QF.and (nB w y) (rCB T x w)
theorem halvesCB (o : V .ind) : Halves S (mC (V := V)) mB rCB eC eB nC nB jCB (bC o) (bB o) where
  minds := bC_minds o
  minds' := bB_minds o
  other := bC_other o
  other' := bB_other o
  same := by
    refine FollowsFrom.done ?_
    take x y h
    exact .use (i_flip _ _) ((h.at_ o).at_ o)
  lim T := granted% hS (.rel kC kB) fun x y => QF.and (rCB T x y) (bC o x)
  rest T := granted% hS (.rel kC kB) fun x y => QF.and (rCB T x y) (.neg (bC o x))
  lim' T := granted% hS (.rel kC kB) fun x y => QF.and (rCB T x y) (bB o y)
  rest' T := granted% hS (.rel kC kB) fun x y => QF.and (rCB T x y) (.neg (bB o y))
  reach T := granted% hS (.cls kB) fun y => ex fun x => QF.and (rCB T x y) (bC o x)
  reach' T := granted% hS (.cls kC) fun x => ex fun y => QF.and (rCB T x y) (bB o y)
  less H C := granted% hS (.cls kB) fun y => QF.and (mB H y) (.neg (mB C y))
  lessN A C := granted% hS (.cls kC) fun x => QF.and (QF.and (mC A x) (.neg (bC o x))) (.neg (mC C x))
  code A H := granted% hS (.cls kB) fun y => .or (Img jCB (Rest (bC o) (mC A)) y) (QF.and (mB H y) (bB o y))
  img A := granted% hS (.cls kC) (Img nC (Half (bC o) (mC A)))
  imgN H := granted% hS (.cls kB) (Img nB (Rest (bB o) (mB H)))
/-- a letter for a relation between classes of the one and classes of the other, applied -/
abbrev sCB (M : V (Arg.rel (.cls kC) (.cls kB)).ty) (A : V (Arg.cls kC).ty) (H : V (Arg.cls kB).ty) : QF V := Arg.app (.rel (.cls kC) (.cls kB)) M (Arg.app (.cls kC) A) (Arg.app (.cls kB) H)
/-- "sm" is given for them. -/
theorem similarCB : QThm S (ex fun M => .all fun A => .all fun H => iff (Er eC eB rCB (mC A) (mB H)) (sCB (V := V) M A H)) := by
  refine FollowsFrom.done ?_
  either o := FollowsFrom.em (ex fun _ : V .ind => T)
  · name i t := o
    have q := halvesCB hS i
    have k := kitCB (V := V) hS
    name K k1 := .of (granted% hS (.cls (.cls kB)) fun Z => Kf jCB rCB eC eB (bC i) (bB i) (mB Z))
    name M m1 := .of (granted% hS (.rel (.cls kC) (.cls kB)) fun A H => F1 mC mB jCB (bC i) (bB i) (fun Z => Arg.app (.cls (.cls kB)) K (Arg.app (.cls kB) Z)) A H)
    name M' m1' := .of (granted% hS (.rel (.cls kC) (.cls kB)) fun A H => F1' mB nB (bB i) (sCB M) A H)
    name M₂ m2 := .of (granted% hS (.rel (.cls kC) (.cls kB)) fun A H => F2 mC (bC i) (sCB M) (sCB M') A H)
    name M₃ m3 := .of (granted% hS (.rel (.cls kC) (.cls kB)) fun A H => F3 mC mB nC (bC i) (sCB M₂) A H)
    have h1 := chained2 (flipped2 m1) (step1 k q (flipped k1))
    have h1' := chained2 (flipped2 m1') (step1' k q h1)
    have h2 := chained2 (flipped2 m2) (step2 k q h1 h1')
    exact .ex_i M₃ (flipped2 (chained2 (flipped2 m3) (step3 k q h2)))
  · -- there is no individual
    name M h := .of (granted% hS (.rel (.cls kC) (.cls kB)) fun A H => iff (ex (mC A)) (ex (mB H)))
    refine .ex_i M (flipped2 (chained2 (flipped2 h) fun A H => ?_))
    exact all_same (all_eC o) (all_eB o) (granted% hS (.rel kC kB) fun x y => QF.and (mC A x) (mB H y))
end PM.WithoutRed.Code

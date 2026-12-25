import PM.WithoutRed.SimilarSteps
/-!
  "sm" between classes of things x and classes of things y, where the x and the y are classes or relations of individuals, is given on the third reading of "predicative" (docs/REDUCIBILITY_MAP_RELATIONS.md):
  the argument, for types of which a few facts are supposed (`Kit`, `Halves`). PM/WithoutRed/SimilarGiven.lean supplies these.

  A function of two classes A and H of such things may not have an apparent correlator, on the wording of page 57 of the Introduction: A and H do not presuppose relations between their members. But a function of
  one class Z may, if it has an idle argument that is such a relation. So A and H are coded in one class. J x y puts for each x a y, one for one (identity, if the types are the same; the relation that holds of t and u
  when t is a member of x, if y is a relation). Let o be an individual, let b x say that o is a member of x (or that x holds of o and o), and let N x w say that w is the complement of x; so of x and its complement one has b
  and the other has not. `K Z` says that those x without b whose y is in Z are similar to those members of Z that have b. Then:
  `F1`: the part of A without b is similar to the part of H with b; the class Z is the sum of the two parts;
  `F1'`: the part of A without b is similar to the part of H without b; for the latter its image under N is put;
  `F2`: the part of A without b is similar to H; it is the sum of two classes, to which the two former apply;
  `F3`: A is similar to H; H is the sum of two classes, one similar to the part of A without b, one to the part with b, for which its image is put.
  Each has classes of the types of A and H for its apparent variables, and so is granted.
-/
namespace PM.WithoutRed.Code
open QF
variable {V : Ty → Type} {S : Sys V} {e : QF V}
/-- some letter for a relation correlates A and H -/
abbrev Er {σ τ ρ : Ty} (E : V σ → V σ → QF V) (F : V τ → V τ → QF V) (r : V ρ → V σ → V τ → QF V) (A : V σ → QF V) (H : V τ → QF V) : QF V := ex fun T => Cor E F (r T) A H
abbrev Half {τ : Ty} (b : V τ → QF V) (A : V τ → QF V) : V τ → QF V := fun x => QF.and (A x) (b x)
abbrev Rest {τ : Ty} (b : V τ → QF V) (A : V τ → QF V) : V τ → QF V := fun x => QF.and (A x) (.neg (b x))
abbrev Img {σ τ : Ty} (J : V σ → V τ → QF V) (A : V σ → QF V) : V τ → QF V := fun y => ex fun x => QF.and (J x y) (A x)
/-- H is the sum of H₁ and H₂, which have nothing in common. -/
abbrev Parts {τ : Ty} (H H₁ H₂ : V τ → QF V) : QF V := QF.and (Eqv H fun x => .or (H₁ x) (H₂ x)) (Apart H₁ H₂)
section
variable {σ τ ρ κ κ' : Ty}
/-- What is supposed of the things x and y: letters A for classes of the x, H for classes of the y, and T for relations between them, applied by m, m' and r; E and F are their identities; N and N' put for them their
    complements; and what is formed from letters is given. -/
structure Kit (S : Sys V) (m : V κ → V σ → QF V) (m' : V κ' → V τ → QF V) (r : V ρ → V σ → V τ → QF V) (E : V σ → V σ → QF V) (F : V τ → V τ → QF V) (N : V σ → V σ → QF V) (N' : V τ → V τ → QF V)
    (J : V σ → V τ → QF V) : Prop where
  ident : QThm S (Ident E)
  ident' : QThm S (Ident F)
  minds : ∀ A, QThm S (Minds E (m A))
  minds' : ∀ H, QThm S (Minds F (m' H))
  mindsL : ∀ T, QThm S (MindsL E (r T))
  mindsR : ∀ T, QThm S (MindsL F fun y x => r T x y)
  image : QThm S (Image E E N)
  image' : QThm S (Image F F N')
  imageJ : QThm S (Image E F J)
  sum : ∀ T U, QThm S (ex fun W => Eqv2 (fun x y => .or (r T x y) (r U x y)) (r W))
  via : ∀ T, QThm S (ex fun U => Eqv2 (fun x y => ex fun w => QF.and (N x w) (r T w y)) (r U))
  viaC : ∀ T, QThm S (ex fun U => Eqv2 (fun x y => ex fun w => QF.and (N w x) (r T w y)) (r U))
  via' : ∀ T, QThm S (ex fun U => Eqv2 (fun x y => ex fun w => QF.and (N' y w) (r T x w)) (r U))
  viaC' : ∀ T, QThm S (ex fun U => Eqv2 (fun x y => ex fun w => QF.and (N' w y) (r T x w)) (r U))
/-- and what is supposed of b and b', by which they are divided -/
structure Halves (S : Sys V) (m : V κ → V σ → QF V) (m' : V κ' → V τ → QF V) (r : V ρ → V σ → V τ → QF V) (E : V σ → V σ → QF V) (F : V τ → V τ → QF V) (N : V σ → V σ → QF V) (N' : V τ → V τ → QF V)
    (J : V σ → V τ → QF V) (b : V σ → QF V) (b' : V τ → QF V) : Prop where
  minds : QThm S (Minds E b)
  minds' : QThm S (Minds F b')
  other : QThm S (.all fun x => .all fun y => imp (N x y) (iff (b y) (.neg (b x))))
  other' : QThm S (.all fun x => .all fun y => imp (N' x y) (iff (b' y) (.neg (b' x))))
  same : QThm S (.all fun x => .all fun y => imp (J x y) (iff (b' y) (b x)))
  lim : ∀ T, QThm S (ex fun U => Eqv2 (fun x y => QF.and (r T x y) (b x)) (r U))
  rest : ∀ T, QThm S (ex fun U => Eqv2 (fun x y => QF.and (r T x y) (.neg (b x))) (r U))
  lim' : ∀ T, QThm S (ex fun U => Eqv2 (fun x y => QF.and (r T x y) (b' y)) (r U))
  rest' : ∀ T, QThm S (ex fun U => Eqv2 (fun x y => QF.and (r T x y) (.neg (b' y))) (r U))
  reach : ∀ T, QThm S (ex fun C => Eqv (fun y => ex fun x => QF.and (r T x y) (b x)) (m' C))
  reach' : ∀ T, QThm S (ex fun C => Eqv (fun x => ex fun y => QF.and (r T x y) (b' y)) (m C))
  less : ∀ H C, QThm S (ex fun D => Eqv (fun y => QF.and (m' H y) (.neg (m' C y))) (m' D))
  lessN : ∀ A C, QThm S (ex fun D => Eqv (fun x => QF.and (QF.and (m A x) (.neg (b x))) (.neg (m C x))) (m D))
  code : ∀ A H, QThm S (ex fun Z => Eqv (fun y => .or (Img J (Rest b (m A)) y) (QF.and (m' H y) (b' y))) (m' Z))
  img : ∀ A, QThm S (ex fun C => Eqv (Img N (Half b (m A))) (m C))
  imgN : ∀ H, QThm S (ex fun C => Eqv (Img N' (Rest b' (m' H))) (m' C))
end
/-! ## Steps from one such pair of classes to another -/
section
variable {σ τ υ ρ κ : Ty} {r : V ρ → V σ → V τ → QF V} {E : V σ → V σ → QF V} {F : V τ → V τ → QF V} {A A' : V σ → QF V} {H H' : V τ → QF V}
theorem er_same (h : FollowsFrom S e (Er E F r A H)) (a : FollowsFrom S e (Eqv A A')) (b : FollowsFrom S e (Eqv H H')) : FollowsFrom S e (Er E F r A' H') := by
  name T t := h
  exact .ex_i T (cor_same t (.of (q11_11 fun _ _ => iff_refl' _)) a b)
/-- from a correlator to a letter for it -/
theorem er_of {T : V σ → V τ → QF V} (h : FollowsFrom S e (Cor E F T A H)) (g : QThm S (ex fun U => Eqv2 T (r U))) : FollowsFrom S e (Er E F r A H) := by
  name U u := FollowsFrom.of g
  exact .ex_i U (cor_same h u (.of (q10_11 fun _ => iff_refl' _)) (.of (q10_11 fun _ => iff_refl' _)))
/-- the same letter, for the converse -/
theorem er_conv (h : FollowsFrom S e (Er E F r A H)) : FollowsFrom S e (Er F E (fun T y x => r T x y) H A) := by
  name T t := h
  exact .ex_i T (cor_conv t)
theorem turned {T : V σ → V τ → QF V} {r : V ρ → V σ → V τ → QF V} (h : QThm S (ex fun U => Eqv2 T (r U))) : QThm S (ex fun U => Eqv2 (fun y x => T x y) fun y x => r U x y) := by
  refine FollowsFrom.done ?_
  name U u := FollowsFrom.of h
  refine .ex_i U ?_
  take y x
  exact (u.at_ x).at_ y
theorem er_or (g : ∀ T U, QThm S (ex fun W => Eqv2 (fun x y => .or (r T x y) (r U x y)) (r W))) (h : FollowsFrom S e (Er E F r A H)) (h' : FollowsFrom S e (Er E F r A' H')) (a : FollowsFrom S e (Apart A A')) (b : FollowsFrom S e (Apart H H')) :
    FollowsFrom S e (Er E F r (fun x => .or (A x) (A' x)) (fun x => .or (H x) (H' x))) := by
  name T t := h
  name U u := h'
  exact er_of (cor_or t u a b) (g T U)
/-- for A its image, for the converse domain nothing new -/
theorem er_into {r' : V ρ → V υ → V τ → QF V} {G : V υ → V υ → QF V} {N : V σ → V υ → QF V} (j : FollowsFrom S e (Image E G N)) (l : ∀ T, FollowsFrom S e (MindsL E (r T)))
    (g : ∀ T, QThm S (ex fun U => Eqv2 (fun y z => ex fun x => QF.and (N x y) (r T x z)) (r' U))) (h : FollowsFrom S e (Er E F r A H)) : FollowsFrom S e (Er G F r' (Img N A) H) :=
  .ex_e h fun _ T w t => er_of (cor_into (j.mono' w) t ((l T).mono' w)) (g T)
/-- and back -/
theorem er_from {r' : V ρ → V υ → V τ → QF V} {G : V υ → V υ → QF V} {N : V υ → V σ → QF V} {B : V υ → QF V} (j : FollowsFrom S e (Image G E N)) (l : ∀ T, FollowsFrom S e (MindsL E (r T)))
    (g : ∀ T, QThm S (ex fun U => Eqv2 (fun x z => ex fun y => QF.and (N x y) (r T y z)) (r' U))) (h : FollowsFrom S e (Er E F r A H)) (b : FollowsFrom S e (Eqv (Img N B) A)) (a : FollowsFrom S e (Minds G B)) :
    FollowsFrom S e (Er G F r' B H) :=
  .ex_e h fun _ T w t => er_of (cor_from (j.mono' w) t ((l T).mono' w) (b.mono' w) (a.mono' w)) (g T)
/-- A is divided by b, and H accordingly. -/
theorem er_split {b : V σ → QF V} {m : V κ → V τ → QF V} (q : QThm S (Minds E b)) (lim : ∀ T, QThm S (ex fun U => Eqv2 (fun x y => QF.and (r T x y) (b x)) (r U)))
    (rest : ∀ T, QThm S (ex fun U => Eqv2 (fun x y => QF.and (r T x y) (.neg (b x))) (r U))) (reach : ∀ T, QThm S (ex fun C => Eqv (fun y => ex fun x => QF.and (r T x y) (b x)) (m C)))
    (h : FollowsFrom S e (Er E F r A H)) :
    FollowsFrom S e (ex fun C => QF.and (Er E F r (Half b A) (m C)) (QF.and (Er E F r (Rest b A) (fun y => QF.and (H y) (.neg (m C y)))) (.all fun y => imp (m C y) (H y)))) := by
  name T t := h
  name C c := FollowsFrom.of (reach T)
  refine .ex_i C (.and_i ?_ (.and_i ?_ ?_))
  · exact er_same (er_of (cor_limited t b) (lim T)) (.of (q10_11 fun _ => iff_refl' _)) c
  · refine er_same (er_of (cor_rest t (.of q)) (rest T)) (.of (q10_11 fun _ => iff_refl' _)) ?_
    have l (a c h : QF V) : QThm S (imp (iff a c) (iff (QF.and h (.neg a)) (QF.and h (.neg c)))) := byLogic% 500
    take y
    exact .use (l _ _ _) (c.at_ y)
  · take y u
    name x o := (c.at_ y).back u
    exact right t o.l
end
theorem with_ (p c b : QF V) : QThm S (imp (QF.and (imp p b) (iff p c)) (iff p (QF.and c b))) := byLogic% 500
theorem with' (p c b : QF V) : QThm S (imp (QF.and (imp p (.neg b)) (iff p c)) (iff p (QF.and c (.neg b)))) := byLogic% 500
theorem p1 (a b c : QF V) : QThm S (imp (QF.and (imp b a) (iff (QF.and a (.neg b)) c)) (iff a (.or b c))) := byLogic% 2000
theorem p2 (a b c : QF V) : QThm S (imp (iff (QF.and a (.neg b)) c) (imp b (.neg c))) := byLogic% 2000
theorem p3 (a b c : QF V) : QThm S (imp (imp b (QF.and a (.neg c))) (iff b (QF.and b (.neg c)))) := byLogic% 2000
theorem p4 (a b c d : QF V) : QThm S (imp (iff (QF.and (QF.and a (.neg b)) (.neg c)) d) (iff (QF.and (QF.and a (.neg b)) (.neg c)) (QF.and d (.neg b)))) := byLogic% 2000
theorem turn (b c : QF V) : QThm S (imp (iff b (.neg c)) (imp c (.neg b))) := byLogic% 1000
section
variable {τ : Ty} {b : V τ → QF V} {E N : V τ → V τ → QF V}
theorem half_minds {A : V τ → QF V} (h : QThm S (Minds E A)) (q : QThm S (Minds E b)) : QThm S (Minds E (Half b A)) := by
  refine FollowsFrom.done ?_
  take x x' i a
  exact .and_i (((((FollowsFrom.of h).at_ x).at_ x').mp i).mp a.l) ((((FollowsFrom.of q).at_ x).at_ x').mp i |>.mp a.r)
theorem rest_minds {A : V τ → QF V} (h : QThm S (Minds E A)) (q : QThm S (Minds E b)) (i : QThm S (Ident E)) : QThm S (Minds E (Rest b A)) := by
  refine FollowsFrom.done ?_
  take x x' j a
  refine .and_i (((((FollowsFrom.of h).at_ x).at_ x').mp j).mp a.l) ?_
  take u
  exact .no a.r ((((FollowsFrom.of q).at_ x').at_ x).mp ((((FollowsFrom.of i).l.r.at_ x).at_ x').mp j) |>.mp u)
theorem img_half (o : QThm S (.all fun x => .all fun y => imp (N x y) (iff (b y) (.neg (b x))))) (A : V τ → QF V) : QThm S (.all fun y => imp (Img N (Half b A) y) (.neg (b y))) := by
  refine FollowsFrom.done ?_
  take y u
  name x k := u
  exact .mp (.use (turn _ _) ((((FollowsFrom.of o).at_ x).at_ y).mp k.l)) k.r.r
theorem img_rest (o : QThm S (.all fun x => .all fun y => imp (N x y) (iff (b y) (.neg (b x))))) (A : V τ → QF V) : QThm S (.all fun y => imp (Img N (Rest b A) y) (b y)) := by
  refine FollowsFrom.done ?_
  take y u
  name x k := u
  exact ((((FollowsFrom.of o).at_ x).at_ y).mp k.l).back k.r.r
end
/-! ## The four steps -/
section
variable {σ τ ρ κ κ' : Ty}
abbrev Kf (J : V σ → V τ → QF V) (r : V ρ → V σ → V τ → QF V) (E : V σ → V σ → QF V) (F : V τ → V τ → QF V) (b : V σ → QF V) (b' : V τ → QF V) (Z : V τ → QF V) : QF V :=
  Er E F r (Rest b fun x => ex fun y => QF.and (J x y) (Z y)) (Half b' Z)
abbrev F1 (m : V κ → V σ → QF V) (m' : V κ' → V τ → QF V) (J : V σ → V τ → QF V) (b : V σ → QF V) (b' : V τ → QF V) (K : V κ' → QF V) (A : V κ) (H : V κ') : QF V :=
  ex fun Z => QF.and (Eqv (fun y => .or (Img J (Rest b (m A)) y) (QF.and (m' H y) (b' y))) (m' Z)) (K Z)
abbrev F1' (m' : V κ' → V τ → QF V) (N' : V τ → V τ → QF V) (b' : V τ → QF V) (M : V κ → V κ' → QF V) (A : V κ) (H : V κ') : QF V := ex fun C => QF.and (Eqv (Img N' (Rest b' (m' H))) (m' C)) (M A C)
abbrev F2 (m : V κ → V σ → QF V) (b : V σ → QF V) (M M' : V κ → V κ' → QF V) (A : V κ) (H : V κ') : QF V :=
  ex fun B => ex fun C => QF.and (Parts (Rest b (m A)) (m B) (m C)) (QF.and (M B H) (M' C H))
abbrev F3 (m : V κ → V σ → QF V) (m' : V κ' → V τ → QF V) (N : V σ → V σ → QF V) (b : V σ → QF V) (M : V κ → V κ' → QF V) (A : V κ) (H : V κ') : QF V :=
  ex fun B => ex fun C => ex fun D => QF.and (Parts (m' H) (m' B) (m' C)) (QF.and (Eqv (Img N (Half b (m A))) (m D)) (QF.and (M D B) (M A C)))
variable {m : V κ → V σ → QF V} {m' : V κ' → V τ → QF V} {r : V ρ → V σ → V τ → QF V} {E : V σ → V σ → QF V} {F : V τ → V τ → QF V} {N : V σ → V σ → QF V} {N' : V τ → V τ → QF V} {J : V σ → V τ → QF V}
  {b : V σ → QF V} {b' : V τ → QF V} (k : Kit S m m' r E F N N' J) (q : Halves S m m' r E F N N' J b b')
include k q
/-- what Z tells: the part of A, and the part of H -/
theorem coded (A : V κ) (H Z : V κ') (z : FollowsFrom S e (Eqv (fun y => .or (Img J (Rest b (m A)) y) (QF.and (m' H y) (b' y))) (m' Z))) :
    FollowsFrom S e (QF.and (Eqv (Rest b fun x => ex fun y => QF.and (J x y) (m' Z y)) (Rest b (m A))) (Eqv (Half b' (m' Z)) (Half b' (m' H)))) := by
  refine .and_i ?_ ?_
  · take x
    refine .iff_i ?_ ?_
    · take u
      refine .and_i ?_ u.r
      name y v := u.l
      either w := (z.at_ y).back v.r
      · name x' o := w
        exact ((((FollowsFrom.of (k.minds A)).at_ x').at_ x).mp (of_one (.of k.imageJ) o.l v.l)).mp o.r.l
      · exact .no u.r (((((FollowsFrom.of q.same).at_ x).at_ y).mp v.l).to w.r)
    · take u
      refine .and_i ?_ u.r
      name y v := image (.of k.imageJ) x
      exact .ex_i y (.and_i v ((z.at_ y).to (.inl (.ex_i x (.and_i v u)))))
  · take y
    refine .iff_i ?_ ?_
    · take u
      either w := (z.at_ y).back u.l
      · name x o := w
        exact .no o.r.r (((((FollowsFrom.of q.same).at_ x).at_ y).mp o.l).to u.r)
      · exact w
    · take u
      exact .and_i ((z.at_ y).to (.inr u)) u.r
theorem step1 {K : V κ' → QF V} (h : FollowsFrom S e (.all fun Z => iff (K Z) (Kf J r E F b b' (m' Z)))) (A : V κ) (H : V κ') : FollowsFrom S e (iff (F1 m m' J b b' K A H) (Er E F r (Rest b (m A)) (Half b' (m' H)))) := by
  refine (.iff_i ?_ ?_)
  · take u
    name Z u := u
    have c := coded k q A H Z u.l
    exact er_same ((h.at_ Z).to u.r) c.l c.r
  · take u
    name Z z := FollowsFrom.of (q.code A H)
    have c := coded k q A H Z z
    exact .ex_i Z (.and_i z ((h.at_ Z).back (er_same u (eqv_symm c.l) (eqv_symm c.r))))
theorem step1' {M : V κ → V κ' → QF V} (h : FollowsFrom S e (.all fun A => .all fun H => iff (M A H) (Er E F r (Rest b (m A)) (Half b' (m' H))))) (A : V κ) (H : V κ') :
    FollowsFrom S e (iff (F1' m' N' b' M A H) (Er E F r (Rest b (m A)) (Rest b' (m' H)))) := by
  refine (.iff_i ?_ ?_)
  · take u
    name C u := u
    refine er_conv (er_from (.of k.image') (fun T => .of (k.mindsR T)) (fun T => turned (k.via' T)) (er_conv (((h.at_ A).at_ C).to u.r)) ?_ (.of (rest_minds (k.minds' H) q.minds' k.ident')))
    take y
    exact .use (with_ _ _ _) (.and_i ((FollowsFrom.of (img_rest q.other' (m' H))).at_ y) (u.l.at_ y))
  · take u
    name C c := FollowsFrom.of (q.imgN H)
    refine .ex_i C (.and_i c (((h.at_ A).at_ C).back (er_same (er_conv (er_into (.of k.image') (fun T => .of (k.mindsR T)) (fun T => turned (k.viaC' T)) (er_conv u))) (.of (q10_11 fun _ => iff_refl' _)) ?_)))
    take y
    exact .use (with_ _ _ _) (.and_i ((FollowsFrom.of (img_rest q.other' (m' H))).at_ y) (c.at_ y))
theorem step2 {M M' : V κ → V κ' → QF V} (h : FollowsFrom S e (.all fun A => .all fun H => iff (M A H) (Er E F r (Rest b (m A)) (Half b' (m' H)))))
    (h' : FollowsFrom S e (.all fun A => .all fun H => iff (M' A H) (Er E F r (Rest b (m A)) (Rest b' (m' H))))) (A : V κ) (H : V κ') : FollowsFrom S e (iff (F2 m b M M' A H) (Er E F r (Rest b (m A)) (m' H))) := by
  have t1 (a b c d : QF V) : QThm S (imp (QF.and (iff (QF.and a (.neg d)) (.or b c)) (imp b (.neg c))) (iff (.or (QF.and b (.neg d)) (QF.and c (.neg d))) (QF.and a (.neg d)))) := byLogic% 3000
  have t2 (h b : QF V) : QThm S (iff (.or (QF.and h b) (QF.and h (.neg b))) h) := byLogic% 1000
  have t3 (h b : QF V) : QThm S (imp (QF.and h b) (.neg (QF.and h (.neg b)))) := byLogic% 1000
  have t4 (c d b : QF V) : QThm S (imp (imp c (.neg d)) (imp (QF.and c b) (.neg (QF.and d b)))) := byLogic% 1000
  refine (.iff_i ?_ ?_)
  · take u
    name B u := u
    name C u := u
    refine er_same (er_or k.sum (((h.at_ B).at_ H).to u.r.l) (((h'.at_ C).at_ H).to u.r.r) ?_ ?_) ?_ ?_
    · take x
      exact .use (t4 _ _ _) (u.l.r.at_ x)
    · take x
      exact .of (t3 _ _)
    · take x
      exact .use (t1 _ _ _ _) (.and_i (u.l.l.at_ x) (u.l.r.at_ x))
    · take x
      exact .of (t2 _ _)
  · take u
    -- the part of A without b is divided by what is correlated with the part of H with b'
    name B d := er_split q.minds' (fun T => turned (q.lim' T)) (fun T => turned (q.rest' T)) q.reach' (er_conv u)
    name C c := FollowsFrom.of (q.lessN A B)
    refine .ex_i B (.ex_i C (.and_i (.and_i ?_ ?_) (.and_i (((h.at_ B).at_ H).back ?_) (((h'.at_ C).at_ H).back ?_))))
    · take x
      exact .use (p1 _ _ _) (.and_i (d.r.r.at_ x) (c.at_ x))
    · take x
      exact .use (p2 _ _ _) (c.at_ x)
    · refine er_same (er_conv d.l) ?_ (.of (q10_11 fun _ => iff_refl' _))
      take x
      exact .use (p3 _ _ _) (d.r.r.at_ x)
    · refine er_same (er_conv d.r.l) ?_ (.of (q10_11 fun _ => iff_refl' _))
      take x
      exact .use (p4 _ _ _ _) (c.at_ x)
theorem step3 {M : V κ → V κ' → QF V} (h : FollowsFrom S e (.all fun A => .all fun H => iff (M A H) (Er E F r (Rest b (m A)) (m' H)))) (A : V κ) (H : V κ') : FollowsFrom S e (iff (F3 m m' N b M A H) (Er E F r (m A) (m' H))) := by
  have t2 (h b : QF V) : QThm S (iff (.or (QF.and h b) (QF.and h (.neg b))) h) := byLogic% 1000
  have t3 (h b : QF V) : QThm S (imp (QF.and h b) (.neg (QF.and h (.neg b)))) := byLogic% 1000
  refine (.iff_i ?_ ?_)
  · take u
    name B u := u
    name C u := u
    name D u := u
    refine er_same (er_or k.sum (er_from (.of k.image) (fun T => .of (k.mindsL T)) k.via (((h.at_ D).at_ B).to u.r.r.l) ?_ (.of (half_minds (k.minds A) q.minds))) (((h.at_ A).at_ C).to u.r.r.r) ?_ u.l.r) ?_ (eqv_symm u.l.l)
    · take y
      exact .use (with' _ _ _) (.and_i ((FollowsFrom.of (img_half q.other (m A))).at_ y) (u.r.l.at_ y))
    · take x
      exact .of (t3 _ _)
    · take x
      exact .of (t2 _ _)
  · take u
    name B d := er_split q.minds q.lim q.rest q.reach u
    name C c := FollowsFrom.of (q.less H B)
    name D i := FollowsFrom.of (q.img A)
    refine .ex_i B (.ex_i C (.ex_i D (.and_i (.and_i ?_ ?_) (.and_i i (.and_i (((h.at_ D).at_ B).back ?_) (((h.at_ A).at_ C).back ?_))))))
    · take x
      exact .use (p1 _ _ _) (.and_i (d.r.r.at_ x) (c.at_ x))
    · take x
      exact .use (p2 _ _ _) (c.at_ x)
    · refine er_same (er_into (.of k.image) (fun T => .of (k.mindsL T)) k.viaC d.l) ?_ (.of (q10_11 fun _ => iff_refl' _))
      take y
      exact .use (with' _ _ _) (.and_i ((FollowsFrom.of (img_half q.other (m A))).at_ y) (i.at_ y))
    · exact er_same d.r.l (.of (q10_11 fun _ => iff_refl' _)) c
end
end PM.WithoutRed.Code

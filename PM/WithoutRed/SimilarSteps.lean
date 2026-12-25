import PM.WithoutRed.Deduce
/-!
  Correlators between things of any types (✱73), by what they are: the steps from one correlator to another that are used to show that "sm" is given between classes of classes and
  between classes of relations (docs/REDUCIBILITY_MAP_RELATIONS.md). Everything here is ✱1 to ✱11; no comprehension is used.

  T, A, H, … are formulas with places. E is the identity of the things of one type, F that of the other.
-/
namespace PM.WithoutRed.Code
open QF
section
variable {V : Ty → Type}
/-- T correlates A and H: it is one-many and many-one, and A is its domain and H its converse domain. -/
abbrev Cor {σ τ : Ty} (E : V σ → V σ → QF V) (F : V τ → V τ → QF V) (T : V σ → V τ → QF V) (A : V σ → QF V) (H : V τ → QF V) : QF V :=
  QF.and (QF.and (QF.and (.all fun y => .all fun x => .all fun x' => imp (T x y) (imp (T x' y) (E x x'))) (.all fun x => .all fun y => .all fun y' => imp (T x y) (imp (T x y') (F y y'))))
    (.all fun x => iff (A x) (ex fun y => T x y))) (.all fun y => iff (H y) (ex fun x => T x y))
/-- the same members, the same terms, and no common member -/
abbrev Eqv {σ : Ty} (A B : V σ → QF V) : QF V := .all fun x => iff (A x) (B x)
abbrev Eqv2 {σ τ : Ty} (A B : V σ → V τ → QF V) : QF V := .all fun x => .all fun y => iff (A x y) (B x y)
abbrev Apart {σ : Ty} (A B : V σ → QF V) : QF V := .all fun x => imp (A x) (.neg (B x))
/-- A does not tell apart what E takes for the same. -/
abbrev Minds {σ : Ty} (E : V σ → V σ → QF V) (A : V σ → QF V) : QF V := .all fun x => .all fun x' => imp (E x x') (imp (A x) (A x'))
/-- E is an identity: reflexive, symmetrical and transitive. -/
abbrev Ident {σ : Ty} (E : V σ → V σ → QF V) : QF V :=
  QF.and (QF.and (.all fun x => E x x) (.all fun x => .all fun y => imp (E x y) (E y x))) (.all fun x => .all fun y => .all fun z => imp (E x y) (imp (E y z) (E x z)))
/-- J x y says that y is the image of x under a one-one correspondence of all x. -/
abbrev Image {σ τ : Ty} (E : V σ → V σ → QF V) (F : V τ → V τ → QF V) (J : V σ → V τ → QF V) : QF V :=
  QF.and (QF.and (QF.and (QF.and (.all fun x => ex fun y => J x y) (.all fun x => .all fun y => .all fun y' => imp (J x y) (imp (J x y') (F y y'))))
    (.all fun x => .all fun x' => .all fun y => imp (J x y) (imp (J x' y) (E x x')))) (.all fun x => .all fun x' => .all fun y => imp (E x x') (imp (J x y) (J x' y))))
    (.all fun x => .all fun y => .all fun y' => imp (F y y') (imp (J x y) (J x y')))
/-- T does not tell apart what E takes for the same. -/
abbrev MindsL {σ τ : Ty} (E : V σ → V σ → QF V) (T : V σ → V τ → QF V) : QF V := .all fun x => .all fun x' => .all fun y => imp (E x x') (imp (T x y) (T x' y))
end
variable {V : Ty → Type} {S : Sys V} {σ τ υ : Ty} {E : V σ → V σ → QF V} {F : V τ → V τ → QF V} {G : V υ → V υ → QF V} {e : QF V}
section
variable {T U : V σ → V τ → QF V} {A B : V σ → QF V} {H K : V τ → QF V}
theorem col (h : FollowsFrom S e (Cor E F T A H)) {x x' : V σ} {y : V τ} (k : FollowsFrom S e (T x y)) (k' : FollowsFrom S e (T x' y)) : FollowsFrom S e (E x x') := ((((h.l.l.l.at_ y).at_ x).at_ x').mp k).mp k'
theorem row (h : FollowsFrom S e (Cor E F T A H)) {x : V σ} {y y' : V τ} (k : FollowsFrom S e (T x y)) (k' : FollowsFrom S e (T x y')) : FollowsFrom S e (F y y') := ((((h.l.l.r.at_ x).at_ y).at_ y').mp k).mp k'
theorem domain (h : FollowsFrom S e (Cor E F T A H)) (x : V σ) : FollowsFrom S e (iff (A x) (ex fun y => T x y)) := h.l.r.at_ x
theorem converseDomain (h : FollowsFrom S e (Cor E F T A H)) (y : V τ) : FollowsFrom S e (iff (H y) (ex fun x => T x y)) := h.r.at_ y
theorem left (h : FollowsFrom S e (Cor E F T A H)) {x : V σ} {y : V τ} (k : FollowsFrom S e (T x y)) : FollowsFrom S e (A x) := (domain h x).back (.ex_i y k)
theorem right (h : FollowsFrom S e (Cor E F T A H)) {x : V σ} {y : V τ} (k : FollowsFrom S e (T x y)) : FollowsFrom S e (H y) := (converseDomain h y).back (.ex_i x k)
theorem eqv_symm {A B : V σ → QF V} (h : FollowsFrom S e (Eqv A B)) : FollowsFrom S e (Eqv B A) := by
  take x
  exact .iff_i (h.at_ x).r (h.at_ x).l
theorem eqv_trans {A B C : V σ → QF V} (h : FollowsFrom S e (Eqv A B)) (k : FollowsFrom S e (Eqv B C)) : FollowsFrom S e (Eqv A C) := by
  take x
  refine .iff_i ?_ ?_
  · take a
    exact (k.at_ x).to ((h.at_ x).to a)
  · take c
    exact (h.at_ x).back ((k.at_ x).back c)
/-- formulas with the same values -/
theorem cor_same (h : FollowsFrom S e (Cor E F T A H)) (t : FollowsFrom S e (Eqv2 T U)) (a : FollowsFrom S e (Eqv A B)) (b : FollowsFrom S e (Eqv H K)) : FollowsFrom S e (Cor E F U B K) := by
  refine .and_i (.and_i (.and_i ?_ ?_) ?_) ?_
  · take y x x' u u'
    exact col h (((t.at_ x).at_ y).back u) (((t.at_ x').at_ y).back u')
  · take x y y' u u'
    exact row h (((t.at_ x).at_ y).back u) (((t.at_ x).at_ y').back u')
  · take x
    refine .iff_i ?_ ?_
    · take u
      name y k := (domain h x).to ((a.at_ x).back u)
      exact .ex_i y (((t.at_ x).at_ y).to k)
    · take u
      name y k := u
      exact (a.at_ x).to (left h (((t.at_ x).at_ y).back k))
  · take y
    refine .iff_i ?_ ?_
    · take u
      name x k := (converseDomain h y).to ((b.at_ y).back u)
      exact .ex_i x (((t.at_ x).at_ y).to k)
    · take u
      name x k := u
      exact (b.at_ y).to (right h (((t.at_ x).at_ y).back k))
/-- the converse -/
theorem cor_conv (h : FollowsFrom S e (Cor E F T A H)) : FollowsFrom S e (Cor F E (fun y x => T x y) H A) := .and_i (.and_i (.and_i h.l.l.r h.l.l.l) h.r) h.l.r
/-- the sum of two correlators with nothing in common -/
theorem cor_or (h : FollowsFrom S e (Cor E F T A H)) (k : FollowsFrom S e (Cor E F U B K)) (a : FollowsFrom S e (Apart A B)) (b : FollowsFrom S e (Apart H K)) :
    FollowsFrom S e (Cor E F (fun x y => .or (T x y) (U x y)) (fun x => .or (A x) (B x)) (fun y => .or (H y) (K y))) := by
  refine .and_i (.and_i (.and_i ?_ ?_) ?_) ?_
  · take y x x' u u'
    either u := u
    · either u' := u'
      · exact col h u u'
      · exact .no ((b.at_ y).mp (right h u)) (right k u')
    · either u' := u'
      · exact .no ((b.at_ y).mp (right h u')) (right k u)
      · exact col k u u'
  · take x y y' u u'
    either u := u
    · either u' := u'
      · exact row h u u'
      · exact .no ((a.at_ x).mp (left h u)) (left k u')
    · either u' := u'
      · exact .no ((a.at_ x).mp (left h u')) (left k u)
      · exact row k u u'
  · take x
    refine .iff_i ?_ ?_
    · take u
      either u := u
      · name y t := (domain h x).to u
        exact .ex_i y t.inl
      · name y t := (domain k x).to u
        exact .ex_i y t.inr
    · take u
      name y t := u
      either t := t
      · exact .inl (left h t)
      · exact .inr (left k t)
  · take y
    refine .iff_i ?_ ?_
    · take u
      either u := u
      · name x t := (converseDomain h y).to u
        exact .ex_i x t.inl
      · name x t := (converseDomain k y).to u
        exact .ex_i x t.inr
    · take u
      name x t := u
      either t := t
      · exact .inl (right h t)
      · exact .inr (right k t)
/-- a correlator with its domain limited -/
theorem cor_limited (h : FollowsFrom S e (Cor E F T A H)) (Q : V σ → QF V) : FollowsFrom S e (Cor E F (fun x y => QF.and (T x y) (Q x)) (fun x => QF.and (A x) (Q x)) (fun y => ex fun x => QF.and (T x y) (Q x))) := by
  refine .and_i (.and_i (.and_i ?_ ?_) ?_) ?_
  · take y x x' u u'
    exact col h u.l u'.l
  · take x y y' u u'
    exact row h u.l u'.l
  · take x
    refine .iff_i ?_ ?_
    · take u
      name y t := (domain h x).to u.l
      exact .ex_i y (.and_i t u.r)
    · take u
      name y t := u
      exact .and_i (left h t.l) t.r
  · take y
    exact .iff_i .self' .self'
/-- the rest of it -/
theorem cor_rest (h : FollowsFrom S e (Cor E F T A H)) {Q : V σ → QF V} (q : FollowsFrom S e (Minds E Q)) :
    FollowsFrom S e (Cor E F (fun x y => QF.and (T x y) (.neg (Q x))) (fun x => QF.and (A x) (.neg (Q x))) (fun y => QF.and (H y) (.neg (ex fun x => QF.and (T x y) (Q x))))) := by
  refine cor_same (cor_limited h fun x => .neg (Q x)) (.of (q11_11 fun _ _ => iff_refl' _)) (.of (q10_11 fun _ => iff_refl' _)) ?_
  take y
  refine .iff_i ?_ ?_
  · take u
    name x t := u
    refine .and_i (right h t.l) ?_
    take k
    name x' t' := k
    exact .no t.r ((((q.at_ x').at_ x).mp (col h t'.l t.l)).mp t'.r)
  · take u
    name x t := (converseDomain h y).to u.l
    refine .ex_i x (.and_i t ?_)
    take k
    exact .no u.r (.ex_i x (.and_i t k))
end
section
variable {J : V σ → V τ → QF V} {A : V σ → QF V} {H : V υ → QF V}
theorem image (j : FollowsFrom S e (Image E F J)) (x : V σ) : FollowsFrom S e (ex fun y => J x y) := j.l.l.l.l.at_ x
theorem image_one (j : FollowsFrom S e (Image E F J)) {x : V σ} {y y' : V τ} (h : FollowsFrom S e (J x y)) (h' : FollowsFrom S e (J x y')) : FollowsFrom S e (F y y') := (((j.l.l.l.r.at_ x).at_ y).at_ y').mp h |>.mp h'
theorem of_one (j : FollowsFrom S e (Image E F J)) {x x' : V σ} {y : V τ} (h : FollowsFrom S e (J x y)) (h' : FollowsFrom S e (J x' y)) : FollowsFrom S e (E x x') := (((j.l.l.r.at_ x).at_ x').at_ y).mp h |>.mp h'
theorem image_same (j : FollowsFrom S e (Image E F J)) {x x' : V σ} {y : V τ} (i : FollowsFrom S e (E x x')) (h : FollowsFrom S e (J x y)) : FollowsFrom S e (J x' y) := (((j.l.r.at_ x).at_ x').at_ y).mp i |>.mp h
theorem same_image (j : FollowsFrom S e (Image E F J)) {x : V σ} {y y' : V τ} (i : FollowsFrom S e (F y y')) (h : FollowsFrom S e (J x y)) : FollowsFrom S e (J x y') := (((j.r.at_ x).at_ y).at_ y').mp i |>.mp h
/-- For the things correlated their images are put: the correlator goes from the images; -/
theorem cor_into {T : V σ → V υ → QF V} (j : FollowsFrom S e (Image E F J)) (h : FollowsFrom S e (Cor E G T A H)) (t : FollowsFrom S e (MindsL E T)) :
    FollowsFrom S e (Cor F G (fun y z => ex fun x => QF.and (J x y) (T x z)) (fun y => ex fun x => QF.and (J x y) (A x)) H) := by
  refine .and_i (.and_i (.and_i ?_ ?_) ?_) ?_
  · take z y y' u u'
    name x k := u
    name x' k' := u'
    exact image_one j k.l (image_same j (col h k'.r k.r) k'.l)
  · take y z z' u u'
    name x k := u
    name x' k' := u'
    exact row h k.r ((((t.at_ x').at_ x).at_ z').mp (of_one j k'.l k.l) |>.mp k'.r)
  · take y
    refine .iff_i ?_ ?_
    · take u
      name x k := u
      name z o := (domain h x).to k.r
      exact .ex_i z (.ex_i x (.and_i k.l o))
    · take u
      name z k := u
      name x o := k
      exact .ex_i x (.and_i o.l (left h o.r))
  · take z
    refine .iff_i ?_ ?_
    · take u
      name x k := (converseDomain h z).to u
      name y o := image j x
      exact .ex_i y (.ex_i x (.and_i o k))
    · take u
      name y k := u
      name x o := k
      exact right h o.r
/-- and back. -/
theorem cor_from {T : V τ → V υ → QF V} {B : V τ → QF V} (j : FollowsFrom S e (Image E F J)) (h : FollowsFrom S e (Cor F G T B H)) (t : FollowsFrom S e (MindsL F T))
    (b : FollowsFrom S e (Eqv (fun y => ex fun x => QF.and (J x y) (A x)) B)) (a : FollowsFrom S e (Minds E A)) : FollowsFrom S e (Cor E G (fun x z => ex fun y => QF.and (J x y) (T y z)) A H) := by
  refine .and_i (.and_i (.and_i ?_ ?_) ?_) ?_
  · take z x x' u u'
    name y k := u
    name y' k' := u'
    exact of_one j k.l (same_image j (col h k'.r k.r) k'.l)
  · take x z z' u u'
    name y k := u
    name y' k' := u'
    exact row h k.r ((((t.at_ y').at_ y).at_ z').mp (image_one j k'.l k.l) |>.mp k'.r)
  · take x
    refine .iff_i ?_ ?_
    · take u
      name y k := image j x
      name z o := (domain h y).to ((b.at_ y).to (.ex_i x (.and_i k u)))
      exact .ex_i z (.ex_i y (.and_i k o))
    · take u
      name z k := u
      name y o := k
      name x' o' := (b.at_ y).back (left h o.r)
      exact ((a.at_ x').at_ x).mp (of_one j o'.l o.l) |>.mp o'.r
  · take z
    refine .iff_i ?_ ?_
    · take u
      name y k := (converseDomain h z).to u
      name x o := (b.at_ y).back (left h k)
      exact .ex_i x (.ex_i y (.and_i o.l k))
    · take u
      name x k := u
      name y o := k
      exact right h o.r
/-! How ✱71 says that a relation is one-many: what has T to y, if anything has, is all that is E to one thing. -/
theorem units_of {T : V σ → V τ → QF V} (i : FollowsFrom S e (Ident E)) (t : FollowsFrom S e (MindsL E T)) (h : FollowsFrom S e (.all fun y => .all fun x => .all fun x' => imp (T x y) (imp (T x' y) (E x x')))) :
    FollowsFrom S e (.all fun y => imp (ex fun x => T x y) (ex fun x₀ => .all fun x => iff (T x y) (E x x₀))) := by
  take y u
  name x k := u
  refine .ex_i x ?_
  take x'
  refine .iff_i ?_ ?_
  · take k'
    exact (((h.at_ y).at_ x').at_ x).mp k' |>.mp k
  · take o
    exact (((t.at_ x).at_ x').at_ y).mp (((i.l.r.at_ x').at_ x).mp o) |>.mp k
theorem of_units {T : V σ → V τ → QF V} (i : FollowsFrom S e (Ident E)) (h : FollowsFrom S e (.all fun y => imp (ex fun x => T x y) (ex fun x₀ => .all fun x => iff (T x y) (E x x₀)))) :
    FollowsFrom S e (.all fun y => .all fun x => .all fun x' => imp (T x y) (imp (T x' y) (E x x'))) := by
  take y x x' u u'
  name x₀ k := (h.at_ y).mp (.ex_i x u)
  exact (((i.r.at_ x).at_ x₀).at_ x').mp ((k.at_ x).to u) |>.mp (((i.l.r.at_ x').at_ x₀).mp ((k.at_ x').to u'))
end
end PM.WithoutRed.Code

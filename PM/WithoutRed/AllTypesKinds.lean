import PM.WithoutRed.AllTypesPrinted
import PM.KindProducts
/-!
  ✱34·1 with a relation for the middle term gives back ✱12·1 and ✱12·11 for functions of individuals.

  In PM/WithoutRed/AllTypesByOrder.lean and PM/WithoutRed/AllTypesPrinted.lean the middle term of a relative product may be a function, as a term. "We shall never have occasion explicitly to
  consider classes of functions", says PM (p. 199). Here the middle term is a relation, as in ✱43: a relation φ!(x̂, ŷ) as an argument is eliminated by
  ✱21·01 or ✱21·08, so that what holds of it holds of the function φ! only through those that agree with it. The instances of ✱34·1 that are used
  (`Printed34_1_relations`), for x(R | S)z:
    x and z are individuals; y is a relation of an individual to a class of the kind `clsUp n`: for n = 0 a class of individuals, for n = 1 a class of
    classes of individuals, and so on.
  From these for every n come ✱12·1 and ✱12·11 for functions of individuals that are written out with predicative letters (`rep1_of_relations`, `rep2_of_relations`),
  where at least the formulas of `Frm.Ok` are granted that go by order (p. 56). No function is then a term of R or of S. PM has relations of an individual to a relation
  (F, ✱33·04) and to a class (✱62).

  What this leaves out. The theorems are stated for x and z of any types a and b, as terms. If a function φ to be reduced has itself a class or a relation for its argument, then x is a
  function as a term; for x as a class nothing is shown here. Nor is there a converse for these instances alone. Inside the formulas, functions
  are arguments and apparent variables as before.

  The order. y, being a relation of an individual to a class of the kind `clsUp n`, is of the order n + 2 (`relN_ord`). In the proof n is the order of the type
  `Frm.idle` of the formula, which is enough but is not claimed to be the least.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {a b : Ty}

/-- classes of individuals for n = 0, classes of these for n = 1, and so on -/
def clsUp : Nat → Arg
  | 0 => .cls (.ind .ind)
  | n + 1 => .cls (clsUp n)
/-- the type of the predicative functions of the members of these -/
def memTy : Nat → Ty
  | 0 => .ind
  | n + 1 => (clsUp n).ty
theorem clsUp_ty : (n : Nat) → (clsUp n).ty = Ty.pred1 (memTy n)
  | 0 => rfl
  | _ + 1 => rfl
theorem clsUp_ord : (n : Nat) → (clsUp n).ty.ord = n + 1
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (clsUp_ord n)
/-- the relations of a term to one of these -/
abbrev relN (b : Ty) (n : Nat) : Arg := .rel (.ind b) (clsUp n)
/-- If the term is an individual, the relation is of the order n + 2. -/
theorem relN_ord : (n : Nat) → (relN .ind n).ty.ord = n + 2 := fun n =>
  congrArg (· + 1) ((zero_max' _).trans (clsUp_ord n))
where
  zero_max' : (m : Nat) → max 0 m = m
    | 0 => rfl
    | _ + 1 => rfl
/-- ✱34·1 `x(R | S)z . ≡ . (∃y) . xRy . ySz`, for predicative R and S, terms x and z, and y a relation of a term to a class of the kind
    `clsUp n`, for every n -/
def Printed34_1_relations (S : Sys V) (a b : Ty) : Prop :=
  ∀ (n : Nat) (R : V (Arg.rel (.ind a) (relN b n)).ty) (T : V (Arg.rel (relN b n) (.ind b)).ty) (x : V a) (z : V b),
    let R' : Sym V (.rel (.ind a) (relN b n)) := Arg.app (.rel (.ind a) (relN b n)) R
    let T' : Sym V (.rel (relN b n) (.ind b)) := Arg.app (.rel (relN b n) (.ind b)) T
    QThm S (iff (symHolds (k := .ind a) (l := .ind b) x (R' ❘ₖ T') z)
      (symEx fun Y => QF.and (symHolds (k := .ind a) x R' Y) (symHolds (l := .ind b) Y T' z)))

/-! ## A letter for a class or a relation, as an argument -/
/-- f{φ!} holds if fφ, whatever the kind of the symbol, -/
theorem el_of_letter (u : Arg) (φ : V u.ty) (f : V u.ty → QF V) : QThm S (imp (f φ) (Arg.el u (Arg.app u φ) f)) :=
  have k (H : V u.ty → QF V) (h : QThm S (H φ)) : QThm S (imp (f φ) (ex fun φ => QF.and (H φ) (f φ))) :=
    qsyl (QThm.mp h (QL.t3_2 _ _)) (q10_24 (fun φ => QF.and (H φ) (f φ)) φ)
  match u, φ, f, k with
  | .ind _, _, _, _ => QL.t2_08 _
  | .cls (.ind _), _, _, k => k _ (q10_11 fun _ => QL.t4_2 _)
  | .cls (.cls _), _, _, k => k _ (q10_11 fun _ => QL.t4_2 _)
  | .cls (.rel _ _), _, _, k => k _ (q10_11 fun _ => QL.t4_2 _)
  | .rel (.ind _) (.ind _), _, _, k => k _ (q11_11 fun _ _ => QL.t4_2 _)
  | .rel (.ind _) (.cls _), _, _, k => k _ (q11_11 fun _ _ => QL.t4_2 _)
  | .rel (.ind _) (.rel _ _), _, _, k => k _ (q11_11 fun _ _ => QL.t4_2 _)
  | .rel (.cls _) _, _, _, k => k _ (q11_11 fun _ _ => QL.t4_2 _)
  | .rel (.rel _ _) _, _, _, k => k _ (q11_11 fun _ _ => QL.t4_2 _)
/-- and only if f holds of something. -/
theorem ex_of_el (u : Arg) (X : Sym V u) (f : V u.ty → QF V) : QThm S (imp (Arg.el u X f) (ex f)) :=
  match u, X, f with
  | .ind _, x, f => q10_24 f x
  | .cls (.ind _), _, _ => q10_11_28 fun _ => QL.t3_27 _ _
  | .cls (.cls _), _, _ => q10_11_28 fun _ => QL.t3_27 _ _
  | .cls (.rel _ _), _, _ => q10_11_28 fun _ => QL.t3_27 _ _
  | .rel (.ind _) (.ind _), _, _ => q10_11_28 fun _ => QL.t3_27 _ _
  | .rel (.ind _) (.cls _), _, _ => q10_11_28 fun _ => QL.t3_27 _ _
  | .rel (.ind _) (.rel _ _), _, _ => q10_11_28 fun _ => QL.t3_27 _ _
  | .rel (.cls _) _, _, _ => q10_11_28 fun _ => QL.t3_27 _ _
  | .rel (.rel _ _) _, _, _ => q10_11_28 fun _ => QL.t3_27 _ _

/-! ## The product through relations -/
section Product
variable {n : Nat}
/-- z(y, w) for a letter z, the class w being an argument -/
abbrev at2 (z : V (relN b n).ty) (y : V b) (w : V (clsUp n).ty) : QF V := Arg.el (clsUp n) (Arg.app (clsUp n) w) fun θ => .app2 z y θ
/-- z' is z as a relation. -/
abbrev sameRel (z z' : V (relN b n).ty) : QF V := .all fun y => .all fun w => iff (at2 z y w) (at2 z' y w)
/-- xRz and zTy, for letters, are ✱21·08 with z as an argument. -/
theorem left_letter (R : V (Arg.rel (.ind a) (relN b n)).ty) (x : V a) (z : V (relN b n).ty) :
    QThm S (iff (symHolds (k := .ind a) (l := relN b n) x (Arg.app (.rel (.ind a) (relN b n)) R) (Arg.app (relN b n) z))
      (ex fun z' => QF.and (sameRel z z') (.app2 R x z'))) :=
  match n with
  | 0 => holds_app (fun φ x z => ex fun z' => QF.and (sameRel z z') (.app2 φ x z')) R x z
  | _ + 1 => holds_app (fun φ x z => ex fun z' => QF.and (sameRel z z') (.app2 φ x z')) R x z
where
  holds_app {σ τ : Ty} (el : V (Ty.pred2 σ τ) → V σ → V τ → QF V) (R : V (Ty.pred2 σ τ)) (x : V σ) (z : V τ) :
      QThm S (iff (ex fun φ => QF.and (.all fun χ => .all fun θ => iff (el R χ θ) (el φ χ θ)) (el φ x z)) (el R x z)) :=
    qiffI (QThm.mp (q10_11 fun φ => QThm.mp (qsyl (q11_1 (fun χ θ => iff (el R χ θ) (el φ χ θ)) x z) (QL.t3_27 _ _)) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _)))
      (qsyl (QThm.mp (q11_11 fun _ _ => QL.t4_2 _) (QL.t3_2 _ _)) (q10_24 (fun φ => QF.and (.all fun χ => .all fun θ => iff (el R χ θ) (el φ χ θ)) (el φ x z)) R))
theorem right_letter (T : V (Arg.rel (relN b n) (.ind b)).ty) (z : V (relN b n).ty) (y : V b) :
    QThm S (iff (symHolds (k := relN b n) (l := .ind b) (Arg.app (relN b n) z) (Arg.app (.rel (relN b n) (.ind b)) T) y)
      (ex fun z' => QF.and (sameRel z z') (.app2 T z' y))) :=
  match n with
  | 0 => left_letter.holds_app (fun φ z y => ex fun z' => QF.and (sameRel z z') (.app2 φ z' y)) T z y
  | _ + 1 => left_letter.holds_app (fun φ z y => ex fun z' => QF.and (sameRel z z') (.app2 φ z' y)) T z y
end Product

/-- The logic of it: P(x, y) is F | G, F and G being what `RowOf` and `inDom` give, and z an argument of them as a relation. -/
theorem logic {U : Ty} (H : V (Ty.pred2 b U) → V b → V U → QF V) (h1 : ∀ z y w, QThm S (imp (.app2 z y w) (H z y w)))
    (h2 : ∀ z y w, QThm S (imp (H z y w) (ex fun θ => .app2 z y θ))) (hU : QThm S (ex fun _ : V U => T)) (P : V a → V b → QF V) (x : V a) (y : V b)
    (hz : QThm S (ex fun z : V (Ty.pred2 b U) => .all fun y => .all fun w => iff (.app2 z y w) (P x y)))
    (R : V (Ty.pred2 a (Ty.pred2 b U))) (T' : V (Ty.pred2 (Ty.pred2 b U) b)) :
    let same z z' := .all fun y => .all fun w => iff (H z y w) (H z' y w)
    QThm S (imp (QF.and (fiff2 (fun x z => .all fun y => .all fun w => iff (.app2 z y w) (P x y)) fun x z => .app2 R x z)
        (fiff2 (fun z y => ex fun w => .app2 z y w) fun z y => .app2 T' z y))
      (iff (P x y) (ex fun z => QF.and (ex fun z' => QF.and (same z z') (.app2 R x z')) (ex fun z' => QF.and (same z z') (.app2 T' z' y))))) :=
  let F : V a → V (Ty.pred2 b U) → QF V := fun x z => .all fun y => .all fun w => iff (.app2 z y w) (P x y)
  let G : V (Ty.pred2 b U) → V b → QF V := fun z y => ex fun w => .app2 z y w
  let same z z' : QF V := .all fun y => .all fun w => iff (H z y w) (H z' y w)
  let E := QF.and (fiff2 F fun x z => .app2 R x z) (fiff2 G fun z y => .app2 T' z y)
  have f z : QThm S (imp E (iff (F x z) (.app2 R x z))) := qsyl (QL.t3_26 _ _) (q11_1 (fun x z => iff (F x z) (.app2 R x z)) x z)
  have g z : QThm S (imp E (iff (G z y) (.app2 T' z y))) := qsyl (QL.t3_27 _ _) (q11_1 (fun z y => iff (G z y) (.app2 T' z y)) z y)
  have refl z : QThm S (same z z) := q11_11 fun _ _ => QL.t4_2 _
  have into z : QThm S (imp E (imp (F x z) (imp (P x y) (QF.and (ex fun z' => QF.and (same z z') (.app2 R x z')) (ex fun z' => QF.and (same z z') (.app2 T' z' y)))))) :=
    ex_use hU fun w =>
      have k1 : QThm S (imp (F x z) (imp (P x y) (G z y))) :=
        qimpImpTransR (qsyl (q11_1 (fun y w => iff (.app2 z y w) (P x y)) y w) (QL.t3_27 _ _)) (q10_24 (fun w => .app2 z y w) w)
      have k2 : QThm S (imp (.app2 R x z) (ex fun z' => QF.and (same z z') (.app2 R x z'))) :=
        qsyl (QThm.mp (refl z) (QL.t3_2 _ _)) (q10_24 (fun z' => QF.and (same z z') (.app2 R x z')) z)
      have k3 : QThm S (imp (.app2 T' z y) (ex fun z' => QF.and (same z z') (.app2 T' z' y))) :=
        qsyl (QThm.mp (refl z) (QL.t3_2 _ _)) (q10_24 (fun z' => QF.and (same z z') (.app2 T' z' y)) z)
      QThm.mp (QThm.mp (qandI (qandI (f z) (g z)) (qandI k1 (qandI k2 k3))) (join _ _ _ _ _ _ _ _)) (QL.t2_02 _ _)
  have from_ z z' z'' : QThm S (imp E (imp (QF.and (same z z') (.app2 R x z')) (imp (QF.and (same z z'') (.app2 T' z'' y)) (P x y)))) :=
    -- z''(y, w) for some w, so H of z'', of z and of z', so z'(y, θ) for some θ, so P(x, y)
    have m w : QThm S (imp (QF.and (same z z') (same z z'')) (imp (F x z') (imp (.app2 z'' y w) (P x y)))) :=
      have a1 : QThm S (imp (same z z') (iff (H z y w) (H z' y w))) := q11_1 (fun y w => iff (H z y w) (H z' y w)) y w
      have a2 : QThm S (imp (same z z'') (iff (H z y w) (H z'' y w))) := q11_1 (fun y w => iff (H z y w) (H z'' y w)) y w
      have a3 : QThm S (imp (F x z') (imp (ex fun θ => .app2 z' y θ) (P x y))) :=
        qsyl (q10_11_21 fun θ => qsyl (q11_1 (fun y w => iff (.app2 z' y w) (P x y)) y θ) (QL.t3_26 _ _)) (qiffMp (q10_23 _ _))
      QThm.mp (qandI (qandI a1 a2) (qandI a3 (qandI (h1 z'' y w) (h2 z' y w)))) (chain _ _ _ _ _ _ _ _ _)
    have m' : QThm S (imp (QF.and (same z z') (same z z'')) (imp (F x z') (imp (G z'' y) (P x y)))) :=
      QThm.mp (qsyl (q10_11_21 fun w => QThm.mp (m w) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _))) (QL.t3_3 _ _ _)
    QThm.mp (qandI (qandI (f z') (g z'')) m') (fold _ _ _ _ _ _ _ _)
  have l : QThm S (imp E (imp (P x y) (ex fun z => QF.and (ex fun z' => QF.and (same z z') (.app2 R x z')) (ex fun z' => QF.and (same z z') (.app2 T' z' y))))) :=
    ex_use hz fun z => QThm.mp (qimpImpTransR (QThm.mp (into z) (QL.t3_31 _ _ _))
      (q10_24 (fun z => QF.and (ex fun z' => QF.and (same z z') (.app2 R x z')) (ex fun z' => QF.and (same z z') (.app2 T' z' y))) z)) (order _ _ _)
  have r : QThm S (imp E (imp (ex fun z => QF.and (ex fun z' => QF.and (same z z') (.app2 R x z')) (ex fun z' => QF.and (same z z') (.app2 T' z' y))) (P x y))) :=
    ex_under fun z => qsyl (ex_under fun z' => QThm.mp (ex_under fun z'' => QThm.mp (from_ z z' z'') (QL.t3_31 _ _ _)) (QL.t3_3 _ _ _)) (QL.t3_31 _ _ _)
  qcomp l r
where
  join (e p r t g r' t' q : QF V) : QThm S (imp (QF.and (QF.and (imp e (iff p r)) (imp e (iff g t))) (QF.and (imp p (imp q g)) (QF.and (imp r r') (imp t t'))))
    (imp e (imp p (imp q (QF.and r' t'))))) := byLogic% 20000
  chain (s s' h h' h'' f p a x : QF V) : QThm S (imp (QF.and (QF.and (imp s (iff h h')) (imp s' (iff h h''))) (QF.and (imp f (imp x p)) (QF.and (imp a h'') (imp h' x))))
    (imp (QF.and s s') (imp f (imp a p)))) := byLogic% 20000
  fold (e f r g t s s' p : QF V) : QThm S (imp (QF.and (QF.and (imp e (iff f r)) (imp e (iff g t))) (imp (QF.and s s') (imp f (imp g p))))
    (imp e (imp (QF.and s r) (imp (QF.and s' t) p)))) := byLogic% 20000
  order (e f q : QF V) : QThm S (imp (imp (QF.and e f) q) (imp f (imp e q))) := byLogic% 1000
  ex_under {τ : Ty} {e q : QF V} {φ : V τ → QF V} (h : ∀ z, QThm S (imp e (imp (φ z) q))) : QThm S (imp e (imp (ex φ) q)) :=
    qsyl (q10_11_21 h) (qiffMp (q10_23 _ _))

/-- **✱12·11 from ✱34·1 with relations for middle terms**: for all that is written out with predicative letters as a function of x and y, x of type a and
    y of type b. -/
theorem rep2_of_relations (hS : Presupposes .orders S) (h : Printed34_1_relations S a b) (A : Frm V [a, b]) (hA : A.PredLetters) :
    Rep2 S fun x y => A.den (x, y, ()) :=
  let n := A.idle.ord
  let U := (clsUp n).ty
  have hn : n ≤ U.ord := Nat.le_trans (Nat.le_succ n) (Nat.le_of_eq (clsUp_ord n).symm)
  have hU : A.Ok (Apparent.orders.at_ U) U.ord := (Frm.ok_orders hA).wide (fun _ t => rep1_of_sums_by.ofOrd (Nat.le_trans (Nat.le_of_ble_eq_true t) hn)) hn
  have some_ : QThm S (ex fun _ : V U => T) := 
    Eq.subst (motive := fun U : Ty => QThm S (ex fun _ : V U => T)) (clsUp_ty n).symm (ex_fn hS.low (memTy n))
  ex_use2 (rep_rowIs (w := .orders) nofun hS A hU) (rep_inDom (w := .orders) nofun hS b U) fun R T' =>
    rep2_of_agree (fun x y => qimpIffTransR
        (logic (fun z y w => at2 z y w) (fun z y w => el_of_letter (clsUp n) w fun θ => .app2 z y θ) (fun z y w => ex_of_el (clsUp n) (Arg.app (clsUp n) w) fun θ => .app2 z y θ)
          some_ (fun x y => A.den (x, y, ())) x y (ex_row hS A hU x) R T')
        (q10_11_281 fun z => qandIffCongr (qiffSymm (left_letter R x z)) (qiffSymm (right_letter T' z y))))
      (rep2_of_holds hS.low _ fun x y => qiffMpr (h n R T' x y))
/-- **✱12·1 likewise**, x being of type a: φx is written as a function of x and an x'. -/
theorem rep1_of_relations (hS : Presupposes .orders S) (h : Printed34_1_relations S a a) (A : Frm V [a]) (hA : A.PredLetters) :
    Rep1 S fun x => A.den (x, ()) := rep1_of_rep2 hS.low A (rep2_of_relations hS h _ (hA.put _))
/-- With ✱12·1 and ✱12·11, ✱34·1 holds there too (the library's `qsym34_1`). -/
theorem printed_relations_of_red [Reducibility S] : Printed34_1_relations S a b := fun _ _ _ _ _ => qsym34_1 _ _ _ _
end WithoutRed
end PM

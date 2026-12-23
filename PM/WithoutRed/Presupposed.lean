import PM.WithoutRed.Periodic
import PM.WithoutRed.Constant
/-!
  Comprehension with apparent variables (docs/REDUCIBILITY_MAP_RELATIONS.md).

  "A predicative function of a variable argument is one which involves no totality except that of the possible values of the
  argument, and those that are presupposed by any one of the possible arguments" (Introduction, p. 57). For an individual x
  that is the totality of individuals, so that `(∃y) . xRy` is a predicative function of x; for φ!ẑ it is that of the
  individuals too, and that of the functions φ!ẑ. By pp. 172 and 175 a predicative function has no apparent variable at all.

  `Frm V Γ` is a formula written out: built by ∼, ∨ and quantifiers from elementary propositions and applications, a term
  being a place, one for each type in Γ, or a variable of V. Its value at values for the places is `Frm.den`. So no such
  formula compares variables, and it is one formula for all values of its apparent variables.

  Which apparent variables a function may have (`Apparent`) is said by the types of its arguments: individuals only; those that an
  argument presupposes, as p. 57 has it, which are of the type of an argument, or of the type of an argument of such a one, and so on
  down to individuals (`brings`); or, more widely, all of no higher order than an argument, since p. 56 goes by order.

  `Frm.Ok P n` limits a formula as a function of arguments of order n at most: P says of what types its apparent variables may be. What
  is applied is of order n + 1 at most, and predicative if it is applied to a place. So F!(φ!ẑ, x), as a function of an individual
  x, is left out, and what is proved with these formulas holds on both readings of F! (docs/REDUCIBILITY_MAP.md).

  `Presupposes w S`: the system S has comprehension at least for these. The style of the Introduction with real variables at
  their own order has it (`presupposes_lowestOrder`), and so has `sysWithin w`, which grants exactly these. That system is
  within the bounds under which propositions are shown to fail at a letter and at `x = a` (`writtenOnly_within`,
  `firstOrderOnly_within`), and within that of PM/WithoutRed/Exchange.lean (`individualsOnly_within`).
-/
namespace PM
namespace WithoutRed
open QF

/-! ## Formulas written out -/
-- No injectivity lemmas are generated for these types: none is used.
set_option genInjectivity false in
/-- a place of type a among those of Γ -/
inductive Place : List Ty → Ty → Type where
  | z {τ : Ty} {Γ : List Ty} : Place (τ :: Γ) τ
  | s {τ a : Ty} {Γ : List Ty} : Place Γ a → Place (τ :: Γ) a
/-- values for the places -/
def Env (V : Ty → Type) : List Ty → Type
  | [] => Unit
  | τ :: Γ => V τ × Env V Γ
def Place.get {V : Ty → Type} : {Γ : List Ty} → {a : Ty} → Place Γ a → Env V Γ → V a
  | _, _, .z, e => e.1
  | _, _, .s i, e => i.get e.2
set_option genInjectivity false in
/-- a term: a place, or a variable of V -/
inductive Term (V : Ty → Type) (Γ : List Ty) (a : Ty) where
  | place : Place Γ a → Term V Γ a
  | var : V a → Term V Γ a
def Term.get {V : Ty → Type} {Γ : List Ty} {a : Ty} : Term V Γ a → Env V Γ → V a
  | .place i, e => i.get e
  | .var x, _ => x
set_option genInjectivity false in
inductive Frm (V : Ty → Type) : List Ty → Type where
  | atom {Γ : List Ty} (P : String) (xs : List (Term V Γ .ind)) : Frm V Γ
  | app1 {Γ : List Ty} {a : Ty} {k : Nat} (f : Term V Γ (.fn1 a k)) (x : Term V Γ a) : Frm V Γ
  | app2 {Γ : List Ty} {a b : Ty} {k : Nat} (f : Term V Γ (.fn2 a b k)) (x : Term V Γ a) (y : Term V Γ b) : Frm V Γ
  | neg {Γ : List Ty} : Frm V Γ → Frm V Γ
  | or {Γ : List Ty} : Frm V Γ → Frm V Γ → Frm V Γ
  | all {Γ : List Ty} (τ : Ty) : Frm V (τ :: Γ) → Frm V Γ
/-- the formula at these values for its places -/
def Frm.den {V : Ty → Type} : {Γ : List Ty} → Frm V Γ → Env V Γ → QF V
  | _, .atom P xs, e => .atom P (xs.map (·.get e))
  | _, .app1 f x, e => .app1 (f.get e) (x.get e)
  | _, .app2 f x y, e => .app2 (f.get e) (x.get e) (y.get e)
  | _, .neg A, e => .neg (A.den e)
  | _, .or A B, e => .or (A.den e) (B.den e)
  | _, .all τ A, e => .all fun z : V τ => A.den (z, e)

/-! ## Which apparent variables are granted -/
def isInd : Ty → Bool
  | .ind => true
  | .fn1 _ _ => false
  | .fn2 _ _ _ => false
theorem isInd_eq : {τ : Ty} → isInd τ = true → τ = .ind
  | .ind, _ => rfl
  | .fn1 _ _, h => Bool.noConfusion h
  | .fn2 _ _ _, h => Bool.noConfusion h
private theorem and_t : {p q : Bool} → (p && q) = true → p = true ∧ q = true
  | true, true, _ => ⟨rfl, rfl⟩
private theorem or_t : {p q : Bool} → (p || q) = true → p = true ∨ q = true
  | true, _, _ => .inl rfl
  | false, true, _ => .inr rfl
private theorem t_or : {p q : Bool} → p = true ∨ q = true → (p || q) = true
  | true, _, _ => rfl
  | false, _, .inr h => h
  | false, _, .inl h => Bool.noConfusion h
private theorem not_t : {p : Bool} → (!p) = true → p = false
  | false, _ => rfl
/-- An argument of type a presupposes the totality of the values of its type, and of the types of its arguments, and so on: does it bring τ? -/
def brings : Ty → Ty → Bool
  | .ind, τ => isInd τ
  | .fn1 a k, τ => decide (Ty.fn1 a k = τ) || brings a τ
  | .fn2 a b k, τ => decide (Ty.fn2 a b k = τ) || (brings a τ || brings b τ)
theorem brings_ord : {a τ : Ty} → brings a τ = true → τ.ord ≤ a.ord
  | .ind, _, h => isInd_eq h ▸ Nat.le_refl _
  | .fn1 _ k, _, h => match or_t h with
    | .inl h => of_decide_eq_true h ▸ Nat.le_refl _
    | .inr h => Nat.le_trans (brings_ord h) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ k))
  | .fn2 _ _ k, _, h => match or_t h with
    | .inl h => of_decide_eq_true h ▸ Nat.le_refl _
    | .inr h => Nat.le_trans (match or_t h with
        | .inl h => Nat.le_trans (brings_ord h) (le_max_left' _ _)
        | .inr h => Nat.le_trans (brings_ord h) (le_max_right' _ _)) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ k))
/-- the apparent variables granted in a function, besides individuals -/
inductive Apparent where
  /-- none -/
  | individuals
  /-- those "that are presupposed by any one of the possible arguments", and those of the arguments' own types (p. 57) -/
  | presupposed
  /-- all of no higher order than an argument (p. 56) -/
  | orders
/-- An apparent variable of type τ is granted in a function with an argument of type a. -/
def Apparent.at_ (w : Apparent) (a τ : Ty) : Bool := isInd τ || match w with
  | .individuals => false
  | .presupposed => brings a τ
  | .orders => Nat.ble τ.ord a.ord
theorem Apparent.ord {a τ : Ty} (w : Apparent) (h : w.at_ a τ = true) : τ.ord ≤ a.ord := match w, or_t h with
  | _, .inl h => isInd_eq h ▸ Nat.zero_le _
  | .presupposed, .inr h => brings_ord h
  | .orders, .inr h => Nat.le_of_ble_eq_true h
theorem Apparent.ord2 {a b τ : Ty} (w : Apparent) (h : (w.at_ a τ || w.at_ b τ) = true) : τ.ord ≤ max a.ord b.ord := match or_t h with
  | .inl h => Nat.le_trans (w.ord h) (le_max_left' _ _)
  | .inr h => Nat.le_trans (w.ord h) (le_max_right' _ _)
/-- What an argument presupposes is of no higher order than it. -/
theorem Apparent.wide {a τ : Ty} (w : Apparent) (h : w.at_ a τ = true) : Apparent.orders.at_ a τ = true :=
  t_or (.inr (Nat.ble_eq_true_of_le (w.ord h)))
/-- Individuals are always granted. -/
theorem Apparent.narrow {a τ : Ty} (w : Apparent) (h : Apparent.individuals.at_ a τ = true) : w.at_ a τ = true := match or_t h with
  | .inl h => t_or (.inl h)
def Term.IsPlace {V : Ty → Type} {Γ : List Ty} {a : Ty} : Term V Γ a → Prop
  | .place _ => True
  | .var _ => False
/-- Its apparent variables are of the types for which P holds, and what is applied is of order n + 1 at most, and predicative if it is
    applied to a place. -/
def Frm.Ok {V : Ty → Type} (P : Ty → Bool) (n : Nat) : {Γ : List Ty} → Frm V Γ → Prop
  | _, .atom _ _ => True
  | _, @Frm.app1 _ _ a k _ x => (Ty.fn1 a k).ord ≤ n + 1 ∧ (¬ x.IsPlace ∨ k = 0)
  | _, @Frm.app2 _ _ a b k _ x y => (Ty.fn2 a b k).ord ≤ n + 1 ∧ ((¬ x.IsPlace ∧ ¬ y.IsPlace) ∨ k = 0)
  | _, .neg A => A.Ok P n
  | _, .or A B => A.Ok P n ∧ B.Ok P n
  | _, .all τ A => P τ = true ∧ A.Ok P n

variable {V : Ty → Type} {S : Sys V} {a b : Ty}
/-- ψ is such a formula, as a function of x. -/
def Within (w : Apparent) (ψ : V a → QF V) : Prop := ∃ A : Frm V [a], A.Ok (w.at_ a) a.ord ∧ ψ = fun x => A.den (x, ())
/-- The same for a function of two variables. -/
def Within2 (w : Apparent) (ψ : V a → V b → QF V) : Prop :=
  ∃ A : Frm V [a, b], A.Ok (fun τ => w.at_ a τ || w.at_ b τ) (max a.ord b.ord) ∧ ψ = fun x y => A.den (x, y, ())
/-- The system has comprehension at least for these formulas, at predicative types. -/
structure Presupposes (w : Apparent) (S : Sys V) : Prop where
  compr : S.compr = true
  b1 : ∀ {a : Ty} (ψ : V a → QF V), Within w ψ → S.style.adm1 0 ψ
  b2 : ∀ {a b : Ty} (ψ : V a → V b → QF V), Within2 w ψ → S.style.adm2 0 ψ
theorem rep1_within {w : Apparent} (hS : Presupposes w S) (ψ : V a → QF V) (h : Within w ψ) : Rep1 S ψ :=
  .compr1 hS.compr ψ (hS.b1 ψ h)
theorem rep2_within {w : Apparent} (hS : Presupposes w S) (ψ : V a → V b → QF V) (h : Within2 w ψ) : Rep2 S ψ :=
  .compr2 hS.compr ψ (hS.b2 ψ h)

/-- The system grants matrices, and, in functions of one or of two individuals, apparent variables for individuals too: at least what is
    predicative on the second reading. -/
structure ForIndividuals (S : Sys V) : Prop where
  low : Low false S
  b1 : ∀ ψ : V .ind → QF V, Within .individuals ψ → S.style.adm1 0 ψ
  b2 : ∀ ψ : V .ind → V .ind → QF V, Within2 .individuals ψ → S.style.adm2 0 ψ

/-! A test by computation, for the programs that look for proofs. -/
def Term.isPlace {Γ : List Ty} {a : Ty} : Term V Γ a → Bool
  | .place _ => true
  | .var _ => false
def Frm.ok (P : Ty → Bool) (n : Nat) : {Γ : List Ty} → Frm V Γ → Bool
  | _, .atom _ _ => true
  | _, @Frm.app1 _ _ a k _ x => Nat.ble (Ty.fn1 a k).ord (n + 1) && (!x.isPlace || Nat.beq k 0)
  | _, @Frm.app2 _ _ a b k _ x y => Nat.ble (Ty.fn2 a b k).ord (n + 1) && ((!x.isPlace && !y.isPlace) || Nat.beq k 0)
  | _, .neg A => A.ok P n
  | _, .or A B => A.ok P n && B.ok P n
  | _, .all τ A => P τ && A.ok P n
theorem Term.not_isPlace {Γ : List Ty} {a : Ty} : {t : Term V Γ a} → t.isPlace = false → ¬ t.IsPlace
  | .var _, _ => fun h => h
theorem Frm.ok_iff {P : Ty → Bool} {n : Nat} : {Γ : List Ty} → {A : Frm V Γ} → A.ok P n = true → A.Ok P n
  | _, .atom _ _, _ => trivial
  | _, .app1 _ _, h => ⟨Nat.le_of_ble_eq_true (and_t h).1, match or_t (and_t h).2 with
      | .inl h => .inl (Term.not_isPlace (not_t h))
      | .inr h => .inr (Nat.eq_of_beq_eq_true h)⟩
  | _, .app2 _ _ _, h => ⟨Nat.le_of_ble_eq_true (and_t h).1, match or_t (and_t h).2 with
      | .inl h => .inl ⟨Term.not_isPlace (not_t (and_t h).1), Term.not_isPlace (not_t (and_t h).2)⟩
      | .inr h => .inr (Nat.eq_of_beq_eq_true h)⟩
  | _, .neg A, h => ok_iff (A := A) h
  | _, .or _ _, h => ⟨ok_iff (and_t h).1, ok_iff (and_t h).2⟩
  | _, .all _ _, h => ⟨(and_t h).1, ok_iff (and_t h).2⟩
theorem rep1_frm {w : Apparent} (hS : Presupposes w S) (A : Frm V [a]) (h : A.ok (w.at_ a) a.ord = true) : Rep1 S fun x => A.den (x, ()) :=
  rep1_within hS _ ⟨A, Frm.ok_iff h, rfl⟩
theorem rep2_frm {w : Apparent} (hS : Presupposes w S) (A : Frm V [a, b])
    (h : A.ok (fun τ => w.at_ a τ || w.at_ b τ) (max a.ord b.ord) = true) : Rep2 S fun x y => A.den (x, y, ()) :=
  rep2_within hS _ ⟨A, Frm.ok_iff h, rfl⟩

theorem rep1_ind (hS : ForIndividuals S) (A : Frm V [.ind]) (h : A.ok (Apparent.individuals.at_ .ind) (Ty.ord .ind) = true) :
    Rep1 S fun x : V .ind => A.den (x, ()) := .compr1 hS.low.compr _ (hS.b1 _ ⟨A, Frm.ok_iff h, rfl⟩)
theorem rep2_ind (hS : ForIndividuals S) (A : Frm V [.ind, .ind])
    (h : A.ok (fun τ => Apparent.individuals.at_ .ind τ || Apparent.individuals.at_ .ind τ) (max (Ty.ord .ind) (Ty.ord .ind)) = true) :
    Rep2 S fun x y : V .ind => A.den (x, y, ()) := .compr2 hS.low.compr _ (hS.b2 _ ⟨A, Frm.ok_iff h, rfl⟩)

/-! A class context or a relation context with an equivalent defining function -/
theorem iff_right_congr {p q r : QF V} (h : QThm S (iff q r)) : QThm S (iff (iff p q) (iff p r)) :=
  iff_neg' (iff_or' (iff_neg' (iff_or' (iff_refl' _) h)) (iff_neg' (iff_or' (iff_neg' h) (iff_refl' _))))
theorem cls_congr {ψ ψ' : V a → QF V} {G G' : V (Ty.pred1 a) → QF V} (h : ∀ x, QThm S (iff (ψ x) (ψ' x)))
    (k : ∀ φ, QThm S (iff (G φ) (G' φ))) : QThm S (iff (cls ψ G) (cls ψ' G')) :=
  q10_11_281 fun φ => iff_neg' (iff_or' (iff_neg' (iff_all' _ _ fun x => iff_right_congr (h x))) (iff_neg' (k φ)))
theorem rel_congr {ψ ψ' : V a → V b → QF V} {G G' : V (Ty.pred2 a b) → QF V} (h : ∀ x y, QThm S (iff (ψ x y) (ψ' x y)))
    (k : ∀ φ, QThm S (iff (G φ) (G' φ))) : QThm S (iff (rel ψ G) (rel ψ' G')) :=
  q10_11_281 fun φ => iff_neg' (iff_or' (iff_neg' (iff_all' _ _ fun x => iff_all' _ _ fun y => iff_right_congr (h x y))) (iff_neg' (k φ)))

/-! Identity of classes of classes, and of relations of classes: `X = Y` by ✱13·01, ✱20·08 and ✱21·08 for X and Y. `EL φ χ θ` is
    φ!(χ, θ) with the classes χ and θ eliminated. If X is given by a predicative function, then it is formal equivalence. -/
theorem mixEq1 {τ σ : Ty} (EL : V τ → V σ → QF V) (Ψ Χ : V σ → QF V)
    (mono : ∀ φ θ χ, QThm S (imp (ident φ θ) (iff (EL φ χ) (EL θ χ)))) (hr : QThm S (ex fun φ => .all fun χ => iff (Ψ χ) (EL φ χ))) :
    QThm S (iff (ex fun φ => QF.and (.all fun χ => iff (Ψ χ) (EL φ χ)) (ex fun θ => QF.and (.all fun χ => iff (Χ χ) (EL θ χ)) (ident φ θ)))
      (fiff Ψ Χ)) :=
  let A (Ψ : V σ → QF V) (φ : V τ) : QF V := .all fun χ => iff (Ψ χ) (EL φ χ)
  have h1 (φ θ : V τ) : QThm S (imp (QF.and (A Ψ φ) (QF.and (A Χ θ) (ident φ θ))) (fiff Ψ Χ)) := q10_11_21 fun χ =>
    have k1 := qsyl (QL.t3_26 (A Ψ φ) (QF.and (A Χ θ) (ident φ θ))) (q10_1 (fun χ => iff (Ψ χ) (EL φ χ)) χ)
    have k2 := qsyl (qsyl (QL.t3_27 (A Ψ φ) (QF.and (A Χ θ) (ident φ θ))) (QL.t3_26 _ _)) (q10_1 (fun χ => iff (Χ χ) (EL θ χ)) χ)
    have k3 := qsyl (qsyl (QL.t3_27 (A Ψ φ) (QF.and (A Χ θ) (ident φ θ))) (QL.t3_27 _ _)) (mono φ θ χ)
    qimpIffTrans (qimpIffTrans k1 k3) (qimpIffSymm k2)
  have h2 (φ : V τ) : QThm S (imp (QF.and (fiff Ψ Χ) (A Ψ φ)) (A Χ φ)) := q10_11_21 fun χ =>
    qimpIffTrans (qimpIffSymm (qsyl (QL.t3_26 _ _) (q10_1 (fun χ => iff (Ψ χ) (Χ χ)) χ))) (qsyl (QL.t3_27 _ _) (q10_1 (fun χ => iff (Ψ χ) (EL φ χ)) χ))
  qiffI
    (QThm.mp (q10_11 fun φ => QThm.mp (QThm.mp (q10_11 fun θ => QThm.mp (QThm.mp (h1 φ θ) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _))
      (qiffMp (q10_23 _ _)) |> fun h => QThm.mp h (QL.t2_04 _ _ _)) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _)))
    (QThm.mp hr (QThm.mp (q10_11 fun φ => QThm.mp (QThm.mp
      (qsyl (qcomp (QL.t3_27 (fiff Ψ Χ) (A Ψ φ)) (qsyl (qcomp (h2 φ) (QThm.mp (q13_15 φ) (QL.t2_02 _ _)))
        (q10_24 (fun θ => QF.and (A Χ θ) (ident φ θ)) φ))) (q10_24 (fun φ => QF.and (A Ψ φ) (ex fun θ => QF.and (A Χ θ) (ident φ θ))) φ))
      (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)) (qiffMp (q10_23 (A Ψ) _))))
theorem mixEq2 {τ σ ρ : Ty} (EL : V τ → V σ → V ρ → QF V) (Ψ Χ : V σ → V ρ → QF V)
    (mono : ∀ φ θ χ ζ, QThm S (imp (ident φ θ) (iff (EL φ χ ζ) (EL θ χ ζ))))
    (hr : QThm S (ex fun φ => .all fun χ => .all fun ζ => iff (Ψ χ ζ) (EL φ χ ζ))) :
    QThm S (iff (ex fun φ => QF.and (.all fun χ => .all fun ζ => iff (Ψ χ ζ) (EL φ χ ζ))
      (ex fun θ => QF.and (.all fun χ => .all fun ζ => iff (Χ χ ζ) (EL θ χ ζ)) (ident φ θ))) (fiff2 Ψ Χ)) :=
  let A (Ψ : V σ → V ρ → QF V) (φ : V τ) : QF V := .all fun χ => .all fun ζ => iff (Ψ χ ζ) (EL φ χ ζ)
  have h1 (φ θ : V τ) : QThm S (imp (QF.and (A Ψ φ) (QF.and (A Χ θ) (ident φ θ))) (fiff2 Ψ Χ)) := q10_11_21 fun χ => q10_11_21 fun ζ =>
    have k1 := qsyl (QL.t3_26 (A Ψ φ) (QF.and (A Χ θ) (ident φ θ))) (q11_1 (fun χ ζ => iff (Ψ χ ζ) (EL φ χ ζ)) χ ζ)
    have k2 := qsyl (qsyl (QL.t3_27 (A Ψ φ) (QF.and (A Χ θ) (ident φ θ))) (QL.t3_26 _ _)) (q11_1 (fun χ ζ => iff (Χ χ ζ) (EL θ χ ζ)) χ ζ)
    have k3 := qsyl (qsyl (QL.t3_27 (A Ψ φ) (QF.and (A Χ θ) (ident φ θ))) (QL.t3_27 _ _)) (mono φ θ χ ζ)
    qimpIffTrans (qimpIffTrans k1 k3) (qimpIffSymm k2)
  have h2 (φ : V τ) : QThm S (imp (QF.and (fiff2 Ψ Χ) (A Ψ φ)) (A Χ φ)) := q10_11_21 fun χ => q10_11_21 fun ζ =>
    qimpIffTrans (qimpIffSymm (qsyl (QL.t3_26 _ _) (q11_1 (fun χ ζ => iff (Ψ χ ζ) (Χ χ ζ)) χ ζ)))
      (qsyl (QL.t3_27 _ _) (q11_1 (fun χ ζ => iff (Ψ χ ζ) (EL φ χ ζ)) χ ζ))
  qiffI
    (QThm.mp (q10_11 fun φ => QThm.mp (QThm.mp (q10_11 fun θ => QThm.mp (QThm.mp (h1 φ θ) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _))
      (qiffMp (q10_23 _ _)) |> fun h => QThm.mp h (QL.t2_04 _ _ _)) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _)))
    (QThm.mp hr (QThm.mp (q10_11 fun φ => QThm.mp (QThm.mp
      (qsyl (qcomp (QL.t3_27 (fiff2 Ψ Χ) (A Ψ φ)) (qsyl (qcomp (h2 φ) (QThm.mp (q13_15 φ) (QL.t2_02 _ _)))
        (q10_24 (fun θ => QF.and (A Χ θ) (ident φ θ)) φ))) (q10_24 (fun φ => QF.and (A Ψ φ) (ex fun θ => QF.and (A Χ θ) (ident φ θ))) φ))
      (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)) (qiffMp (q10_23 (A Ψ) _))))
/-- X is given by the predicative function φ, if it is what φ gives. -/
theorem given1 {τ σ : Ty} (EL : V τ → V σ → QF V) (φ : V τ) : QThm S (ex fun θ => .all fun χ => iff (EL φ χ) (EL θ χ)) :=
  QThm.mp (q10_11 fun χ => QL.t4_2 (EL φ χ)) (q10_24 (fun θ => .all fun χ => iff (EL φ χ) (EL θ χ)) φ)
theorem given2 {τ σ ρ : Ty} (EL : V τ → V σ → V ρ → QF V) (φ : V τ) :
    QThm S (ex fun θ => .all fun χ => .all fun ζ => iff (EL φ χ ζ) (EL θ χ ζ)) :=
  QThm.mp (q11_11 fun χ ζ => QL.t4_2 (EL φ χ ζ)) (q10_24 (fun θ => .all fun χ => .all fun ζ => iff (EL φ χ ζ) (EL θ χ ζ)) φ)

/-! What is proved with quantifiers over individuals only holds where more are granted. -/
theorem Frm.Ok.mono {P Q : Ty → Bool} (hPQ : ∀ τ, P τ = true → Q τ = true) {n : Nat} : {Γ : List Ty} → {A : Frm V Γ} → A.Ok P n → A.Ok Q n
  | _, .atom _ _, _ => trivial
  | _, .app1 _ _, h => h
  | _, .app2 _ _ _, h => h
  | _, .neg A, h => mono hPQ (A := A) h
  | _, .or _ _, h => ⟨mono hPQ h.1, mono hPQ h.2⟩
  | _, .all _ _, h => ⟨hPQ _ h.1, mono hPQ h.2⟩
theorem or_imp {p q p' q' : Bool} (h : p = true → p' = true) (k : q = true → q' = true) (r : (p || q) = true) : (p' || q') = true :=
  t_or ((or_t r).imp h k)
theorem Presupposes.individuals {w : Apparent} (hS : Presupposes w S) : Presupposes .individuals S :=
  ⟨hS.compr, fun ψ ⟨A, h, e⟩ => hS.b1 ψ ⟨A, h.mono fun _ => w.narrow, e⟩,
    fun ψ ⟨A, h, e⟩ => hS.b2 ψ ⟨A, h.mono fun _ => or_imp w.narrow w.narrow, e⟩⟩
/-- What an argument presupposes is of no higher order than it, so these formulas are among those that go by order. -/
theorem Within.wide {w : Apparent} {ψ : V a → QF V} : Within w ψ → Within .orders ψ := fun ⟨A, h, e⟩ => ⟨A, h.mono fun _ => w.wide, e⟩
theorem Within2.wide {w : Apparent} {ψ : V a → V b → QF V} : Within2 w ψ → Within2 .orders ψ :=
  fun ⟨A, h, e⟩ => ⟨A, h.mono fun _ => or_imp w.wide w.wide, e⟩

/-! `Built false` is among them, so what is proved with comprehension for matrices holds here. -/
/-- what `Lvl` says of a formula, by its form -/
theorem lvl_parts {p : QF V} {m : Nat} (h : Lvl p m) : match p with
    | .app1 (a := a) (k := k) _ _ => (Ty.fn1 a k).ord ≤ m
    | .app2 (a := a) (b := b) (k := k) _ _ _ => (Ty.fn2 a b k).ord ≤ m
    | .neg p => Lvl p m
    | .or p q => Lvl p m ∧ Lvl q m
    | .atom _ _ => True
    | .all _ => True := by
  induction h with
  | app1 h => exact h
  | app2 h => exact h
  | neg h => exact h
  | or h k => exact ⟨h, k⟩
  | atom _ => trivial
  | all _ _ => trivial
theorem frm_matrix {P : Ty → Bool} {n : Nat} {Γ : List Ty} {p : QF V} (h : Lvl p (n + 1)) (m : IsMatrix p) :
    ∃ A : Frm V Γ, A.Ok P n ∧ (fun _ => p) = A.den := by
  induction m with
  | @atom P xs =>
    have e : ∀ xs : List (V .ind), (fun _ : Env V Γ => xs) = fun e => (xs.map Term.var).map (Term.get · e) := fun xs => by
      induction xs with
      | nil => rfl
      | cons x xs ih => exact congrArg (fun g : Env V Γ → List (V .ind) => fun e => x :: g e) ih
    exact ⟨.atom P (xs.map .var), trivial, congrArg (fun g : Env V Γ → List (V .ind) => fun e => QF.atom P (g e)) (e xs)⟩
  | @app1 a k f x => exact ⟨.app1 (.var f) (.var x), ⟨lvl_parts h, .inl fun h => h⟩, rfl⟩
  | @app2 a b k f x y => exact ⟨.app2 (.var f) (.var x) (.var y), ⟨lvl_parts h, .inl ⟨fun h => h, fun h => h⟩⟩, rfl⟩
  | neg _ ih => have ⟨A, h, e⟩ := ih (lvl_parts h); exact ⟨.neg A, h, congrArg (fun g => fun e => QF.neg (g e)) e⟩
  | @or p q _ _ ih1 ih2 =>
    have ⟨h1, h2⟩ := lvl_parts h
    have ⟨A, h, e⟩ := ih1 h1
    have ⟨B, k, e'⟩ := ih2 h2
    exact ⟨.or A B, ⟨h, k⟩, (congrArg (fun g => fun e => QF.or (g e) q) e).trans (congrArg (fun g => fun e => QF.or (A.den e) (g e)) e')⟩
/-- a term from an entry of `Built.atom`: a variable, or the place -/
def optTerm : Option (V .ind) → Term V [.ind] .ind
  | some c => .var c
  | none => .place .z
theorem optTerm_get : ∀ xs : List (Option (V .ind)),
    (fun x : V .ind => xs.map fun o => o.getD x) = fun x => (xs.map optTerm).map fun t => t.get (show Env V [.ind] from (x, ()))
  | [] => rfl
  | none :: xs => congrArg (fun g : V .ind → List (V .ind) => fun x => x :: g x) (optTerm_get xs)
  | some c :: xs => congrArg (fun g : V .ind → List (V .ind) => fun x => c :: g x) (optTerm_get xs)
theorem Built.within {w : Apparent} {ψ : V a → QF V} (h : Built false ψ) : Within w ψ := by
  induction h with
  | @const a p h k =>
    have ⟨A, h, e⟩ := frm_matrix (P := w.at_ a) (Γ := [a]) h (k rfl)
    exact ⟨A, h, congrArg (fun g => fun x => g (x, ())) e⟩
  | atom P xs => exact ⟨.atom P (xs.map optTerm), trivial, congrArg (fun g : V .ind → List (V .ind) => fun x => QF.atom P (g x)) (optTerm_get xs)⟩
  | app1 f => exact ⟨.app1 (.var f) (.place .z), ⟨Nat.le_refl _, .inr rfl⟩, rfl⟩
  | left f z h => exact ⟨.app2 (.var f) (.place .z) (.var z), ⟨Nat.succ_le_succ (max_le' (Nat.le_refl _) h), .inr rfl⟩, rfl⟩
  | right f z h => exact ⟨.app2 (.var f) (.var z) (.place .z), ⟨Nat.succ_le_succ (max_le' h (Nat.le_refl _)), .inr rfl⟩, rfl⟩
  | both f => exact ⟨.app2 (.var f) (.place .z) (.place .z), ⟨Nat.succ_le_succ (max_le' (Nat.le_refl _) (Nat.le_refl _)), .inr rfl⟩, rfl⟩
  | arg1 z => exact ⟨.app1 (.place .z) (.var z), ⟨Nat.le_succ _, .inl fun h => h⟩, rfl⟩
  | arg2 z w => exact ⟨.app2 (.place .z) (.var z) (.var w), ⟨Nat.le_succ _, .inl ⟨fun h => h, fun h => h⟩⟩, rfl⟩
  | neg _ ih => have ⟨A, h, e⟩ := ih; exact ⟨.neg A, h, congrArg (fun g => fun x => QF.neg (g x)) e⟩
  | @or _ ψ χ _ _ ih1 ih2 =>
    have ⟨A, h, e⟩ := ih1
    have ⟨B, k, e'⟩ := ih2
    exact ⟨.or A B, ⟨h, k⟩, by rw [e, e']; rfl⟩
  | all hq => cases hq
theorem Built2.within {w : Apparent} {ψ : V a → V b → QF V} (h : Built2 false ψ) : Within2 w ψ := by
  induction h with
  | @const p h k =>
    have ⟨A, h, e⟩ := frm_matrix (P := fun τ => w.at_ a τ || w.at_ b τ) (Γ := [a, b]) h (k rfl)
    exact ⟨A, h, congrArg (fun g => fun x y => g (x, y, ())) e⟩
  | app2 f => exact ⟨.app2 (.var f) (.place .z) (.place (.s .z)), ⟨Nat.le_refl _, .inr rfl⟩, rfl⟩
  | swap f => exact ⟨.app2 (.var f) (.place (.s .z)) (.place .z),
      ⟨Nat.succ_le_succ (max_le' (le_max_right' _ _) (le_max_left' _ _)), .inr rfl⟩, rfl⟩
  | fst f => exact ⟨.app1 (.var f) (.place .z), ⟨Nat.succ_le_succ (le_max_left' _ _), .inr rfl⟩, rfl⟩
  | snd f => exact ⟨.app1 (.var f) (.place (.s .z)), ⟨Nat.succ_le_succ (le_max_right' _ _), .inr rfl⟩, rfl⟩
  | neg _ ih => have ⟨A, h, e⟩ := ih; exact ⟨.neg A, h, congrArg (fun g => fun x y => QF.neg (g x y)) e⟩
  | @or ψ χ _ _ ih1 ih2 =>
    have ⟨A, h, e⟩ := ih1
    have ⟨B, k, e'⟩ := ih2
    exact ⟨.or A B, ⟨h, k⟩, by rw [e, e']; rfl⟩
  | all hq => cases hq
theorem Presupposes.low {w : Apparent} (hS : Presupposes w S) : Low false S :=
  ⟨hS.compr, fun ψ h => hS.b1 ψ h.within, fun ψ h => hS.b2 ψ h.within⟩

theorem Presupposes.forIndividuals {w : Apparent} (hS : Presupposes w S) : ForIndividuals S :=
  ⟨hS.low, fun ψ h => hS.individuals.b1 ψ h, fun ψ h => hS.individuals.b2 ψ h⟩

/-! ## Systems that have it -/
theorem Frm.lvl {P : Ty → Bool} {n : Nat} (hP : ∀ τ, P τ = true → τ.ord ≤ n) : {Γ : List Ty} → {A : Frm V Γ} → A.Ok P n → ∀ e, Lvl (A.den e) (n + 1)
  | _, .atom _ _, _, _ => .atom (Nat.succ_pos _)
  | _, .app1 _ _, h, _ => .app1 h.1
  | _, .app2 _ _ _, h, _ => .app2 h.1
  | _, .neg A, h, e => .neg (lvl hP (A := A) h e)
  | _, .or _ _, h, e => .or (lvl hP h.1 e) (lvl hP h.2 e)
  | _, .all _ _, h, e => .all (Nat.lt_succ_of_le (hP _ h.1)) fun z => lvl hP h.2 (z, e)
/-- The style of the Introduction (p. 56), real variables counting at their own order (p. 55), has it. -/
theorem presupposes_lowestOrder (w : Apparent) : Presupposes w (Sys.predicative (Style.of (V := V) .lowestOrder .ownOrder)) :=
  ⟨rfl, fun _ ⟨_, h, e⟩ x => e ▸ Frm.lvl (fun _ => w.ord) h (x, ()), fun _ ⟨_, h, e⟩ x y => e ▸ Frm.lvl (fun _ => w.ord2) h (x, y, ())⟩
/-- The system that grants exactly these, without ✱12·1 and ✱12·11. -/
abbrev sysWithin (w : Apparent) : Sys V := Sys.predicative ⟨fun k ψ => k = 0 ∧ Within w ψ, fun k ψ => k = 0 ∧ Within2 w ψ⟩
theorem presupposes_within (w : Apparent) : Presupposes w (sysWithin (V := V) w) := ⟨rfl, fun _ h => ⟨rfl, h⟩, fun _ h => ⟨rfl, h⟩⟩

/-! ## It is within the bounds under which propositions are shown to fail -/
/-- a term as a function of x: a variable, or x itself -/
inductive View (a : Ty) : {b : Ty} → (V a → V b) → Prop where
  | const {b : Ty} (c : V b) : View a fun _ => c
  | id : View a (b := a) fun x => x
theorem View.const_of_ord {X : V a → V b} (h : View a X) (k : b.ord < a.ord) : ∃ c, X = fun _ => c := by
  cases h with
  | const c => exact ⟨c, rfl⟩
  | id => exact (Nat.lt_irrefl _ k).elim
/-- a list of individuals as a function of x -/
inductive ViewL : {a : Ty} → (V a → List (V .ind)) → Prop where
  | const {a : Ty} (cs : List (V .ind)) : ViewL (a := a) fun _ => cs
  | opt (os : List (Option (V .ind))) : ViewL (a := .ind) fun x => os.map fun o => o.getD x
theorem view_term {Γ : List Ty} {e : V a → Env V Γ} (he : ∀ {b : Ty} (i : Place Γ b), View a fun x => i.get (e x)) {b : Ty} :
    (t : Term V Γ b) → View a fun x => t.get (e x)
  | .place i => he i
  | .var c => .const c
theorem view_list {Γ : List Ty} : {a : Ty} → {e : V a → Env V Γ} → (∀ {b : Ty} (i : Place Γ b), View a fun x => i.get (e x)) →
    (xs : List (Term V Γ .ind)) → ViewL fun x => xs.map fun t => t.get (e x)
  | .ind, e, he, xs =>
    have : ∃ os : List (Option (V .ind)), (fun x => xs.map fun t => t.get (e x)) = fun x => os.map fun o => o.getD x := by
      induction xs with
      | nil => exact ⟨[], rfl⟩
      | cons t xs ih =>
        have ⟨os, h⟩ := ih
        have k := view_term he t
        have : ∃ o : Option (V .ind), (fun x => t.get (e x)) = fun x => o.getD x := by
          generalize (fun x => t.get (e x)) = F at k
          cases k with
          | const c => exact ⟨some c, rfl⟩
          | id => exact ⟨none, rfl⟩
        have ⟨o, h'⟩ := this
        exact ⟨o :: os, (congrArg (fun g : V .ind → List (V .ind) => fun x => t.get (e x) :: g x) h).trans
          (congrArg (fun f : V .ind → V .ind => fun x => f x :: os.map fun o => o.getD x) h')⟩
    have ⟨os, h⟩ := this
    h ▸ .opt os
  | .fn1 b k, e, he, xs => fn (a := .fn1 b k) (e := e) (fun h : Ty.fn1 b k = .ind => nomatch h) he xs
  | .fn2 b c k, e, he, xs => fn (a := .fn2 b c k) (e := e) (fun h : Ty.fn2 b c k = .ind => nomatch h) he xs
where
  fn {a : Ty} {e : V a → Env V Γ} (ha : a ≠ .ind) (he : ∀ {b : Ty} (i : Place Γ b), View a fun x => i.get (e x))
      (xs : List (Term V Γ .ind)) : ViewL fun x => xs.map fun t => t.get (e x) :=
    have at_ : ∀ {b : Ty} (F : V a → V b), View a F → b = .ind → ∃ c, F = fun _ => c := fun _ k hb => by
      cases k with
      | const c => exact ⟨c, rfl⟩
      | id => exact (ha hb).elim
    have : ∃ cs : List (V .ind), (fun x => xs.map fun t => t.get (e x)) = fun _ => cs := by
      induction xs with
      | nil => exact ⟨[], rfl⟩
      | cons t xs ih =>
        have ⟨cs, h⟩ := ih
        have ⟨c, h'⟩ := at_ _ (view_term he t) rfl
        exact ⟨c :: cs, (congrArg (fun g : V a → List (V .ind) => fun x => t.get (e x) :: g x) h).trans
          (congrArg (fun f : V a → V .ind => fun x => f x :: cs) h')⟩
    have ⟨cs, h⟩ := this
    h ▸ .const cs
theorem written_atom {P : String} {F : V a → List (V .ind)} : ViewL F → Written true fun x => .atom P (F x)
  | .const _ => .const nofun
  | .opt os => .atom P os
/-- what does not vary with x -/
theorem written_idle {b : Ty} (ψ : V b → QF V) (h : ∃ c, (fun x : V b => x) = fun _ => c) : Written true ψ :=
  have ⟨_, h⟩ := h
  Eq.subst (motive := fun g : V b → V b => Written true fun x => ψ (g x)) h.symm (.const nofun)
/-- a predicative function, or one applied to a variable -/
theorem written_app1 {b : Ty} {k : Nat} {F : V a → V (.fn1 b k)} {X : V a → V b} (hF : View a F) (hX : View a X)
    (h : (∃ c, X = fun _ => c) ∨ k = 0) : Written true fun x => .app1 (F x) (X x) := by
  cases hF with
  | const f => cases hX with
    | const c => exact .const nofun
    | id => cases h with
      | inl h => exact written_idle (fun x => .app1 f x) h
      | inr h => subst h; exact .app1 f
  | id =>
    have ⟨c, e⟩ := hX.const_of_ord (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))
    exact Eq.subst (motive := fun X : V (.fn1 b k) → V b => Written true fun x => .app1 x (X x)) e.symm (.arg1 c)
theorem written_app2 {b c : Ty} {k : Nat} {F : V a → V (.fn2 b c k)} {X : V a → V b} {Y : V a → V c} (hF : View a F) (hX : View a X)
    (hY : View a Y) (h : ((∃ z, X = fun _ => z) ∧ ∃ z, Y = fun _ => z) ∨ k = 0) : Written true fun x => .app2 (F x) (X x) (Y x) := by
  cases hF with
  | const f => cases hX with
    | const z => cases hY with
      | const w => exact .const nofun
      | id => cases h with
        | inl h => exact written_idle (fun y => .app2 f z y) h.2
        | inr h => subst h; exact .right f z
    | id => cases hY with
      | const w => cases h with
        | inl h => exact written_idle (fun x => .app2 f x w) h.1
        | inr h => subst h; exact .left f w
      | id => cases h with
        | inl h => exact written_idle (fun x => .app2 f x x) h.1
        | inr h => subst h; exact .both f
  | id =>
    have ⟨z, e⟩ := hX.const_of_ord (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left' _ _)) (Nat.le_add_right _ _))
    have ⟨w, e'⟩ := hY.const_of_ord (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right' _ _)) (Nat.le_add_right _ _))
    have h : Written true fun x : V (.fn2 b c k) => .app2 x ((fun _ => z) x) (Y x) :=
      Eq.subst (motive := fun Y : V (.fn2 b c k) → V c => Written true fun x => .app2 x z (Y x)) e'.symm (.arg2 z w)
    exact Eq.subst (motive := fun X : V (.fn2 b c k) → V b => Written true fun x => .app2 x (X x) (Y x)) e.symm h
theorem Term.const_of {Γ : List Ty} {b : Ty} {T : Type} (e : T → Env V Γ) : {t : Term V Γ b} → ¬ t.IsPlace → ∃ c, (fun x => t.get (e x)) = fun _ => c
  | .place _, h => (h trivial).elim
  | .var c, _ => ⟨c, rfl⟩
theorem written_den {P : Ty → Bool} {n : Nat} : {Γ : List Ty} → (A : Frm V Γ) → A.Ok P n → {a : Ty} → (e : V a → Env V Γ) →
    (∀ {b : Ty} (i : Place Γ b), View a fun x => i.get (e x)) → Written true fun x => A.den (e x)
  | _, .atom _ xs, _, _, _, he => written_atom (view_list he xs)
  | _, .app1 f x, h, _, e, he => written_app1 (view_term he f) (view_term he x) (h.2.imp (Term.const_of e) id)
  | _, .app2 f x y, h, _, e, he => written_app2 (view_term he f) (view_term he x) (view_term he y)
      (h.2.imp (fun h => ⟨Term.const_of e h.1, Term.const_of e h.2⟩) id)
  | _, .neg A, h, _, e, he => .neg (written_den A h e he)
  | _, .or A B, h, _, e, he => .or (written_den A h.1 e he) (written_den B h.2 e he)
  | _, .all _ A, h, _, e, he => .all rfl fun z => written_den A h.2 (fun x => (z, e x)) fun
      | .z => .const z
      | .s i => he i
theorem Within.written {w : Apparent} {ψ : V a → QF V} (h : Within w ψ) : Written true ψ :=
  have ⟨A, h, e⟩ := h
  e ▸ written_den A h _ fun
    | .z => .id
/-- As a function of either variable it is written so. -/
theorem Within2.sections {w : Apparent} {ψ : V a → V b → QF V} (h : Within2 w ψ) :
    (∀ y, Written true fun x => ψ x y) ∧ ∀ x, Written true (ψ x) :=
  have ⟨A, h, e⟩ := h
  e ▸ ⟨fun y => written_den A h (fun x => (x, y, ())) fun
      | .z => .id
      | .s .z => .const y,
    fun x => written_den A h (fun y => (x, y, ())) fun
      | .z => .const x
      | .s .z => .id⟩
theorem writtenOnly_within (w : Apparent) : WrittenOnly (sysWithin (V := V) w) :=
  ⟨rfl, fun _ _ h => h.2.written, fun _ _ _ h => h.2.sections.1, fun _ _ _ h => h.2.sections.2⟩

/-! With individuals only among the arguments, the apparent variables are individuals, and the formula is one of `Fi`. -/
/-- a term as a function of k individuals: a variable, or one of them -/
inductive ViewV (V : Ty → Type) (k : Nat) : {b : Ty} → (Vec V k → V b) → Prop where
  | const {b : Ty} (c : V b) : ViewV V k fun _ => c
  | pos (i : Pos k) : ViewV V k (b := .ind) fun v => i.get v
theorem viewV_term {k : Nat} {Γ : List Ty} {e : Vec V k → Env V Γ} (he : ∀ {b : Ty} (i : Place Γ b), ViewV V k fun v => i.get (e v)) {b : Ty} :
    (t : Term V Γ b) → ViewV V k fun v => t.get (e v)
  | .place i => he i
  | .var c => .const c
theorem zero_of_ord {l m : Nat} (h : m + 1 + l ≤ 1) : l = 0 := by
  cases l with
  | zero => rfl
  | succ l => exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ
      (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.succ_pos m) (Nat.le_add_right _ l)))) h))).elim
theorem fi_app1 {r : Reading} {k : Nat} {b : Ty} {l : Nat} {F : Vec V k → V (.fn1 b l)} {X : Vec V k → V b} (hF : ViewV V k F)
    (hX : ViewV V k X) (h : (Ty.fn1 b l).ord ≤ 1) : Fi r k fun v => .app1 (F v) (X v) := by
  cases hF with
  | const f => cases hX with
    | const c => exact .const _
    | pos i =>
      have e := zero_of_ord h
      subst e
      exact .app1 f i
theorem fi_app2 {r : Reading} {k : Nat} {b c : Ty} {l : Nat} {F : Vec V k → V (.fn2 b c l)} {X : Vec V k → V b} {Y : Vec V k → V c}
    (hF : ViewV V k F) (hX : ViewV V k X) (hY : ViewV V k Y) (h : (Ty.fn2 b c l).ord ≤ 1) : Fi r k fun v => .app2 (F v) (X v) (Y v) := by
  have e := zero_of_ord h
  subst e
  have h : max b.ord c.ord ≤ 0 := Nat.le_of_succ_le_succ h
  cases hF with
  | const f => cases hX with
    | const z => cases hY with
      | const w => exact .const _
      | pos j => exact .right f z j fun _ => ind_of_ord (Nat.le_trans (le_max_left' _ _) h)
    | pos i => cases hY with
      | const w => exact .left f i w fun _ => ind_of_ord (Nat.le_trans (le_max_right' _ _) h)
      | pos j => exact .app2 f i j
theorem viewV_snd {k : Nat} {b : Ty} {F : Vec V k → V b} (h : ViewV V k F) : ViewV V (k + 1) fun v : Vec V (k + 1) => F v.2 := by
  cases h with
  | const c => exact .const c
  | pos j => exact .pos (.s j)
theorem Frm.fi {P : Ty → Bool} (hP : ∀ τ, P τ = true → τ.ord ≤ 0) {r : Reading} : {Γ : List Ty} → (A : Frm V Γ) → A.Ok P 0 → {k : Nat} → (e : Vec V k → Env V Γ) →
    (∀ {b : Ty} (i : Place Γ b), ViewV V k fun v => i.get (e v)) → Fi r k fun v => A.den (e v)
  | _, .atom P xs, _, _, e, _ => .atom P fun v => xs.map fun t => t.get (e v)
  | _, .app1 f x, h, _, _, he => fi_app1 (viewV_term he f) (viewV_term he x) h.1
  | _, .app2 f x y, h, _, _, he => fi_app2 (viewV_term he f) (viewV_term he x) (viewV_term he y) h.1
  | _, .neg A, h, _, e, he => .neg (fi hP A h e he)
  | _, .or A B, h, _, e, he => .or (fi hP A h.1 e he) (fi hP B h.2 e he)
  | _, .all .ind A, h, k, e, he => .all (fi hP A h.2 (fun v : Vec V (k + 1) => (v.1, e v.2)) fun
      | .z => .pos .z
      | .s i => viewV_snd (he i))
  | _, .all (.fn1 _ _) _, h, _, _, _ => nomatch ind_of_ord (hP _ h.1)
  | _, .all (.fn2 _ _ _) _, h, _, _, _ => nomatch ind_of_ord (hP _ h.1)
/-- So the system is within the bound of the second reading, by which nothing is said of a function of φ!ẑ and x. -/
theorem individualsOnly_within (w : Apparent) : IndividualsOnly .second (sysWithin (V := V) w) :=
  ⟨rfl, fun _ _ ⟨_, A, h, e⟩ => e ▸ A.fi (fun _ => w.ord) h (fun v : Vec V 1 => (v.1, ())) fun
      | .z => .pos .z,
    fun _ _ ⟨_, A, h, e⟩ => e ▸ A.fi (fun _ => w.ord2) h (fun v : Vec V 2 => (v.1, v.2.1, ())) fun
      | .z => .pos .z
      | .s .z => .pos (.s .z),
    fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
theorem firstOrderOnly_within (w : Apparent) : FirstOrderOnly .second (sysWithin (V := V) w) := (individualsOnly_within w).firstOrder
end WithoutRed
end PM

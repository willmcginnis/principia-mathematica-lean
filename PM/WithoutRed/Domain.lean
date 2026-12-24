import PM.WithoutRed.Selected
import PM.WithoutRed.Limit
import PM.WithoutRed.Refute
import PM.WithoutRed.Tableau
import PM.Star37
/-!
  The domain of a relation (docs/REDUCIBILITY_MAP_RELATIONS.md). Is the class x̂{(∃y) . xRy} given by a predicative function, and is the
  relation D by which PM describes it as D‘R?

  The defining function of the class has an apparent variable for individuals. Where matrices only are granted as predicative (✱12, p. 172), no
  predicative function need have its values (`not_12_1_dom`), and a term that has the relation R to something need not be a member of
  the class (`not_20_3_dom`). Where apparent variables for individuals are granted too (Introduction, pp. 54 and 57), some predicative function
  has them (`dom_given`).

  PM's proposition ✱33·13, `x ∈ D‘R . ≡ . (∃y) . xRy`, asks for more. D‘R is the class that has the relation D to R (✱30·01), D is a relation of
  a class to a relation (✱33·01), and `α = x̂{(∃y) . xRy}` has to be a predicative function of α and R. For a predicative R it is a theorem if
  both are granted (`dom_33_13`). It fails if either is granted for matrices only, whatever is granted of the other: if functions of
  individuals are matrices (`not_33_13_individuals`), and if functions of functions are (`not_33_13_functions`). All this is for
  relations between individuals. For a relation of individuals to functions see PM/WithoutRed/EveryReading.lean (`not_33_13_to_functions`).
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V}

/-- Under e, p false and q true. -/
theorem no_iff_of {e p q : QF V} (h : QThm S (imp e (.neg p))) (k : QThm S (imp e q)) : QThm S (imp e (.neg (iff p q))) :=
  have h1 : QThm S (imp e (.neg (imp q p))) := qsyl (qcomp h (qsyl k (qsyl (QL.t2_27 q p) (QL.t2_16 _ _)))) (QL.t3_35 _ _)
  qsyl h1 (QThm.mp (QL.t3_27 _ _) (QL.t2_16 _ _))

/-! ## The class x̂{(∃y) . xRy} -/
/-- `(∃y) . R!(x, y)`, for a predicative R: what PM proves equivalent to x ∈ D‘R (✱33·13) -/
abbrev domOf (R : V (Ty.pred2 .ind .ind)) : V .ind → QF V := fun x => ex fun y => .app2 R x y
/-- ✱12·1 fails at `(∃y) . xRy` for a predicative R, with comprehension for matrices, or with less. -/
theorem not_12_1_dom (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatrixIndividuals (Sf V)) :
    ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)), QThm (Sf V) (ex (τ := Ty.pred1 .ind) fun f => fiff (domOf R) fun x => .app1 f x) :=
  fun h => Limit.refute (hS _) Limit.no_dom (QThm.mp (ex_flip1' _) (QL.t2_16 _ _)) (h Limit.den Limit.pairs)
/-- Where no predicative function has the values of ψ, the class ẑ(ψz) has no member. -/
theorem not_mem_of_none (ψ : V .ind → QF V) (x : V .ind) :
    QThm S (imp (.neg (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 f x) ψ)) (.neg (x ∈ ψ))) :=
  QThm.mp (q10_11_28 fun _ => QL.t3_26 _ _) (QL.t2_16 _ _)
/-- ✱20·3 fails there: `x ∈ x̂{(∃y) . xRy} . ≡ . (∃y) . xRy`. In the structure an x that has the relation R to something is no
    member of the class. -/
theorem not_20_3_dom (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatrixIndividuals (Sf V)) :
    ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (x : V .ind), QThm (Sf V) (iff (x ∈ domOf R) (domOf R x)) :=
  fun h => Limit.refute (hS _) (Limit.struct.valid_and Limit.no_dom (Limit.dom_a 0))
    (no_of_iff (not_mem_of_none _ _)) (h Limit.den Limit.pairs (.a 0 : Limit.Pt))
where
  no_of_iff {V : Ty → Type} {S : Sys V} {n p q : QF V} (h : QThm S (imp n (.neg p))) : QThm S (imp (QF.and n q) (.neg (iff p q))) :=
    no_iff_of (qsyl (QL.t3_26 _ _) h) (QL.t3_27 _ _)

/-- Where predicative functions of an individual may have apparent variables for individuals, there is one with the values of
    `(∃y) . xRy`. -/
theorem dom_given (hS : Presupposes .individuals S) (R : V (Ty.pred2 .ind .ind)) : Rep1 S (domOf R) :=
  rep1_frm hS (.neg (.all .ind (.neg (.app2 (.var R) (.place (.s .z)) (.place .z))))) rfl
/-- So ✱20·3 holds there. -/
theorem s20_3_dom (hS : Presupposes .individuals S) (R : V (Ty.pred2 .ind .ind)) (x : V .ind) : QThm S (iff (x ∈ domOf R) (domOf R x)) :=
  cls_elim (domOf R) (fun φ => .app1 φ x) (domOf R x) (fun φ => ext_atom1 φ (domOf R) x) (dom_given hS R)

/-! ## ✱33·13 `x ∈ D‘R . ≡ . (∃y) . xRy`, and ✱33·11 `D‘R = x̂{(∃y) . xRy}` -/
/-- Both are theorems where apparent variables for individuals are granted, for any relation R between individuals, or for a
    predicative one. -/
theorem more_33_13 (hS : Presupposes .individuals S) (R : V .ind → V .ind → QF V) (x : V .ind) :
    QThm S (iff (descCls (𝐃 ʻ R) fun γ => x ∈ γ) (ex fun y => relHolds x R y)) := (sparedMoreByCases% q33_13) hS R x
theorem more_33_11 (hS : Presupposes .individuals S) (R : V (Ty.pred2 .ind .ind)) :
    QThm S (descCls (𝐃 ʻ pf2 R) fun γ => clsEq γ fun x => ex fun y => relHolds x (pf2 R) y) := (sparedMore% q33_11 pred) hS R
/-- Neither is one, for a predicative R, where predicative functions of functions are matrices, whatever functions of
    individuals are predicative. -/
theorem not_33_13_functions (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatricesOnly (Sf V)) :
    ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (x : V .ind),
      QThm (Sf V) (iff (descCls (𝐃 ʻ pf2 R) fun γ => x ∈ γ) (ex fun y => relHolds x (pf2 R) y)) := (failsWithMatrices% q33_13) Sf hS
theorem not_33_11_functions (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatricesOnly (Sf V)) :
    ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)),
      QThm (Sf V) (descCls (𝐃 ʻ pf2 R) fun γ => clsEq γ fun x => ex fun y => relHolds x (pf2 R) y) := (failsWithMatrices% q33_11) Sf hS
/-- If x is a member of D‘R, then some predicative function has the values of `(∃y) . xRy`, for a y of any type. No comprehension is used. -/
theorem dom_given_of_mem {b : Ty} (R : V (Ty.pred2 .ind b)) (x : V .ind) : QThm S (imp (descCls (𝐃 ʻ pf2 R) fun γ => x ∈ γ)
    (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 f x) fun x => ex fun y => relHolds x (pf2 R) y)) :=
  let D : V .ind → QF V := fun x => ex fun y => relHolds x (pf2 R) y
  let G : QF V := ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 f x) D
  -- θ = D‘R, for a predicative θ, gives G
  have h1 (θ : V (Ty.pred1 .ind)) : QThm S (imp (clsEq (pf θ) D) G) :=
    QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) (q10_11_28 fun _ => QL.t3_26 _ _)) (qiffMp (q10_23 _ G))
  -- and θDR gives θ = D‘R
  have h2 (θ : V (Ty.pred1 .ind)) : QThm S (imp (relCRHolds (pf θ) 𝐃 (pf2 R)) (clsEq (pf θ) D)) :=
    QThm.mp (q10_11 fun _ => QThm.mp (qsyl (q10_1 _ θ) (qsyl (q10_1 _ R) (QL.t3_27 _ _))) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _))
  -- θ being what describes D‘R, θDR
  have h3 (θ : V (Ty.pred1 .ind)) : QThm S (imp (clsAll fun α => iff (relCRHolds α 𝐃 (pf2 R)) (clsEq α (pf θ))) (relCRHolds (pf θ) 𝐃 (pf2 R))) :=
    QThm.mp (spared_20_2 θ) (QThm.mp (qsyl (q10_1 _ θ) (QL.t3_27 _ _)) (QL.t2_04 _ _ _))
  QThm.mp (q10_11 fun θ => qsyl (QL.t3_26 _ _) (qsyl (h3 θ) (qsyl (h2 θ) (h1 θ)))) (qiffMp (q10_23 _ G))
/-- ✱33·13 is not a theorem, for a predicative R, where predicative functions of individuals are matrices, whatever functions of
    functions are predicative. -/
theorem not_33_13_individuals (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatrixIndividuals (Sf V)) :
    ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (x : V .ind),
      QThm (Sf V) (iff (descCls (𝐃 ʻ pf2 R) fun γ => x ∈ γ) (ex fun y => relHolds x (pf2 R) y)) := fun h =>
  let R := Limit.pairs
  let x : Limit.den .ind := (.a 0 : Limit.Pt)
  have e (x : Limit.den .ind) : QThm (sysBuilt false) (iff (ex fun y => relHolds x (pf2 R) y) (domOf R x)) :=
    q10_11_281 fun y => (spared% q21_3 pred bare) R x y
  have k : QThm (sysBuilt false) (imp (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 f x) fun x => ex fun y => relHolds x (pf2 R) y)
      (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 f x) (domOf R))) :=
    q10_11_28 fun _ => q10_11_27 fun x => QThm.mp (e x) (qiffTransR _ _ _)
  Limit.refute (hS _) (Limit.struct.valid_and Limit.no_dom (Limit.dom_a 0))
    (no_iff_of (qsyl (QL.t3_26 _ _) (QThm.mp (qsyl (dom_given_of_mem R x) k) (QL.t2_16 _ _)))
      (qsyl (QL.t3_27 _ _) (qiffMpr (e x)))) (h Limit.den R x)
where
  qiffTransR {V : Ty → Type} {S : Sys V} (p q r : QF V) : QThm S (imp (iff q r) (imp (iff p q) (iff p r))) :=
    QThm.mp (qsyl (QL.t3_22 _ _) (QL.t4_22 p q r)) (QL.t3_3 _ _ _)

/-- What ✱33·13 asks for, R being predicative: that `(∃y) . xRy` be given by a predicative function of x, and
    `α = x̂{(∃y) . xRy}` by one of α and R. -/
theorem dom_33_13 (hS : Low false S) (R : V (Ty.pred2 .ind .ind)) (x : V .ind)
    (h1 : Rep1 S fun x => ex fun y => relHolds x (pf2 R) y)
    (h2 : QThm S (ex (τ := Ty.pred2 (Ty.pred1 .ind) (Ty.pred2 .ind .ind)) fun φ =>
      clsAll fun α => relAll fun R => iff (clsEq α fun x => ex fun y => relHolds x R y) (relCRApp φ α R))) :
    QThm S (iff (descCls (𝐃 ʻ pf2 R) fun γ => x ∈ γ) (ex fun y => relHolds x (pf2 R) y)) :=
  let D : V .ind → QF V := fun x => ex fun y => relHolds x (pf2 R) y
  let A : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred2 .ind .ind)) → QF V := fun φ =>
    clsAll fun α => relAll fun R => iff (clsEq α fun x => ex fun y => relHolds x R y) (relCRApp φ α R)
  have at_ (θ : V (Ty.pred1 .ind)) (φ) : QThm S (imp (A φ) (iff (clsEq (pf θ) D) (relCRApp φ (pf θ) (pf2 R)))) :=
    qsyl (q10_1 _ θ) (q10_1 _ R)
  -- θDR is θ ≡ₓ (∃y) . xRy
  have holds (θ : V (Ty.pred1 .ind)) : QThm S (iff (relCRHolds (pf θ) 𝐃 (pf2 R)) (fiff (pf θ) D)) :=
    qiffTrans (qiffI
      (QThm.mp (q10_11 fun φ => QThm.mp (qsyl (at_ θ φ) (QL.t3_27 _ _)) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _)))
      (QThm.mp h2 (QThm.mp (q10_11 fun φ => QThm.mp
        (qsyl (qcomp (QL.t3_26 (A φ) (clsEq (pf θ) D)) (QThm.mp (qsyl (at_ θ φ) (QL.t3_26 _ _)) (QL.t3_31 _ _ _)))
          (q10_24 (fun φ => QF.and (A φ) (relCRApp φ (pf θ) (pf2 R))) φ)) (QL.t3_3 _ _ _)) (qiffMp (q10_23 A _)))))
      (clsEq_rep hS (pf θ) D (rep1_var θ))
  let K : V (Ty.pred1 .ind) → QF V := fun θ => clsAll fun α => iff (relCRHolds α 𝐃 (pf2 R)) (clsEq α (pf θ))
  have k1 (θ : V (Ty.pred1 .ind)) : QThm S (imp (K θ) (fiff (pf θ) D)) :=
    qsyl (QThm.mp (spared_20_2 θ) (QThm.mp (qsyl (q10_1 _ θ) (QL.t3_27 _ _)) (QL.t2_04 _ _ _))) (qiffMp (holds θ))
  have k2 (θ : V (Ty.pred1 .ind)) : QThm S (imp (fiff (pf θ) D) (K θ)) := q10_11_21 fun χ =>
    have s : QThm S (imp (fiff (pf θ) D) (iff (fiff (pf χ) D) (fiff (pf χ) (pf θ)))) := qcomp
      (QThm.mp (qsyl (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qiffMp (q10_32 (pf θ) D)))) (q10_301 (pf χ) D (pf θ))) (QL.t3_3 _ _ _))
      (QThm.mp (qsyl (QL.t3_22 _ _) (q10_301 (pf χ) (pf θ) D)) (QL.t3_3 _ _ _))
    qimpIffTransL (holds χ) (qimpIffTrans s (QThm.mp (qiffSymm (clsEq_rep hS (pf χ) (pf θ) (rep1_var χ))) (QL.t2_02 _ _)))
  have mem_ (θ : V (Ty.pred1 .ind)) : QThm S (imp (fiff (pf θ) D) (iff (x ∈ pf θ) (D x))) :=
    qimpIffTransL (spared_20_3 θ x) (q10_1 (fun x => iff (.app1 θ x) (D x)) x)
  qiffI
    (QThm.mp (q10_11 fun θ => QThm.mp (qsyl (k1 θ) (qsyl (mem_ θ) (QL.t3_26 _ _))) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _)))
    (QThm.mp (ex_flip1 h1) (QThm.mp (q10_11 fun θ => QThm.mp
      (qsyl (qcomp (qsyl (QL.t3_26 (fiff (pf θ) D) (D x)) (k2 θ)) (QThm.mp (qsyl (mem_ θ) (QL.t3_27 _ _)) (QL.t3_31 _ _ _)))
        (q10_24 (fun θ => QF.and (K θ) (x ∈ pf θ)) θ)) (QL.t3_3 _ _ _)) (qiffMp (q10_23 (fun θ => fiff (pf θ) D) _))))
/-- Where quantifiers over individuals are granted, some predicative function has the values of `α = x̂{(∃y) . xRy}`, written as
    `x ∈ α . ≡ₓ . (∃y) . xRy`, as a function of α and R. -/
theorem holds_given (hS : Presupposes .individuals S) :
    Rep2 S fun (α : V (Ty.pred1 .ind)) (R : V (Ty.pred2 .ind .ind)) => fiff (pf α) (domOf R) :=
  rep2_frm hS (.all .ind (.neg (.or
    (.neg (.or (.neg (.app1 (.place (.s .z)) (.place .z))) (.neg (.all .ind (.neg (.app2 (.place (.s (.s (.s .z)))) (.place (.s .z)) (.place .z)))))))
    (.neg (.or (.neg (.neg (.all .ind (.neg (.app2 (.place (.s (.s (.s .z)))) (.place (.s .z)) (.place .z)))))) (.app1 (.place (.s .z)) (.place .z))))))) rfl

/-! ## Two systems between the two accounts

  In the one, predicative functions of individuals may have apparent variables for individuals, and those of functions are
  matrices; in the other it is the other way about. In the one `(∃y) . xRy` is given, in the other `α = x̂{(∃y) . xRy}`. ✱33·13 is a
  theorem of neither. The first is also what pp. 171 and 174 come to, if they say that the predicative functions of individuals are the
  first-order functions; the second belongs to none of the readings that the page lists. -/
def adm1I : (a : Ty) → (V a → QF V) → Prop
  | .ind, ψ => Within .individuals ψ
  | .fn1 _ _, ψ => Written false ψ
  | .fn2 _ _ _, ψ => Written false ψ
def adm2I : (a b : Ty) → (V a → V b → QF V) → Prop
  | .ind, .ind, ψ => Within2 .individuals ψ
  | .ind, .fn1 _ _, ψ => Written2 false ψ
  | .ind, .fn2 _ _ _, ψ => Written2 false ψ
  | .fn1 _ _, _, ψ => Written2 false ψ
  | .fn2 _ _ _, _, ψ => Written2 false ψ
abbrev sysOnIndividuals : Sys V := Sys.predicative ⟨fun {a} k ψ => k = 0 ∧ adm1I a ψ, fun {a b} k ψ => k = 0 ∧ adm2I a b ψ⟩
theorem adm1I_fn : (a : Ty) → a ≠ .ind → {ψ : V a → QF V} → adm1I a ψ → Written false ψ
  | .ind, h, _, _ => (h rfl).elim
  | .fn1 _ _, _, _, h => h
  | .fn2 _ _ _, _, _, h => h
theorem adm2I_fn : (a b : Ty) → (a = .ind → b = .ind → False) → {ψ : V a → V b → QF V} → adm2I a b ψ → Written2 false ψ
  | .ind, .ind, h, _, _ => (h rfl rfl).elim
  | .ind, .fn1 _ _, _, _, h => h
  | .ind, .fn2 _ _ _, _, _, h => h
  | .fn1 _ _, _, _, _, h => h
  | .fn2 _ _ _, _, _, _, h => h
theorem matricesOnly_onIndividuals : MatricesOnly (sysOnIndividuals (V := V)) :=
  ⟨rfl, fun _ _ ha _ h => adm1I_fn _ ha h.2, fun _ _ _ hab _ h => adm2I_fn _ _ hab h.2⟩
theorem dom_onIndividuals (R : V (Ty.pred2 .ind .ind)) : Rep1 (sysOnIndividuals (V := V)) (domOf R) :=
  .compr1 rfl _ ⟨rfl, .neg (.all .ind (.neg (.app2 (.var R) (.place (.s .z)) (.place .z)))), Frm.ok_iff rfl, rfl⟩

def adm1F : (a : Ty) → (V a → QF V) → Prop
  | .ind, ψ => Written false ψ
  | .fn1 _ _, ψ => Within .individuals ψ
  | .fn2 _ _ _, ψ => Within .individuals ψ
def adm2F : (a b : Ty) → (V a → V b → QF V) → Prop
  | .ind, _, ψ => Written2 false ψ
  | .fn1 _ _, .ind, ψ => Written2 false ψ
  | .fn2 _ _ _, .ind, ψ => Written2 false ψ
  | .fn1 _ _, .fn1 _ _, ψ => Within2 .individuals ψ
  | .fn1 _ _, .fn2 _ _ _, ψ => Within2 .individuals ψ
  | .fn2 _ _ _, .fn1 _ _, ψ => Within2 .individuals ψ
  | .fn2 _ _ _, .fn2 _ _ _, ψ => Within2 .individuals ψ
abbrev sysOnFunctions : Sys V := Sys.predicative ⟨fun {a} k ψ => k = 0 ∧ adm1F a ψ, fun {a b} k ψ => k = 0 ∧ adm2F a b ψ⟩
theorem adm2F_ind : (a : Ty) → {ψ : V a → V .ind → QF V} → adm2F a .ind ψ → Written2 false ψ
  | .ind, _, h => h
  | .fn1 _ _, _, h => h
  | .fn2 _ _ _, _, h => h
theorem matrixIndividuals_onFunctions : MatrixIndividuals (sysOnFunctions (V := V)) :=
  ⟨rfl, fun _ _ h => h.2, fun _ _ h => h.2, fun _ _ _ _ h => (Written2.sections h.2).1, fun _ _ _ _ h => (Written2.sections (adm2F_ind _ h.2)).2⟩
theorem holds_onFunctions :
    Rep2 (sysOnFunctions (V := V)) fun (α : V (Ty.pred1 .ind)) (R : V (Ty.pred2 .ind .ind)) => fiff (pf α) (domOf R) :=
  .compr2 rfl _ ⟨rfl, .all .ind (.neg (.or
    (.neg (.or (.neg (.app1 (.place (.s .z)) (.place .z))) (.neg (.all .ind (.neg (.app2 (.place (.s (.s (.s .z)))) (.place (.s .z)) (.place .z)))))))
    (.neg (.or (.neg (.neg (.all .ind (.neg (.app2 (.place (.s (.s (.s .z)))) (.place (.s .z)) (.place .z)))))) (.app1 (.place (.s .z)) (.place .z)))))),
    Frm.ok_iff rfl, rfl⟩

/-! ## With the axioms the readings agree -/
/-- What S proves, S' proves from the axioms, if S grants functions of predicative types only: ✱12·1 and ✱12·11 say as much. -/
theorem of_axioms {S S' : Sys V} [Reducibility S'] (h1 : S.compr = true → ∀ {a : Ty} {k : Nat} (ψ : V a → QF V), S.style.adm1 k ψ → k = 0)
    (h2 : S.compr = true → ∀ {a b : Ty} {k : Nat} (ψ : V a → V b → QF V), S.style.adm2 k ψ → k = 0) {p : QF V} (h : QThm S p) : QThm S' p := by
  induction h with
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | taut p => exact .taut p
  | add p q => exact .add p q
  | perm p q => exact .perm p q
  | assoc p q r => exact .assoc p q r
  | sum p q r => exact .sum p q r
  | inst φ y => exact .inst φ y
  | gen _ ih => exact .gen ih
  | distrib p φ => exact .distrib p φ
  | red1 _ φ => exact .red1 Reducibility.red φ
  | red2 _ φ => exact .red2 Reducibility.red φ
  | compr1 hc ψ h => cases h1 hc ψ h; exact .red1 Reducibility.red ψ
  | compr2 hc ψ h => cases h2 hc ψ h; exact .red2 Reducibility.red ψ
/-- With ✱12·1 and ✱12·11 added, the systems for the three readings of "predicative" have the same theorems: matrices, and no more; for
    functions of individuals apparent variables for individuals too; and for all functions those that the argument presupposes. So have
    the axioms alone. -/
theorem same_with_axioms (st : Style V) (w : Apparent) (p : QF V) :
    (QThm (Sys.full sysMatrices.style) p ↔ QThm (Sys.reducibility st) p) ∧ (QThm (Sys.full sysOnIndividuals.style) p ↔ QThm (Sys.reducibility st) p) ∧
      (QThm (Sys.full (sysWithin w).style) p ↔ QThm (Sys.reducibility st) p) :=
  have back {st' : Style V} (h : QThm (Sys.reducibility st) p) : QThm (Sys.full st') p :=
    of_axioms (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) h
  ⟨⟨of_axioms (S := Sys.full sysMatrices.style) (fun _ _ _ _ h => h.1) fun _ _ _ _ _ h => h.1, back⟩,
    ⟨of_axioms (S := Sys.full sysOnIndividuals.style) (fun _ _ _ _ h => h.1) fun _ _ _ _ _ h => h.1, back⟩,
    ⟨of_axioms (S := Sys.full (sysWithin w).style) (fun _ _ _ _ h => h.1) fun _ _ _ _ _ h => h.1, back⟩⟩
/-- On the second reading matrices are granted, as on the first. So whatever is proved from this alone (`Low false`) holds on both. -/
theorem low_onIndividuals : Low false (sysOnIndividuals (V := V)) :=
  ⟨rfl, fun {a} _ h => ⟨rfl, match a with
      | .ind => h.within
      | .fn1 _ _ => h.written
      | .fn2 _ _ _ => h.written⟩,
    fun {a b} _ h => ⟨rfl, match a, b with
      | .ind, .ind => h.within
      | .ind, .fn1 _ _ => h.written
      | .ind, .fn2 _ _ _ => h.written
      | .fn1 _ _, _ => h.written
      | .fn2 _ _ _, _ => h.written⟩⟩
/-- What is proved for every system that grants apparent variables for individuals in functions of individuals holds on the second reading. -/
theorem forIndividuals_onIndividuals : ForIndividuals (sysOnIndividuals (V := V)) := ⟨low_onIndividuals, fun _ h => ⟨rfl, h⟩, fun _ h => ⟨rfl, h⟩⟩
/-- The systems of the other two readings grant them too. The map's program has Lean check its labels for these three systems themselves. -/
theorem low_matrices : Low false (sysMatrices (V := V)) := matrices_sys.low
theorem low_within : Low false (sysWithin (V := V) .presupposed) := (presupposes_within _).low
theorem individuals_within : Presupposes .individuals (sysWithin (V := V) .presupposed) := (presupposes_within _).individuals
/-- So on the second reading the class x̂{(∃y) . xRy} is given for every predicative relation R between individuals (`dom_onIndividuals`), and the
    relation D of these classes to the relations R need not be: with both, ✱33·13 would be a theorem (`dom_33_13`). -/
theorem not_D_onIndividuals : ¬ ∀ V : Ty → Type, QThm (sysOnIndividuals (V := V)) (ex (τ := Ty.pred2 (Ty.pred1 .ind) (Ty.pred2 .ind .ind)) fun φ =>
    clsAll fun α => relAll fun R => iff (clsEq α fun x => ex fun y => relHolds x R y) (relCRApp φ α R)) := fun h =>
  not_33_13_functions (fun _ => sysOnIndividuals) (fun _ => matricesOnly_onIndividuals) fun V R x => dom_33_13 low_onIndividuals R x
    (rep1_congr _ _ (fun x => q10_11_281 fun y => (spared% q21_3 pred bare) R x y) (dom_onIndividuals R)) (h V)

/-! F!{ẑ(xRz)} is by ✱20·01 `(∃θ) : θ!z . ≡_z . xRz : F!(θ!ẑ)`, with the apparent function θ. As a function of x it is granted for every F and R by none
  of the systems here (`not_12_1_context`, PM/WithoutRed/EveryReading.lean, which has it for the converse of R). If it were granted, then
  x̂{(∃y) . xRy} would be given in `sysOnFunctions`: let F!(φ!ẑ) be `(∃y) . φ!y`. -/
theorem dom_of_section (R : V (Ty.pred2 .ind .ind))
    (hF : Rep1 S fun φ : V (Ty.pred1 .ind) => ex fun y => .app1 φ y)
    (hsec : ∀ x, Rep1 S fun y => .app2 R x y)
    (hG : ∀ F : V (Ty.pred1 (Ty.pred1 .ind)), Rep1 S fun x => cls (fun y => .app2 R x y) fun θ => .app1 F θ) :
    Rep1 S (domOf R) :=
  let e : V (Ty.pred1 (Ty.pred1 .ind)) → QF V := fun F => fiff (fun φ : V (Ty.pred1 .ind) => ex fun y => .app1 φ y) fun φ => .app1 F φ
  let C : V (Ty.pred1 (Ty.pred1 .ind)) → V .ind → QF V := fun F x => cls (fun y => .app2 R x y) fun θ => .app1 F θ
  have h1 (x : V .ind) : QThm S (iff (cls (fun y => .app2 R x y) fun θ => ex fun y => .app1 θ y) (domOf R x)) :=
    cls_elim (fun y => .app2 R x y) (fun θ => ex fun y => .app1 θ y) (domOf R x)
      (fun φ => q10_281 (fun y => .app1 φ y) fun y => .app2 R x y) (hsec x)
  have h2 (F) (x : V .ind) : QThm S (imp (e F) (iff (cls (fun y => .app2 R x y) fun θ => ex fun y => .app1 θ y) (C F x))) :=
    impIff_neg (impIff_all fun φ => impIff_neg (impIff_neg (impIff_or (imp_refl' _ _) (impIff_neg
      (q10_1 (fun φ : V (Ty.pred1 .ind) => iff (ex fun y => .app1 φ y) (.app1 F φ)) φ)))))
  have h3 (F) (x : V .ind) : QThm S (imp (e F) (iff (domOf R x) (C F x))) := qimpIffTransL (qiffSymm (h1 x)) (h2 F x)
  have h4 (F) (f : V (Ty.pred1 .ind)) : QThm S (imp (QF.and (e F) (fiff (C F) fun x => .app1 f x)) (fiff (domOf R) fun x => .app1 f x)) :=
    q10_11_21 fun x => qimpIffTrans (qsyl (QL.t3_26 _ _) (h3 F x)) (qsyl (QL.t3_27 _ _) (q10_1 (fun x => iff (C F x) (.app1 f x)) x))
  have h5 (F) : QThm S (imp (e F) (ex (τ := Ty.pred1 .ind) fun f => fiff (domOf R) fun x => .app1 f x)) :=
    QThm.mp (hG F) (QThm.mp (q10_11 fun f => QThm.mp (QThm.mp (qsyl (h4 F f)
      (q10_24 (fun f : V (Ty.pred1 .ind) => fiff (domOf R) fun x => .app1 f x) f)) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)) (qiffMp (q10_23 _ _)))
  QThm.mp hF (QThm.mp (q10_11 h5) (qiffMp (q10_23 _ _)))
/-- In `sysOnFunctions` the first premiss holds, and the second, so the third fails there for some R. -/
theorem some_onFunctions : Rep1 (sysOnFunctions (V := V)) fun φ : V (Ty.pred1 .ind) => ex fun y => .app1 φ y :=
  .compr1 rfl _ ⟨rfl, .neg (.all .ind (.neg (.app1 (.place (.s .z)) (.place .z)))), Frm.ok_iff rfl, rfl⟩
theorem section_onFunctions (R : V (Ty.pred2 .ind .ind)) (x : V .ind) : Rep1 (sysOnFunctions (V := V)) fun y => .app2 R x y :=
  .compr1 rfl _ ⟨rfl, .right R x⟩

/-! ## Other propositions of the kind -/
/-- ✱34·1 `x(R | S)z . ≡ . (∃y) . xRy . ySz` fails, for predicative R and S, where predicative functions of individuals are
    matrices. -/
theorem not_34_1_individuals (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatrixIndividuals (Sf V)) :
    ¬ ∀ (V : Ty → Type) (R S' : V (Ty.pred2 .ind .ind)) (x z : V .ind), QThm (Sf V)
      (iff (relHolds x (pf2 R ❘ pf2 S') z) (ex fun y => QF.and (relHolds x (pf2 R) y) (relHolds y (pf2 S') z))) :=
  (failsForIndividuals% q34_1) Sf hS
/-- ✱37·2 `α ⊂ β . ⊃ . P‘‘α ⊂ P‘‘β` fails there too: P‘‘α may be given where P‘‘β is not. -/
theorem not_37_2_individuals (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatrixIndividuals (Sf V)) :
    ¬ ∀ (V : Ty → Type) (P : V (Ty.pred2 .ind .ind)) (α β : V (Ty.pred1 .ind)), QThm (Sf V)
      (imp (pf α ⊂ pf β) (pf2 P ʻʻ pf α ⊂ pf2 P ʻʻ pf β)) :=
  (failsForIndividuals% q37_2) Sf hS
/-- ✱31·13 `E!Cnv‘P` fails, for a predicative P, where predicative functions of functions are matrices. -/
theorem not_31_13_functions (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatricesOnly (Sf V)) :
    ¬ ∀ (V : Ty → Type) (P : V (Ty.pred2 .ind .ind)), QThm (Sf V) (exists1Rel (Cnv ʻ pf2 P)) := (failsWithMatrices% q31_13) Sf hS

/-! ## Proofs and refutations by hand -/
/-- Under e, a relation context with an equivalent defining function. -/
theorem rel_under {a b : Ty} {e : QF V} {ψ χ : V a → V b → QF V} (h : ∀ x y, QThm S (imp e (iff (ψ x y) (χ x y)))) (G : V (Ty.pred2 a b) → QF V) :
    QThm S (imp e (iff (rel ψ G) (rel χ G))) :=
  impIff_neg (impIff_all fun _ => impIff_neg (impIff_neg (impIff_or (impIff_neg (impIff_all fun x => impIff_all fun y =>
    impIff_neg (impIff_or (impIff_neg (impIff_or (imp_refl' _ _) (h x y))) (impIff_neg (impIff_or (impIff_neg (h x y)) (imp_refl' _ _))))))
    (imp_refl' _ _))))
/-- P = Q under e, if they have the same values and Q is given. -/
theorem relEq_under {a b : Ty} (hS : Low false S) {e : QF V} {ψ χ : V a → V b → QF V} (h : ∀ x y, QThm S (imp e (iff (ψ x y) (χ x y))))
    (hr : Rep2 S χ) : QThm S (imp e (relEq ψ χ)) :=
  of_impIff' (rel_under h _) (QThm.mp (q11_11 fun x y => QL.t4_2 (χ x y)) (qiffMpr (relEq_rep hS χ χ hr)))
/-- ✱35·89, where matrices are granted, for predicative α, β, γ: by cases on ∃!β, in which neither x nor z occurs. If β has a
    member, (α ↑ β) | (β ↑ γ) has the values of x ∈ α . z ∈ γ, and if not, it has none. -/
theorem pred_35_89 {a b c : Ty} (hS : Low false S) (α : V (Ty.pred1 a)) (β : V (Ty.pred1 b)) (γ : V (Ty.pred1 c)) :
    QThm S (QF.and (imp (clsNonempty (pf β)) (relEq ((pf α ⇡ pf β) ❘ (pf β ⇡ pf γ)) (pf α ⇡ pf γ)))
      (imp (.neg (clsNonempty (pf β))) (relEq ((pf α ⇡ pf β) ❘ (pf β ⇡ pf γ)) Λ̇))) :=
  have h1 (x : V a) (z : V c) : QThm S (iff (((pf α ⇡ pf β) ❘ (pf β ⇡ pf γ)) x z)
      (ex fun y => QF.and (QF.and (x ∈ pf α) (y ∈ pf β)) (QF.and (y ∈ pf β) (z ∈ pf γ)))) :=
    q10_11_281 fun y => qandIffCongr ((spared% q35_103 pred matrix) hS α β x y) ((spared% q35_103 pred matrix) hS β γ y z)
  have r1 : Rep2 S (pf α ⇡ pf γ : V a → V c → QF V) := rep2_congr _ (fun x z => QF.and (.app1 α x) (.app1 γ z))
    (fun x z => qandIffCongr (spared_20_3 α x) (spared_20_3 γ z)) (rep2_built hS _ (.neg (.or (.neg (.fst α)) (.neg (.snd γ)))))
  have l1 (x : V a) (z : V c) : QThm S (iff ((Λ̇ : V a → V c → QF V) x z) Fm) :=
    iff_neg' (iff_T (QThm.mp (QThm.mp ((spared% q25_104 pred matrix) hS) (q10_1 _ x)) (q10_1 _ z)))
  have r2 : Rep2 S (Λ̇ : V a → V c → QF V) := rep2_congr _ (fun _ _ => Fm) l1 (rep2_built hS _ (.const (.neg (.or (.atom (Nat.succ_pos _))
    (.neg (.atom (Nat.succ_pos _))))) fun _ => .neg (.or .atom (.neg .atom))))
  have n1 (x : V a) (z : V c) : QThm S (imp (.neg (clsNonempty (pf β)))
      (iff (ex fun y => QF.and (QF.and (x ∈ pf α) (y ∈ pf β)) (QF.and (y ∈ pf β) (z ∈ pf γ))) Fm)) := byLogic% 1000
  qandI
    (relEq_under hS (fun x z => qimpIffTransL (h1 x z) (byLogic% 1000)) r1)
    (relEq_under hS (fun x z => qimpIffTransL (h1 x z) (qimpIffTransR (n1 x z) (qiffSymm (l1 x z)))) r2)

/-- `x ∈ α . ≡ₓ . (∃y) . y ∈ β . xPy`: α = P‘‘β -/
abbrev isImg (P : V (Ty.pred2 .ind .ind)) (α β : V (Ty.pred1 .ind)) : QF V :=
  .all fun x => iff (.app1 α x) (ex fun y => QF.and (.app1 β y) (.app2 P x y))
theorem img_app (P : V (Ty.pred2 .ind .ind)) (φ : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind))) (α β : V (Ty.pred1 .ind)) :
    QThm S (imp (.all fun χ => .all fun ζ => iff (isImg P χ ζ) (.app2 φ χ ζ)) (iff (relCCApp φ (pf α) (pf β)) (.app2 φ α β))) := byLogic% 100000
theorem eps_isImg (hS : Low false S) (P : V (Ty.pred2 .ind .ind)) (α β : V (Ty.pred1 .ind)) :
    QThm S (iff ((pf2 P)₍∈₎ (pf α) (pf β)) (isImg P α β)) :=
  qiffTrans (clsEq_rep hS (pf α) (pf2 P ʻʻ pf β) (rep1_var α))
    (iff_all' _ _ fun x => iff_right_congr (q10_11_281 fun y => qandIffCongr (spared_20_3 β y) ((spared% q21_3 pred bare) P x y)))
theorem eps_given (hS : Presupposes .individuals S) (P : V (Ty.pred2 .ind .ind)) :
    QThm S (ex (τ := Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)) fun φ => .all fun α => .all fun β => iff ((pf2 P)₍∈₎ (pf α) (pf β)) (relCCApp φ (pf α) (pf β))) :=
  QThm.mp (rep2_frm hS (a := Ty.pred1 .ind) (b := Ty.pred1 .ind) (.all .ind (.neg (.or
      (.neg (.or (.neg (.app1 (.place (.s .z)) (.place .z)))
        (.neg (.all .ind (.neg (.neg (.or (.neg (.app1 (.place (.s (.s (.s .z)))) (.place .z))) (.neg (.app2 (.var P) (.place (.s .z)) (.place .z))))))))))
      (.neg (.or
        (.neg (.neg (.all .ind (.neg (.neg (.or (.neg (.app1 (.place (.s (.s (.s .z)))) (.place .z))) (.neg (.app2 (.var P) (.place (.s .z)) (.place .z)))))))))
        (.app1 (.place (.s .z)) (.place .z))))))) rfl)
    (q10_11_28 fun φ => q10_11_21 fun α => q10_11_21 fun β => qimpIffTransL (eps_isImg hS.low P α β)
      (qimpIffTrans (q11_1 (fun α β => iff (isImg P α β) (.app2 φ α β)) α β) (qimpIffSymm (img_app P φ α β))))
/-- ✱37·14 `P = Q . ≡ . P_∈ = Q_∈`, for predicative P and Q, where apparent variables for individuals are granted. If xPw and not xQw,
    take ẑ(∼xQz) for β. Then x is a member of P‘‘β and not of Q‘‘β. PM's proof takes the class of w alone, and ẑ(z = w) need not be given here. -/
theorem pred_37_14 (hS : Presupposes .individuals S) (P Q : V (Ty.pred2 .ind .ind)) :
    QThm S (iff (relEq (pf2 P) (pf2 Q)) (relCCEq (pf2 P)₍∈₎ (pf2 Q)₍∈₎)) :=
  let G : QF V := .all fun α => .all fun β => iff (isImg P α β) (isImg Q α β)
  have mono_ (φ θ : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind))) (α β : V (Ty.pred1 .ind)) :
      QThm S (imp (ident φ θ) (iff (relCCApp φ (pf α) (pf β)) (relCCApp θ (pf α) (pf β)))) :=
    have h : QThm S (imp (ident φ θ) (.all fun χ => .all fun ζ => iff (.app2 φ χ ζ) (.app2 θ χ ζ))) := q10_11_21 fun χ => q10_11_21 fun ζ =>
      iff_of_imp (mono_rep (fun f => .app2 f χ ζ) (rep1_built hS.low _ (.arg2 χ ζ)) φ θ)
        (mono_rep_neg (fun f => .app2 f χ ζ) (rep1_built hS.low _ (.neg (.arg2 χ ζ))) φ θ)
    qsyl h (byLogic% 100000)
  have h1 : QThm S (iff (relCCEq (pf2 P)₍∈₎ (pf2 Q)₍∈₎) G) := qiffTrans
    (mixEq2 (fun φ α β => relCCApp φ (pf α) (pf β)) (fun α β => (pf2 P)₍∈₎ (pf α) (pf β)) (fun α β => (pf2 Q)₍∈₎ (pf α) (pf β)) mono_ (eps_given hS P))
    (iff_all' _ _ fun α => iff_all' _ _ fun β => qiffTrans (iff_right_congr (eps_isImg hS.low Q α β)) (iff_left_congr (eps_isImg hS.low P α β)))
  have h2 (P Q : V (Ty.pred2 .ind .ind)) (x w : V .ind) :
      QThm S (imp (.all fun α => .all fun β => iff (isImg P α β) (isImg Q α β)) (imp (.app2 P x w) (.app2 Q x w))) :=
    have k (α β : V (Ty.pred1 .ind)) : QThm S (imp (fiff (pf β) fun z => .neg (.app2 Q x z)) (imp (isImg P α β)
        (imp (.all fun α => .all fun β => iff (isImg P α β) (isImg Q α β)) (imp (.app2 P x w) (.app2 Q x w))))) := byLogic% 100000
    have i (β : V (Ty.pred1 .ind)) : QThm S (ex fun α => isImg P α β) :=
      ex_flip1 (rep1_frm hS (.neg (.all .ind (.neg (.neg (.or (.neg (.app1 (.var β) (.place .z))) (.neg (.app2 (.var P) (.place (.s .z)) (.place .z)))))))) rfl)
    QThm.mp (ex_flip1 (rep1_built hS.low _ (.neg (.right Q x (Nat.le_refl _))))) (QThm.mp (q10_11 fun β =>
      QThm.mp (i β) (QThm.mp (qsyl (q10_11_21 fun α => k α β) (qiffMp (q10_23 _ _))) (QL.t2_04 _ _ _))) (qiffMp (q10_23 _ _)))
  have h3 : QThm S (iff (fiff2 (pf2 P) (pf2 Q)) G) := qiffI (byLogic% 100000)
    (q10_11_21 fun x => q10_11_21 fun w => qcomp (h2 P Q x w)
      (qsyl (byLogic% 1000 : QThm S (imp G (.all fun α => .all fun β => iff (isImg Q α β) (isImg P α β)))) (h2 Q P x w)))
  qiffTrans (relEq_rep hS.low (pf2 P) (pf2 Q) (rep2_var P)) (qiffTrans h3 (qiffSymm h1))
where
  iff_left_congr {p q r : QF V} (h : QThm S (iff p q)) : QThm S (iff (iff p r) (iff q r)) :=
    qiffTrans (QL.t4_21 _ _) (qiffTrans (iff_right_congr h) (QL.t4_21 _ _))

/-- Every class that a predicative function gives is a member of Cls, where matrices are granted. For all classes of the kind are, and so
    the function that is true of all of them gives Cls. -/
theorem mem_Cls {a : Ty} (hS : Low false S) (θ : V (Ty.pred1 a)) : QThm S (pf θ ∈ (Cls : (V a → QF V) → QF V)) :=
  let G (K : V (Ty.pred1 (Ty.pred1 a))) : QF V := QF.and (clsAll fun α : V a → QF V => iff (Cls α) (clsApp K α)) (clsApp K (pf θ))
  have all_true : Rep1 S fun _ : V (Ty.pred1 a) => T := rep1_built hS _ (.const (.or (.atom (Nat.succ_pos _)) (.neg (.atom (Nat.succ_pos _))))
    fun _ => .or .atom (.neg .atom))
  have is_cls (η : V (Ty.pred1 a)) : QThm S (Cls (pf η)) := QThm.mp (spared_20_2 η) (q10_24 (fun φ => clsEq (pf η) (pf φ)) η)
  have h (K : V (Ty.pred1 (Ty.pred1 a))) (p : V (Ty.pred1 a) → QF V) : QThm S (imp (.all p) (imp (.all fun η => iff T (.app1 K η))
      (QF.and (.all fun η => iff (p η) (clsApp K (pf η))) (clsApp K (pf θ))))) := byLogic% 1000
  QThm.mp all_true (QThm.mp (q10_11 fun K => qsyl (QThm.mp (q10_11 is_cls) (h K _)) (q10_24 G K)) (qiffMp (q10_23 _ _)))
/-- ✱37·76 `R⃗‘‘β ⊂ Cls` and ✱37·761 `R⃖‘‘α ⊂ Cls`, for any functions R, β and α, where matrices are granted: whatever is a class is a
    member of Cls. -/
theorem alt_37_76 {a b : Ty} (hS : Low false S) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (relImgCI R⃗ β ⊂ (Cls : (V a → QF V) → QF V)) := q10_11 fun θ => QThm.mp (mem_Cls hS θ) (QL.t2_02 _ _)
theorem alt_37_761 {a b : Ty} (hS : Low false S) (R : V a → V b → QF V) (α : V a → QF V) :
    QThm S (relImgCI R⃖ α ⊂ (Cls : (V b → QF V) → QF V)) := q10_11 fun θ => QThm.mp (mem_Cls hS θ) (QL.t2_02 _ _)

/-! In `sysOnFunctions` what a description by D or ᗡ comes to is known, while predicative functions of individuals are matrices. So a
    proposition with such a description can be shown to fail for want of a class only. -/
theorem low_onFunctions : Low false (sysOnFunctions (V := V)) :=
  ⟨rfl, fun {a} _ h => ⟨rfl, match a with
      | .ind => h.written
      | .fn1 _ _ => h.within
      | .fn2 _ _ _ => h.within⟩,
    fun {a b} _ h => ⟨rfl, match a, b with
      | .ind, _ => h.written
      | .fn1 _ _, .ind => h.written
      | .fn2 _ _ _, .ind => h.written
      | .fn1 _ _, .fn1 _ _ => h.within
      | .fn1 _ _, .fn2 _ _ _ => h.within
      | .fn2 _ _ _, .fn1 _ _ => h.within
      | .fn2 _ _ _, .fn2 _ _ _ => h.within⟩⟩
section
variable (hS : Low false S) (K : (V .ind → V .ind → QF V) → V .ind → QF V) (K0 : V (Ty.pred2 .ind .ind) → V .ind → QF V)
    (hK : ∀ R x, QThm S (iff (K (pf2 R) x) (K0 R x))) (hr : Rep2 S fun (α : V (Ty.pred1 .ind)) (R : V (Ty.pred2 .ind .ind)) => fiff (pf α) (K0 R))
    (hx : ∀ (φ : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred2 .ind .ind))) α R, QThm S (imp (fiff2 (fun α R => fiff (pf α) (K0 R)) fun α R => .app2 φ α R)
      (iff (relCRApp φ (pf α) (pf2 R)) (.app2 φ α R))))
include hS hK
theorem clsEq_of (α : V (Ty.pred1 .ind)) (R : V (Ty.pred2 .ind .ind)) : QThm S (iff (clsEq (pf α) (K (pf2 R))) (fiff (pf α) (K0 R))) :=
  qiffTrans (clsEq_rep hS (pf α) (K (pf2 R)) (rep1_var α)) (iff_all' _ _ fun x => iff_right_congr (hK R x))
include hr hx
/-- `α = x̂{(∃y) . xRy}` is given by φ!(α, R), so that D is given; and the same for other relations of a class to a relation. -/
theorem given_of : QThm S (ex fun φ : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred2 .ind .ind)) => clsAll fun α => relAll fun R => iff (clsEq α (K R)) (relCRApp φ α R)) :=
  QThm.mp hr (q10_11_28 fun _ => q10_11_21 fun α => q10_11_21 fun R => qimpIffTransL (clsEq_of hS K K0 hK α R)
    (qimpIffTrans (q11_1 (fun α R => iff (fiff (pf α) (K0 R)) (.app2 _ α R)) α R) (qimpIffSymm (hx _ α R))))
/-- What `[D‘R] . f(D‘R)` comes to; and the same for `β = ŷ{(∃x) . xRy}` and ᗡ. -/
theorem desc_of (R : V (Ty.pred2 .ind .ind)) (G : V (Ty.pred1 .ind) → QF V) :
    QThm S (iff (ex fun θ => QF.and (.all fun χ => iff (relCRHolds (pf χ) (fun α R => clsEq α (K R)) (pf2 R)) (clsEq (pf χ) (pf θ))) (G θ)) (cls (K0 R) G)) :=
  desc_cls hS _ (K0 R) G fun χ => qiffTrans (ex_elim' _ (fun φ => relCRApp φ (pf χ) (pf2 R)) _
    (fun _ => qimpIffSymm (qsyl (q10_1 _ χ) (q10_1 _ R))) (given_of hS K K0 hK hr hx)) (clsEq_of hS K K0 hK χ R)
end
abbrev cdomOf (R : V (Ty.pred2 .ind .ind)) : V .ind → QF V := fun y => ex fun x => .app2 R x y
theorem cdom_onFunctions : Rep2 (sysOnFunctions (V := V)) fun (α : V (Ty.pred1 .ind)) (R : V (Ty.pred2 .ind .ind)) => fiff (pf α) (cdomOf R) :=
  .compr2 rfl _ ⟨rfl, .all .ind (.neg (.or
      (.neg (.or (.neg (.app1 (.place (.s .z)) (.place .z))) (.neg (.all .ind (.neg (.app2 (.place (.s (.s (.s .z)))) (.place .z) (.place (.s .z))))))))
      (.neg (.or (.neg (.neg (.all .ind (.neg (.app2 (.place (.s (.s (.s .z)))) (.place .z) (.place (.s .z))))))) (.app1 (.place (.s .z)) (.place .z)))))),
      Frm.ok_iff rfl, rfl⟩
theorem desc_cdom (R : V (Ty.pred2 .ind .ind)) (G : (V .ind → QF V) → QF V) :
    QThm (sysOnFunctions (V := V)) (iff (descCls (ᗡ ʻ pf2 R) G) (cls (cdomOf R) fun θ => G (pf θ))) :=
  desc_of low_onFunctions cdomCls cdomOf (fun R y => q10_11_281 fun x => (spared% q21_3 pred bare) R x y) cdom_onFunctions
    (fun _ _ _ => byLogic% 100000) R fun θ => G (pf θ)
theorem desc_dom (R : V (Ty.pred2 .ind .ind)) (G : (V .ind → QF V) → QF V) :
    QThm (sysOnFunctions (V := V)) (iff (descCls (𝐃 ʻ pf2 R) G) (cls (domOf R) fun θ => G (pf θ))) :=
  desc_of low_onFunctions domCls domOf (fun R x => q10_11_281 fun y => (spared% q21_3 pred bare) R x y) holds_onFunctions
    (fun _ _ _ => byLogic% 100000) R fun θ => G (pf θ)

namespace Limit
open Cohen
/-- the class of all the bₙ: ŷ{(∃x) . xRy}, for the relation R of aₙ to bₙ -/
def IsB : Pt → Prop
  | .b _ => True
  | .a _ => False
  | .c => False
def allB : den (Ty.pred1 .ind) := Subtype.mk (p := Local1 pts) (fun x => ofProp (IsB x)) ((local1_pt _).mpr ⟨0, fun _ _ => Same.refl _⟩)
theorem allB_val : ∀ (y : Pt) (s : List Bool), ¬¬ IsB y ↔ (eval (cdomOf pairs y)).val s
  | .b n, _ => ⟨fun _ => struct.ex_intro (φ := fun x : den .ind => .app2 pairs x (.b n : Pt)) (.a n : Pt) fun h => h (rfl : n = n), fun _ h => h trivial⟩
  | .a n, _ => ⟨fun h => (h fun h => h).elim, fun h => (struct.ex_absurd h fun _ _ _ k => k (not_pairs_tail (n := n) (y := .a n) (Nat.le_refl n))).elim⟩
  | .c, _ => ⟨fun h => (h fun h => h).elim, fun h => (struct.ex_absurd h fun x _ _ k => k (not_pairs_c x)).elim⟩
theorem allB_all : (eval (.all fun y => iff (.app1 allB y) (cdomOf pairs y))).Valid := fun s (y : Pt) =>
  TV.valid_iff (x := eval (.app1 allB y)) (allB_val y) s
/-- What the two refutations use of the structure. -/
def handFacts : QF den := QF.and (QF.and (.all fun y => iff (.app1 allB y) (cdomOf pairs y))
    (.neg (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 f x) (domOf pairs))))
  (QF.and (.app2 pairs (a 0) (b 0)) (QF.and (.all fun x => .app1 true1 x) (.all fun x => .all fun y => .app2 true2 x y)))
theorem handFacts_true : (eval handFacts).Valid := struct.valid_and (struct.valid_and allB_all no_dom)
  (struct.valid_and (fun _ h => h rfl) (struct.valid_and (fun _ _ h => h trivial) fun _ _ _ h => h trivial))
/-- p is no theorem of S, if in `sysOnFunctions` the facts contradict it. -/
theorem refute_hand {S : Sys den} (hS : MatrixIndividuals S) {p : QF den} (h : QThm (sysOnFunctions (V := den)) (imp handFacts (.neg p))) (hp : QThm S p) : False :=
  struct.absurd (sound matrixIndividuals_onFunctions h) handFacts_true (sound hS hp)
end Limit
section
variable {e : QF V} {R P : V (Ty.pred2 .ind .ind)} {β U : V (Ty.pred1 .ind)}
/-- `[ᗡ‘R] . β ⊂ ᗡ‘R`, if β has the members of ᗡ‘R -/
theorem sub_cdom : QThm (sysOnFunctions (V := V)) (imp (.all fun y => iff (.app1 β y) (cdomOf R y)) (descCls (ᗡ ʻ pf2 R) fun γ => pf β ⊂ γ)) :=
  have h : QThm (sysOnFunctions (V := V)) (imp (.all fun y => iff (.app1 β y) (cdomOf R y)) (cls (cdomOf R) fun θ => pf β ⊂ pf θ)) := byLogic% 10000
  qsyl h (qiffMpr (desc_cdom R fun γ => pf β ⊂ γ))
/-- `[ᗡ‘R] . [D‘P] . ᗡ‘R ⊂ D‘P`, if β has the members of ᗡ‘R and everything has the relation P to everything -/
theorem sub_dom : QThm (sysOnFunctions (V := V)) (imp
    (QF.and (.all fun y => iff (.app1 β y) (cdomOf R y)) (QF.and (.all fun x => .app1 U x) (.all fun x => .all fun y => .app2 P x y)))
    (descCls (ᗡ ʻ pf2 R) fun γ => descCls (𝐃 ʻ pf2 P) fun α => γ ⊂ α)) :=
  have at_ (K L : V .ind → QF V) : QThm (sysOnFunctions (V := V)) (imp
      (QF.and (.all fun y => iff (.app1 β y) (K y)) (QF.and (.all fun x => .app1 U x) (.all fun x => iff (.app1 U x) (L x))))
      (cls K fun θ => cls L fun η => pf θ ⊂ pf η)) := byLogic% 10000
  have h (x : V .ind) : QThm (sysOnFunctions (V := V)) (imp (QF.and (.all fun x => .app1 U x) (.all fun x => .all fun y => .app2 P x y))
      (iff (.app1 U x) (domOf P x))) := byLogic% 1000
  qsyl (qsyl (qcomp (QL.t3_26 _ _) (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (q10_11_21 h)))) (at_ (cdomOf R) (domOf P)))
    (qiffMpr (qiffTrans (desc_cdom R _) (cls_congr (fun _ => iff_refl' _) fun θ => desc_dom P fun α => pf θ ⊂ α)))
/-- No predicative function has the values of `(∃y) . y ∈ β . xRy`, the function that defines R‘‘β, if β has the members of ᗡ‘R and none
    has those of `(∃y) . xRy`. So ∼∃!R‘‘β. -/
theorem no_img : QThm S (imp (QF.and (.all fun y => iff (.app1 β y) (cdomOf R y)) (.neg (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 f x) (domOf R))))
    (.neg (clsNonempty (pf2 R ʻʻ pf β)))) :=
  have h : QThm S (imp (QF.and (.all fun y => iff (.app1 β y) (cdomOf R y)) (.neg (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 f x) (domOf R))))
    (.neg (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 f x) (pf2 R ʻʻ pf β)))) := byLogic% 100000
  qsyl (q10_11_21 fun x => qsyl h (not_mem_of_none (pf2 R ʻʻ pf β) x)) (QL.t2_12 _)
/-- The same for `(∃y) . xRy . yPz`, the function that defines R | P, if everything has the relation P to everything. -/
theorem no_prod (hS : Low false S) (c : V .ind) : QThm S (imp (QF.and (.all fun x => .all fun y => .app2 P x y)
    (.neg (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 f x) (domOf R)))) (.neg (relNonempty (pf2 R ❘ pf2 P)))) :=
  let H : QF V := QF.and (.all fun x => .all fun y => .app2 P x y) (.neg (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 f x) (domOf R)))
  have at_ (K : V .ind → QF V) (ψ : V .ind → V .ind → QF V) (f : V (Ty.pred2 .ind .ind)) (g : V (Ty.pred1 .ind)) :
      QThm S (imp (QF.and (.all fun x => .all fun z => iff (ψ x z) (K x)) (.neg (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 f x) K)))
        (imp (fiff (fun x => .app2 f x c) fun x => .app1 g x) (.neg (fiff2 (fun x y => .app2 f x y) ψ)))) := byLogic% 10000
  have k (x z : V .ind) : QThm S (imp (.all fun x => .all fun y => .app2 P x y) (iff ((pf2 R ❘ pf2 P) x z) (domOf R x))) :=
    have k1 (y : V .ind) : QThm S (imp (.all fun x => .all fun y => .app2 P x y) (iff (QF.and (.app2 R x y) (.app2 P y z)) (.app2 R x y))) := byLogic% 1000
    qimpIffTransL (q10_11_281 fun y => qandIffCongr ((spared% q21_3 pred bare) R x y) ((spared% q21_3 pred bare) P y z))
      (impIff_neg (impIff_all fun y => impIff_neg (k1 y)))
  have h1 (f : V (Ty.pred2 .ind .ind)) (g : V (Ty.pred1 .ind)) : QThm S (imp (fiff (fun x => .app2 f x c) fun x => .app1 g x)
      (imp H (.neg (fiff2 (fun x y => .app2 f x y) (pf2 R ❘ pf2 P))))) :=
    QThm.mp (qsyl (qcomp (qsyl (QL.t3_26 _ _) (q10_11_21 fun x => q10_11_21 fun z => k x z)) (QL.t3_27 _ _)) (at_ (domOf R) (pf2 R ❘ pf2 P) f g)) (QL.t2_04 _ _ _)
  have h2 (f : V (Ty.pred2 .ind .ind)) : QThm S (imp H (.neg (fiff2 (fun x y => .app2 f x y) (pf2 R ❘ pf2 P)))) :=
    QThm.mp (rep1_built hS _ (.left f c (Nat.le_refl _))) (QThm.mp (q10_11 (h1 f)) (qiffMp (q10_23 _ _)))
  have h3 (ψ : V .ind → V .ind → QF V) (x z : V .ind) : QThm S (imp (.all fun f => .neg (fiff2 (fun x y => .app2 f x y) ψ)) (.neg (relHolds x ψ z))) :=
    qsyl (QL.t2_12 _) (QThm.mp (q10_11_28 fun _ => QL.t3_26 _ _) (QL.t2_16 _ _))
  have h4 (ψ : V .ind → V .ind → QF V) : QThm S (imp (.all fun x => .all fun z => .neg (relHolds x ψ z)) (.neg (relNonempty ψ))) := byLogic% 1000
  qsyl (q10_11_21 h2) (qsyl (q10_11_21 fun x => q10_11_21 fun z => h3 _ x z) (h4 _))
end
theorem not_43 {e p q r : QF V} (h1 : QThm S (imp e p)) (h2 : QThm S (imp e (.neg q))) (h3 : QThm S (imp e r)) : QThm S (imp e (.neg (imp p (iff q r)))) :=
  qsyl (qcomp h1 (qcomp h2 h3)) (byLogic% 100 : QThm S (imp (QF.and p (QF.and (.neg q) r)) (.neg (imp p (iff q r)))))
theorem not_35 {e p q r : QF V} (h1 : QThm S (imp e p)) (h2 : QThm S (imp e q)) (h3 : QThm S (imp e (.neg r))) : QThm S (imp e (.neg (imp (QF.and p q) r))) :=
  qsyl (qcomp h1 (qcomp h2 h3)) (byLogic% 100 : QThm S (imp (QF.and p (QF.and q (.neg r))) (.neg (imp (QF.and p q) r))))
/-- ✱37·43 `β ⊂ ᗡ‘R . ⊃ : ∃!R‘‘β . ≡ . ∃!β` fails, for predicative R and β, where predicative functions of individuals are matrices: R
    is the relation of each aₙ to bₙ, and β the class of all the bₙ. -/
theorem not_37_43_individuals (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatrixIndividuals (Sf V)) :
    ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)), QThm (Sf V)
      (imp (descCls (ᗡ ʻ pf2 R) fun γ => pf β ⊂ γ) (iff (clsNonempty (pf2 R ʻʻ pf β)) (clsNonempty (pf β)))) := fun h =>
  let R := Limit.pairs
  let β := Limit.allB
  have some_ (a b : Limit.den .ind) : QThm (sysOnFunctions (V := Limit.den)) (imp (QF.and (.all fun y => iff (.app1 β y) (cdomOf R y)) (.app2 R a b)) (clsNonempty (pf β))) :=
    member β R a b
  Limit.refute_hand (hS _) (not_43 (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) sub_cdom)) (qsyl (QL.t3_26 _ _) no_img)
    (qsyl (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (some_ _ _))) (h Limit.den R β)
where
  member {V : Ty → Type} {S : Sys V} (β : V (Ty.pred1 .ind)) (R : V (Ty.pred2 .ind .ind)) (a b : V .ind) :
    QThm S (imp (QF.and (.all fun y => iff (.app1 β y) (cdomOf R y)) (.app2 R a b)) (clsNonempty (pf β))) := byLogic% 1000
/-- ✱34·35 `∃!R . ᗡ‘R ⊂ D‘P . ⊃ . ∃!(R | P)` fails there: R is the same relation, and P holds between all individuals. -/
theorem not_34_35_individuals (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatrixIndividuals (Sf V)) :
    ¬ ∀ (V : Ty → Type) (R P : V (Ty.pred2 .ind .ind)), QThm (Sf V)
      (imp (QF.and (relNonempty (pf2 R)) (descCls (ᗡ ʻ pf2 R) fun β => descCls (𝐃 ʻ pf2 P) fun α => β ⊂ α)) (relNonempty (pf2 R ❘ pf2 P))) := fun h =>
  let e1 := QL.t3_26 (S := sysOnFunctions (V := Limit.den))
  let e2 := QL.t3_27 (S := sysOnFunctions (V := Limit.den))
  Limit.refute_hand (hS _) (not_35
    (qsyl (e2 _ _) (qsyl (e1 _ _) (member Limit.pairs _ _)))
    (qsyl (qcomp (qsyl (e1 _ _) (e1 _ _)) (qsyl (e2 _ _) (e2 _ _))) sub_dom)
    (qsyl (qcomp (qsyl (e2 _ _) (qsyl (e2 _ _) (e2 _ _))) (qsyl (e1 _ _) (e2 _ _))) (no_prod low_onFunctions Limit.c))) (h Limit.den Limit.pairs Limit.true2)
where
  member {V : Ty → Type} {S : Sys V} (R : V (Ty.pred2 .ind .ind)) (a b : V .ind) : QThm S (imp (.app2 R a b) (relNonempty (pf2 R))) := byLogic% 1000
end WithoutRed
end PM

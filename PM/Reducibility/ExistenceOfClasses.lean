import PM.Reducibility.ClassTypes
import PM.Models.Cohen
/-!
  What the existence of classes proves, and what does not prove it (Introduction pp. 60–61; claim B12
  of docs/PM_CLAIMS.md; docs/CLASSES_GIVE_REDUCIBILITY.md). The types, formulas and systems are those of
  PM/Reducibility/ClassTypes.lean, where ✱12·1 and ✱12·11 are proved from the existence of classes.

  p. 61: "The assumption of the axiom of reducibility is therefore a smaller assumption than the assumption
  that there are classes."

  Reading classes as functions. `CQF.tr` reads a class of index i as a function of one argument, `o i` above
  the lowest order, and x ∈ α as α applied to x; a relation as a function of two. The existence of the class
  determined by φ becomes ✱12·1 at φ, letter for letter (`tr_hasClass`); `CQF.ofQF` writes a formula of
  PM/Quant.lean as one of the wider language.
  - `existence_conservative`: with the existence of classes (their identity not assumed) exactly those
    formulas without classes are theorems that are theorems with ✱12·1 and ✱12·11.
  - `graded_conservative`, `not_red1_of_graded`: a function determines a class only at an order at which comprehension
    admits the function, "x belongs to α" has the order of α, and relations are treated alike. Then exactly those
    formulas without classes are theorems that are theorems without the two axioms, and ✱12·1 is not one, as a
    schema uniform in the variable family and a second-order function of individuals. Here too the identity of
    classes with the same members is not assumed. (An index on classes alone would not do this: where "x belongs to
    α" is admitted at the lowest order, `red1_of_classes` gives ✱12·1 for each function that determines a class.)
  In all three the variables for classes have the range of the variables for functions (`CTy.fam`), and the order check is
  that of p. 55. With the identity of classes the two `conservative` theorems are false, because of the shared range:
  `existence_identity_not_conservative`, `graded_identity_not_conservative` (PM/Reducibility/ClassContrasts.lean).

  Finite structures (`CShape`, `CQF.eval`). Every type has finitely many values. A function or class value is
  a truth table, or there is just one, true of nothing.
  - `existence_consistent`: the existence of classes, with classes that have the same members identical, is
    consistent. (Objects that are classes of objects of their own type give a contradiction:
    `classAx_inconsistent`, PM/Reducibility/Classes.lean.)
  - `not_existence_of_red`: comprehension, ✱12·1, ✱12·11 and the identity of classes with the same members do
    not prove that a class of all individuals exists.
  - `not_red1_without_compr`: the existence of classes without any comprehension does not prove ✱12·1, not even at
    φx̂ ⊃ φx̂, a matrix without classes. That here a rule is needed for the step from "x belongs to α" to a predicative
    function of x is `membership_needs_comprehension` (PM/Reducibility/ClassContrasts.lean).
  Every declaration here uses no axiom.
-/
namespace PM
open CQF

variable {I : Type}

/-! ## Classes read as functions -/

/-- A class of index i read as a function of its members, `o i` above the lowest order. -/
def CTy.tr (o : I → Nat) : CTy I → Ty
  | .ind => .ind
  | .fn1 a k => .fn1 (a.tr o) k
  | .fn2 a b k => .fn2 (a.tr o) (b.tr o) k
  | .cls i a => .fn1 (a.tr o) (o i)
  | .rel i a b => .fn2 (a.tr o) (b.tr o) (o i)

/-- The variables of `V`, those for classes being its variables for functions. -/
abbrev CTy.fam (o : I → Nat) (V : Ty → Type) : CTy I → Type := fun τ => V (τ.tr o)

/-- x ∈ α read as αx, and xRy as R(x, y). -/
def CQF.tr (o : I → Nat) {V : Ty → Type} : CQF (CTy.fam o V) → QF V
  | .atom P xs => .atom P xs
  | @CQF.app1 _ _ a k f x => .app1 (a := a.tr o) (k := k) f x
  | @CQF.app2 _ _ a b k f x y => .app2 (a := a.tr o) (b := b.tr o) (k := k) f x y
  | @CQF.mem1 _ _ i a x α => .app1 (a := a.tr o) (k := o i) α x
  | @CQF.mem2 _ _ i a b x R y => .app2 (a := a.tr o) (b := b.tr o) (k := o i) R x y
  | .neg p => .neg (p.tr o)
  | .or p q => .or (p.tr o) (q.tr o)
  | @CQF.all _ _ τ φ => .all (τ := τ.tr o) fun x => (φ x).tr o

theorem CTy.ord_tr (o : I → Nat) : ∀ τ : CTy I, (τ.tr o).ord = τ.ord o
  | .ind => rfl
  | .fn1 a k => congrArg (· + 1 + k) (a.ord_tr o)
  | .fn2 a b k => by
    show max (a.tr o).ord (b.tr o).ord + 1 + k = _
    rw [a.ord_tr o, b.ord_tr o]; rfl
  | .cls i a => congrArg (· + 1 + o i) (a.ord_tr o)
  | .rel i a b => by
    show max (a.tr o).ord (b.tr o).ord + 1 + o i = _
    rw [a.ord_tr o, b.ord_tr o]; rfl

variable {V : Ty → Type}

theorem lvl_tr {o : I → Nat} {p : CQF (CTy.fam o V)} {n : Nat} (h : CLvl o p n) : Lvl (p.tr o) n := by
  induction h with
  | atom h => exact .atom h
  | @app1 a k _ _ _ h => exact .app1 (Nat.le_trans (Nat.le_of_eq (CTy.ord_tr o (.fn1 a k))) h)
  | @app2 a b k _ _ _ _ h => exact .app2 (Nat.le_trans (Nat.le_of_eq (CTy.ord_tr o (.fn2 a b k))) h)
  | @mem1 i a _ _ _ h => exact .app1 (Nat.le_trans (Nat.le_of_eq (CTy.ord_tr o (.cls i a))) h)
  | @mem2 i a b _ _ _ _ h => exact .app2 (Nat.le_trans (Nat.le_of_eq (CTy.ord_tr o (.rel i a b))) h)
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | @all τ _ _ h _ ih => exact .all (Nat.lt_of_le_of_lt (Nat.le_of_eq (CTy.ord_tr o τ)) h) ih

theorem isMatrix_tr {o : I → Nat} {p : CQF (CTy.fam o V)} (h : CIsMatrix p) : IsMatrix (p.tr o) := by
  induction h with
  | atom => exact .atom
  | app1 => exact .app1
  | app2 => exact .app2
  | mem1 => exact .app1
  | mem2 => exact .app2
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2

/-- What comprehension admits is admitted after the reading, in the same style. -/
theorem adm1_tr {P : PredReading} {o : I → Nat} {a : CTy I} {k : Nat} {ψ : CTy.fam o V a → CQF (CTy.fam o V)}
    (h : CAdm1 P o k ψ) : (Style.of P .ownOrder).adm1 (V := V) (a := a.tr o) k fun x => (ψ x).tr o := by
  have e : (Ty.fn1 (a.tr o) k).ord = (CTy.fn1 a k).ord o := CTy.ord_tr o (.fn1 a k)
  cases P
  · intro x; show Lvl _ _ ∧ _; rw [e]; exact ⟨lvl_tr (h x).1, fun hk => isMatrix_tr ((h x).2 hk)⟩
  · intro x; show Lvl _ _; rw [e]; exact lvl_tr (h x)

theorem adm2_tr {P : PredReading} {o : I → Nat} {a b : CTy I} {k : Nat}
    {ψ : CTy.fam o V a → CTy.fam o V b → CQF (CTy.fam o V)} (h : CAdm2 P o k ψ) :
    (Style.of P .ownOrder).adm2 (V := V) (a := a.tr o) (b := b.tr o) k fun x y => (ψ x y).tr o := by
  have e : (Ty.fn2 (a.tr o) (b.tr o) k).ord = (CTy.fn2 a b k).ord o := CTy.ord_tr o (.fn2 a b k)
  cases P
  · intro x y; show Lvl _ _ ∧ _; rw [e]
    exact ⟨lvl_tr (h x y).1, fun hk => isMatrix_tr ((h x y).2 hk)⟩
  · intro x y; show Lvl _ _; rw [e]; exact lvl_tr (h x y)

/-- **The assumption of the class determined by φ, classes read as predicative functions, is ✱12·1 at φ**,
    letter for letter. -/
theorem tr_hasClass {o : I → Nat} {i : I} (hi : o i = 0) {a : CTy I}
    (φ : CTy.fam o V a → CQF (CTy.fam o V)) :
    (hasClass i φ).tr o = QF.ex (τ := Ty.pred1 (a.tr o)) fun f => QF.fiff (fun x => (φ x).tr o) fun x => .app1 f x := by
  show QF.ex (τ := .fn1 (a.tr o) (o i)) (fun f => QF.fiff (fun x => (φ x).tr o) fun x => .app1 f x) = _
  rw [hi]

/-- If S assumes neither ✱12·1, ✱12·11 nor the identity of classes, and what its comprehension and its
    existence of classes grant is a theorem of S' after the reading, so is every theorem of S. -/
theorem CThm.tr {o : I → Nat} {S : CSys (CTy.fam o V)} {S' : Sys V} (hr : S.red = false) (he : S.ext = false)
    (h1 : ∀ {a : CTy I} (k : Nat) (ψ : CTy.fam o V a → CQF (CTy.fam o V)), S.adm1 k ψ →
      QThm S' ((rep1 k ψ).tr o))
    (h2 : ∀ {a b : CTy I} (k : Nat) (ψ : CTy.fam o V a → CTy.fam o V b → CQF (CTy.fam o V)), S.adm2 k ψ →
      QThm S' ((rep2 k ψ).tr o))
    (h3 : ∀ {a : CTy I} (i : I) (φ : CTy.fam o V a → CQF (CTy.fam o V)), S.cls1 i φ →
      QThm S' ((hasClass i φ).tr o))
    (h4 : ∀ {a b : CTy I} (i : I) (φ : CTy.fam o V a → CTy.fam o V b → CQF (CTy.fam o V)), S.cls2 i φ →
      QThm S' ((hasRel i φ).tr o))
    {p : CQF (CTy.fam o V)} (h : CThm S p) : QThm S' (p.tr o) := by
  induction h with
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | taut p => exact .taut _
  | add p q => exact .add _ _
  | perm p q => exact .perm _ _
  | assoc p q r => exact .assoc _ _ _
  | sum p q r => exact .sum _ _ _
  | inst φ y => exact .inst (fun x => (φ x).tr o) y
  | gen _ ih => exact .gen ih
  | distrib p φ => exact .distrib _ (fun x => (φ x).tr o)
  | compr1 _ ψ h => exact h1 _ ψ h
  | compr2 _ ψ h => exact h2 _ ψ h
  | red1 h => rw [hr] at h; cases h
  | red2 h => rw [hr] at h; cases h
  | cls1 i φ h => exact h3 i φ h
  | cls2 i φ h => exact h4 i φ h
  | ext1 h => rw [he] at h; cases h
  | ext2 h => rw [he] at h; cases h

/-! ## Formulas without classes in the wider language -/

/-- A type without classes, in the wider language. -/
def Ty.toC : Ty → CTy I
  | .ind => .ind
  | .fn1 a k => .fn1 a.toC k
  | .fn2 a b k => .fn2 a.toC b.toC k

theorem Ty.tr_toC (o : I → Nat) : ∀ τ : Ty, (τ.toC (I := I)).tr o = τ
  | .ind => rfl
  | .fn1 a k => congrArg (Ty.fn1 · k) (a.tr_toC o)
  | .fn2 a b k => by
    show Ty.fn2 ((a.toC (I := I)).tr o) ((b.toC (I := I)).tr o) k = _
    rw [a.tr_toC o, b.tr_toC o]

theorem Ty.ord_toC (o : I → Nat) (τ : Ty) : (τ.toC (I := I)).ord o = τ.ord := by
  rw [← CTy.ord_tr o, Ty.tr_toC]

/-- A variable of type a as one of type b, a and b being the same type. -/
def castVar {a b : Ty} (h : a = b) (x : V a) : V b := h ▸ x

theorem castVar_castVar {a b : Ty} (h : a = b) (h' : b = a) (x : V a) :
    castVar h' (castVar h x) = x := by cases h; rfl

/-- A variable of `V` as a variable of the wider language, and back. -/
def upVar (o : I → Nat) {τ : Ty} (x : V τ) : CTy.fam o V (τ.toC (I := I)) := castVar (Ty.tr_toC o τ).symm x
def downVar (o : I → Nat) {τ : Ty} (x : CTy.fam o V (τ.toC (I := I))) : V τ := castVar (Ty.tr_toC o τ) x

theorem up_down (o : I → Nat) {τ : Ty} (x : CTy.fam o V (τ.toC (I := I))) : upVar o (downVar o x) = x :=
  castVar_castVar (Ty.tr_toC o τ) _ x
theorem down_up (o : I → Nat) {τ : Ty} (x : V τ) : downVar (I := I) o (upVar o x) = x :=
  castVar_castVar (Ty.tr_toC (I := I) o τ).symm _ x

/-- A formula without classes, as a formula of the wider language. -/
def CQF.ofQF (o : I → Nat) : QF V → CQF (CTy.fam o V)
  | .atom P xs => .atom P xs
  | @QF.app1 _ a k f x => .app1 (a := a.toC) (k := k) (upVar o f) (upVar o x)
  | @QF.app2 _ a b k f x y => .app2 (a := a.toC) (b := b.toC) (k := k) (upVar o f) (upVar o x) (upVar o y)
  | .neg p => .neg (.ofQF o p)
  | .or p q => .or (.ofQF o p) (.ofQF o q)
  | @QF.all _ τ φ => .all (τ := τ.toC) fun x => .ofQF o (φ (downVar o x))

private theorem app1_cast {a a' : Ty} {k : Nat} (h : a = a') (h' : Ty.fn1 a k = Ty.fn1 a' k)
    (f : V (.fn1 a k)) (x : V a) :
    QF.app1 (V := V) (a := a') (k := k) (castVar h' f) (castVar h x) = QF.app1 f x := by cases h; rfl

private theorem app2_cast {a a' b b' : Ty} {k : Nat} (h : a = a') (h2 : b = b') (h' : Ty.fn2 a b k = Ty.fn2 a' b' k)
    (f : V (.fn2 a b k)) (x : V a) (y : V b) :
    QF.app2 (V := V) (a := a') (b := b') (k := k) (castVar h' f) (castVar h x) (castVar h2 y) = QF.app2 f x y := by
  cases h; cases h2; rfl

/-- A formula without classes is provably equivalent to itself written in the wider language and read
    back. -/
theorem tr_ofQF (o : I → Nat) {S : Sys V} (p : QF V) : QThm S (QF.iff p ((CQF.ofQF o p).tr o)) := by
  let N : QF V → Prop := fun _ => False
  suffices h : Der S N [] (QF.iff p ((CQF.ofQF o p).tr o)) from QThmWith.toQThm (Ax := N) (fun _ h => h.elim) h
  have refl : ∀ q : QF V, Der S N [] (QF.iff q q) := fun q => .thm (QL.t4_2 q)
  induction p with
  | atom P xs => exact refl _
  | @app1 a k f x =>
    have e : (CQF.ofQF (I := I) o (.app1 f x)).tr o = QF.app1 f x :=
      app1_cast (Ty.tr_toC o a).symm (Ty.tr_toC o (.fn1 a k)).symm f x
    rw [e]; exact refl _
  | @app2 a b k f x y =>
    have e : (CQF.ofQF (I := I) o (.app2 f x y)).tr o = QF.app2 f x y :=
      app2_cast (Ty.tr_toC o a).symm (Ty.tr_toC o b).symm (Ty.tr_toC o (.fn2 a b k)).symm f x y
    rw [e]; exact refl _
  | neg p ih =>
    exact .iffIntro (.negIntro (.absurd (.iffMpr (.weak (.weak ih)) .hyp) .hyp1))
      (.negIntro (.absurd (.iffMp (.weak (.weak ih)) .hyp) .hyp1))
  | or p q ih1 ih2 =>
    exact .iffIntro (.orElim .hyp (.inl (.iffMp (.weak (.weak ih1)) .hyp)) (.inr (.iffMp (.weak (.weak ih2)) .hyp)))
      (.orElim .hyp (.inl (.iffMpr (.weak (.weak ih1)) .hyp)) (.inr (.iffMpr (.weak (.weak ih2)) .hyp)))
  | @all τ φ ih =>
    refine .iffIntro (.allIntro fun x => ?_) (.allIntro fun x => ?_)
    · exact .iffMp (.weak (ih (downVar o x))) (.allElim .hyp (downVar o x))
    · have h := Der.allElim (S := S) (Ax := N) (Γ := [_]) (φ := fun x => (CQF.ofQF o (φ (downVar o x))).tr o)
        .hyp (upVar (I := I) o x)
      rw [down_up] at h
      exact .iffMpr (.weak (ih x)) h

theorem lvl_ofQF (o : I → Nat) {p : QF V} {n : Nat} (h : Lvl p n) : CLvl o (CQF.ofQF o p) n := by
  induction h with
  | atom h => exact .atom h
  | @app1 a k _ _ _ h => exact .app1 (Nat.le_trans (Nat.le_of_eq (Ty.ord_toC o (.fn1 a k))) h)
  | @app2 a b k _ _ _ _ h => exact .app2 (Nat.le_trans (Nat.le_of_eq (Ty.ord_toC o (.fn2 a b k))) h)
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | @all τ _ _ h _ ih =>
    exact .all (Nat.lt_of_le_of_lt (Nat.le_of_eq (Ty.ord_toC o τ)) h) fun y => ih (downVar o y)

theorem isMatrix_ofQF (o : I → Nat) {p : QF V} (h : IsMatrix p) : CIsMatrix (CQF.ofQF o p) := by
  induction h with
  | atom => exact .atom
  | app1 => exact .app1
  | app2 => exact .app2
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2

theorem adm1_ofQF {P : PredReading} (o : I → Nat) {a : Ty} {k : Nat} {ψ : V a → QF V}
    (h : (Style.of P .ownOrder).adm1 k ψ) :
    CAdm1 P o (a := a.toC) k fun x => CQF.ofQF o (ψ (downVar o x)) := by
  have e : (CTy.fn1 (a.toC (I := I)) k).ord o = (Ty.fn1 a k).ord := Ty.ord_toC o (.fn1 a k)
  cases P
  · intro x; show CLvl _ _ _ ∧ _; rw [e]
    exact ⟨lvl_ofQF o (h _).1, fun hk => isMatrix_ofQF o ((h _).2 hk)⟩
  · intro x; show CLvl _ _ _; rw [e]; exact lvl_ofQF o (h _)

theorem adm2_ofQF {P : PredReading} (o : I → Nat) {a b : Ty} {k : Nat} {ψ : V a → V b → QF V}
    (h : (Style.of P .ownOrder).adm2 k ψ) :
    CAdm2 P o (a := a.toC) (b := b.toC) k fun x y => CQF.ofQF o (ψ (downVar o x) (downVar o y)) := by
  have e : (CTy.fn2 (a.toC (I := I)) b.toC k).ord o = (Ty.fn2 a b k).ord := Ty.ord_toC o (.fn2 a b k)
  cases P
  · intro x y; show CLvl _ _ _ ∧ _; rw [e]
    exact ⟨lvl_ofQF o (h _ _).1, fun hk => isMatrix_ofQF o ((h _ _).2 hk)⟩
  · intro x y; show CLvl _ _ _; rw [e]; exact lvl_ofQF o (h _ _)

/-- `rep1` of a formula without classes is that formula's ✱12·1 (or comprehension) in the wider language. -/
private theorem rep1_ofQF (o : I → Nat) {S : CSys (CTy.fam o V)} {a : Ty} {k : Nat} (φ : V a → QF V)
    (h : CThm S (rep1 (a := a.toC) k fun x => CQF.ofQF o (φ (downVar o x)))) :
    CThm S (CQF.ofQF o (QF.ex (τ := .fn1 a k) fun f => QF.fiff φ fun x => .app1 f x)) :=
  CDer.exElim (Γ := []) h fun f => CDer.exIntro (τ := .fn1 a.toC k)
    (φ := fun f => .all (τ := a.toC) fun x => iff (CQF.ofQF o (φ (downVar o x)))
      (.app1 (a := a.toC) (k := k) (upVar o (τ := .fn1 a k) (downVar o f)) (upVar o (downVar o x)))) f <|
    CDer.allIntro fun x => by
      show CDer S _ (iff _ (.app1 (a := a.toC) (k := k) (upVar o (τ := .fn1 a k) (downVar o f)) (upVar o (downVar o x))))
      rw [up_down (τ := .fn1 a k) o f, up_down o x]; exact CDer.allElim .hyp x

private theorem rep2_ofQF (o : I → Nat) {S : CSys (CTy.fam o V)} {a b : Ty} {k : Nat} (φ : V a → V b → QF V)
    (h : CThm S (rep2 (a := a.toC) (b := b.toC) k fun x y => CQF.ofQF o (φ (downVar o x) (downVar o y)))) :
    CThm S (CQF.ofQF o (QF.ex (τ := .fn2 a b k) fun f => .all fun x => .all fun y =>
      QF.iff (φ x y) (.app2 f x y))) :=
  CDer.exElim (Γ := []) h fun f => CDer.exIntro (τ := .fn2 a.toC b.toC k)
    (φ := fun f => .all (τ := a.toC) fun x => .all (τ := b.toC) fun y =>
      iff (CQF.ofQF o (φ (downVar o x) (downVar o y)))
        (.app2 (a := a.toC) (b := b.toC) (k := k) (upVar o (τ := .fn2 a b k) (downVar o f)) (upVar o (downVar o x))
          (upVar o (downVar o y)))) f <|
    CDer.allIntro fun x => CDer.allIntro fun y => by
      show CDer S _ (iff _ (.app2 (a := a.toC) (b := b.toC) (k := k) (upVar o (τ := .fn2 a b k) (downVar o f))
        (upVar o (downVar o x)) (upVar o (downVar o y))))
      rw [up_down (τ := .fn2 a b k) o f, up_down o x, up_down o y]
      exact CDer.allElim (φ := fun y => iff (CQF.ofQF o (φ (downVar o x) (downVar o y))) (.app2 f x y))
        (CDer.allElim .hyp x) y

/-- If S grants at least the comprehension of the style P, and proves ✱12·1 and ✱12·11 if r is `true`, then
    each theorem without classes of the system with r (`red`) is a theorem of S. -/
theorem QThm.toC {P : PredReading} (o : I → Nat) {S : CSys (CTy.fam o V)} {r : Bool} (hc : S.compr = true)
    (h1 : ∀ {a : CTy I} (k : Nat) (ψ : CTy.fam o V a → CQF (CTy.fam o V)), CAdm1 P o k ψ → S.adm1 k ψ)
    (h2 : ∀ {a b : CTy I} (k : Nat) (ψ : CTy.fam o V a → CTy.fam o V b → CQF (CTy.fam o V)),
      CAdm2 P o k ψ → S.adm2 k ψ)
    (hr1 : r = true → ∀ {a : CTy I} (φ : CTy.fam o V a → CQF (CTy.fam o V)), CThm S (rep1 0 φ))
    (hr2 : r = true → ∀ {a b : CTy I} (φ : CTy.fam o V a → CTy.fam o V b → CQF (CTy.fam o V)),
      CThm S (rep2 0 φ))
    {p : QF V} (h : QThm ⟨true, r, Style.of P .ownOrder⟩ p) : CThm S (CQF.ofQF o p) := by
  induction h with
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | taut p => exact .taut _
  | add p q => exact .add _ _
  | perm p q => exact .perm _ _
  | assoc p q r => exact .assoc _ _ _
  | sum p q r => exact .sum _ _ _
  | @inst τ φ y =>
    have h := CThm.inst (S := S) (fun x : CTy.fam o V τ.toC => CQF.ofQF o (φ (downVar o x))) (upVar o y)
    rw [down_up] at h; exact h
  | gen _ ih => exact .gen fun y => ih (downVar o y)
  | distrib p φ => exact .distrib _ (fun x => CQF.ofQF o (φ (downVar o x)))
  | compr1 _ ψ h => exact rep1_ofQF o ψ (.compr1 hc _ (h1 _ _ (adm1_ofQF o h)))
  | compr2 _ ψ h => exact rep2_ofQF o ψ (.compr2 hc _ (h2 _ _ (adm2_ofQF o h)))
  | red1 h φ => exact rep1_ofQF o φ (hr1 h _)
  | red2 h φ => exact rep2_ofQF o φ (hr2 h _)

/-! ## The existence of classes proves about functions what ✱12·1 and ✱12·11 prove -/

/-- **With the existence of classes, exactly those formulas without classes are theorems that are theorems
    with the axiom of reducibility**, in the same reading of "predicative". The variables for classes are those for
    predicative functions. The identity of classes with the same members is not among the assumptions (e = `false`);
    with it the statement is false (`existence_identity_not_conservative`). -/
theorem existence_conservative (P : PredReading) (p : QF V) :
    CThm (CSys.existence P false) (CQF.ofQF (fun _ => 0) p) ↔ QThm (Sys.full (Style.of P .ownOrder)) p := by
  constructor
  · intro h
    have h' : QThm (Sys.full (Style.of P .ownOrder)) ((CQF.ofQF (fun _ : Unit => 0) p).tr fun _ => 0) :=
      CThm.tr rfl rfl (fun _ _ h => .compr1 rfl _ (adm1_tr h)) (fun _ _ h => .compr2 rfl _ (adm2_tr h))
        (fun _ φ _ => .red1 rfl fun x => (φ x).tr _) (fun _ φ _ => .red2 rfl fun x y => (φ x y).tr _) h
    exact .mp h' (.mp (tr_ofQF (fun _ : Unit => 0) p) (QL.t3_27 _ _))
  · exact QThm.toC (P := P) (S := CSys.existence P false) (r := true) (fun _ => 0) rfl (fun _ _ h => h) (fun _ _ h => h)
      (fun _ {_} φ => existence_red1 P false φ) (fun _ {_ _} φ => existence_red2 P false φ)

/-! ## Classes divided by order, and membership with them -/

/-- **Classes divided by order, with membership of that order.** As `CSys.existence`, but a class of index i is
    granted only for the functions that comprehension admits `o i` above the lowest order, and "x belongs to α" is of
    that order; relations likewise. With I = `Nat` and `o i` = i there are classes of every order. This is a proposal
    made for the contrast. PM says that a class is "an object derived from a function and presupposing the function"
    (p. 65), but does not say there that membership has the order of that function. e says whether classes with the
    same members are identical. -/
abbrev CSys.graded (P : PredReading) (e : Bool) (o : I → Nat) : CSys (CTy.fam o V) where
  compr := true
  red := false
  ext := e
  adm1 := CAdm1 P o
  adm2 := CAdm2 P o
  cls1 i φ := CAdm1 P o (o i) φ
  cls2 i φ := CAdm2 P o (o i) φ

/-- With classes divided by order in this way, exactly those formulas without classes are theorems that are theorems
    without ✱12·1 and ✱12·11. The identity of classes is not assumed (e = `false`). -/
theorem graded_conservative (P : PredReading) (o : I → Nat) (p : QF V) :
    CThm (CSys.graded P false o) (CQF.ofQF o p) ↔ QThm (Sys.predicative (Style.of P .ownOrder)) p := by
  constructor
  · intro h
    have h' : QThm (Sys.predicative (Style.of P .ownOrder)) ((CQF.ofQF o p).tr o) :=
      CThm.tr rfl rfl (fun _ _ h => .compr1 rfl _ (adm1_tr h)) (fun _ _ h => .compr2 rfl _ (adm2_tr h))
        (fun _ _ h => .compr1 rfl _ (adm1_tr h)) (fun _ _ h => .compr2 rfl _ (adm2_tr h)) h
    exact .mp h' (.mp (tr_ofQF o p) (QL.t3_27 _ _))
  · exact QThm.toC (P := P) (S := CSys.graded P false o) (r := false) o rfl (fun _ _ h => h) (fun _ _ h => h)
      (fun h => nomatch h) (fun h => nomatch h)

/-- **With classes divided by order in this way, ✱12·1 is not a theorem**: not for a second-order function g of
    individuals, as a schema uniform in the variable family and g. From `not_qthm_12_1_nonpred_without_red`
    (PM/Models/Cohen.lean). -/
theorem not_red1_of_graded (P : PredReading) (o : I → Nat) :
    ¬ ∀ (V : Ty → Type) (g : V (.fn1 .ind 1)),
      CThm (V := CTy.fam o V) (CSys.graded P false o) (rep1 (a := .ind) 0 fun x => .app1 (a := .ind) (k := 1) g x) :=
  fun h => not_qthm_12_1_nonpred_without_red P .ownOrder true fun V g =>
    CThm.tr rfl rfl (fun _ _ h => .compr1 rfl _ (adm1_tr h)) (fun _ _ h => .compr2 rfl _ (adm2_tr h))
      (fun _ _ h => .compr1 rfl _ (adm1_tr h)) (fun _ _ h => .compr2 rfl _ (adm2_tr h)) (h V g)

/-! ## Finite structures

  Each type has a finite set of values (a shape, PM/Models/Finite.lean). With `f` true a function is the
  truth table of its values, any table; with `f` false there is one function of each type, true of
  nothing. `c` does the same for classes and relations. -/

/-- The shape of the truth tables over `A`, or of a single value. -/
def Sh.tab : Bool → Sh → Sh
  | true, A => A.pow .bool
  | false, _ => .unit

/-- The value at x: from the table, or false. -/
def Sh.look : (b : Bool) → (A : Sh) → (Sh.tab b A).T → A.T → Bool
  | true, A, f, x => Sh.ap A .bool f x
  | false, _, _, _ => false

/-- Every Boolean function has its table. -/
theorem Sh.look_lam (A : Sh) (g : A.T → Bool) (x : A.T) : Sh.look true A (Sh.lam A .bool g) x = g x :=
  Sh.ap_lam A .bool g x

/-- Tables with the same values are the same table. -/
theorem Sh.ap_ext : (A R : Sh) → (f g : (A.pow R).T) → (∀ x, Sh.ap A R f x = Sh.ap A R g x) → f = g
  | .empty, _, (), (), _ => rfl
  | .unit, _, _, _, h => h ()
  | .bool, _, (_, _), (_, _), h => by
    have h0 := h false
    have h1 := h true
    dsimp only [Sh.ap] at h0 h1
    rw [h0, h1]
  | .prod A B, R, f, g, h => Sh.ap_ext A (B.pow R) f g fun a => Sh.ap_ext B R _ _ fun b => h (a, b)

theorem Sh.look_ext : (b : Bool) → (A : Sh) → (f g : (Sh.tab b A).T) →
    (∀ x, Sh.look b A f x = Sh.look b A g x) → f = g
  | true, A, f, g, h => Sh.ap_ext A .bool f g h
  | false, _, (), (), _ => rfl

/-- The shape of the values of a type. -/
def CTy.sh (f c : Bool) : CTy I → Sh
  | .ind => .bool
  | .fn1 a _ => Sh.tab f (a.sh f c)
  | .fn2 a b _ => Sh.tab f (.prod (a.sh f c) (b.sh f c))
  | .cls _ a => Sh.tab c (a.sh f c)
  | .rel _ a b => Sh.tab c (.prod (a.sh f c) (b.sh f c))

/-- The values of each type. -/
abbrev CTy.den (f c : Bool) : CTy I → Type := fun τ => (τ.sh f c).T

/-- The truth value of a formula whose real variables are values. Every letter is false. -/
def CQF.eval (f c : Bool) : CQF (CTy.den (I := I) f c) → Bool
  | .atom _ _ => false
  | @CQF.app1 _ _ a _ g x => Sh.look f (a.sh f c) g x
  | @CQF.app2 _ _ a b _ g x y => Sh.look f (.prod (a.sh f c) (b.sh f c)) g (x, y)
  | @CQF.mem1 _ _ _ a x α => Sh.look c (a.sh f c) α x
  | @CQF.mem2 _ _ _ a b x R y => Sh.look c (.prod (a.sh f c) (b.sh f c)) R (x, y)
  | .neg p => !(p.eval f c)
  | .or p q => p.eval f c || q.eval f c
  | @CQF.all _ _ τ φ => Sh.all (τ.sh f c) fun d => (φ d).eval f c

section
variable {f c : Bool}

private theorem eval_iff {p q : CQF (CTy.den (I := I) f c)} :
    (iff p q).eval f c = true ↔ p.eval f c = q.eval f c := by
  show (!(!(!(p.eval f c) || q.eval f c) || !(!(q.eval f c) || p.eval f c))) = true ↔ _
  cases p.eval f c <;> cases q.eval f c <;>
    first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

private theorem eval_ex {τ : CTy I} {φ : CTy.den f c τ → CQF (CTy.den (I := I) f c)} (d : CTy.den f c τ)
    (h : (φ d).eval f c = true) : (ex φ).eval f c = true := by
  show (!(Sh.all (τ.sh f c) fun d => !((φ d).eval f c))) = true
  cases hA : Sh.all (τ.sh f c) fun d => !((φ d).eval f c) with
  | false => rfl
  | true => have := (Sh.all_spec _ _).mp hA d; rw [h] at this; cases this

private theorem eval_imp {p q : CQF (CTy.den (I := I) f c)} (h : p.eval f c = true → q.eval f c = true) :
    (imp p q).eval f c = true := by
  show (!(p.eval f c) || q.eval f c) = true
  cases hp : p.eval f c with
  | false => rfl
  | true => exact h hp

/-- Soundness. If S has comprehension or ✱12·1, ✱12·11, functions are to be tables; if it has classes or
    relations, those are. Classes with the same members are the same value in either case. -/
theorem CThm.sound {S : CSys (CTy.den (I := I) f c)} (hf : S.compr = true ∨ S.red = true → f = true)
    (hc1 : ∀ {a : CTy I} (i : I) (φ : CTy.den f c a → CQF (CTy.den f c)), S.cls1 i φ → c = true)
    (hc2 : ∀ {a b : CTy I} (i : I) (φ : CTy.den f c a → CTy.den f c b → CQF (CTy.den f c)), S.cls2 i φ →
      c = true)
    {p : CQF (CTy.den f c)} (h : CThm S p) : p.eval f c = true := by
  have r1 : f = true → ∀ {a : CTy I} (k : Nat) (ψ : CTy.den f c a → CQF (CTy.den f c)),
      (rep1 k ψ).eval f c = true := by
    intro hf a k ψ
    cases hf
    exact eval_ex (Sh.lam (a.sh true c) .bool fun x => (ψ x).eval true c) <| (Sh.all_spec _ _).mpr fun x =>
      eval_iff.mpr (Sh.look_lam (a.sh true c) (fun x => (ψ x).eval true c) x).symm
  have r2 : f = true → ∀ {a b : CTy I} (k : Nat) (ψ : CTy.den f c a → CTy.den f c b → CQF (CTy.den f c)),
      (rep2 k ψ).eval f c = true := by
    intro hf a b k ψ
    cases hf
    exact eval_ex (Sh.lam (.prod (a.sh true c) (b.sh true c)) .bool fun x => (ψ x.1 x.2).eval true c) <|
      (Sh.all_spec _ _).mpr fun x => (Sh.all_spec _ _).mpr fun y =>
        eval_iff.mpr (Sh.look_lam (.prod (a.sh true c) (b.sh true c)) (fun x => (ψ x.1 x.2).eval true c) (x, y)).symm
  induction h with
  | @mp p q _ _ ih1 ih2 =>
    have h2 : (!(p.eval f c) || q.eval f c) = true := ih2
    rw [ih1] at h2; exact h2
  | taut p =>
    show (!(p.eval f c || p.eval f c) || p.eval f c) = true
    cases p.eval f c <;> rfl
  | add p q =>
    show (!(q.eval f c) || (p.eval f c || q.eval f c)) = true
    cases p.eval f c <;> cases q.eval f c <;> rfl
  | perm p q =>
    show (!(p.eval f c || q.eval f c) || (q.eval f c || p.eval f c)) = true
    cases p.eval f c <;> cases q.eval f c <;> rfl
  | assoc p q r =>
    show (!(p.eval f c || (q.eval f c || r.eval f c)) || (q.eval f c || (p.eval f c || r.eval f c))) = true
    cases p.eval f c <;> cases q.eval f c <;> cases r.eval f c <;> rfl
  | sum p q r =>
    show (!(!(q.eval f c) || r.eval f c) || (!(p.eval f c || q.eval f c) || (p.eval f c || r.eval f c))) = true
    cases p.eval f c <;> cases q.eval f c <;> cases r.eval f c <;> rfl
  | inst φ y => exact eval_imp fun h => (Sh.all_spec _ _).mp h y
  | gen _ ih => exact (Sh.all_spec _ _).mpr ih
  | @distrib τ p φ =>
    refine eval_imp fun h => ?_
    have h' := (Sh.all_spec _ _).mp h
    show (p.eval f c || Sh.all (τ.sh f c) fun d => (φ d).eval f c) = true
    cases hp : p.eval f c with
    | true => rfl
    | false =>
      refine (Sh.all_spec _ _).mpr fun d => ?_
      have hd : (p.eval f c || (φ d).eval f c) = true := h' d
      rw [hp] at hd; exact hd
  | compr1 h ψ _ => exact r1 (hf (.inl h)) _ ψ
  | compr2 h ψ _ => exact r2 (hf (.inl h)) _ ψ
  | red1 h φ => exact r1 (hf (.inr h)) _ φ
  | red2 h φ => exact r2 (hf (.inr h)) _ φ
  | @cls1 a i φ h =>
    cases hc1 i φ h
    exact eval_ex (Sh.lam (a.sh f true) .bool fun x => (φ x).eval f true) <| (Sh.all_spec _ _).mpr fun x =>
      eval_iff.mpr (Sh.look_lam (a.sh f true) (fun x => (φ x).eval f true) x).symm
  | @cls2 a b i φ h =>
    cases hc2 i φ h
    exact eval_ex (Sh.lam (.prod (a.sh f true) (b.sh f true)) .bool fun x => (φ x.1 x.2).eval f true) <|
      (Sh.all_spec _ _).mpr fun x => (Sh.all_spec _ _).mpr fun y =>
        eval_iff.mpr (Sh.look_lam (.prod (a.sh f true) (b.sh f true)) (fun x => (φ x.1 x.2).eval f true) (x, y)).symm
  | @ext1 i a _ α β =>
    exact eval_imp fun h => by
      cases Sh.look_ext c (a.sh f c) α β fun x => eval_iff.mp ((Sh.all_spec _ _).mp h x)
      exact (Sh.all_spec _ _).mpr fun g => eval_imp fun h => h
  | @ext2 i a b _ R R' =>
    exact eval_imp fun h => by
      cases Sh.look_ext c (.prod (a.sh f c) (b.sh f c)) R R' fun x =>
        eval_iff.mp ((Sh.all_spec _ _).mp ((Sh.all_spec _ _).mp h x.1) x.2)
      exact (Sh.all_spec _ _).mpr fun g => eval_imp fun h => h

end

/-- **The existence of classes is consistent**, with or without the identity of classes that have the same
    members: the letter p is not a theorem at every variable family. -/
theorem existence_consistent (P : PredReading) (e : Bool) :
    ¬ ∀ V : CTy Unit → Type, CThm (V := V) (CSys.existence P e) (.atom "p" []) :=
  fun h => nomatch CThm.sound (f := true) (c := true) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (h _)

/-- Comprehension, ✱12·1, ✱12·11 and the identity of classes with the same members, without the existence of
    any class or relation. -/
abbrev CSys.redOnly {V : CTy Unit → Type} (P : PredReading) (e : Bool) : CSys V where
  compr := true
  red := true
  ext := e
  adm1 := CAdm1 P fun _ => 0
  adm2 := CAdm2 P fun _ => 0
  cls1 _ _ := False
  cls2 _ _ := False

/-- **The axiom of reducibility does not prove that there are classes**: "there is a class of the x's such that
    φx ⊃ φx", which would be the class of all individuals, is not a theorem at every variable family. -/
theorem not_existence_of_red (P : PredReading) (e : Bool) :
    ¬ ∀ V : CTy Unit → Type, CThm (V := V) (CSys.redOnly P e)
      (hasClass () fun x : V .ind => imp (.atom "φ" [x]) (.atom "φ" [x])) :=
  fun h => by
    have h' := CThm.sound (S := CSys.redOnly P e) (f := true) (c := false) (fun _ => rfl)
      (fun _ _ h => False.elim h) (fun _ _ h => False.elim h) (h _)
    exact nomatch h'

/-- The existence of classes and of relations, for every function, without comprehension. -/
abbrev CSys.existenceOnly {V : CTy Unit → Type} (e : Bool) : CSys V where
  compr := false
  red := false
  ext := e
  adm1 _ _ := False
  adm2 _ _ := False
  cls1 _ _ := True
  cls2 _ _ := True

/-- **Without any comprehension the existence of classes does not prove ✱12·1**: that some predicative function is
    formally equivalent to φx̂ ⊃ φx̂ is not a theorem at every variable family. -/
theorem not_red1_without_compr (e : Bool) :
    ¬ ∀ V : CTy Unit → Type, CThm (V := V) (CSys.existenceOnly e)
      (rep1 0 fun x : V .ind => imp (.atom "φ" [x]) (.atom "φ" [x])) :=
  fun h => by
    have h' := CThm.sound (S := CSys.existenceOnly e) (f := false) (c := true)
      (fun h => h.elim (fun h => nomatch h) fun h => nomatch h) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (h _)
    exact nomatch h'

end PM

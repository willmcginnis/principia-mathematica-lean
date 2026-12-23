import PM.Reducibility.ExistenceOfClasses
import PM.Orders
import PM.Star13
/-!
  Systems that differ from `CSys.existence` (PM/Reducibility/ClassTypes.lean) in one point each: what PM's proof on
  p. 60 uses, and what the identity of classes changes (claim B12 of docs/PM_CLAIMS.md;
  docs/CLASSES_GIVE_REDUCIBILITY.md). In the first two every function, of whatever order, determines a class, and
  every function of two arguments a relation.

  - `membership_needs_comprehension`: comprehension admits only formulas in which neither x ∈ α nor xRy occurs. Then
    "x belongs to α" need not be equivalent to any f!x: ✱12·1 at x ∈ α is not a theorem, as a schema in the
    variable family and the class α of individuals. Both have to be left out. If comprehension admits formulas with
    xRy, but none with x ∈ α, ✱12·1 is a theorem for every function (`existenceNoMem_red1`).
  - `order_of_membership`: comprehension admits x ∈ α and xRy again, but classes and relations count as of the order
    next above the lowest, and so do x ∈ α and xRy. Then ✱12·1 is not a theorem at x ∈ α, nor at a second-order
    function g of individuals, as schemas. To raise classes alone would not be enough: with relations at the lowest
    order, `red1_of_relations` gives ✱12·1.
  Both are shown in the Cohen structure (PM/Models/Cohen.lean), a class being read as a function of its members one
  order above the lowest. The identity of classes with the same members is not assumed in either.

  - `sharedRange_with_identity`, `existence_identity_not_conservative`, `graded_identity_not_conservative`:
    `existence_conservative` and `graded_conservative` are false if classes with the same members are identical.
    In those theorems the variables for classes have the same range as those for functions, so that a formula with
    a hole may use one variable as a function in one place and as a class in another. No formula written out with
    separate variables for functions and classes does that. The sentence that separates the systems,
    `idByRelation`, has only PM's symbols and no classes. For formulas written out with separate variables
    docs/CLASSES_GIVE_REDUCIBILITY.md argues on paper that both theorems hold with the identity of classes.
  Every declaration here uses no axiom.
-/
namespace PM
open CQF

/-! ## Orders in the Cohen structure -/

private theorem zero_of_add {n k : Nat} (h : n + 1 + k ≤ 1) : n = 0 ∧ k = 0 :=
  ⟨Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right (n + 1) k) h)),
   Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_trans
     (Nat.le_trans (Nat.le_of_eq (Nat.add_comm k 1)) (Nat.add_le_add_right (Nat.le_add_left 1 n) k)) h))⟩

private theorem succ_ne {n k : Nat} (h : n + 1 + k = 0) : False :=
  Nat.not_succ_le_zero n (Nat.le_trans (Nat.le_add_right (n + 1) k) (Nat.le_of_eq h))

/-- Only individuals are of order 0. -/
theorem CTy.eq_ind {I : Type} {o : I → Nat} : ∀ {a : CTy I}, a.ord o = 0 → a = .ind
  | .ind, _ => rfl
  | .fn1 _ _, h => (succ_ne h).elim
  | .fn2 _ _ _, h => (succ_ne h).elim
  | .cls _ _, h => (succ_ne h).elim
  | .rel _ _ _, h => (succ_ne h).elim

/-- A type of functions of order at most 1 is that of the predicative functions of one individual, or of two. -/
private theorem fn1_low {I : Type} {o : I → Nat} {a : CTy I} {k : Nat} (h : (CTy.fn1 a k).ord o ≤ 1) :
    a = .ind ∧ k = 0 :=
  have h' := zero_of_add (n := a.ord o) h
  ⟨CTy.eq_ind h'.1, h'.2⟩

private theorem fn2_low {I : Type} {o : I → Nat} {a b : CTy I} {k : Nat} (h : (CTy.fn2 a b k).ord o ≤ 1) :
    a = .ind ∧ b = .ind ∧ k = 0 :=
  have h' := zero_of_add (n := max (a.ord o) (b.ord o)) h
  have h0 : max (a.ord o) (b.ord o) ≤ 0 := Nat.le_of_eq h'.1
  ⟨CTy.eq_ind (Nat.eq_zero_of_le_zero (max_le_l h0)),
   CTy.eq_ind (Nat.eq_zero_of_le_zero (max_le_r h0)), h'.2⟩

private theorem not_low {n : Nat} (h : Nat.ble (n + 1 + 1) 1 = true) : False :=
  Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_ble_eq_true h))

/-- The two orders of "belongs to" compared here: the lowest for the members, and the next above it. -/
abbrev lowestO : Unit → Nat := fun _ => 0
abbrev nextO : Unit → Nat := fun _ => 1

/-- The values of the Cohen structure, a class being a function of its members one order above the lowest. -/
abbrev cohenFam : CTy Unit → Type := CTy.fam nextO Cohen.den

/-- "φ determines a class" is valid there for every φ, since these functions take any truth value. -/
private theorem valid_hasClass {a : CTy Unit} (i : Unit) (φ : cohenFam a → CQF cohenFam) :
    (Cohen.eval ((hasClass i φ).tr nextO)).Valid :=
  Cohen.TV.valid_ex (f := fun f : cohenFam (.cls i a) => Cohen.eval ((fiff φ fun x => .mem1 x f).tr nextO))
    (fun x => Cohen.Val.mk _ (Cohen.eval ((φ x).tr nextO)) fun hb => (not_low hb).elim)
    (Cohen.TV.valid_all fun _ => Cohen.TV.valid_iff fun s => (Cohen.Val.tv_mk _ _ _ s).symm)

private theorem valid_hasRel {a b : CTy Unit} (i : Unit) (φ : cohenFam a → cohenFam b → CQF cohenFam) :
    (Cohen.eval ((hasRel i φ).tr nextO)).Valid :=
  Cohen.TV.valid_ex (f := fun f : cohenFam (.rel i a b) =>
      Cohen.eval ((CQF.all fun x => .all fun y => iff (φ x y) (.mem2 x f y)).tr nextO))
    (fun x y => Cohen.Val.mk _ (Cohen.eval ((φ x y).tr nextO)) fun hb => (not_low hb).elim)
    (Cohen.TV.valid_all fun _ => Cohen.TV.valid_all fun _ =>
      Cohen.TV.valid_iff fun s => (Cohen.Val.tv_mk _ _ _ s).symm)

/-- A system without ✱12·1, ✱12·11 and the identity of classes is sound in the Cohen structure if its comprehension
    is valid there. -/
private theorem cohen_sound {S : CSys cohenFam} (hr : S.red = false) (he : S.ext = false)
    (h1 : ∀ {a : CTy Unit} (k : Nat) (ψ : cohenFam a → CQF cohenFam), S.adm1 k ψ →
      (Cohen.eval ((rep1 k ψ).tr nextO)).Valid)
    (h2 : ∀ {a b : CTy Unit} (k : Nat) (ψ : cohenFam a → cohenFam b → CQF cohenFam), S.adm2 k ψ →
      (Cohen.eval ((rep2 k ψ).tr nextO)).Valid)
    {p : CQF cohenFam} (h : CThm S p) : (Cohen.eval (p.tr nextO)).Valid := by
  induction h with
  | mp _ _ ih1 ih2 => exact Cohen.TV.valid_mp ih1 ih2
  | taut p => exact Cohen.TV.valid_imp fun _ h => Cohen.TV.ax_taut h
  | add p q => exact Cohen.TV.valid_imp fun _ h => Cohen.TV.ax_add h
  | perm p q => exact Cohen.TV.valid_imp fun _ h => Cohen.TV.ax_perm h
  | assoc p q r => exact Cohen.TV.valid_imp fun _ h => Cohen.TV.ax_assoc h
  | sum p q r => exact Cohen.TV.valid_imp fun _ h => Cohen.TV.ax_sum h
  | inst φ y => exact Cohen.TV.valid_imp fun _ h => h y
  | gen _ ih => exact Cohen.TV.valid_all ih
  | distrib p φ => exact Cohen.TV.valid_imp fun _ h => Cohen.TV.ax_distrib h
  | compr1 _ ψ h => exact h1 _ ψ h
  | compr2 _ ψ h => exact h2 _ ψ h
  | red1 h => rw [hr] at h; cases h
  | red2 h => rw [hr] at h; cases h
  | cls1 i φ _ => exact valid_hasClass i φ
  | cls2 i φ _ => exact valid_hasRel i φ
  | ext1 h => rw [he] at h; cases h
  | ext2 h => rw [he] at h; cases h

/-! ## Comprehension without x ∈ α and xRy -/

/-- x ∈ α does not occur in the formula, nor, unless r is `true`, does xRy. -/
def NoMem (r : Bool) {I : Type} {V : CTy I → Type} : CQF V → Prop
  | .atom _ _ => True
  | .app1 _ _ => True
  | .app2 _ _ _ => True
  | .mem1 _ _ => False
  | .mem2 _ _ _ => r = true
  | .neg p => NoMem r p
  | .or p q => NoMem r p ∧ NoMem r q
  | .all φ => ∀ y, NoMem r (φ y)

/-- `CSys.existence` with comprehension only for the formulas in which x ∈ α does not occur, nor, unless r is `true`,
    xRy. The identity of classes is not assumed. -/
abbrev CSys.existenceNoMem {V : CTy Unit → Type} (P : PredReading) (r : Bool) : CSys V where
  compr := true
  red := false
  ext := false
  adm1 k ψ := CAdm1 P lowestO k ψ ∧ ∀ x, NoMem r (ψ x)
  adm2 k ψ := CAdm2 P lowestO k ψ ∧ ∀ x y, NoMem r (ψ x y)
  cls1 _ _ := True
  cls2 _ _ := True

/-- A formula of the lowest order in which neither x ∈ α nor xRy occurs has a crisp truth value (`Cohen.crisp_of_lvl`
    for these formulas). -/
private theorem crisp_noMem {p : CQF cohenFam} {n : Nat} (h : CLvl lowestO p n) (hn : n ≤ 1) (hm : NoMem false p) :
    (Cohen.eval (p.tr nextO)).Crisp := by
  induction h with
  | atom _ => exact Cohen.TV.crisp_bot
  | @app1 a k n f x hle =>
    have ⟨ha, hk⟩ := fn1_low (Nat.le_trans hle hn)
    subst ha; subst hk
    exact Cohen.Val.crisp (b := true) (f x) rfl
  | @app2 a b k n f x y hle =>
    have ⟨ha, hb, hk⟩ := fn2_low (Nat.le_trans hle hn)
    subst ha; subst hb; subst hk
    exact Cohen.Val.crisp (b := true) (f x y) rfl
  | mem1 _ => exact hm.elim
  | mem2 _ => exact nomatch (hm : false = true)
  | neg _ ih => exact Cohen.TV.crisp_neg (ih hn hm)
  | or _ _ ih1 ih2 => exact Cohen.TV.crisp_or (ih1 hn hm.1) (ih2 hn hm.2)
  | all _ _ ih => exact Cohen.TV.crisp_all fun y => ih y hn (hm y)

private theorem CAdm.lvl {I : Type} {V : CTy I → Type} {P : PredReading} {o : I → Nat} {k n : Nat} {p : CQF V}
    (h : CAdm P o k n p) : CLvl o p n := by
  cases P
  · exact h.1
  · exact h

/-- **In this calculus some rule has to take membership as a value of a predicative variable.** Every function
    determines a class, every function of two arguments a relation, and comprehension admits exactly the formulas it
    admits in `CSys.existence` in which neither x ∈ α nor xRy occurs. Then "x belongs to α" need not be equivalent to
    any f!x: `(∃f) : x ∈ α . ≡ₓ . f!x` is not a theorem, as a schema in the variable family and the class α of
    individuals. In `existence_red1` comprehension supplies the step. -/
theorem membership_needs_comprehension (P : PredReading) :
    ¬ ∀ (V : CTy Unit → Type) (α : V (.cls () .ind)),
      CThm (CSys.existenceNoMem P false) (rep1 0 fun x => .mem1 x α) := fun h => by
  refine Cohen.not_valid_red1_generic (cohen_sound (S := CSys.existenceNoMem P false) rfl rfl (fun {a} k ψ hψ => ?_)
    (fun {a b} k ψ hψ => ?_) (h cohenFam Cohen.generic))
  · refine Cohen.TV.valid_ex (f := fun f : cohenFam (.fn1 a k) => Cohen.eval ((fiff ψ fun x => .app1 f x).tr nextO))
      (fun x => Cohen.Val.mk _ (Cohen.eval ((ψ x).tr nextO)) fun hb => ?_)
      (Cohen.TV.valid_all fun _ => Cohen.TV.valid_iff fun s => (Cohen.Val.tv_mk _ _ _ s).symm)
    have ⟨ha, hk⟩ := fn1_low (o := nextO) (a := a) (k := k)
      (Nat.le_trans (Nat.le_of_eq (CTy.ord_tr nextO (.fn1 a k)).symm) (Nat.le_of_ble_eq_true hb))
    subst ha; subst hk
    exact crisp_noMem (hψ.1 x).lvl (Nat.le_refl 1) (hψ.2 x)
  · refine Cohen.TV.valid_ex (f := fun f : cohenFam (.fn2 a b k) =>
        Cohen.eval ((CQF.all fun x => .all fun y => iff (ψ x y) (.app2 f x y)).tr nextO))
      (fun x y => Cohen.Val.mk _ (Cohen.eval ((ψ x y).tr nextO)) fun hb => ?_)
      (Cohen.TV.valid_all fun _ => Cohen.TV.valid_all fun _ =>
        Cohen.TV.valid_iff fun s => (Cohen.Val.tv_mk _ _ _ s).symm)
    have ⟨ha, hb', hk⟩ := fn2_low (o := nextO) (a := a) (b := b) (k := k)
      (Nat.le_trans (Nat.le_of_eq (CTy.ord_tr nextO (.fn2 a b k)).symm) (Nat.le_of_ble_eq_true hb))
    subst ha; subst hb'; subst hk
    exact crisp_noMem (hψ.1 x y).lvl (Nat.le_refl 1) (hψ.2 x y)

/-- **With formulas in xRy left to comprehension, and none in x ∈ α, ✱12·1 is a theorem**, for every function of an
    argument of any type (`red1_of_relations`). -/
theorem existenceNoMem_red1 {V : CTy Unit → Type} (P : PredReading) {a : CTy Unit} (φ : V a → CQF V) :
    CThm (CSys.existenceNoMem P true) (rep1 0 φ) :=
  red1_of_relations (S := CSys.existenceNoMem P true) () rfl
    (fun R => ⟨mem2_self_admitted (o := lowestO) P rfl R, fun _ => rfl⟩) φ trivial

/-! ## The order of classes and relations -/

/-- `CSys.existence` with one change: a class counts, in the order check, as of the order next above the lowest for its
    members, and a relation likewise. So x ∈ α and xRy, for fixed α and R, are of that order, and functions of classes
    and relations are of an order one higher too. Every function, of whatever order, still determines a class, all
    classes of objects of one type are of one type, and comprehension admits formulas in which x ∈ α and xRy occur. The
    identity of classes is not assumed. -/
abbrev CSys.existenceNext {V : CTy Unit → Type} (P : PredReading) : CSys V where
  compr := true
  red := false
  ext := false
  adm1 := CAdm1 P nextO
  adm2 := CAdm2 P nextO
  cls1 _ _ := True
  cls2 _ _ := True

/-- **Raising the order of classes and relations loses the result of p. 60.** With a class for every function of
    whatever order, and relations likewise, but classes and relations, x ∈ α and xRy one order above the lowest, ✱12·1
    is not a theorem at x ∈ α, nor at a second-order function g of individuals, as schemas in the variable family and
    α, or g. -/
theorem order_of_membership (P : PredReading) :
    (¬ ∀ (V : CTy Unit → Type) (α : V (.cls () .ind)), CThm (CSys.existenceNext P) (rep1 0 fun x => .mem1 x α)) ∧
    ¬ ∀ (V : CTy Unit → Type) (g : V (.fn1 .ind 1)),
      CThm (CSys.existenceNext P) (rep1 0 fun x : V .ind => .app1 (a := .ind) (k := 1) g x) := by
  have hS : ∀ {q : QF Cohen.den}, QThm ⟨true, false, Style.of P .ownOrder⟩ q → (Cohen.eval q).Valid :=
    Cohen.sound rfl (adm1_lvl P .ownOrder) (adm2_lvl P .ownOrder)
  have sound : ∀ {p : CQF cohenFam}, CThm (CSys.existenceNext P) p → (Cohen.eval (p.tr nextO)).Valid :=
    cohen_sound rfl rfl (fun _ _ h => hS (.compr1 rfl _ (adm1_tr h))) (fun _ _ h => hS (.compr2 rfl _ (adm2_tr h)))
  exact ⟨fun h => Cohen.not_valid_red1_generic (sound (h cohenFam Cohen.generic)),
    fun h => Cohen.not_valid_red1_generic (sound (h cohenFam Cohen.generic))⟩

/-! ## The identity of classes, when class variables share the range of function variables -/

/-- `(∃R) :: (f, g) :. R!(x, f) . ≡ₓ . R!(x, g) : ⊃ : f = g`, for predicative functions f and g of individuals, and
    identity as in ✱13·01: there is a predicative relation R such that any f and g to which the same individuals
    have the relation R are identical. No classes occur in it. -/
def idByRelation (V : Ty → Type) : QF V :=
  QF.ex (τ := .fn2 .ind (.fn1 .ind 0) 0) fun R => .all (τ := .fn1 .ind 0) fun f => .all (τ := .fn1 .ind 0) fun g =>
    QF.imp (.all (τ := .ind) fun x => QF.iff (.app2 R x f) (.app2 R x g)) (QF.ident f g)

/-- `idByRelation` is not a theorem of any system at the variables of `tagModel`, which has one individual and four
    predicative functions of it, no two identical: whatever R is, the individual has the relation R to f or it has
    not, so that some two of the four are not told apart. -/
theorem not_qthm_idByRelation (S : Sys tagModel.den) : ¬ QThm S (idByRelation tagModel.den) :=
  not_qthm_of_countermodel tagModel rfl

/-- Where the variables for classes of the lowest order are those for predicative functions, comprehension and the
    identity of classes with the same members prove `idByRelation`: R!(x, f) is "x belongs to f", the variable f
    being read as a class. The existence of classes is not used. -/
theorem sharedRange_with_identity {I : Type} {o : I → Nat} {V : Ty → Type} {P : PredReading}
    {S : CSys (CTy.fam o V)} (i : I) (hi : o i = 0) (hc : S.compr = true) (he : S.ext = true)
    (h1 : ∀ {a : CTy I} (k : Nat) (ψ : CTy.fam o V a → CQF (CTy.fam o V)), CAdm1 P o k ψ → S.adm1 k ψ)
    (h2 : ∀ {a b : CTy I} (k : Nat) (ψ : CTy.fam o V a → CTy.fam o V b → CQF (CTy.fam o V)),
      CAdm2 P o k ψ → S.adm2 k ψ) :
    CThm S (CQF.ofQF o (idByRelation V)) := by
  -- the variable f as a class, and back
  let c : V (.fn1 .ind 0) → CTy.fam o V (.cls i .ind) := castVar (V := V) (congrArg (Ty.fn1 .ind) hi.symm)
  let d : CTy.fam o V (.cls i .ind) → V (.fn1 .ind 0) := castVar (V := V) (congrArg (Ty.fn1 .ind) hi)
  have hdc : ∀ f, d (c f) = f := fun f => castVar_castVar _ _ f
  have hR : CThm S (rep2 (a := .ind) (b := .fn1 .ind 0) 0 fun x f => .mem1 x (c f)) := by
    refine .compr2 hc _ (h2 0 _ fun x f => ?_)
    have hl : CLvl o (CQF.mem1 (V := CTy.fam o V) (i := i) (a := .ind) x (c f))
        ((CTy.fn2 .ind (.fn1 .ind 0) 0).ord o) := .mem1 (by show 0 + 1 + o i ≤ 2; rw [hi]; exact Nat.le_succ 1)
    cases P
    · exact ⟨hl, fun _ => .mem1⟩
    · exact hl
  have hP : ∀ F : CTy.fam o V (.fn1 (.fn1 .ind 0) 0),
      CThm S (rep1 (a := .cls i .ind) 0 fun α => .app1 (a := .fn1 .ind 0) (k := 0) F (d α)) := fun F => by
    refine .compr1 hc _ (h1 0 _ fun α => ?_)
    have hl : CLvl o (CQF.app1 (V := CTy.fam o V) (a := .fn1 .ind 0) (k := 0) F (d α))
        ((CTy.fn1 (.cls i .ind) 0).ord o) := .app1 (by show 2 ≤ 0 + 1 + o i + 1 + 0; rw [hi]; exact Nat.le_refl 2)
    cases P
    · exact ⟨hl, fun _ => .app1⟩
    · exact hl
  show CThm S (ex (τ := .fn2 .ind (.fn1 .ind 0) 0) fun R => .all (τ := .fn1 .ind 0) fun f =>
    .all (τ := .fn1 .ind 0) fun g => imp (.all (τ := .ind) fun x => iff (.app2 R x f) (.app2 R x g))
      (.all (τ := .fn1 (.fn1 .ind 0) 0) fun F => imp (.app1 F f) (.app1 F g)))
  refine CDer.exElim (Γ := []) hR fun R => CDer.exIntro R <| CDer.allIntro fun f => CDer.allIntro fun g => ?_
  refine CDer.allIntro (Γ := [_, _]) fun F => CDer.exElim (CDer.thm (hP F)) fun G => ?_
  -- from x ∈ f . ≡ . R!(x, f) for all x and f, the same R for f and g, and F!α . ≡ . G!α for all α
  have key : ∀ {Γ : List (CQF (CTy.fam o V))},
      CDer S Γ (.all (τ := .ind) fun x => .all (τ := .fn1 .ind 0) fun f =>
        iff (.mem1 x (c f)) (.app2 (a := .ind) R x f)) →
      CDer S Γ (.all (τ := .ind) fun x => iff (.app2 (b := .fn1 .ind 0) R x f) (.app2 R x g)) →
      CDer S Γ (.all (τ := .cls i .ind) fun α => iff (.app1 (a := .fn1 .ind 0) (k := 0) F (d α)) (.app1 G α)) →
      CDer S Γ (imp (.app1 F f) (.app1 F g)) := fun {Γ} hR' hfg' hG' => by
    have hRx : ∀ (f : V (.fn1 .ind 0)) (x : CTy.fam o V .ind),
        CDer S Γ (iff (.mem1 x (c f)) (.app2 (a := .ind) (b := .fn1 .ind 0) (k := 0) R x f)) := fun f x =>
      CDer.allElim (τ := .fn1 .ind 0) (φ := fun f => iff (.mem1 x (c f)) (.app2 (a := .ind) R x f))
        (CDer.allElim hR' x) f
    have hG : ∀ f : V (.fn1 .ind 0), CDer S Γ (iff (.app1 (a := .fn1 .ind 0) (k := 0) F f)
        (.app1 (a := .cls i .ind) (k := 0) G (c f))) := fun f => by
      have h := CDer.allElim hG' (c f)
      rw [hdc] at h; exact h
    have hfg : CDer S Γ (fiff (fun x => .mem1 x (c f)) fun x => .mem1 x (c g)) := CDer.allIntro fun x =>
      .iffTrans (.iffTrans (hRx f x) (CDer.allElim hfg' x))
        (.iffIntro (.iffMpr (.weak (hRx g x)) .hyp) (.iffMp (.weak (hRx g x)) .hyp))
    have hid := CDer.allElim (CDer.mp (.thm (.ext1 he (c f) (c g))) hfg) G
    exact CDer.iffMpr (Γ := _ :: Γ) (.weak (hG g)) (.mp (.weak hid) (.iffMp (.weak (hG f)) .hyp))
  exact key (.weak (.weak .hyp)) (.weak .hyp) .hyp

/-- **`existence_conservative` is false with the identity of classes.** `idByRelation`, in which no classes occur, is
    a theorem at every variable family if classes exist and those with the same members are identical; with ✱12·1
    and ✱12·11 and no classes it is not, at the variables of `tagModel`. In the first system the variables for
    classes are those for predicative functions. -/
theorem existence_identity_not_conservative (P : PredReading) :
    (∀ V : Ty → Type, CThm (CSys.existence P true) (CQF.ofQF (fun _ : Unit => 0) (idByRelation V))) ∧
    ¬ QThm (Sys.full (Style.of P .ownOrder)) (idByRelation tagModel.den) :=
  ⟨fun _ => sharedRange_with_identity () rfl rfl rfl (fun _ _ h => h) (fun _ _ h => h), not_qthm_idByRelation _⟩

/-- **`graded_conservative` is false with the identity of classes**, if classes of some index are of the lowest order
    (`o i` = 0): the same sentence is a theorem at every variable family, and is not one of the system without
    ✱12·1 and ✱12·11, at the variables of `tagModel`. -/
theorem graded_identity_not_conservative {I : Type} (P : PredReading) (o : I → Nat) (i : I) (hi : o i = 0) :
    (∀ V : Ty → Type, CThm (CSys.graded P true o) (CQF.ofQF o (idByRelation V))) ∧
    ¬ QThm (Sys.predicative (Style.of P .ownOrder)) (idByRelation tagModel.den) :=
  ⟨fun _ => sharedRange_with_identity i hi rfl rfl (fun _ _ h => h) (fun _ _ h => h), not_qthm_idByRelation _⟩

end PM

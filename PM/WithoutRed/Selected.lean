import PM.WithoutRed.Constant
import PM.WithoutRed.Entries
import PM.WithoutRed.Spare
import PM.Star25
/-!
  Which propositions need ✱12·1 or ✱12·11: selected theorems, stated in full. The table for every proposition is
  docs/REDUCIBILITY_MAP.md, written and checked by scripts/reducibility_map/.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V} {a b : Ty}

/-! ## Classes that a predicative function has: identity is formal equivalence -/
theorem s20_14 {q : Bool} (hS : Low q S) (ψ χ : V a → QF V) : QThm S (imp (clsEq ψ χ) (fiff ψ χ)) := by
  cases q
  · exact (spared% q20_14 any matrix) hS ψ χ
  · exact (spared% q20_14 any lowest) hS ψ χ
theorem s21_14 {q : Bool} (hS : Low q S) (ψ χ : V a → V b → QF V) : QThm S (imp (relEq ψ χ) (fiff2 ψ χ)) := by
  cases q
  · exact (spared% q21_14 any matrix) hS ψ χ
  · exact (spared% q21_14 any lowest) hS ψ χ
theorem clsEq_rep {q : Bool} (hS : Low q S) (ψ χ : V a → QF V) (hr : Rep1 S ψ) :
    QThm S (iff (clsEq ψ χ) (fiff ψ χ)) :=
  let P : V (Ty.pred1 a) → QF V := fun φ => fiff (fun x => .app1 φ x) ψ
  let R : V (Ty.pred1 a) → QF V := fun φ => QF.and (P φ) (cls χ fun θ => ident φ θ)
  have step : ∀ φ : V (Ty.pred1 a), QThm S (imp (fiff ψ χ) (imp (fiff ψ fun x => .app1 φ x) (R φ))) :=
    fun φ =>
      let K := QF.and (fiff ψ χ) (fiff ψ fun x => .app1 φ x)
      have k1 : QThm S (imp K (P φ)) := qsyl (QL.t3_27 _ _) (qiffMp (q10_32 _ _))
      have k2 : QThm S (imp K (fiff (fun x => .app1 φ x) χ)) :=
        qsyl (q10_321 ψ χ fun x => .app1 φ x) (qiffMp (q10_32 _ _))
      have k3 : QThm S (imp (fiff (fun x => .app1 φ x) χ) (cls χ fun θ => ident φ θ)) :=
        qsyl (QThm.mp (q13_15 φ) (QThm.mp (QL.t3_2 _ _) (QL.t2_04 _ _ _)))
          (q10_24 (fun θ => QF.and (fiff (fun x => .app1 θ x) χ) (ident φ θ)) φ)
      QThm.mp (qcomp k1 (qsyl k2 k3)) (QL.t3_3 _ _ _)
  qiffI (s20_14 hS ψ χ) (QThm.mp hr (QThm.mp (qsyl (q10_11_21 step) (q10_28 _ R)) (QL.t2_04 _ _ _)))
theorem relEq_rep {q : Bool} (hS : Low q S) (ψ χ : V a → V b → QF V) (hr : Rep2 S ψ) :
    QThm S (iff (relEq ψ χ) (fiff2 ψ χ)) :=
  let R : V (Ty.pred2 a b) → QF V := fun φ => QF.and (fiff2 (pf2 φ) ψ) (rel χ fun θ => ident φ θ)
  have step : ∀ φ : V (Ty.pred2 a b), QThm S (imp (fiff2 ψ χ) (imp (fiff2 ψ (pf2 φ)) (R φ))) := fun φ =>
    have k1 : QThm S (imp (QF.and (fiff2 ψ χ) (fiff2 ψ (pf2 φ))) (fiff2 (pf2 φ) ψ)) :=
      qsyl (QL.t3_27 _ _) (qiffMp (qfiff2Symm _ _))
    have k2 : QThm S (imp (QF.and (fiff2 ψ χ) (fiff2 ψ (pf2 φ))) (fiff2 (pf2 φ) χ)) :=
      qsyl (qfiff2_321 ψ χ (pf2 φ)) (qiffMp (qfiff2Symm _ _))
    have k3 : QThm S (imp (fiff2 (pf2 φ) χ) (rel χ fun θ => ident φ θ)) :=
      qsyl (QThm.mp (q13_15 φ) (QThm.mp (QL.t3_2 _ _) (QL.t2_04 _ _ _)))
        (q10_24 (fun θ => QF.and (fiff2 (pf2 θ) χ) (ident φ θ)) φ)
    QThm.mp (qcomp k1 (qsyl k2 k3)) (QL.t3_3 _ _ _)
  qiffI (s21_14 hS ψ χ) (QThm.mp hr (QThm.mp (qsyl (q10_11_21 step) (q10_28 _ R)) (QL.t2_04 _ _ _)))
/-! A description of a class or a relation whose condition is formal equivalence to K: `[(ια)(Φα)] . f(ια)(Φα)` is f{ẑ(Kz)} by ✱20·01,
    whether a predicative function has the values of K or not. -/
theorem desc_cls_at (hS : Low false S) (Φ : V (Ty.pred1 a) → QF V) (K : V a → QF V) (h : ∀ χ, QThm S (iff (Φ χ) (fiff (pf χ) K)))
    (θ : V (Ty.pred1 a)) : QThm S (iff (.all fun χ => iff (Φ χ) (clsEq (pf χ) (pf θ))) (fiff (pf θ) K)) :=
  have e (χ θ : V (Ty.pred1 a)) := clsEq_rep hS (pf χ) (pf θ) (rep1_var χ)
  qiffI
    (qsyl (QThm.mp (QThm.mp (q10_11 fun _ => QL.t4_2 _) (qiffMpr (e θ θ))) (QThm.mp (qsyl (q10_1 _ θ) (QL.t3_27 _ _)) (QL.t2_04 _ _ _)))
      (qiffMp (h θ)))
    (q10_11_21 fun χ => qimpIffTransL (h χ) (qimpIffTransR (qcomp
      (QThm.mp (qsyl (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qiffMp (q10_32 (pf θ) K)))) (q10_301 (pf χ) K (pf θ))) (QL.t3_3 _ _ _))
      (QThm.mp (qsyl (QL.t3_22 _ _) (q10_301 (pf χ) (pf θ) K)) (QL.t3_3 _ _ _))) (qiffSymm (e χ θ))))
theorem desc_cls (hS : Low false S) (Φ : V (Ty.pred1 a) → QF V) (K : V a → QF V) (G : V (Ty.pred1 a) → QF V)
    (h : ∀ χ, QThm S (iff (Φ χ) (fiff (pf χ) K))) :
    QThm S (iff (ex fun θ => QF.and (.all fun χ => iff (Φ χ) (clsEq (pf χ) (pf θ))) (G θ)) (cls K G)) :=
  q10_11_281 fun θ => iff_neg' (iff_or' (iff_neg' (desc_cls_at hS Φ K h θ)) (iff_refl' _))
theorem desc_cls_exists (hS : Low false S) (Φ : V (Ty.pred1 a) → QF V) (K : V a → QF V) (h : ∀ χ, QThm S (iff (Φ χ) (fiff (pf χ) K))) :
    QThm S (iff (ex fun θ => .all fun χ => iff (Φ χ) (clsEq (pf χ) (pf θ))) (ex fun θ => fiff K (pf θ))) :=
  q10_11_281 fun θ => qiffTrans (desc_cls_at hS Φ K h θ) (q10_32 _ _)
theorem desc_rel_at (hS : Low false S) (Φ : V (Ty.pred2 a b) → QF V) (K : V a → V b → QF V) (h : ∀ χ, QThm S (iff (Φ χ) (fiff2 (pf2 χ) K)))
    (θ : V (Ty.pred2 a b)) : QThm S (iff (.all fun χ => iff (Φ χ) (relEq (pf2 χ) (pf2 θ))) (fiff2 (pf2 θ) K)) :=
  have e (χ θ : V (Ty.pred2 a b)) := relEq_rep hS (pf2 χ) (pf2 θ) (rep2_var χ)
  qiffI
    (qsyl (QThm.mp (QThm.mp (q11_11 fun _ _ => QL.t4_2 _) (qiffMpr (e θ θ))) (QThm.mp (qsyl (q10_1 _ θ) (QL.t3_27 _ _)) (QL.t2_04 _ _ _)))
      (qiffMp (h θ)))
    (q10_11_21 fun χ => qimpIffTransL (h χ) (qimpIffTransR (qcomp
      (QThm.mp (qsyl (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qiffMp (qfiff2Symm (pf2 θ) K)))) (q11_371 (pf2 χ) K (pf2 θ))) (QL.t3_3 _ _ _))
      (QThm.mp (qsyl (QL.t3_22 _ _) (q11_371 (pf2 χ) (pf2 θ) K)) (QL.t3_3 _ _ _))) (qiffSymm (e χ θ))))
theorem desc_rel (hS : Low false S) (Φ : V (Ty.pred2 a b) → QF V) (K : V a → V b → QF V) (G : V (Ty.pred2 a b) → QF V)
    (h : ∀ χ, QThm S (iff (Φ χ) (fiff2 (pf2 χ) K))) :
    QThm S (iff (ex fun θ => QF.and (.all fun χ => iff (Φ χ) (relEq (pf2 χ) (pf2 θ))) (G θ)) (rel K G)) :=
  q10_11_281 fun θ => iff_neg' (iff_or' (iff_neg' (desc_rel_at hS Φ K h θ)) (iff_refl' _))
theorem desc_rel_exists (hS : Low false S) (Φ : V (Ty.pred2 a b) → QF V) (K : V a → V b → QF V)
    (h : ∀ χ, QThm S (iff (Φ χ) (fiff2 (pf2 χ) K))) :
    QThm S (iff (ex fun θ => .all fun χ => iff (Φ χ) (relEq (pf2 χ) (pf2 θ))) (ex fun θ => fiff2 K (pf2 θ))) :=
  q10_11_281 fun θ => qiffTrans (desc_rel_at hS Φ K h θ) (qfiff2Symm _ _)
/-! ✱14·17 and ✱14·171 without ✱12·1, for a description with a condition of any order -/
private theorem T_rep {q : Bool} (hS : Low q S) : QThm S (ex (τ := Ty.pred1 a) fun t => fiff (fun _ => T) fun x => .app1 t x) :=
  rep1_built hS _ (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom)))
/-- `(ψ) : ψ!b ⊃ ψ!(ιx)(φx) . ⊃ . E!(ιx)(φx)` -/
theorem exists_of_all {q : Bool} (hS : Low q S) (φ : V a → QF V) (b : V a) :
    QThm S (imp (.all (τ := Ty.pred1 a) fun ψ => imp (.app1 ψ b) (desc φ fun z => .app1 ψ z)) (exists1 φ)) :=
  let Q : QF V := .all (τ := Ty.pred1 a) fun ψ => imp (.app1 ψ b) (desc φ fun z => .app1 ψ z)
  have k : ∀ t : V (Ty.pred1 a), QThm S (imp (fiff (fun _ => T) fun x => .app1 t x) (imp Q (exists1 φ))) := fun t =>
    have e1 : QThm S (imp (fiff (fun _ => T) fun x => .app1 t x) (.app1 t b)) :=
      of_impIff (q10_1 (fun x => iff T (.app1 t x)) b) T_thm
    have e2 : QThm S (imp Q (imp (.app1 t b) (desc φ fun z => .app1 t z))) :=
      q10_1 (fun ψ : V (Ty.pred1 a) => imp (.app1 ψ b) (desc φ fun z => .app1 ψ z)) t
    have e3 : QThm S (imp (desc φ fun z => .app1 t z) (exists1 φ)) := q10_11_28 fun _ => QL.t3_26 _ _
    qsyl e1 (qsyl (QThm.mp e2 (QL.t2_04 _ _ _)) (QThm.mp e3 (QL.t2_05 _ _ _)))
  QThm.mp (T_rep hS) (QThm.mp (q10_11 k) (qiffMp (q10_23 _ _)))
theorem s14_171 {q : Bool} (hS : Low q S) (φ : V a → QF V) (b : V a)
    (h14_15 : ∀ ψ : V (Ty.pred1 a), QThm S (imp (desc φ fun z => ident z b) (iff (desc φ fun z => .app1 ψ z) (.app1 ψ b))))
    (hsymm : ∀ x y : V a, QThm S (imp (ident x y) (ident y x))) :
    QThm S (iff (desc φ fun z => ident z b)
      (.all (τ := Ty.pred1 a) fun ψ => imp (.app1 ψ b) (desc φ fun z => .app1 ψ z))) :=
  let Q : QF V := .all (τ := Ty.pred1 a) fun ψ => imp (.app1 ψ b) (desc φ fun z => .app1 ψ z)
  let E : V a → QF V := fun c => fiff φ fun x => ident x c
  -- E c . E c' . ⊃ . c' = c
  have u : ∀ c c', QThm S (imp (QF.and (E c) (E c')) (ident c' c)) := fun c c' =>
    qsyl (q14_121 φ c c') (hsymm c c')
  have g : ∀ c, QThm S (imp Q (imp (E c) (QF.and (E c) (ident c b)))) := fun c =>
    have l : ∀ ψ : V (Ty.pred1 a), QThm S (imp (E c) (imp (desc φ fun z => .app1 ψ z) (.app1 ψ c))) := fun ψ =>
      QThm.mp (q10_11_21 fun c' =>
        have m1 : QThm S (imp (QF.and (E c) (QF.and (E c') (.app1 ψ c'))) (imp (.app1 ψ c') (.app1 ψ c))) :=
          qsyl (qandR (QL.t3_26 _ _)) (qsyl (u c c') (q10_1 (fun f : V (Ty.pred1 a) => imp (.app1 f c') (.app1 f c)) ψ))
        have m2 : QThm S (imp (QF.and (E c) (QF.and (E c') (.app1 ψ c'))) (.app1 ψ c')) :=
          qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
        QThm.mp (qsyl (qcomp m2 m1) (QL.t3_35 _ _)) (QL.t3_3 _ _ _))
        (QThm.mp (qiffMp (q10_23 (fun c' => QF.and (E c') (.app1 ψ c')) (.app1 ψ c))) (QL.t2_05 _ _ _))
    have m : QThm S (imp (QF.and Q (E c)) (ident b c)) := q10_11_21 fun ψ =>
      qsyl (qcomp (qsyl (QL.t3_26 _ _) (q10_1 (fun ψ : V (Ty.pred1 a) => imp (.app1 ψ b) (desc φ fun z => .app1 ψ z)) ψ))
        (qsyl (QL.t3_27 _ _) (l ψ))) (QL.t3_33 _ _ _)
    QThm.mp (qcomp (QL.t3_27 _ _) (qsyl m (hsymm b c))) (QL.t3_3 _ _ _)
  have h2 : QThm S (imp Q (desc φ fun z => ident z b)) :=
    have g' := qsyl (q10_11_21 g) (q10_28 E fun c => QF.and (E c) (ident c b))
    qsyl (qcomp (exists_of_all hS φ b) g') (QL.t3_35 _ _)
  qiffI (q10_11_21 fun ψ => qsyl (h14_15 ψ) (QL.t3_27 _ _)) h2
theorem s14_17 {q : Bool} (hS : Low q S) (φ : V a → QF V) (b : V a)
    (h14_15 : ∀ ψ : V (Ty.pred1 a), QThm S (imp (desc φ fun z => ident z b) (iff (desc φ fun z => .app1 ψ z) (.app1 ψ b))))
    (hsymm : ∀ x y : V a, QThm S (imp (ident x y) (ident y x))) :
    QThm S (iff (desc φ fun z => ident z b)
      (.all (τ := Ty.pred1 a) fun ψ => iff (desc φ fun z => .app1 ψ z) (.app1 ψ b))) :=
  qiffI (q10_11_21 h14_15) (qsyl (q10_11_27 fun _ => QL.t3_27 _ _) (qiffMpr (s14_171 hS φ b h14_15 hsymm)))

/-! ## ✱13·101

  With comprehension for matrices it is a theorem at every formula that can be written with predicative function
  variables (`iff_written`, PM/WithoutRed/Written.lean), and not for a variable for a second-order function. -/
/-- ✱13·101 `x = y . ⊃ . ψx ⊃ ψy` for every ψ written with predicative function variables. -/
theorem written_13_101 (hS : Matrices S) {ψ : V a → QF V} (h : Written true ψ) (x y : V a) :
    QThm S (imp (ident x y) (imp (ψ x) (ψ y))) := mono_written hS h x y
/-- So at `(φ) . F!(φ!û, x)` and `(∃φ) . F!(φ!û, x)`, φ!û being of any type, where F! stands for matrices (pp. 171 to
    173). PM reduces every non-predicative function of x to these two forms (p. 56), but there F! may have apparent
    variables of its own; on that reading see `not_13_101_own_all`. -/
theorem written_13_101_all (hS : Matrices S) (F : V (Ty.pred2 b a)) (x y : V a) :
    QThm S (imp (ident x y) (imp (.all fun φ => .app2 F φ x) (.all fun φ => .app2 F φ y))) :=
  mono_written hS (.all rfl fun φ => .right F φ) x y
theorem written_13_101_ex (hS : Matrices S) (F : V (Ty.pred2 b a)) (x y : V a) :
    QThm S (imp (ident x y) (imp (ex fun φ => .app2 F φ x) (ex fun φ => .app2 F φ y))) :=
  mono_written hS (.neg (.all rfl fun φ => .neg (.right F φ))) x y
/-- ✱13·101 for a variable g for a second-order function of individuals is not a theorem of a system without ✱12·1,
    ✱12·11, whatever comprehension it has for formulas written with predicative function variables. -/
theorem not_13_101 (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, WrittenOnly (Sf V)) :
    ¬ ∀ (V : Ty → Type) (g : V (.fn1 .ind 1)) (x y : V .ind),
      QThm (Sf V) (imp (ident x y) (imp (.app1 g x) (.app1 g y))) :=
  fun h => refute_written (hS _) (by exact rfl) (h constS.den ((false, true) : Bool × Bool) true false)
/-- Nor at a formula with an apparent variable for second-order functions, `(g) . gx ⊃ ga`, which the language of this
    library can write. PM has no such apparent variables (p. 173). -/
theorem not_13_101_second (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, WrittenOnly (Sf V)) :
    ¬ ∀ (V : Ty → Type) (a b : V .ind), QThm (Sf V) (imp (ident a b)
      (imp (.all fun g : V (.fn1 .ind 1) => imp (.app1 g a) (.app1 g a)) (.all fun g : V (.fn1 .ind 1) => imp (.app1 g b) (.app1 g a)))) :=
  fun h => refute_written (hS _) (by exact rfl) (h constS.den true false)
/-- Where comprehension at individuals admits only formulas in which x stands in predicative functions of individuals
    (`OwnOrder`), and so not F!(φ!ẑ, x) with F and φ assigned, ✱13·101 fails at a formula with predicative variables only: `(φ, F) : F!(φ!ẑ, x) . ⊃ . F!(φ!ẑ, a)`. -/
theorem not_13_101_own (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, OwnOrder (Sf V)) :
    ¬ ∀ (V : Ty → Type) (a b : V .ind), QThm (Sf V) (imp (ident a b) (imp (sameAs a a) (sameAs a b))) :=
  fun h => refute_own (hS _) (by exact rfl) (h ownS.den true false)
/-- It fails there already at `(φ) . F!(φ!ẑ, x)`, for a variable F: Russell's φ₂x (1925, p. xxxvii), without his premiss that
    f!(φ!ẑ, x) is of the form ψ!x once φ is assigned. -/
theorem not_13_101_own_all (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, OwnOrder (Sf V)) :
    ¬ ∀ (V : Ty → Type) (F : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (x y : V .ind),
      QThm (Sf V) (imp (ident x y) (imp (allF F x) (allF F y))) :=
  fun h => refute_own (hS _) (by exact rfl)
    (h ownS.den (((false, true), (false, true)) : (Bool × Bool) × (Bool × Bool)) true false)
/-- `sameAs a` is so written (`Written`). -/
theorem written_sameAs (a : V .ind) : Written true (sameAs a) :=
  .all rfl fun φ => .all rfl fun F => .or (.neg (.right F φ)) (.const fun h => nomatch h)

/-! ### What the failure at a letter leaves standing

  `sysWritten` admits every written formula as predicative, and `not_13_101` applies to it. In it ✱12·1 is itself a
  theorem at each written formula, and so are ✱20·3 and `α ∩ α = α` (below). So a failure at a letter says that no one
  derivation serves for a ψ about which nothing is given, not that the proposition fails for some function that can be
  written. -/
theorem allWritten_sys : AllWritten (sysWritten (V := V)) := ⟨rfl, fun _ h => ⟨rfl, h⟩, fun _ h => ⟨rfl, h⟩⟩
theorem AllWritten.low (hS : AllWritten S) : Low false S :=
  ⟨hS.compr, fun ψ h => hS.b1 ψ h.written_true, fun ψ h => hS.b2 ψ h.written_true⟩
/-- ✱12·1 at every written formula. -/
theorem written_12_1 (hS : AllWritten S) {ψ : V a → QF V} (h : Written true ψ) :
    QThm S (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x) := .compr1 hS.compr ψ (hS.b1 ψ h)
/-- ✱12·1 fails there for a variable g for a second-order function. -/
theorem not_12_1_letter (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, WrittenOnly (Sf V)) :
    ¬ ∀ (V : Ty → Type) (g : V (.fn1 .ind 1)), QThm (Sf V) (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 g x) fun x => .app1 f x) :=
  fun h => refute_written (hS _) (by exact rfl) (h constS.den ((false, true) : Bool × Bool))

/-! ## Needed: false in a finite structure, for a letter that is a variable for a second-order function -/
/-- ✱13·16 `x = y . ≡ . y = x` is not a theorem of a system with neither ✱12·1, ✱12·11 nor comprehension. -/
theorem not_13_16 (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, (Sf V).compr = false ∧ (Sf V).red = false) :
    ¬ ∀ (V : Ty → Type) (x y : V .ind), QThm (Sf V) (iff (ident x y) (ident y x)) :=
  fun h => refute_base isOne (hS _) (by exact rfl) (h isOne.struct.den false true)
/-- ✱20·3 `x ∈ ẑ(ψz) . ≡ . ψx` for a second-order function ψ is not a theorem of such a system with comprehension. -/
theorem not_20_3 (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, WrittenOnly (Sf V)) :
    ¬ ∀ (V : Ty → Type) (g : V (.fn1 .ind 1)) (x : V .ind),
      QThm (Sf V) (iff (x ∈ fun z => .app1 g z) (.app1 g x)) :=
  fun h => refute_written (hS _) (by exact rfl) (h constS.den ((false, true) : Bool × Bool) true)

/-! ## Spared: with comprehension for matrices -/
/-- ✱13·16, symmetry of identity, at every type. -/
theorem spared_13_16 (hS : Low false S) (x y : V a) : QThm S (iff (ident x y) (ident y x)) :=
  (spared% q13_16 any matrix) hS x y
/-- ✱13·17 needs no comprehension; ✱13·172, `y = x . z = x . ⊃ . y = z`, does. -/
theorem spared_13_172 (hS : Low false S) (x y z : V a) :
    QThm S (imp (QF.and (ident y x) (ident z x)) (ident y z)) := (spared% q13_172 any matrix) hS x y z
/-- ✱20·3 for a predicative ψ needs neither comprehension nor ✱12·1. -/
theorem spared_20_3 (ψ : V (Ty.pred1 a)) (x : V a) : QThm S (iff (x ∈ pf ψ) (.app1 ψ x)) :=
  (spared% q20_3 pred bare) ψ x
/-- ✱20·2 and ✱22·5 for predicative ψ, α: the same. -/
theorem spared_20_2 (ψ : V (Ty.pred1 a)) : QThm S (clsEq (pf ψ) (pf ψ)) := (spared% q20_2 pred bare) ψ
theorem pred_22_5 (α : V (Ty.pred1 a)) : QThm S (clsEq (pf α ∩ pf α) (pf α)) :=
  QThm.mp (q10_11 fun x => qiffTrans (qiffSymm (QL.t4_24 (x ∈ pf α))) (spared_20_3 α x)) (clsEq_of_right _ _ (rep1_var α))
theorem pred_23_5 (R : V (Ty.pred2 a b)) : QThm S (relEq (pf2 R ∩̇ pf2 R) (pf2 R)) :=
  QThm.mp (q10_11 fun x => q10_11 fun y => qiffTrans (qiffSymm (QL.t4_24 _)) ((spared% q21_3 pred bare) R x y))
    (relEq_of_right _ _ (rep2_var R))
/-- ✱22·68, `(α ∩ β) ∪ (α ∩ γ) = α ∩ (β ∪ γ)`, for classes given by functions of any order. -/
theorem spared_22_68 (hS : Low false S) (α β γ : V a → QF V) :
    QThm S (clsEq ((α ∩ β) ∪ (α ∩ γ)) (α ∩ (β ∪ γ))) := (sparedByCases% q22_68) hS α β γ

/-! ## ✱20·19, ✱20·191, ✱20·71 and ✱21·19, ✱21·191, ✱21·71 for predicative letters

  From `(f) : f!ẑ(ψz) . ⊃ . f!ẑ(χz)` PM gets ψx ≡ₓ χx by ✱20·112 at a context with an apparent variable. For
  predicative ψ, χ the contexts φ!z and ∼φ!z will do, taken for each z by itself, and these are matrices. -/

/-- From `(f) : f!ẑ(φ!z) . ⊃ . f!ẑ(θ!z)` to Fφ ⊃ Fθ, if Fχ is the same for formally equivalent χ and some predicative
    function has the values of F. E is formal equivalence, of functions of one argument or of two. -/
theorem indisc {σ : Ty} {E : V σ → V σ → QF V} (hE : Elim S E) (φ θ : V σ) (F : V σ → QF V) (hr : Rep1 S F)
    (hF : ∀ χ ψ, QThm S (imp (E χ ψ) (iff (F χ) (F ψ)))) :
    QThm S (imp (.all (τ := Ty.pred1 σ) fun f =>
        imp (ex fun χ => QF.and (E χ φ) (.app1 f χ)) (ex fun χ => QF.and (E χ θ) (.app1 f χ))) (imp (F φ) (F θ))) :=
  let C : V σ → (V σ → QF V) → QF V := fun ψ K => ex fun χ => QF.and (E χ ψ) (K χ)
  have e : ∀ ψ, QThm S (iff (C ψ F) (F ψ)) := fun ψ => ex_elim' (fun χ => E χ ψ) F (F ψ) (fun χ => hF χ ψ)
    (QThm.mp (hE.refl ψ) (q10_24 (fun χ => E χ ψ) ψ))
  have h : ∀ g : V (Ty.pred1 σ), QThm S (imp (fiff (fun ψ => C ψ F) fun ψ => C ψ fun χ => .app1 g χ)
      (imp (.all (τ := Ty.pred1 σ) fun f => imp (C φ fun χ => .app1 f χ) (C θ fun χ => .app1 f χ)) (imp (C φ F) (C θ F)))) := fun g =>
    qsyl (qsyl (qimpImpIffCongr (q10_1 (fun ψ => iff (C ψ F) (C ψ fun χ => .app1 g χ)) φ)
        (q10_1 (fun ψ => iff (C ψ F) (C ψ fun χ => .app1 g χ)) θ)) (QL.t3_27 _ _))
      (QThm.mp (q10_1 (fun f : V (Ty.pred1 σ) => imp (C φ fun χ => .app1 f χ) (C θ fun χ => .app1 f χ)) g) (QL.t2_06 _ _ _))
  qsyl (QThm.mp (rep1_elim hE F (QThm.mp hr (q10_11_28 fun _ => fiff_step e _))) (QThm.mp (q10_11 h) (qiffMp (q10_23 _ _))))
    (qiffMp (qimpIffCongr (e φ) (e θ)))
/-- To Fφ ≡ Fθ, if some predicative function has the values of ∼F too. -/
theorem indisc_iff {σ : Ty} {E : V σ → V σ → QF V} (hE : Elim S E) (φ θ : V σ) (F : V σ → QF V) (hr : Rep1 S F)
    (hn : Rep1 S fun χ => .neg (F χ)) (hF : ∀ χ ψ, QThm S (imp (E χ ψ) (iff (F χ) (F ψ)))) :
    QThm S (imp (.all (τ := Ty.pred1 σ) fun f =>
        imp (ex fun χ => QF.and (E χ φ) (.app1 f χ)) (ex fun χ => QF.and (E χ θ) (.app1 f χ))) (iff (F φ) (F θ))) :=
  iff_of_imp (indisc hE φ θ F hr hF)
    (qsyl (indisc hE φ θ (fun χ => .neg (F χ)) hn fun χ ψ => qsyl (hF χ ψ) (qiffMp (QL.t4_11 _ _))) (QL.t2_17 _ _))

/-- ✱20·19 `ẑ(φ!z) = ẑ(θ!z) . ≡ : (f) : f!ẑ(φ!z) . ⊃ . f!ẑ(θ!z)`. -/
theorem pred_20_19 (hS : Low false S) (φ θ : V (Ty.pred1 a)) :
    QThm S (iff (clsEq (pf φ) (pf θ)) (.all (τ := Ty.pred1 (Ty.pred1 a)) fun f =>
      imp (cls (pf φ) fun χ => .app1 f χ) (cls (pf θ) fun χ => .app1 f χ))) :=
  qiffI (q10_11_21 fun f => qsyl (qsyl (s20_14 hS _ _) (q20_11 (pf φ) (pf θ) fun χ => .app1 f χ)) (QL.t3_26 _ _))
    (qsyl (q10_11_21 fun z => indisc_iff elim_cls φ θ (fun χ => .app1 χ z) (rep1_built hS _ (.arg1 z))
        (rep1_built hS _ (.neg (.arg1 z))) fun χ ψ => ext_atom1 χ (pf ψ) z)
      (qiffMpr (clsEq_rep hS (pf φ) (pf θ) (rep1_var φ))))
/-- ✱20·191, the same with ≡ for ⊃. -/
theorem pred_20_191 (hS : Low false S) (φ θ : V (Ty.pred1 a)) :
    QThm S (iff (clsEq (pf φ) (pf θ)) (.all (τ := Ty.pred1 (Ty.pred1 a)) fun f =>
      iff (cls (pf φ) fun χ => .app1 f χ) (cls (pf θ) fun χ => .app1 f χ))) :=
  qiffI (q10_11_21 fun f => qsyl (s20_14 hS _ _) (q20_11 (pf φ) (pf θ) fun χ => .app1 f χ))
    (qsyl (qfiffMp (τ := Ty.pred1 (Ty.pred1 a)) (fun f => cls (pf φ) fun χ => .app1 f χ) fun f => cls (pf θ) fun χ => .app1 f χ)
      (qiffMpr (pred_20_19 hS φ θ)))
/-- ✱20·71 is ✱20·19 again. -/
theorem pred_20_71 (hS : Low false S) (φ θ : V (Ty.pred1 a)) :
    QThm S (iff (clsEq (pf φ) (pf θ)) (.all (τ := Ty.pred1 (Ty.pred1 a)) fun g =>
      imp (cls (pf φ) fun χ => .app1 g χ) (cls (pf θ) fun χ => .app1 g χ))) := pred_20_19 hS φ θ
/-- ✱21·19, for relations. -/
theorem pred_21_19 (hS : Low false S) (φ θ : V (Ty.pred2 a b)) :
    QThm S (iff (relEq (pf2 φ) (pf2 θ)) (.all (τ := Ty.pred1 (Ty.pred2 a b)) fun f =>
      imp (rel (pf2 φ) fun χ => .app1 f χ) (rel (pf2 θ) fun χ => .app1 f χ))) :=
  qiffI (q10_11_21 fun f => qsyl (qsyl (s21_14 hS _ _) (q21_11 (pf2 φ) (pf2 θ) fun χ => .app1 f χ)) (QL.t3_26 _ _))
    (qsyl (q10_11_21 fun x => q10_11_21 fun y => indisc_iff elim_rel φ θ (fun χ => .app2 χ x y) (rep1_built hS _ (.arg2 x y))
        (rep1_built hS _ (.neg (.arg2 x y))) fun χ ψ => ext_atom2 χ (pf2 ψ) x y)
      (qiffMpr (relEq_rep hS (pf2 φ) (pf2 θ) (rep2_var φ))))
/-- ✱21·191 -/
theorem pred_21_191 (hS : Low false S) (φ θ : V (Ty.pred2 a b)) :
    QThm S (iff (relEq (pf2 φ) (pf2 θ)) (.all (τ := Ty.pred1 (Ty.pred2 a b)) fun f =>
      iff (rel (pf2 φ) fun χ => .app1 f χ) (rel (pf2 θ) fun χ => .app1 f χ))) :=
  qiffI (q10_11_21 fun f => qsyl (s21_14 hS _ _) (q21_11 (pf2 φ) (pf2 θ) fun χ => .app1 f χ))
    (qsyl (qfiffMp (τ := Ty.pred1 (Ty.pred2 a b)) (fun f => rel (pf2 φ) fun χ => .app1 f χ) fun f => rel (pf2 θ) fun χ => .app1 f χ)
      (qiffMpr (pred_21_19 hS φ θ)))
/-- ✱21·71 is ✱21·19 again. -/
theorem pred_21_71 (hS : Low false S) (φ θ : V (Ty.pred2 a b)) :
    QThm S (iff (relEq (pf2 φ) (pf2 θ)) (.all (τ := Ty.pred1 (Ty.pred2 a b)) fun g =>
      imp (rel (pf2 φ) fun χ => .app1 g χ) (rel (pf2 θ) fun χ => .app1 g χ))) := pred_21_19 hS φ θ

/-! ## Other proofs, where the library's uses the axiom at a letter

  From `alt_13_3` to `alt_14_204` each statement is the library's, for letters of any order, and no rule beyond
  ✱1–✱11 is used. ✱14·3 and ✱14·16 follow. -/
/-- ✱13·3 `φa ∨ ∼φa . ⊃ :. φx ∨ ∼φx . ≡ : x = a . ∨ . x ≠ a`: both sides by excluded middle. -/
theorem alt_13_3 {τ : Ty} (φ : V τ → QF V) (c x : V τ) :
    QThm S (imp (.or (φ c) (.neg (φ c))) (iff (.or (φ x) (.neg (φ x))) (.or (ident x c) (nident x c)))) :=
  QThm.mp (QThm.mp (qandI (QL.t2_11 _) (QL.t2_11 _)) (QL.t5_1 _ _)) (QL.t2_02 _ _)
/-- ✱14·22 `E!(ιx)(φx) . ≡ . φ(ιx)(φx)`: from φx ≡ₓ x = b, φb, since b = b. PM cites ✱14·122. -/
theorem alt_14_22 (φ : V a → QF V) : QThm S (iff (exists1 φ) (desc φ φ)) :=
  q10_11_281 fun b => QThm.mp (qsyl (q10_1 (fun x => iff (φ x) (ident x b)) b) (qiff_refl_elim φ b))
    (qiffMp (QL.t4_71 _ _))
/-- ✱14·23 `E!(ιx)(φx . ψx) . ≡ . φ{(ιx)(φx . ψx)}`. -/
theorem alt_14_23 (φ ψ : V a → QF V) :
    QThm S (iff (exists1 fun x => QF.and (φ x) (ψ x)) (desc (fun x => QF.and (φ x) (ψ x)) φ)) :=
  qiffI (qsyl (qiffMp (alt_14_22 fun x => QF.and (φ x) (ψ x)))
    (q10_11_28 fun b => qandR (QL.t3_26 (φ b) (ψ b)))) (q14_21 _ φ)
/-- ✱14·241 `E!(ιx)(φx) . ⊃ : φy . ≡_y . y = (ιx)(φx)`. -/
theorem alt_14_241 (φ : V a → QF V) :
    QThm S (imp (exists1 φ) (fiff φ fun y => desc φ fun z => ident y z)) :=
  q10_11_21 fun y =>
    have at_ : ∀ b, QThm S (imp (fiff φ fun x => ident x b) (iff (φ y) (ident y b))) := fun b =>
      q10_1 (fun x => iff (φ x) (ident x b)) y
    have h1 : ∀ b, QThm S (imp (fiff φ fun x => ident x b) (imp (φ y) (desc φ fun z => ident y z))) := fun b =>
      QThm.mp (qsyl (qcomp (QL.t3_26 _ _) (QThm.mp (qsyl (at_ b) (QL.t3_26 _ _)) (QL.t3_31 _ _ _)))
        (q10_24 (fun b => QF.and (fiff φ fun x => ident x b) (ident y b)) b)) (QL.t3_3 _ _ _)
    have h2 : QThm S (imp (desc φ fun z => ident y z) (φ y)) :=
      QThm.mp (q10_11 fun b => QThm.mp (qsyl (at_ b) (QL.t3_27 _ _)) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _))
    qcomp (QThm.mp (q10_11 h1) (qiffMp (q10_23 _ _))) (QThm.mp h2 (QL.t2_02 _ _))
/-- ✱14·31 `E!(ιx)(φx) . ⊃ :. [(ιx)(φx)] . p ∨ χ(ιx)(φx) . ≡ : p . ∨ . [(ιx)(φx)] . χ(ιx)(φx)`. -/
theorem alt_14_31 (φ χ : V a → QF V) (p : QF V) :
    QThm S (imp (exists1 φ) (iff (desc φ fun z => .or p (χ z)) (.or p (desc φ χ)))) :=
  let E : V a → QF V := fun b => fiff φ fun x => ident x b
  have h1 : QThm S (imp (desc φ fun z => .or p (χ z)) (.or p (desc φ χ))) :=
    QThm.mp (q10_11 fun b =>
      have k : QThm S (imp (E b) (imp (.or p (χ b)) (.or p (desc φ χ)))) :=
        qsyl (qsyl (QL.t3_2 (E b) (χ b)) (QThm.mp (q10_24 (fun b => QF.and (E b) (χ b)) b) (QL.t2_05 _ _ _)))
          (.sum p (χ b) (desc φ χ))
      QThm.mp k (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _))
  have h2 : QThm S (imp (exists1 φ) (imp p (desc φ fun z => .or p (χ z)))) :=
    QThm.mp (qsyl (q10_11_21 fun b =>
        qsyl (QThm.mp (QL.t2_2 p (χ b)) (QL.t2_08 _)) (QThm.mp (QL.t3_2 (E b) (.or p (χ b))) (QL.t2_04 _ _ _)))
      (q10_28 E fun b => QF.and (E b) (.or p (χ b)))) (QL.t2_04 _ _ _)
  have h3 : QThm S (imp (desc φ χ) (desc φ fun z => .or p (χ z))) :=
    q10_11_28 fun b => qandR (QThm.add p (χ b))
  qcomp (QThm.mp h1 (QL.t2_02 _ _)) (qsyl (qcomp h2 (QThm.mp h3 (QL.t2_02 _ _))) (QL.t3_44 _ _ _))
/-- ✱14·33, the same with `p ⊃` for `p ∨`. -/
theorem alt_14_33 (φ χ : V a → QF V) (p : QF V) :
    QThm S (imp (exists1 φ) (iff (desc φ fun z => imp p (χ z)) (imp p (desc φ χ)))) := alt_14_31 φ χ (.neg p)
/-- ✱14·2 `(ιx)(x = c) = c`. -/
theorem alt_14_2 (c : V a) : QThm S (desc (fun x => ident x c) fun z => ident z c) :=
  QThm.mp (qandI (q10_11 fun _ => QL.t4_2 _) (q13_15 c))
    (q10_24 (fun b => QF.and (fiff (fun x => ident x c) fun x => ident x b) (ident b c)) c)
/-- ✱14·14 `a = b . b = (ιx)(φx) . ⊃ . a = (ιx)(φx)`: ✱13·17 at each term that the condition φ describes. -/
theorem alt_14_14 (φ : V a → QF V) (b c : V a) :
    QThm S (imp (QF.and (ident b c) (desc φ fun z => ident c z)) (desc φ fun z => ident b z)) :=
  have k : ∀ d, QThm S (imp (ident b c) (imp (QF.and (fiff φ fun x => ident x d) (ident c d))
      (QF.and (fiff φ fun x => ident x d) (ident b d)))) := fun d =>
    QThm.mp (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qsyl (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (q13_17 b c d))) (QL.t3_3 _ _ _)
  QThm.mp (qsyl (q10_11_21 k) (q10_28 _ _)) (QL.t3_31 _ _ _)
/-- `a = (ιx)(φx)`, and c being what φ describes, a = c. -/
theorem desc_eq (φ : V a → QF V) (b c : V a) :
    QThm S (imp (QF.and (desc φ fun z => ident b z) (fiff φ fun x => ident x c)) (ident b c)) :=
  let E : V a → QF V := fun d => fiff φ fun x => ident x d
  have k : ∀ d, QThm S (imp (QF.and (E d) (ident b d)) (imp (E c) (ident b c))) := fun d =>
    QThm.mp (qsyl (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
      (qsyl (QThm.mp (QL.t3_26 _ _) (QL.t3_45 _ _ _)) (q14_121 φ d c))) (q13_17 b d c)) (QL.t3_3 _ _ _)
  QThm.mp (QThm.mp (q10_11 k) (qiffMp (q10_23 (fun d => QF.and (E d) (ident b d)) _))) (QL.t3_31 _ _ _)
/-- ✱14·142 `a = (ιx)(φx) . (ιx)(φx) = (ιx)(ψx) . ⊃ . a = (ιx)(ψx)`. -/
theorem alt_14_142 (φ ψ : V a → QF V) (b : V a) :
    QThm S (imp (QF.and (desc φ fun z => ident b z) (desc2 φ ψ fun c d => ident c d)) (desc ψ fun z => ident b z)) :=
  let E : V a → QF V := fun c => fiff φ fun x => ident x c
  let R : V a → QF V := fun c => desc ψ fun z => ident c z
  have k : ∀ c, QThm S (imp (QF.and (E c) (R c)) (imp (desc φ fun z => ident b z) (R b))) := fun c =>
    QThm.mp (qsyl (qcomp (qsyl (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (desc_eq φ b c))
      (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (alt_14_14 ψ b c)) (QL.t3_3 _ _ _)
  QThm.mp (QThm.mp (QThm.mp (q10_11 k) (qiffMp (q10_23 (fun c => QF.and (E c) (R c)) _))) (QL.t2_04 _ _ _)) (QL.t3_31 _ _ _)
/-- ✱14·144 `(ιx)(φx) = (ιx)(ψx) . (ιx)(ψx) = (ιx)(χx) . ⊃ . (ιx)(φx) = (ιx)(χx)`: ✱14·142 at each term that φ
    describes. -/
theorem alt_14_144 (φ ψ χ : V a → QF V) :
    QThm S (imp (QF.and (desc2 φ ψ fun b c => ident b c) (desc2 ψ χ fun b c => ident b c)) (desc2 φ χ fun b c => ident b c)) :=
  let E : V a → QF V := fun b => fiff φ fun x => ident x b
  let R (θ : V a → QF V) (b : V a) : QF V := desc θ fun z => ident b z
  have k : ∀ b, QThm S (imp (desc2 ψ χ fun b c => ident b c) (imp (QF.and (E b) (R ψ b)) (QF.and (E b) (R χ b)))) := fun b =>
    QThm.mp (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qsyl (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (QL.t3_26 _ _)) (alt_14_142 ψ χ b))) (QL.t3_3 _ _ _)
  QThm.mp (QThm.mp (qsyl (q10_11_21 k) (q10_28 _ _)) (QL.t2_04 _ _ _)) (QL.t3_31 _ _ _)
/-- ✱14·204 `E!(ιx)(φx) . ≡ : (∃b) . (ιx)(φx) = b`: b is itself what φ describes, one way; the other way the identity is
    dropped. -/
theorem alt_14_204 (φ : V a → QF V) : QThm S (iff (exists1 φ) (ex fun b => desc φ fun z => ident z b)) :=
  let E : V a → QF V := fun b => fiff φ fun x => ident x b
  have k : ∀ b, QThm S (imp (E b) (desc φ fun z => ident z b)) := fun b =>
    qsyl (QThm.mp (q13_15 b) (QThm.mp (QL.t3_2 (E b) (ident b b)) (QL.t2_04 _ _ _)))
      (q10_24 (fun z => QF.and (E z) (ident z b)) b)
  qiffI (q10_11_28 k) (QThm.mp (q10_11 fun _ => q10_11_28 fun _ => QL.t3_26 _ _) (qiffMp (q10_23 _ _)))
/-- ✱14·242 for a χ over which an identity carries. -/
theorem s14_242 (φ χ : V a → QF V) (hχ : ∀ x y, QThm S (imp (ident x y) (iff (χ x) (χ y)))) (b : V a) :
    QThm S (imp (fiff φ fun x => ident x b) (iff (desc φ χ) (χ b))) :=
  let E : V a → QF V := fun c => fiff φ fun x => ident x c
  have k : ∀ c, QThm S (imp (QF.and (E c) (χ c)) (imp (E b) (χ b))) := fun c =>
    have u : QThm S (imp (QF.and (E c) (E b)) (ident c b)) := q14_121 φ c b
    have h : QThm S (imp (QF.and (E c) (E b)) (imp (χ c) (χ b))) := qsyl u (qsyl (hχ c b) (QL.t3_26 _ _))
    QThm.mp (qsyl (QThm.mp h (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)) (QL.t3_31 _ _ _)
  qcomp (QThm.mp (QThm.mp (q10_11 k) (qiffMp (q10_23 (fun c => QF.and (E c) (χ c)) _))) (QL.t2_04 _ _ _))
    (QThm.mp (q10_24 (fun c => QF.and (E c) (χ c)) b) (QL.t3_3 _ _ _))
/-- ✱14·3 for a χ over which an identity carries, φ being of any order. -/
theorem s14_3 (φ χ : V a → QF V) (hχ : ∀ x y, QThm S (imp (ident x y) (iff (χ x) (χ y)))) {f : QF V → QF V}
    (hf : ∀ p q : QF V, QThm S (imp (iff p q) (iff (f p) (f q)))) :
    QThm S (imp (exists1 φ) (iff (f (desc φ χ)) (desc φ fun z => f (χ z)))) :=
  QThm.mp (q10_11 fun b =>
    qimpIffTrans (qsyl (s14_242 φ χ hχ b) (hf _ _))
      (qimpIffSymm (s14_242 φ (fun z => f (χ z)) (fun x y => qsyl (hχ x y) (hf _ _)) b))) (qiffMp (q10_23 _ _))
/-- ✱14·3 for a predicative χ needs no comprehension: only two terms that φ describes are compared, and ✱14·121 gives
    identity between them both ways. -/
theorem pred_14_3 (φ χ : V (Ty.pred1 a)) {f : QF V → QF V}
    (hf : ∀ p q : QF V, QThm S (imp (iff p q) (iff (f p) (f q)))) :
    QThm S (imp (exists1 (pf φ)) (iff (f (desc (pf φ) (pf χ))) (desc (pf φ) fun z => f (.app1 χ z)))) :=
  let E : V a → QF V := fun c => fiff (pf φ) fun x => ident x c
  have e : ∀ c b, QThm S (imp (QF.and (E c) (E b)) (iff (.app1 χ c) (.app1 χ b))) := fun c b =>
    have at_ : ∀ x y : V a, QThm S (imp (ident x y) (imp (.app1 χ x) (.app1 χ y))) := fun x y =>
      q10_1 (fun φ : V (Ty.pred1 a) => imp (.app1 φ x) (.app1 φ y)) χ
    qcomp (qsyl (q14_121 (pf φ) c b) (at_ c b)) (qsyl (QL.t3_22 _ _) (qsyl (q14_121 (pf φ) b c) (at_ b c)))
  have k : ∀ (θ : V a → QF V), (∀ c b, QThm S (imp (QF.and (E c) (E b)) (iff (θ c) (θ b)))) →
      ∀ b, QThm S (imp (E b) (iff (desc (pf φ) θ) (θ b))) := fun θ h b =>
    have l : ∀ c, QThm S (imp (QF.and (E c) (θ c)) (imp (E b) (θ b))) := fun c =>
      QThm.mp (qsyl (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
        (qsyl (QThm.mp (QL.t3_26 _ _) (QL.t3_45 _ _ _)) (qsyl (h c b) (QL.t3_26 _ _)))) (QL.t3_35 _ _)) (QL.t3_3 _ _ _)
    qcomp (QThm.mp (QThm.mp (q10_11 l) (qiffMp (q10_23 (fun c => QF.and (E c) (θ c)) _))) (QL.t2_04 _ _ _))
      (QThm.mp (q10_24 (fun c => QF.and (E c) (θ c)) b) (QL.t3_3 _ _ _))
  QThm.mp (q10_11 fun b =>
    qimpIffTrans (qsyl (k (pf χ) e b) (hf _ _)) (qimpIffSymm (k (fun z => f (.app1 χ z)) (fun c b => qsyl (e c b) (hf _ _)) b)))
    (qiffMp (q10_23 _ _))
theorem written_14_3 (hS : Matrices S) (φ χ : V a → QF V) (hχ : Written true χ) {f : QF V → QF V}
    (hf : ∀ p q : QF V, QThm S (imp (iff p q) (iff (f p) (f q)))) :
    QThm S (imp (exists1 φ) (iff (f (desc φ χ)) (desc φ fun z => f (χ z)))) :=
  s14_3 φ χ (fun x y => iff_written hS hχ x y) hf
/-- ✱14·3 fails for a variable for a second-order function: f being ∼, and every individual satisfying φ (✱14·32). -/
theorem needs_14_3 (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, WrittenOnly (Sf V)) :
    ¬ ∀ (V : Ty → Type) (φ χ : V (.fn1 .ind 1)) {f : QF V → QF V} (_ : ∀ p q : QF V, QThm (Sf V) (imp (iff p q) (iff (f p) (f q)))),
      QThm (Sf V) (imp (exists1 fun x => .app1 φ x) (iff (f (desc (fun x => .app1 φ x) fun x => .app1 χ x))
        (desc (fun x => .app1 φ x) fun z => f (.app1 χ z)))) :=
  fun h => refute_written (hS _) (by exact rfl) (h constS.den ((true, true) : Bool × Bool) ((false, true) : Bool × Bool)
    (f := .neg) fun p q => qiffMp (QL.t4_11 p q))
/-- The same at a written formula, where F!(φ!ẑ, x) is not counted a predicative function of x. -/
theorem own_14_3 (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, OwnOrder (Sf V)) :
    ¬ ∀ (V : Ty → Type) (a : V .ind), QThm (Sf V) (imp (exists1 fun _ : V .ind => T)
      (iff (.neg (desc (fun _ => T) (sameAs a))) (desc (fun _ => T) fun z => .neg (sameAs a z)))) :=
  fun h => refute_own (hS _) (by exact rfl) (h ownS.den true)
/-- ✱14·16 `(ιx)(φx) = (ιx)(ψx) . ⊃ : χ{(ιx)(φx)} . ≡ . χ{(ιx)(ψx)}`, χ of any order: the conditions of the two
    descriptions are formally equivalent. -/
theorem alt_14_16 (hS : Low false S) (φ ψ χ : V a → QF V) :
    QThm S (imp (desc2 φ ψ fun b c => ident b c) (iff (desc φ χ) (desc ψ χ))) :=
  have e : ∀ b c x : V a, QThm S (imp (ident b c) (iff (ident x b) (ident x c))) := fun b c x =>
    have h := ident_left_congr (S := S) (x := b) (y := c) (fun f =>
      iff_of_imp (mono_rep (fun x => .app1 f x) (rep1_var f) b c)
        (mono_rep_neg (fun x => .app1 f x) (rep1_built hS _ (.neg (.app1 f))) b c)) x
    qimpIffTransL (spared_13_16 hS x b) (qimpIffTransR h (spared_13_16 hS c x))
  have k : ∀ b c, QThm S (imp (QF.and (fiff φ fun x => ident x b) (QF.and (fiff ψ fun x => ident x c) (ident b c)))
      (fiff φ ψ)) := fun b c => q10_11_21 fun x =>
    have h1 := qsyl (QL.t3_26 (fiff φ fun x => ident x b) (QF.and (fiff ψ fun x => ident x c) (ident b c)))
      (q10_1 (fun x => iff (φ x) (ident x b)) x)
    have h2 := qsyl (qsyl (QL.t3_27 (fiff φ fun x => ident x b) (QF.and (fiff ψ fun x => ident x c) (ident b c)))
      (QL.t3_26 _ _)) (q10_1 (fun x => iff (ψ x) (ident x c)) x)
    have h3 := qsyl (qsyl (QL.t3_27 (fiff φ fun x => ident x b) (QF.and (fiff ψ fun x => ident x c) (ident b c)))
      (QL.t3_27 _ _)) (e b c x)
    qimpIffTrans (qimpIffTrans h1 h3) (qimpIffSymm h2)
  have m : QThm S (imp (desc2 φ ψ fun b c => ident b c) (fiff φ ψ)) :=
    QThm.mp (q10_11 fun b =>
      QThm.mp (QThm.mp (QThm.mp (q10_11 fun c => QThm.mp (QThm.mp (k b c) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _))
        (qiffMp (q10_23 _ _))) (QL.t2_04 _ _ _)) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _))
  qsyl m (qdescCongr φ ψ χ)

/-! ## Equivalent to the axiom, letter by letter

  With comprehension for matrices, each of these holds for a function ψ just when some predicative function has the
  values of ψ. PM (pp. 60–61) says that if classes are assumed the axiom of reducibility can be proved. -/
/-- ✱20·2 `ẑ(ψz) = ẑ(ψz)`. -/
theorem equiv_20_2 (hS : Low false S) (ψ : V a → QF V) :
    QThm S (iff (clsEq ψ ψ) (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x)) :=
  (equivalentToRed% q20_2) hS ψ
/-- ✱20·41 `ẑ(ψz) ∈ Cls`. -/
theorem equiv_20_41 (hS : Low false S) (ψ : V a → QF V) :
    QThm S (iff (ψ ∈ Cls) (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x)) :=
  (equivalentToRed% q20_41) hS ψ
/-- ✱22·5 `α ∩ α = α`. -/
theorem equiv_22_5 (hS : Low false S) (ψ : V a → QF V) :
    QThm S (iff (clsEq (ψ ∩ ψ) ψ) (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x)) :=
  (equivalentToRed% q22_5) hS ψ
/-- ✱22·8 `−(−α) = α`. -/
theorem equiv_22_8 (hS : Low false S) (ψ : V a → QF V) :
    QThm S (iff (clsEq (−(−ψ)) ψ) (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x)) :=
  (equivalentToRed% q22_8) hS ψ

/-! ✱20·3 and ✱22·5 at every written formula, in the systems that admit them all. -/
theorem written_20_3 (hS : AllWritten S) {ψ : V a → QF V} (h : Written true ψ) (x : V a) : QThm S (iff (x ∈ ψ) (ψ x)) :=
  cls_elim ψ (fun φ => .app1 φ x) (ψ x) (fun φ => ext_atom1 φ ψ x) (written_12_1 hS h)
theorem written_22_5 (hS : AllWritten S) {ψ : V a → QF V} (h : Written true ψ) : QThm S (clsEq (ψ ∩ ψ) ψ) :=
  QThm.mp (written_12_1 hS h) (qiffMpr (equiv_22_5 hS.low ψ))

/-! ## They fail where ψx is `x = a`

  The comprehension at individuals is for the matrices that the reading of F!(φ!ẑ, x) admits, all on the first, and for the
  formulas made from them by quantifiers over individuals (`Fo`, PM/WithoutRed/Periodic.lean). ẑ(z = a) is the class whose only member is a: later ι‘a (✱51·11). -/
/-- ✱20·2: `ẑ(z = a) = ẑ(z = a)`. -/
theorem not_20_2_ident (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V)) :
    ¬ ∀ (V : Ty → Type) (a : V .ind), QThm (Sf V) (clsEq (fun x => ident x a) fun x => ident x a) :=
  (failsWritten% q20_2) r Sf hS
/-- ✱20·3: `x ∈ ẑ(z = a) . ≡ . x = a`. It fails where x is a: then a = a, and a is not a member. -/
theorem not_20_3_ident (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V)) :
    ¬ ∀ (V : Ty → Type) (a x : V .ind), QThm (Sf V) (iff (x ∈ fun z => ident z a) (ident x a)) :=
  fun h => (failsWritten% q20_3) r Sf hS fun V a => h V a a
/-- ✱20·41: `ẑ(z = a) ∈ Cls`. -/
theorem not_20_41_ident (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V)) :
    ¬ ∀ (V : Ty → Type) (a : V .ind), QThm (Sf V) ((fun x : V .ind => ident x a) ∈ Cls) :=
  (failsWritten% q20_41) r Sf hS
/-- ✱22·5: `α ∩ α = α` where α is ẑ(z = a). -/
theorem not_22_5_ident (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V)) :
    ¬ ∀ (V : Ty → Type) (a : V .ind), QThm (Sf V) (clsEq ((fun x => ident x a) ∩ fun x => ident x a) fun x => ident x a) :=
  (failsWritten% q22_5) r Sf hS
/-- With comprehension for matrices `x = y . ⊃ : x = a . ≡ . y = a` is a theorem, as ✱13·12 is at every written formula. So
    it is in `sysFirstOrder .first` (`matrices_firstOrder`), where the four above are not (`firstOrderOnly_sys`). -/
theorem written_ident (hS : Matrices S) (c x y : V a) : QThm S (imp (ident x y) (iff (ident x c) (ident y c))) :=
  iff_written hS (.ident c) x y
end WithoutRed
end PM

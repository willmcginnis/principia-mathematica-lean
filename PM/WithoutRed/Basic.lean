import PM.IdentLowest
import PM.Star21
/-!
  What is left of ✱12–✱25 without the axiom of reducibility (✱12·1, ✱12·11): comprehension for finite formulas, and
  the lemmas from which proofs without the axiom are put together (docs/REDUCIBILITY_MAP.md).

  Comprehension. The styles of PM/Pred/ admit a formula with a hole by looking at its values, so a formula may
  compare variables (PM/Exotic.lean), which no formula of PM does. `Built q` admits by clauses instead: at a
  predicative type, a formula built from elementary propositions, f!x, f!(x, z), f!(z, x), f!(x, x) (and, where x is
  itself a function, x applied) and formulas without x, by ∼ and ∨. With q = `false` these are matrices (✱12, p. 172);
  with q = `true` quantifiers over variables of no higher order than x are added (Introduction, p. 56). The order of a
  real function variable is its own (p. 55). That PM has comprehension apart from the axiom of reducibility at all is
  a reading: Landini (1998, p. 267) holds that its comprehension principles are its reducibility schemata.

  `Built` is less than all matrices: it leaves out f!(x, z) where z is of higher order than x, such as F!(x, φ!ẑ).
  PM/WithoutRed/Written.lean has these too, x standing only in variables for predicative functions, and what is proved here
  holds with them (`Matrices.low`).

  `Low q S`: the system S has comprehension at least for these formulas. Two of the project's styles do
  (`low_matrix`, `low_lowestOrder`), so what is proved under `Low` holds in them. `styleBuilt q` is the style that
  admits exactly these.

  The lemmas. `Rep1 S ψ` says that ψ is formally equivalent to a predicative function: ✱12·1 at ψ. The rest replace
  parts of a formula: a class context by its value at a function the class is known to have (`cls_elim`), a letter
  under an identity (`mono_…`), and a letter of any order, by cases, whether a predicative function has its values or
  not (`by_rep`, `nonrep1`). No lemma here uses ✱12·1 or ✱12·11.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V} {a b : Ty}

/-- ψ is built, as a function of x, from predicative function variables, x standing beside arguments of no higher order:
    without quantifiers (q = `false`), or with quantifiers of no higher order than x (q = `true`). No clause compares
    variables. -/
inductive Built (q : Bool) : {a : Ty} → (V a → QF V) → Prop where
  | const {a : Ty} {p : QF V} : Lvl p (a.ord + 1) → (q = false → IsMatrix p) → Built q (a := a) fun _ => p
  | atom (P : String) (xs : List (Option (V .ind))) : Built q (a := .ind) fun x => .atom P (xs.map fun o => o.getD x)
  | app1 {a : Ty} (f : V (Ty.pred1 a)) : Built q fun x => .app1 f x
  | left {a b : Ty} (f : V (Ty.pred2 a b)) (z : V b) : b.ord ≤ a.ord → Built q fun x => .app2 f x z
  | right {a b : Ty} (f : V (Ty.pred2 b a)) (z : V b) : b.ord ≤ a.ord → Built q fun x => .app2 f z x
  | both {a : Ty} (f : V (Ty.pred2 a a)) : Built q fun x => .app2 f x x
  | arg1 {b : Ty} {k : Nat} (z : V b) : Built q (a := .fn1 b k) fun x => .app1 x z
  | arg2 {b c : Ty} {k : Nat} (z : V b) (w : V c) : Built q (a := .fn2 b c k) fun x => .app2 x z w
  | neg {a : Ty} {ψ : V a → QF V} : Built q ψ → Built q fun x => .neg (ψ x)
  | or {a : Ty} {ψ χ : V a → QF V} : Built q ψ → Built q χ → Built q fun x => .or (ψ x) (χ x)
  | all {a τ : Ty} {φ : V a → V τ → QF V} : q = true → τ.ord ≤ a.ord → (∀ z, Built q fun x => φ x z) →
      Built q fun x => .all (φ x)

/-- The same for a formula with two holes. -/
inductive Built2 (q : Bool) : {a b : Ty} → (V a → V b → QF V) → Prop where
  | const {a b : Ty} {p : QF V} : Lvl p (max a.ord b.ord + 1) → (q = false → IsMatrix p) →
      Built2 q (a := a) (b := b) fun _ _ => p
  | app2 {a b : Ty} (f : V (Ty.pred2 a b)) : Built2 q fun x y => .app2 f x y
  | swap {a b : Ty} (f : V (Ty.pred2 b a)) : Built2 q fun x y => .app2 f y x
  | fst {a b : Ty} (f : V (Ty.pred1 a)) : Built2 q (a := a) (b := b) fun x _ => .app1 f x
  | snd {a b : Ty} (f : V (Ty.pred1 b)) : Built2 q (a := a) (b := b) fun _ y => .app1 f y
  | neg {a b : Ty} {ψ : V a → V b → QF V} : Built2 q ψ → Built2 q fun x y => .neg (ψ x y)
  | or {a b : Ty} {ψ χ : V a → V b → QF V} : Built2 q ψ → Built2 q χ → Built2 q fun x y => .or (ψ x y) (χ x y)
  | all {a b τ : Ty} {φ : V a → V b → V τ → QF V} : q = true → τ.ord ≤ max a.ord b.ord →
      (∀ z, Built2 q fun x y => φ x y z) → Built2 q fun x y => .all (φ x y)

/-- The system has comprehension at least for the formulas of `Built q`, `Built2 q`, at predicative types. -/
structure Low (q : Bool) (S : Sys V) : Prop where
  compr : S.compr = true
  b1 : ∀ {a : Ty} (ψ : V a → QF V), Built q ψ → S.style.adm1 0 ψ
  b2 : ∀ {a b : Ty} (ψ : V a → V b → QF V), Built2 q ψ → S.style.adm2 0 ψ

/-! The styles -/
theorem Built.adm {q : Bool} {a : Ty} {ψ : V a → QF V} (h : Built q ψ) (x : V a) :
    Lvl (ψ x) (a.ord + 1) ∧ (q = false → IsMatrix (ψ x)) := by
  induction h with
  | const hl hm => exact ⟨hl, hm⟩
  | atom _ _ => exact ⟨.atom (Nat.succ_pos _), fun _ => .atom⟩
  | app1 _ => exact ⟨.app1 (Nat.le_refl _), fun _ => .app1⟩
  | left _ _ h => exact ⟨.app2 (Nat.succ_le_succ (max_le' (Nat.le_refl _) h)), fun _ => .app2⟩
  | right _ _ h => exact ⟨.app2 (Nat.succ_le_succ (max_le' h (Nat.le_refl _))), fun _ => .app2⟩
  | both _ => exact ⟨.app2 (Nat.succ_le_succ (max_le' (Nat.le_refl _) (Nat.le_refl _))), fun _ => .app2⟩
  | arg1 _ => exact ⟨.app1 (Nat.le_succ _), fun _ => .app1⟩
  | arg2 _ _ => exact ⟨.app2 (Nat.le_succ _), fun _ => .app2⟩
  | neg _ ih => exact ⟨.neg (ih x).1, fun h => .neg ((ih x).2 h)⟩
  | or _ _ ih1 ih2 => exact ⟨.or (ih1 x).1 (ih2 x).1, fun h => .or ((ih1 x).2 h) ((ih2 x).2 h)⟩
  | all hq ho _ ih => exact ⟨.all (Nat.lt_succ_of_le ho) fun z => (ih z x).1, fun h => nomatch hq.symm.trans h⟩
theorem Built2.adm {q : Bool} {a b : Ty} {ψ : V a → V b → QF V} (h : Built2 q ψ) (x : V a) (y : V b) :
    Lvl (ψ x y) (max a.ord b.ord + 1) ∧ (q = false → IsMatrix (ψ x y)) := by
  induction h with
  | const hl hm => exact ⟨hl, hm⟩
  | app2 _ => exact ⟨.app2 (Nat.le_refl _), fun _ => .app2⟩
  | swap _ => exact ⟨.app2 (Nat.succ_le_succ (max_le' (le_max_right' _ _) (le_max_left' _ _))), fun _ => .app2⟩
  | fst _ => exact ⟨.app1 (Nat.succ_le_succ (le_max_left' _ _)), fun _ => .app1⟩
  | snd _ => exact ⟨.app1 (Nat.succ_le_succ (le_max_right' _ _)), fun _ => .app1⟩
  | neg _ ih => exact ⟨.neg ih.1, fun h => .neg (ih.2 h)⟩
  | or _ _ ih1 ih2 => exact ⟨.or ih1.1 ih2.1, fun h => .or (ih1.2 h) (ih2.2 h)⟩
  | all hq ho _ ih => exact ⟨.all (Nat.lt_succ_of_le ho) fun z => (ih z).1, fun h => nomatch hq.symm.trans h⟩

/-- The style that admits exactly the formulas of `Built q`, at predicative types. -/
def styleBuilt (q : Bool) : Style V where
  adm1 k ψ := k = 0 ∧ Built q ψ
  adm2 k ψ := k = 0 ∧ Built2 q ψ
/-- The system with that comprehension and without ✱12·1, ✱12·11. -/
abbrev sysBuilt (q : Bool) : Sys V := Sys.predicative (styleBuilt q)
theorem low_built (q : Bool) : Low q (sysBuilt (V := V) q) := ⟨rfl, fun _ h => ⟨rfl, h⟩, fun _ h => ⟨rfl, h⟩⟩
/-- The matrix style with real variables at their own order (p. 172, p. 55) has comprehension for matrices. -/
theorem low_matrix : Low false (Sys.predicative (Style.of (V := V) .matrix .ownOrder)) :=
  ⟨rfl, fun _ h x => ⟨(h.adm x).1, fun _ => (h.adm x).2 rfl⟩, fun _ h x y => ⟨(h.adm x y).1, fun _ => (h.adm x y).2 rfl⟩⟩
/-- The lowest-order style with real variables at their own order (p. 56, p. 55) has both kinds. -/
theorem low_lowestOrder (q : Bool) : Low q (Sys.predicative (Style.of (V := V) .lowestOrder .ownOrder)) :=
  ⟨rfl, fun _ h x => (h.adm x).1, fun _ h x y => (h.adm x y).1⟩

/-! Representation by predicative functions -/
/-- ✱12·1 at ψ: some predicative function has the values of ψ. -/
abbrev Rep1 (S : Sys V) (ψ : V a → QF V) : Prop :=
  QThm S (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x)
/-- ✱12·11 at ψ. -/
abbrev Rep2 (S : Sys V) (ψ : V a → V b → QF V) : Prop :=
  QThm S (ex (τ := Ty.pred2 a b) fun f => fiff2 ψ fun x y => .app2 f x y)

theorem rep1_var (f : V (Ty.pred1 a)) : Rep1 S fun x => .app1 f x :=
  QThm.mp (q10_11 fun x => QL.t4_2 (.app1 f x)) (q10_24 (fun g => fiff (fun x => .app1 f x) fun x => .app1 g x) f)
theorem rep2_var (f : V (Ty.pred2 a b)) : Rep2 S fun x y => .app2 f x y :=
  QThm.mp (q11_11 fun x y => QL.t4_2 (.app2 f x y))
    (q10_24 (fun g => fiff2 (fun x y => .app2 f x y) fun x y => .app2 g x y) f)
theorem rep1_built {q : Bool} (hS : Low q S) (ψ : V a → QF V) (h : Built q ψ) : Rep1 S ψ := .compr1 hS.compr ψ (hS.b1 ψ h)
theorem rep2_built {q : Bool} (hS : Low q S) (ψ : V a → V b → QF V) (h : Built2 q ψ) : Rep2 S ψ := .compr2 hS.compr ψ (hS.b2 ψ h)

/-- `ψ ≡ χ` asserted, then `χ ≡ₓ f ⊃ ψ ≡ₓ f`. -/
theorem fiff_step {ψ χ : V a → QF V} (h : ∀ x, QThm S (iff (ψ x) (χ x))) (θ : V a → QF V) :
    QThm S (imp (fiff χ θ) (fiff ψ θ)) :=
  QThm.mp (q10_11 h) (QThm.mp (q10_301 ψ χ θ) (QL.t3_3 _ _ _))
theorem rep1_congr (ψ χ : V a → QF V) (h : ∀ x, QThm S (iff (ψ x) (χ x))) (hr : Rep1 S χ) : Rep1 S ψ :=
  QThm.mp hr (q10_11_28 fun _ => fiff_step h _)
theorem rep2_congr (ψ χ : V a → V b → QF V) (h : ∀ x y, QThm S (iff (ψ x y) (χ x y))) (hr : Rep2 S χ) : Rep2 S ψ :=
  QThm.mp hr (q10_11_28 fun _ => q10_11_27 fun x => fiff_step (h x) _)

/-! Replacement -/
theorem iff_refl' (p : QF V) : QThm S (iff p p) := QL.t4_2 p
theorem iff_neg' {p q : QF V} (h : QThm S (iff p q)) : QThm S (iff (.neg p) (.neg q)) := qiffNeg h
theorem iff_or' {p q r s : QF V} (h1 : QThm S (iff p q)) (h2 : QThm S (iff r s)) :
    QThm S (iff (.or p r) (.or q s)) := QThm.mp (qandI h1 h2) (QL.t4_39 p r q s)
theorem iff_all' {τ : Ty} (φ ψ : V τ → QF V) (h : ∀ z, QThm S (iff (φ z) (ψ z))) :
    QThm S (iff (.all φ) (.all ψ)) := QThm.mp (q10_11 h) (q10_271 φ ψ)

/-- p ∨ ∼p for an elementary p, the true matrix. -/
abbrev T : QF V := .or (.atom "p" []) (.neg (.atom "p" []))
theorem T_thm : QThm S (T (V := V)) := QL.t2_11 _
theorem iff_T {p : QF V} (h : QThm S p) : QThm S (iff p T) :=
  qiffI (QThm.mp T_thm (QL.t2_02 _ _)) (QThm.mp h (QL.t2_02 _ _))
/-- A quantifier can go whose variable does not occur after it, if its type has a value z. -/
theorem all_idle {τ : Ty} (z : V τ) (p : QF V) : QThm S (iff (.all fun _ : V τ => p) p) :=
  qiffI (q10_1 (fun _ => p) z) (q10_11_21 fun _ => QL.t2_08 p)
theorem all_T {τ : Ty} : QThm S (.all fun _ : V τ => T (V := V)) := q10_11 fun _ => T_thm

/-- Under e ≡ "φ is formally equivalent to ψ". -/
theorem ext_atom1 (φ : V (Ty.pred1 a)) (ψ : V a → QF V) (z : V a) :
    QThm S (imp (fiff (fun x => .app1 φ x) ψ) (iff (.app1 φ z) (ψ z))) := q10_1 (fun x => iff (.app1 φ x) (ψ x)) z
theorem ext_atom2 (φ : V (Ty.pred2 a b)) (ψ : V a → V b → QF V) (z : V a) (w : V b) :
    QThm S (imp (fiff2 (fun x y => .app2 φ x y) ψ) (iff (.app2 φ z w) (ψ z w))) :=
  q11_1 (fun x y => iff (.app2 φ x y) (ψ x y)) z w
theorem imp_refl' (e p : QF V) : QThm S (imp e (iff p p)) := QThm.mp (QL.t4_2 p) (QL.t2_02 _ _)

theorem ex_elim' {τ : Ty} (A G : V τ → QF V) (q : QF V) (h : ∀ φ, QThm S (imp (A φ) (iff (G φ) q)))
    (hr : QThm S (ex A)) : QThm S (iff (ex fun φ => QF.and (A φ) (G φ)) q) :=
  qiffI
    (QThm.mp (q10_11 fun φ => QThm.mp (qsyl (h φ) (QL.t3_26 _ _)) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ q)))
    (QThm.mp hr (QThm.mp (q10_11 fun φ =>
        have h1 : QThm S (imp (A φ) (imp q (G φ))) := qsyl (h φ) (QL.t3_27 _ _)
        have h2 : QThm S (imp (A φ) (imp q (QF.and (A φ) (G φ)))) :=
          QThm.mp (qcomp (QL.t3_26 _ _) (QThm.mp h1 (QL.t3_31 _ _ _))) (QL.t3_3 _ _ _)
        qsyl h2 (QThm.mp (q10_24 (fun φ => QF.and (A φ) (G φ)) φ) (QL.t2_05 _ _ _)))
      (qiffMp (q10_23 A _))))
theorem ex_flip1 {ψ : V a → QF V} (h : Rep1 S ψ) : QThm S (ex (τ := Ty.pred1 a) fun f => fiff (fun x => .app1 f x) ψ) :=
  QThm.mp h (q10_11_28 fun f => qiffMp (q10_32 ψ fun x => .app1 f x))
theorem ex_flip2 {ψ : V a → V b → QF V} (h : Rep2 S ψ) :
    QThm S (ex (τ := Ty.pred2 a b) fun f => fiff2 (fun x y => .app2 f x y) ψ) :=
  QThm.mp h (q10_11_28 fun f => q10_11_27 fun x => qiffMp (q10_32 (ψ x) fun y => .app2 f x y))
theorem cls_elim (ψ : V a → QF V) (G : V (Ty.pred1 a) → QF V) (q : QF V)
    (h : ∀ φ : V (Ty.pred1 a), QThm S (imp (fiff (fun x => .app1 φ x) ψ) (iff (G φ) q))) (hr : Rep1 S ψ) :
    QThm S (iff (ex (τ := Ty.pred1 a) fun φ => QF.and (fiff (fun x => .app1 φ x) ψ) (G φ)) q) :=
  ex_elim' (fun φ => fiff (fun x => .app1 φ x) ψ) G q h (ex_flip1 hr)
theorem rel_elim (ψ : V a → V b → QF V) (G : V (Ty.pred2 a b) → QF V) (q : QF V)
    (h : ∀ φ : V (Ty.pred2 a b), QThm S (imp (fiff2 (fun x y => .app2 φ x y) ψ) (iff (G φ) q))) (hr : Rep2 S ψ) :
    QThm S (iff (ex (τ := Ty.pred2 a b) fun φ => QF.and (fiff2 (fun x y => .app2 φ x y) ψ) (G φ)) q) :=
  ex_elim' (fun φ => fiff2 (fun x y => .app2 φ x y) ψ) G q h (ex_flip2 hr)

/-! Monotone replacement under a hypothesis e -/
theorem mono_const (e p : QF V) : QThm S (imp e (imp p p)) := QThm.mp (QL.t2_08 p) (QL.t2_02 _ _)
theorem mono_neg {e p q : QF V} (h : QThm S (imp e (imp q p))) : QThm S (imp e (imp (.neg p) (.neg q))) :=
  qsyl h (QL.t2_16 q p)
theorem mono_or {e p q r s : QF V} (h1 : QThm S (imp e (imp p q))) (h2 : QThm S (imp e (imp r s))) :
    QThm S (imp e (imp (.or p r) (.or q s))) := qsyl (qcomp h1 h2) (QL.t3_48 p r q s)
theorem mono_all {τ : Ty} {e : QF V} (φ ψ : V τ → QF V) (h : ∀ z, QThm S (imp e (imp (φ z) (ψ z)))) :
    QThm S (imp e (imp (.all φ) (.all ψ))) := qsyl (q10_11_21 h) (q10_27 φ ψ)
theorem mono_rep (ψ : V a → QF V) (h : Rep1 S ψ) (x y : V a) : QThm S (imp (ident x y) (imp (ψ x) (ψ y))) :=
  ident_imp_of_rep ψ h x y
theorem mono_rep_neg (ψ : V a → QF V) (h : Rep1 S fun x => .neg (ψ x)) (x y : V a) :
    QThm S (imp (ident x y) (imp (ψ y) (ψ x))) :=
  qsyl (ident_imp_of_rep (fun x => .neg (ψ x)) h x y) (QL.t2_17 (ψ y) (ψ x))

/-- `p ∨ ∼p` -/
theorem lem_right (p : QF V) : QThm S (.or p (.neg p)) := QL.t2_11 p
theorem iff_of_imp {e p r : QF V} (h1 : QThm S (imp e (imp p r))) (h2 : QThm S (imp e (imp r p))) :
    QThm S (imp e (iff p r)) := qcomp h1 h2
theorem mono_fn {e p r : QF V} (f : QF V → QF V) (hf : ∀ p q : QF V, QThm S (imp (iff p q) (iff (f p) (f q))))
    (h1 : QThm S (imp e (imp p r))) (h2 : QThm S (imp e (imp r p))) : QThm S (imp e (imp (f p) (f r))) :=
  qsyl (qsyl (qcomp h1 h2) (hf p r)) (QL.t3_26 _ _)

/-- Functions that agree in all their predicative functions are formally equivalent: at `φ ↦ φ!z`. -/
theorem fiff_of_leib1 {q : Bool} (hS : Low q S) (φ θ : V (Ty.pred1 a)) :
    QThm S (imp (ident φ θ) (fiff (fun x => .app1 φ x) fun x => .app1 θ x)) :=
  q10_11_21 fun z => iff_of_imp (mono_rep (fun x => .app1 x z) (rep1_built hS _ (.arg1 z)) φ θ)
    (mono_rep_neg (fun x => .app1 x z) (rep1_built hS _ (.neg (.arg1 z))) φ θ)

/-! Letters of any order: by cases, whether or not a predicative function has the letter's values -/
/-- `∼(p ∨ ∼p)`, the false matrix. -/
abbrev Fm : QF V := .neg T
theorem Fm_thm : QThm S (.neg (Fm (V := V))) := QThm.mp T_thm (QL.t2_12 _)
theorem nonrep1 {q : Bool} (hS : Low q S) (ψ : V a → QF V) (x : V a) :
    QThm S (imp (.neg (ex (τ := Ty.pred1 a) fun φ => fiff (fun x => .app1 φ x) ψ))
      (iff (cls ψ fun φ => .app1 φ x) (cls (fun _ => Fm) fun φ => .app1 φ x))) :=
  have h1 := QThm.mp (q10_11_28 (φ := fun φ : V (Ty.pred1 a) => QF.and (fiff (fun x => .app1 φ x) ψ) (.app1 φ x))
    (ψ := fun φ => fiff (fun x => .app1 φ x) ψ) fun _ => QL.t3_26 _ _) (QL.t2_16 _ _)
  have h2 : QThm S (iff (cls (fun _ => Fm) fun φ : V (Ty.pred1 a) => .app1 φ x) Fm) :=
    cls_elim (fun _ => Fm) (fun φ => .app1 φ x) Fm (fun φ => ext_atom1 φ (fun _ => Fm) x)
      (rep1_built hS _ (.neg (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom)
        (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom)))))
  qsyl (qcomp h1 (QThm.mp (QThm.mp Fm_thm (qiffMpr (qiffNeg h2))) (QL.t2_02 _ _))) (QL.t5_21 _ _)
theorem nonrep2 {q : Bool} (hS : Low q S) (ψ : V a → V b → QF V) (x : V a) (y : V b) :
    QThm S (imp (.neg (ex (τ := Ty.pred2 a b) fun φ => fiff2 (fun x y => .app2 φ x y) ψ))
      (iff (rel ψ fun φ => .app2 φ x y) (rel (fun _ _ => Fm) fun φ => .app2 φ x y))) :=
  have h1 := QThm.mp (q10_11_28 (φ := fun φ : V (Ty.pred2 a b) => QF.and (fiff2 (fun x y => .app2 φ x y) ψ) (.app2 φ x y))
    (ψ := fun φ => fiff2 (fun x y => .app2 φ x y) ψ) fun _ => QL.t3_26 _ _) (QL.t2_16 _ _)
  have h2 : QThm S (iff (rel (fun _ _ => Fm) fun φ : V (Ty.pred2 a b) => .app2 φ x y) Fm) :=
    rel_elim (fun _ _ => Fm) (fun φ => .app2 φ x y) Fm (fun φ => ext_atom2 φ (fun _ _ => Fm) x y)
      (rep2_built hS _ (.neg (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom)
        (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom)))))
  qsyl (qcomp h1 (QThm.mp (QThm.mp Fm_thm (qiffMpr (qiffNeg h2))) (QL.t2_02 _ _))) (QL.t5_21 _ _)
theorem by_rep {τ : Ty} (A : V τ → QF V) (F : QF V) (h1 : ∀ α, QThm S (imp (A α) F)) (h2 : QThm S (imp (.neg (ex A)) F)) :
    QThm S F :=
  QThm.mp (QThm.mp (q10_11 h1) (qiffMp (q10_23 A F))) (QThm.mp h2 (QL.t2_6 _ _))
theorem of_impIff {e p q : QF V} (h : QThm S (imp e (iff p q))) (hp : QThm S p) : QThm S (imp e q) :=
  QThm.mp hp (QThm.mp (qsyl h (QL.t3_26 _ _)) (QL.t2_04 _ _ _))
theorem of_impIff' {e p q : QF V} (h : QThm S (imp e (iff p q))) (hq : QThm S q) : QThm S (imp e p) :=
  QThm.mp hq (QThm.mp (qsyl h (QL.t3_27 _ _)) (QL.t2_04 _ _ _))

/-! ✱13·12 at the formulas in which x stands only as argument of predicative functions of individuals (`OfPred`), with less
    comprehension than `iff_written` of PM/WithoutRed/Written.lean uses -/
theorem iff_ofPred {q : Bool} (hS : Low q S) {ψ : V .ind → QF V} (h : OfPred ψ) (x y : V .ind) :
    QThm S (imp (ident x y) (iff (ψ x) (ψ y))) := by
  have at1 {ψ : V .ind → QF V} (h : Built q ψ) : QThm S (imp (ident x y) (iff (ψ x) (ψ y))) :=
    iff_of_imp (mono_rep ψ (rep1_built hS ψ h) x y) (mono_rep_neg ψ (rep1_built hS _ h.neg) x y)
  induction h with
  | const p => exact QThm.mp (QL.t4_2 p) (QL.t2_02 _ _)
  | atom t xs => exact at1 (.atom t xs)
  | app1 f => exact at1 (.app1 f)
  | left f z => exact at1 (.left f z (Nat.le_refl _))
  | right f z => exact at1 (.right f z (Nat.le_refl _))
  | both f => exact at1 (.both f)
  | neg _ ih => exact impIff_neg ih
  | or _ _ ih1 ih2 => exact impIff_or ih1 ih2
  | all _ ih => exact impIff_all ih
theorem or_T_left (p r : QF V) (h : QThm S p) : QThm S (iff (.or p r) T) := iff_T (QThm.mp h (QL.t2_2 _ _))
theorem or_T_right (p r : QF V) (h : QThm S r) : QThm S (iff (.or p r) T) := iff_T (QThm.mp h (QThm.add _ _))
theorem or_F_left (p r : QF V) (h : QThm S (.neg p)) : QThm S (iff (.or p r) r) := qiffSymm (QThm.mp h (QL.t4_74 _ _))
theorem or_F_right (p r : QF V) (h : QThm S (.neg r)) : QThm S (iff (.or p r) p) :=
  qiffTrans (QL.t4_31 _ _) (or_F_left r p h)
theorem nonrepAny1 (ψ : V a → QF V) (G : V (Ty.pred1 a) → QF V) :
    QThm S (imp (.neg (ex (τ := Ty.pred1 a) fun φ => fiff (fun x => .app1 φ x) ψ)) (iff (cls ψ G) Fm)) :=
  have h1 := QThm.mp (q10_11_28 (φ := fun φ : V (Ty.pred1 a) => QF.and (fiff (fun x => .app1 φ x) ψ) (G φ))
    (ψ := fun φ => fiff (fun x => .app1 φ x) ψ) fun _ => QL.t3_26 _ _) (QL.t2_16 _ _)
  qsyl (qcomp h1 (QThm.mp Fm_thm (QL.t2_02 _ _))) (QL.t5_21 _ _)
theorem nonrepAny2 (ψ : V a → V b → QF V) (G : V (Ty.pred2 a b) → QF V) :
    QThm S (imp (.neg (ex (τ := Ty.pred2 a b) fun φ => fiff2 (fun x y => .app2 φ x y) ψ)) (iff (rel ψ G) Fm)) :=
  have h1 := QThm.mp (q10_11_28 (φ := fun φ : V (Ty.pred2 a b) => QF.and (fiff2 (fun x y => .app2 φ x y) ψ) (G φ))
    (ψ := fun φ => fiff2 (fun x y => .app2 φ x y) ψ) fun _ => QL.t3_26 _ _) (QL.t2_16 _ _)
  qsyl (qcomp h1 (QThm.mp Fm_thm (QL.t2_02 _ _))) (QL.t5_21 _ _)
theorem of_iff_T {p : QF V} (h : QThm S (iff p T)) : QThm S p := QThm.mp T_thm (qiffMpr h)


/-- A proposition equivalent to ✱12·1 at ψ: it holds if a predicative function has the values of ψ, and fails if not. -/
theorem equiv_rep1 (ψ : V a → QF V) (F F' : QF V)
    (h1 : ∀ α : V (Ty.pred1 a), QThm S (imp (fiff (fun x => .app1 α x) ψ) F))
    (h2 : QThm S (imp (.neg (ex (τ := Ty.pred1 a) fun φ => fiff (fun x => .app1 φ x) ψ)) (iff F F')))
    (h3 : QThm S (iff F' Fm)) : QThm S (iff F (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x)) :=
  have e : QThm S (iff (ex (τ := Ty.pred1 a) fun φ => fiff (fun x => .app1 φ x) ψ) (ex fun f => fiff ψ fun x => .app1 f x)) :=
    q10_11_281 fun f => q10_32 (fun x => .app1 f x) ψ
  have n : QThm S (.neg F') := QThm.mp Fm_thm (qiffMpr (qiffNeg h3))
  have k : QThm S (imp (.neg (ex (τ := Ty.pred1 a) fun φ => fiff (fun x => .app1 φ x) ψ)) (.neg F)) :=
    QThm.mp n (QThm.mp (qsyl h2 (qsyl (qiffMp (QL.t4_11 _ _)) (QL.t3_27 _ _))) (QL.t2_04 _ _ _))
  qiffTrans (qiffI (QThm.mp k (QL.t2_17 _ _)) (QThm.mp (q10_11 h1) (qiffMp (q10_23 _ F)))) e
/-- The same for ✱12·11. -/
theorem equiv_rep2 (ψ : V a → V b → QF V) (F F' : QF V)
    (h1 : ∀ α : V (Ty.pred2 a b), QThm S (imp (fiff2 (fun x y => .app2 α x y) ψ) F))
    (h2 : QThm S (imp (.neg (ex (τ := Ty.pred2 a b) fun φ => fiff2 (fun x y => .app2 φ x y) ψ)) (iff F F')))
    (h3 : QThm S (iff F' Fm)) : QThm S (iff F (ex (τ := Ty.pred2 a b) fun f => fiff2 ψ fun x y => .app2 f x y)) :=
  have e : QThm S (iff (ex (τ := Ty.pred2 a b) fun φ => fiff2 (fun x y => .app2 φ x y) ψ)
      (ex fun f => fiff2 ψ fun x y => .app2 f x y)) :=
    q10_11_281 fun f => qfiff2Symm (fun x y => .app2 f x y) ψ
  have n : QThm S (.neg F') := QThm.mp Fm_thm (qiffMpr (qiffNeg h3))
  have k : QThm S (imp (.neg (ex (τ := Ty.pred2 a b) fun φ => fiff2 (fun x y => .app2 φ x y) ψ)) (.neg F)) :=
    QThm.mp n (QThm.mp (qsyl h2 (qsyl (qiffMp (QL.t4_11 _ _)) (QL.t3_27 _ _))) (QL.t2_04 _ _ _))
  qiffTrans (qiffI (QThm.mp k (QL.t2_17 _ _)) (QThm.mp (q10_11 h1) (qiffMp (q10_23 _ F)))) e

end WithoutRed
end PM

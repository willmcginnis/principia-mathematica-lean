import PM.Pred.Styles
/-!
  What comprehension forces in a two-valued structure at its own variables (claims B9 and B11 of
  docs/PM_CLAIMS.md; docs/SEMANTICS.md, exotic terms).

  A formula with a hole is a Lean function `V a → QF V`, and at a structure's own variables
  (`V := M.den`) it may inspect its argument. For every Boolean function g of the values of a type `a`,
  `boolFormula g` is the formula with a hole whose value at x is p ∨ ∼p where g is true and its negation
  where g is false. Each of its values is a matrix of order 1, so each of the four styles of PM/Pred/
  admits it at every type of functions of an `a` (`adm1_boolFormula`), and comprehension at it says that
  some function of that type has the truth table g. Hence, for every `QStruct` M in which the system with
  comprehension and without ✱12·1, ✱12·11 (`Sys.predicative`) of one of the four styles is sound at M's
  own variables (`predicativeSound`):
  - it is not the case that no function of type `fn1 a k` has the truth table g, for every type `a`,
    every k and every Boolean function g (`represented_of_predicativeSound`; two arguments:
    `represented2_of_predicativeSound`);
  - every instance of ✱12·1 and ✱12·11 is true in M, so every system of that style, with or without
    comprehension and ✱12·1, is sound in M at its own variables (`qsound_of_predicativeSound`);
  - so a structure in which no predicative function of individuals has the truth table of some Boolean
    function of individuals is not one in which that fragment is sound (`not_predicativeSound_of_omits`);
    `ordStruct` is such a structure (`not_predicativeSound_ordStruct`).
  So no `QStruct` at its own variables is a model of the system with comprehension and without ✱12·1 of
  one of the four styles and not of the system with both. The Cohen model (PM/Models/Cohen.lean) is one,
  and it has more than two truth values.
-/
namespace PM
open QF

/-- p ∨ ∼p for the propositional letter p: a matrix of order 1, true in every structure. -/
abbrev QF.verum {V : Ty → Type} : QF V := .or (.atom "p" []) (.neg (.atom "p" []))

/-- The formula with a hole whose value at x is `verum` where g is true and `∼verum` where g is false: a
    Lean function, and an exotic term (docs/SEMANTICS.md) when `g` takes different values at two arguments. -/
def boolFormula {V : Ty → Type} {a : Ty} (g : V a → Bool) : V a → QF V :=
  fun x => cond (g x) QF.verum (.neg QF.verum)

/-- The same with two arguments. -/
def boolFormula2 {V : Ty → Type} {a b : Ty} (g : V a → V b → Bool) : V a → V b → QF V :=
  fun x y => cond (g x y) QF.verum (.neg QF.verum)

theorem cond_verum_rec {V : Ty → Type} {P : QF V → Prop} (b : Bool) (h1 : P QF.verum)
    (h2 : P (.neg QF.verum)) : P (cond b QF.verum (.neg QF.verum)) := by
  cases b <;> assumption

theorem Ty.ord_fn1_pos (a : Ty) (k : Nat) : 0 < (Ty.fn1 a k).ord :=
  Nat.lt_of_lt_of_le (Nat.succ_pos a.ord) (Nat.le_add_right _ k)

theorem Ty.ord_fn2_pos (a b : Ty) (k : Nat) : 0 < (Ty.fn2 a b k).ord :=
  Nat.lt_of_lt_of_le (Nat.succ_pos (max a.ord b.ord)) (Nat.le_add_right _ k)

/-- Each of the four styles admits `boolFormula g` at every type `fn1 a k`. -/
theorem adm1_boolFormula {V : Ty → Type} (P : PredReading) (R : RealReading) {a : Ty} (k : Nat)
    (g : V a → Bool) : (Style.of P R).adm1 k (boolFormula g) := by
  have h0 := Ty.ord_fn1_pos a k
  have hl : Lvl (V := V) QF.verum (Ty.fn1 a k).ord := .or (.atom h0) (.neg (.atom h0))
  have hla : LvlArg (V := V) QF.verum (Ty.fn1 a k).ord := .or (.atom h0) (.neg (.atom h0))
  have hm : IsMatrix (V := V) QF.verum := .or .atom (.neg .atom)
  cases P <;> cases R
  · exact fun x => cond_verum_rec (P := fun p => Lvl p _ ∧ (k = 0 → IsMatrix p)) (g x)
      ⟨hl, fun _ => hm⟩ ⟨.neg hl, fun _ => .neg hm⟩
  · exact fun x => cond_verum_rec (P := fun p => LvlArg p _ ∧ (k = 0 → IsMatrix p)) (g x)
      ⟨hla, fun _ => hm⟩ ⟨.neg hla, fun _ => .neg hm⟩
  · exact fun x => cond_verum_rec (P := fun p => Lvl p _) (g x) hl (.neg hl)
  · exact fun x => cond_verum_rec (P := fun p => LvlArg p _) (g x) hla (.neg hla)

/-- Each of the four styles admits `boolFormula2 g` at every type `fn2 a b k`. -/
theorem adm2_boolFormula {V : Ty → Type} (P : PredReading) (R : RealReading) {a b : Ty} (k : Nat)
    (g : V a → V b → Bool) : (Style.of P R).adm2 k (boolFormula2 g) := by
  have h0 := Ty.ord_fn2_pos a b k
  have hl : Lvl (V := V) QF.verum (Ty.fn2 a b k).ord := .or (.atom h0) (.neg (.atom h0))
  have hla : LvlArg (V := V) QF.verum (Ty.fn2 a b k).ord := .or (.atom h0) (.neg (.atom h0))
  have hm : IsMatrix (V := V) QF.verum := .or .atom (.neg .atom)
  cases P <;> cases R
  · exact fun x y => cond_verum_rec (P := fun p => Lvl p _ ∧ (k = 0 → IsMatrix p)) (g x y)
      ⟨hl, fun _ => hm⟩ ⟨.neg hl, fun _ => .neg hm⟩
  · exact fun x y => cond_verum_rec (P := fun p => LvlArg p _ ∧ (k = 0 → IsMatrix p)) (g x y)
      ⟨hla, fun _ => hm⟩ ⟨.neg hla, fun _ => .neg hm⟩
  · exact fun x y => cond_verum_rec (P := fun p => Lvl p _) (g x y) hl (.neg hl)
  · exact fun x y => cond_verum_rec (P := fun p => LvlArg p _) (g x y) hla (.neg hla)

/-! ## Two-valued structures at their own variables -/

/-- The system with comprehension and without ✱12·1, ✱12·11 of the style `st` is sound in M at M's own
    variables. -/
def predicativeSound (M : QStruct) (st : Style M.den) : Prop :=
  ∀ p : QF M.den, QThm (Sys.predicative st) p → p.evalS M = true

theorem evalS_verum (M : QStruct) : (QF.verum : QF M.den).evalS M = true := by
  show (M.R "p" [] || !(M.R "p" [])) = true
  cases M.R "p" [] <;> rfl

theorem evalS_cond_verum (M : QStruct) (b : Bool) :
    (cond b QF.verum (.neg QF.verum) : QF M.den).evalS M = b := by
  cases b
  · show (!((QF.verum : QF M.den).evalS M)) = false
    rw [evalS_verum]; rfl
  · exact evalS_verum M

theorem iffB_eq {b c : Bool} : (!(!(!b || c) || !(!c || b))) = true → c = b := by
  cases b <;> cases c <;> decide

theorem iffB_of_eq {b c : Bool} : c = b → (!(!(!b || c) || !(!c || b))) = true := by
  cases b <;> cases c <;> decide

/-- If the predicative fragment of one of the four styles is sound in M at its own variables, then for
    every Boolean function g of the values of `a` it is not the case that no value of `fn1 a k` has
    the truth table g (comprehension at `boolFormula g`). -/
theorem represented_of_predicativeSound {M : QStruct} {P : PredReading} {R : RealReading}
    (hs : predicativeSound M (Style.of P R)) {a : Ty} (k : Nat) (g : M.den a → Bool) :
    ¬ ¬ ∃ f : M.den (.fn1 a k), ∀ x, M.ap1 f x = g x := fun hn => by
  have h : (!(M.A (.fn1 a k) fun f => !(M.A a fun x =>
      !(!(!((boolFormula g x).evalS M) || M.ap1 f x) || !(!(M.ap1 f x) || (boolFormula g x).evalS M))))) =
      true :=
    hs _ (comprehension1 (S := Sys.predicative (Style.of P R)) (k := k) (boolFormula g)
      (adm1_boolFormula P R k g))
  have hall : (M.A (.fn1 a k) fun f => !(M.A a fun x =>
      !(!(!((boolFormula g x).evalS M) || M.ap1 f x) || !(!(M.ap1 f x) || (boolFormula g x).evalS M)))) =
      true :=
    (M.hA _ _).mpr fun f => by
      cases hin : M.A a (fun x =>
          !(!(!((boolFormula g x).evalS M) || M.ap1 f x) || !(!(M.ap1 f x) || (boolFormula g x).evalS M))) with
      | false => rfl
      | true =>
        exact absurd ⟨f, fun x => (iffB_eq ((M.hA _ _).mp hin x)).trans (evalS_cond_verum M (g x))⟩ hn
  rw [hall] at h
  exact absurd h (by decide)

/-- The same for functions of two arguments (comprehension at `boolFormula2 g`). -/
theorem represented2_of_predicativeSound {M : QStruct} {P : PredReading} {R : RealReading}
    (hs : predicativeSound M (Style.of P R)) {a b : Ty} (k : Nat) (g : M.den a → M.den b → Bool) :
    ¬ ¬ ∃ f : M.den (.fn2 a b k), ∀ x y, M.ap2 f x y = g x y := fun hn => by
  have h : (!(M.A (.fn2 a b k) fun f => !(M.A a fun x => M.A b fun y =>
      !(!(!((boolFormula2 g x y).evalS M) || M.ap2 f x y) ||
        !(!(M.ap2 f x y) || (boolFormula2 g x y).evalS M))))) = true :=
    hs _ (comprehension2 (S := Sys.predicative (Style.of P R)) (k := k) (boolFormula2 g)
      (adm2_boolFormula P R k g))
  have hall : (M.A (.fn2 a b k) fun f => !(M.A a fun x => M.A b fun y =>
      !(!(!((boolFormula2 g x y).evalS M) || M.ap2 f x y) ||
        !(!(M.ap2 f x y) || (boolFormula2 g x y).evalS M)))) = true :=
    (M.hA _ _).mpr fun f => by
      cases hin : M.A a (fun x => M.A b fun y =>
          !(!(!((boolFormula2 g x y).evalS M) || M.ap2 f x y) ||
            !(!(M.ap2 f x y) || (boolFormula2 g x y).evalS M))) with
      | false => rfl
      | true =>
        exact absurd ⟨f, fun x y => (iffB_eq ((M.hA _ _).mp ((M.hA _ _).mp hin x) y)).trans
          (evalS_cond_verum M (g x y))⟩ hn
  rw [hall] at h
  exact absurd h (by decide)

/-- If the predicative fragment of one of the four styles is sound in M at its own variables, every
    instance of ✱12·1 is true in M. -/
theorem evalS_red1_of_predicativeSound {M : QStruct} {P : PredReading} {R : RealReading}
    (hs : predicativeSound M (Style.of P R)) {a : Ty} (φ : M.den a → QF M.den) :
    (ex (τ := Ty.pred1 a) fun f => fiff φ fun x => .app1 f x).evalS M = true := by
  show (!(M.A (Ty.pred1 a) fun f => !(M.A a fun x =>
      !(!(!((φ x).evalS M) || M.ap1 f x) || !(!(M.ap1 f x) || (φ x).evalS M))))) = true
  cases hA : M.A (Ty.pred1 a) (fun f => !(M.A a fun x =>
      !(!(!((φ x).evalS M) || M.ap1 f x) || !(!(M.ap1 f x) || (φ x).evalS M)))) with
  | false => rfl
  | true =>
    refine absurd (fun ⟨f, hf⟩ => ?_) (represented_of_predicativeSound hs 0 fun x => (φ x).evalS M)
    have h1 := (M.hA _ _).mp hA f
    have hin : M.A a (fun x =>
        !(!(!((φ x).evalS M) || M.ap1 f x) || !(!(M.ap1 f x) || (φ x).evalS M))) = true :=
      (M.hA _ _).mpr fun x => iffB_of_eq (hf x)
    rw [hin] at h1
    exact absurd h1 (by decide)

/-- If the predicative fragment of one of the four styles is sound in M at its own variables, every
    instance of ✱12·11 is true in M. -/
theorem evalS_red2_of_predicativeSound {M : QStruct} {P : PredReading} {R : RealReading}
    (hs : predicativeSound M (Style.of P R)) {a b : Ty} (φ : M.den a → M.den b → QF M.den) :
    (ex (τ := Ty.pred2 a b) fun f => .all fun x => .all fun y => iff (φ x y) (.app2 f x y)).evalS M =
      true := by
  show (!(M.A (Ty.pred2 a b) fun f => !(M.A a fun x => M.A b fun y =>
      !(!(!((φ x y).evalS M) || M.ap2 f x y) || !(!(M.ap2 f x y) || (φ x y).evalS M))))) = true
  cases hA : M.A (Ty.pred2 a b) (fun f => !(M.A a fun x => M.A b fun y =>
      !(!(!((φ x y).evalS M) || M.ap2 f x y) || !(!(M.ap2 f x y) || (φ x y).evalS M)))) with
  | false => rfl
  | true =>
    refine absurd (fun ⟨f, hf⟩ => ?_) (represented2_of_predicativeSound hs 0 fun x y => (φ x y).evalS M)
    have h1 := (M.hA _ _).mp hA f
    have hin : M.A a (fun x => M.A b fun y =>
        !(!(!((φ x y).evalS M) || M.ap2 f x y) || !(!(M.ap2 f x y) || (φ x y).evalS M))) = true :=
      (M.hA _ _).mpr fun x => (M.hA _ _).mpr fun y => iffB_of_eq (hf x y)
    rw [hin] at h1
    exact absurd h1 (by decide)

/-- Soundness in a `QStruct` at its own variables, for every system, given that the rules the system
    enables are true there: the cases of `qsound_base`, with comprehension and ✱12·1, ✱12·11 taken from
    the hypotheses. -/
theorem qsound_struct (M : QStruct) {S : Sys M.den}
    (hc1 : ∀ {a : Ty} {k : Nat} (ψ : M.den a → QF M.den), S.compr = true → S.style.adm1 k ψ →
      (ex (τ := .fn1 a k) fun f => fiff ψ fun x => .app1 f x).evalS M = true)
    (hc2 : ∀ {a b : Ty} {k : Nat} (ψ : M.den a → M.den b → QF M.den), S.compr = true → S.style.adm2 k ψ →
      (ex (τ := .fn2 a b k) fun f => .all fun x => .all fun y => iff (ψ x y) (.app2 f x y)).evalS M = true)
    (hr1 : ∀ {a : Ty} (φ : M.den a → QF M.den), S.red = true →
      (ex (τ := Ty.pred1 a) fun f => fiff φ fun x => .app1 f x).evalS M = true)
    (hr2 : ∀ {a b : Ty} (φ : M.den a → M.den b → QF M.den), S.red = true →
      (ex (τ := Ty.pred2 a b) fun f => .all fun x => .all fun y => iff (φ x y) (.app2 f x y)).evalS M = true)
    {p : QF M.den} (h : QThm S p) : p.evalS M = true := by
  induction h with
  | @mp p q _ _ ih1 ih2 =>
    have h2 : (!(p.evalS M) || q.evalS M) = true := ih2
    rw [ih1] at h2; exact h2
  | taut p =>
    show (!(p.evalS M || p.evalS M) || p.evalS M) = true
    cases p.evalS M <;> rfl
  | add p q =>
    show (!(q.evalS M) || (p.evalS M || q.evalS M)) = true
    cases p.evalS M <;> cases q.evalS M <;> rfl
  | perm p q =>
    show (!(p.evalS M || q.evalS M) || (q.evalS M || p.evalS M)) = true
    cases p.evalS M <;> cases q.evalS M <;> rfl
  | assoc p q r =>
    show (!(p.evalS M || (q.evalS M || r.evalS M)) || (q.evalS M || (p.evalS M || r.evalS M))) = true
    cases p.evalS M <;> cases q.evalS M <;> cases r.evalS M <;> rfl
  | sum p q r =>
    show (!(!(q.evalS M) || r.evalS M) || (!(p.evalS M || q.evalS M) || (p.evalS M || r.evalS M))) = true
    cases p.evalS M <;> cases q.evalS M <;> cases r.evalS M <;> rfl
  | @inst τ φ y =>
    show (!(M.A τ fun d => (φ d).evalS M) || (φ y).evalS M) = true
    cases hA : M.A τ (fun d => (φ d).evalS M) with
    | false => rfl
    | true => rw [(M.hA _ _).mp hA y]; rfl
  | gen _ ih => exact (M.hA _ _).mpr ih
  | @distrib τ p φ =>
    show (!(M.A τ fun d => p.evalS M || (φ d).evalS M) || (p.evalS M || M.A τ fun d => (φ d).evalS M)) = true
    cases p.evalS M with
    | true =>
      show (!(M.A τ fun d => true || (φ d).evalS M) || true) = true
      cases M.A τ (fun d => true || (φ d).evalS M) <;> rfl
    | false =>
      show (!(M.A τ fun d => (φ d).evalS M) || M.A τ fun d => (φ d).evalS M) = true
      cases M.A τ (fun d => (φ d).evalS M) <;> rfl
  | compr1 hS ψ hψ => exact hc1 ψ hS hψ
  | compr2 hS ψ hψ => exact hc2 ψ hS hψ
  | red1 hS φ => exact hr1 φ hS
  | red2 hS φ => exact hr2 φ hS

/-- If the predicative fragment of one of the four styles is sound in a `QStruct` M at its own
    variables, so is every system of that style, with or without comprehension and with or without ✱12·1,
    ✱12·11; in particular the full system (`Sys.full`). So no `QStruct` at its own variables shows that
    something is a theorem of that style's system with ✱12·1 and not of its system with comprehension alone. -/
theorem qsound_of_predicativeSound {M : QStruct} {P : PredReading} {R : RealReading}
    (hs : predicativeSound M (Style.of P R)) {c r : Bool} {p : QF M.den}
    (h : QThm (V := M.den) ⟨c, r, Style.of P R⟩ p) : p.evalS M = true :=
  qsound_struct M (S := ⟨c, r, Style.of P R⟩)
    (fun ψ _ hψ => hs _ (comprehension1 (S := Sys.predicative (Style.of P R)) ψ hψ))
    (fun ψ _ hψ => hs _ (comprehension2 (S := Sys.predicative (Style.of P R)) ψ hψ))
    (fun φ _ => evalS_red1_of_predicativeSound hs φ) (fun φ _ => evalS_red2_of_predicativeSound hs φ) h

/-- The argument of 2.1.0's pages, as a theorem: a `QStruct` in which no predicative function of
    individuals has the truth table of some Boolean function g of individuals is not a structure in which
    the system with comprehension and without ✱12·1, ✱12·11 of one of the four styles is sound at its own
    variables. -/
theorem not_predicativeSound_of_omits (M : QStruct) (P : PredReading) (R : RealReading)
    (g : M.den .ind → Bool) (hg : ¬ ∃ f : M.den (Ty.pred1 .ind), ∀ x, M.ap1 f x = g x) :
    ¬ predicativeSound M (Style.of P R) :=
  fun hs => represented_of_predicativeSound hs 0 g hg

/-- `ordStruct` (PM/Models/Finite.lean), whose predicative functions of individuals are the two constants,
    is not a structure in which the system with comprehension and without ✱12·1, ✱12·11 of any of the
    four styles is sound at its own variables: no constant agrees with the identity of the two
    individuals. With `qsound_base` and `not_qthm_ident_nonpred_without_red`, `ordStruct` validates the
    base system and neither the system with comprehension alone nor any system with ✱12·1. -/
theorem not_predicativeSound_ordStruct (P : PredReading) (R : RealReading) :
    ¬ predicativeSound ordStruct (Style.of P R) :=
  not_predicativeSound_of_omits ordStruct P R (fun x => x) fun ⟨_, hf⟩ =>
    Bool.noConfusion ((hf true).symm.trans (hf false))

end PM

import PM.WithoutRed.AppendixB.Grammar
/-!
  Working in the systems of PM/WithoutRed/AppendixB/Grammar.lean: the tautologies of ✱1 to ✱5, and proofs from a hypothesis.

  `impI` is the deduction theorem: if q follows from A and p, then `p . ⊃ . q` follows from A. A free variable of p is given before the
  proof starts, so ✱10·11 is never used for it. With it the rules for `∼`, `∨`, `.`, `≡` and the quantifiers are those of ordinary reasoning.
-/
namespace PM
namespace AppendixB
variable {V : Vars} {A B : BF V → Prop} {p q r e : BF V}

theorem BThm.sub (h : ∀ {p}, A p → B p) {p : BF V} (k : BThm A p) : BThm B p := by
  induction k with
  | ax h1 => exact .ax (h h1)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | taut p => exact .taut p
  | add p q => exact .add p q
  | perm p q => exact .perm p q
  | assoc p q r => exact .assoc p q r
  | sum p q r => exact .sum p q r
  | inst φ y => exact .inst φ y
  | gen _ ih => exact .gen ih
  | distrib p φ => exact .distrib p φ
/-- What follows if every formula of A does. -/
theorem BThm.cut (h : ∀ {p}, A p → BThm B p) {p : BF V} (k : BThm A p) : BThm B p := by
  induction k with
  | ax h1 => exact h h1
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | taut p => exact .taut p
  | add p q => exact .add p q
  | perm p q => exact .perm p q
  | assoc p q r => exact .assoc p q r
  | sum p q r => exact .sum p q r
  | inst φ y => exact .inst φ y
  | gen _ ih => exact .gen ih
  | distrib p φ => exact .distrib p φ

/-- Formulas for the letters of a formula of ✱1 to ✱5. -/
@[reducible] def lift5 (p q r s : BF V) : F → BF V
  | .var x => if x = "q" then q else if x = "r" then r else if x = "s" then s else p
  | .neg f => .neg (lift5 p q r s f)
  | .or f g => .or (lift5 p q r s f) (lift5 p q r s g)
theorem lift_thm (p q r s : BF V) {f : F} (h : Thm f) : BThm A (lift5 p q r s f) := by
  induction h with
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | taut p => exact .taut _
  | add p q => exact .add _ _
  | perm p q => exact .perm _ _
  | assoc p q r => exact .assoc _ _ _
  | sum p q r => exact .sum _ _ _
/-- Every tautology of ✱1 to ✱5 holds, with any formulas for its letters. -/
theorem tau (f : F) (h : f.isTaut = true) (p q r s : BF V) : BThm A (lift5 p q r s f) := lift_thm p q r s (complete f h)

/-- The formulas A, and e. -/
def Add (A : BF V → Prop) (e : BF V) : BF V → Prop := fun p => A p ∨ p = e
theorem hyp : BThm (Add A e) e := .ax (.inr rfl)
theorem wk (h : BThm A p) : BThm (Add A e) p := h.sub .inl
private theorem k1 (p q : BF V) : BThm A (imp p (imp q p)) := tau (F.imp (.var "p") (F.imp (.var "q") (.var "p"))) rfl p q p p
private theorem s1 (p q r : BF V) : BThm A (imp (imp p (imp q r)) (imp (imp p q) (imp p r))) :=
  tau (F.imp (F.imp (.var "p") (F.imp (.var "q") (.var "r"))) (F.imp (F.imp (.var "p") (.var "q")) (F.imp (.var "p") (.var "r")))) rfl
    p q r p
private theorem rfl1 (p : BF V) : BThm A (imp p p) := tau (F.imp (.var "p") (.var "p")) rfl p p p p
/-- The deduction theorem. -/
theorem impI (h : BThm (Add A e) p) : BThm A (imp e p) := by
  induction h with
  | ax h => exact match h with
    | .inl h => .mp (.ax h) (k1 _ _)
    | .inr h => h ▸ rfl1 _
  | mp _ _ ih1 ih2 => exact .mp ih1 (.mp ih2 (s1 _ _ _))
  | taut p => exact .mp (.taut p) (k1 _ _)
  | add p q => exact .mp (.add p q) (k1 _ _)
  | perm p q => exact .mp (.perm p q) (k1 _ _)
  | assoc p q r => exact .mp (.assoc p q r) (k1 _ _)
  | sum p q r => exact .mp (.sum p q r) (k1 _ _)
  | inst φ y => exact .mp (.inst φ y) (k1 _ _)
  | gen _ ih => exact .mp (.gen ih) (.distrib _ _)
  | distrib p φ => exact .mp (.distrib p φ) (k1 _ _)

theorem allE {a : STy} {o : Ord a} {φ : V a o → BF V} (h : BThm A (.all φ)) (y : V a o) : BThm A (φ y) := .mp h (.inst φ y)
theorem all2E {a b : STy} {o : Ord a} {u : Ord b} {φ : V a o → V b u → BF V} (h : BThm A (.all fun x => .all fun y => φ x y))
    (x : V a o) (y : V b u) : BThm A (φ x y) := allE (φ := φ x) (allE (φ := fun x => .all fun y => φ x y) h x) y
theorem andI (h : BThm A p) (k : BThm A q) : BThm A (and p q) :=
  .mp k (.mp h (tau (F.imp (.var "p") (F.imp (.var "q") (F.and (.var "p") (.var "q")))) rfl p q p p))
theorem andL (h : BThm A (and p q)) : BThm A p := .mp h (tau (F.imp (F.and (.var "p") (.var "q")) (.var "p")) rfl p q p p)
theorem andR (h : BThm A (and p q)) : BThm A q := .mp h (tau (F.imp (F.and (.var "p") (.var "q")) (.var "q")) rfl p q p p)
theorem orL (h : BThm A p) : BThm A (.or p q) := .mp h (tau (F.imp (.var "p") (.or (.var "p") (.var "q"))) rfl p q p p)
theorem orR (h : BThm A q) : BThm A (.or p q) := .mp h (.add p q)
theorem orE (h : BThm A (.or p q)) (k : BThm (Add A p) r) (l : BThm (Add A q) r) : BThm A r :=
  .mp h (.mp (impI l) (.mp (impI k) (tau (F.imp (F.imp (.var "p") (.var "r")) (F.imp (F.imp (.var "q") (.var "r"))
    (F.imp (.or (.var "p") (.var "q")) (.var "r")))) rfl p q r p)))
theorem iffI (h : BThm (Add A p) q) (k : BThm (Add A q) p) : BThm A (iff p q) := andI (impI h) (impI k)
theorem iffL (h : BThm A (iff p q)) (k : BThm A p) : BThm A q := .mp k (andL h)
theorem iffR (h : BThm A (iff p q)) (k : BThm A q) : BThm A p := .mp k (andR h)
theorem iffRfl (p : BF V) : BThm A (iff p p) := iffI hyp hyp
theorem iffSymm (h : BThm A (iff p q)) : BThm A (iff q p) := andI (andR h) (andL h)
theorem iffTrans (h : BThm A (iff p q)) (k : BThm A (iff q r)) : BThm A (iff p r) :=
  iffI (iffL (wk k) (iffL (wk h) hyp)) (iffR (wk h) (iffR (wk k) hyp))
/-- Two contradictory formulas give any. -/
theorem absurd' (h : BThm A p) (k : BThm A (.neg p)) : BThm A q :=
  .mp k (.mp h (tau (F.imp (.var "p") (F.imp (.neg (.var "p")) (.var "q"))) rfl p q p p))
theorem negI (h : BThm (Add A p) (.neg p)) : BThm A (.neg p) :=
  .mp (impI h) (tau (F.imp (F.imp (.var "p") (.neg (.var "p"))) (.neg (.var "p"))) rfl p p p p)
theorem exI {a : STy} {o : Ord a} {φ : V a o → BF V} (y : V a o) (h : BThm A (φ y)) : BThm A (ex φ) :=
  negI (absurd' (wk h) (allE hyp y))
theorem exE {a : STy} {o : Ord a} {φ : V a o → BF V} (h : BThm A (ex φ)) (k : ∀ y, BThm (Add A (φ y)) r) : BThm A r :=
  .mp h (.mp (impI (.gen fun y => .mp (hyp (e := .neg r)) (wk (.mp (impI (k y))
      (tau (F.imp (F.imp (.var "p") (.var "q")) (F.imp (.neg (.var "q")) (.neg (.var "p")))) rfl (φ y) r r r)))))
    (tau (F.imp (F.imp (.neg (.var "p")) (.var "q")) (F.imp (.neg (.var "q")) (.var "p"))) rfl r (.all fun y => .neg (φ y)) r r))

/-- `allL` for one of its orders. -/
inductive At {a : STy} (o : Ord a) : Ord a → List (Ord a) → Prop where
  | here (L : List (Ord a)) : At o o L
  | there {u w : Ord a} {L : List (Ord a)} : At o u L → At o w (u :: L)
theorem allL_at {a : STy} {φ : Any V a → BF V} {o u : Ord a} {L : List (Ord a)} (i : At o u L) (h : BThm A (allL u L φ))
    (x : V a o) : BThm A (φ ⟨o, x⟩) := by
  induction i with
  | here L => cases L with
    | nil => exact allE h x
    | cons _ _ => exact allE (andL h) x
  | there _ ih => exact ih (andR h)
end AppendixB
end PM

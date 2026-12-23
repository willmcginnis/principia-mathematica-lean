import PM.WithoutRed.AppendixB.Grammar
/-!
  Working in the systems of PM/WithoutRed/AppendixB/Grammar.lean: the tautologies of ✱1 to ✱5, proofs from a hypothesis, and signs.

  `impI` is the deduction theorem: if q follows from A and p, then `p . ⊃ . q` follows from A. A free variable of p is given before the
  proof starts, so ✱10·11 is never used for it. With it the rules for `∼`, `∨`, `.`, `≡` and the quantifiers are those of ordinary
  reasoning. `putS`, `exS`: a sign of order n may be put for a variable of that order, in what holds of every function and as an instance of
  what holds of some.
-/
namespace PM
namespace AppendixB
variable {V : Vars} {E : Prop} {A B : BF V → Prop} {p q r e : BF V}

/-- What follows if every formula of A does. -/
theorem BThm.cut (h : ∀ {p}, A p → BThm E B p) {p : BF V} (k : BThm E A p) : BThm E B p := by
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
  | conv1 h v t => exact .conv1 h v t
  | conv2 h v t s => exact .conv2 h v t s
  | ext1 h p P Q hψ v _ ih => exact .ext1 h p P Q hψ v ih
  | ext2 h p P Q hψ v _ ih => exact .ext2 h p P Q hψ v ih
theorem BThm.sub (h : ∀ {p}, A p → B p) {p : BF V} (k : BThm E A p) : BThm E B p := k.cut fun a => .ax (h a)

/-- Formulas for the letters of a formula of ✱1 to ✱5. -/
@[reducible] def lift5 (p q r s : BF V) : F → BF V
  | .var x => if x = "q" then q else if x = "r" then r else if x = "s" then s else p
  | .neg f => .neg (lift5 p q r s f)
  | .or f g => .or (lift5 p q r s f) (lift5 p q r s g)
theorem lift_thm (p q r s : BF V) {f : F} (h : Thm f) : BThm E A (lift5 p q r s f) := by
  induction h with
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | taut p => exact .taut _
  | add p q => exact .add _ _
  | perm p q => exact .perm _ _
  | assoc p q r => exact .assoc _ _ _
  | sum p q r => exact .sum _ _ _
/-- Every tautology of ✱1 to ✱5 holds, with any formulas for its letters. -/
theorem tau (f : F) (h : f.isTaut = true) (p q r s : BF V) : BThm E A (lift5 p q r s f) := lift_thm p q r s (complete f h)

/-- The formulas A, and e. -/
def Add (A : BF V → Prop) (e : BF V) : BF V → Prop := fun p => A p ∨ p = e
theorem hyp : BThm E (Add A e) e := .ax (.inr rfl)
theorem wk (h : BThm E A p) : BThm E (Add A e) p := h.sub .inl
private theorem k1 (p q : BF V) : BThm E A (imp p (imp q p)) := tau (F.imp (.var "p") (F.imp (.var "q") (.var "p"))) rfl p q p p
private theorem s1 (p q r : BF V) : BThm E A (imp (imp p (imp q r)) (imp (imp p q) (imp p r))) :=
  tau (F.imp (F.imp (.var "p") (F.imp (.var "q") (.var "r"))) (F.imp (F.imp (.var "p") (.var "q")) (F.imp (.var "p") (.var "r")))) rfl
    p q r p
private theorem cur (p q r : BF V) : BThm E A (imp (imp (and p q) r) (imp p (imp q r))) :=
  tau (F.imp (F.imp (F.and (.var "p") (.var "q")) (.var "r")) (F.imp (.var "p") (F.imp (.var "q") (.var "r")))) rfl p q r p
private theorem unc (p q r : BF V) : BThm E A (imp (imp p (imp q r)) (imp (and p q) r)) :=
  tau (F.imp (F.imp (.var "p") (F.imp (.var "q") (.var "r"))) (F.imp (F.and (.var "p") (.var "q")) (.var "r"))) rfl p q r p
theorem rfl1 (p : BF V) : BThm E A (imp p p) := tau (F.imp (.var "p") (.var "p")) rfl p p p p
/-- The deduction theorem. -/
theorem impI (h : BThm E (Add A e) p) : BThm E A (imp e p) := by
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
  | conv1 h v t => exact .mp (.conv1 h v t) (k1 _ _)
  | conv2 h v t s => exact .mp (.conv2 h v t s) (k1 _ _)
  | ext1 h p P Q hψ v _ ih => exact .mp (.ext1 h (and e p) P Q hψ v fun o => .mp (ih o) (unc _ _ _)) (cur _ _ _)
  | ext2 h p P Q hψ v _ ih => exact .mp (.ext2 h (and e p) P Q hψ v fun o u => .mp (ih o u) (unc _ _ _)) (cur _ _ _)

theorem allE {a : STy} {o : Ord a} {φ : V a o → BF V} (h : BThm E A (.all o φ)) (y : V a o) : BThm E A (φ y) := .mp h (.inst φ y)
theorem all2E {a b : STy} {o : Ord a} {u : Ord b} {φ : V a o → V b u → BF V} (h : BThm E A (.all o fun x => .all u fun y => φ x y))
    (x : V a o) (y : V b u) : BThm E A (φ x y) := allE (φ := φ x) (allE (φ := fun x => .all u fun y => φ x y) h x) y
theorem andI (h : BThm E A p) (k : BThm E A q) : BThm E A (and p q) :=
  .mp k (.mp h (tau (F.imp (.var "p") (F.imp (.var "q") (F.and (.var "p") (.var "q")))) rfl p q p p))
theorem andL (h : BThm E A (and p q)) : BThm E A p := .mp h (tau (F.imp (F.and (.var "p") (.var "q")) (.var "p")) rfl p q p p)
theorem andR (h : BThm E A (and p q)) : BThm E A q := .mp h (tau (F.imp (F.and (.var "p") (.var "q")) (.var "q")) rfl p q p p)
theorem orL (h : BThm E A p) : BThm E A (.or p q) := .mp h (tau (F.imp (.var "p") (.or (.var "p") (.var "q"))) rfl p q p p)
theorem orR (h : BThm E A q) : BThm E A (.or p q) := .mp h (.add p q)
theorem orE (h : BThm E A (.or p q)) (k : BThm E (Add A p) r) (l : BThm E (Add A q) r) : BThm E A r :=
  .mp h (.mp (impI l) (.mp (impI k) (tau (F.imp (F.imp (.var "p") (.var "r")) (F.imp (F.imp (.var "q") (.var "r"))
    (F.imp (.or (.var "p") (.var "q")) (.var "r")))) rfl p q r p)))
theorem iffI (h : BThm E (Add A p) q) (k : BThm E (Add A q) p) : BThm E A (iff p q) := andI (impI h) (impI k)
theorem iffL (h : BThm E A (iff p q)) (k : BThm E A p) : BThm E A q := .mp k (andL h)
theorem iffR (h : BThm E A (iff p q)) (k : BThm E A q) : BThm E A p := .mp k (andR h)
theorem iffRfl (p : BF V) : BThm E A (iff p p) := iffI hyp hyp
theorem iffSymm (h : BThm E A (iff p q)) : BThm E A (iff q p) := andI (andR h) (andL h)
theorem iffTrans (h : BThm E A (iff p q)) (k : BThm E A (iff q r)) : BThm E A (iff p r) :=
  iffI (iffL (wk k) (iffL (wk h) hyp)) (iffR (wk h) (iffR (wk k) hyp))
/-- Two formulas that both hold are equivalent. -/
theorem iffOf (h : BThm E A p) (k : BThm E A q) : BThm E A (iff p q) := iffI (wk k) (wk h)
/-- Two contradictory formulas give any. -/
theorem absurd' (h : BThm E A p) (k : BThm E A (.neg p)) : BThm E A q :=
  .mp k (.mp h (tau (F.imp (.var "p") (F.imp (.neg (.var "p")) (.var "q"))) rfl p q p p))
theorem negI (h : BThm E (Add A p) (.neg p)) : BThm E A (.neg p) :=
  .mp (impI h) (tau (F.imp (F.imp (.var "p") (.neg (.var "p"))) (.neg (.var "p"))) rfl p p p p)
theorem negneg (h : BThm E A (.neg (.neg p))) : BThm E A p := .mp h (tau (F.imp (.neg (.neg (.var "p"))) (.var "p")) rfl p p p p)
theorem transp (h : BThm E A (imp (.neg p) (.neg q))) : BThm E A (imp q p) :=
  .mp h (tau (F.imp (F.imp (.neg (.var "p")) (.neg (.var "q"))) (F.imp (.var "q") (.var "p"))) rfl p q p p)
theorem exI {a : STy} {o : Ord a} {φ : V a o → BF V} (y : V a o) (h : BThm E A (φ y)) : BThm E A (ex o φ) :=
  negI (absurd' (wk h) (allE hyp y))
theorem exE {a : STy} {o : Ord a} {φ : V a o → BF V} (h : BThm E A (ex o φ)) (k : ∀ y, BThm E (Add A (φ y)) r) : BThm E A r :=
  .mp h (.mp (impI (.gen fun y => .mp (hyp (e := .neg r)) (wk (.mp (impI (k y))
      (tau (F.imp (F.imp (.var "p") (.var "q")) (F.imp (.neg (.var "q")) (.neg (.var "p")))) rfl (φ y) r r r)))))
    (tau (F.imp (F.imp (.neg (.var "p")) (.var "q")) (F.imp (.neg (.var "q")) (.var "p"))) rfl r (.all o fun y => .neg (φ y)) r r))

/-! ## Signs -/
section
variable {Γ Δ : List STy} {a b : STy} {M : Nat}
/-- What holds of every function of the order k + 1 holds of a sign of that order. -/
theorem putS {s k : Nat} (hC : ∀ {p}, Compr s p → BThm E A p) {φ : TEnv V (a :: Γ) → BF V} (v : Env V Γ)
    {ψ : TEnv V (.fn1 a :: Δ) → BF V} (w : TEnv V Δ) (hφ : Wr (k + 1 + s) φ) (hv : v.le (k + 1)) (hψ : Wr M ψ)
    (h : BThm E A (.all (a := .fn1 a) k fun f => ψ (.var k f, w))) : BThm E A (ψ (.abs1 fun o x => φ (.var o x, v.tm), w)) :=
  .mp h (hC (.one k v w hφ hv hψ))
/-- What holds of such a sign holds of some function of the order k + 1. -/
theorem exS {s k : Nat} (hC : ∀ {p}, Compr s p → BThm E A p) {φ : TEnv V (a :: Γ) → BF V} (v : Env V Γ)
    {ψ : TEnv V (.fn1 a :: Δ) → BF V} (w : TEnv V Δ) (hφ : Wr (k + 1 + s) φ) (hv : v.le (k + 1)) (hψ : Wr M ψ)
    (h : BThm E A (ψ (.abs1 fun o x => φ (.var o x, v.tm), w))) : BThm E A (ex (a := .fn1 a) k fun f => ψ (.var k f, w)) :=
  negI (absurd' (wk h) (.mp hyp (wk (hC (.one k v w hφ hv hψ.neg)))))
theorem exS2 {s k : Nat} (hC : ∀ {p}, Compr s p → BThm E A p) {φ : TEnv V (a :: b :: Γ) → BF V} (v : Env V Γ)
    {ψ : TEnv V (.fn2 a b :: Δ) → BF V} (w : TEnv V Δ) (hφ : Wr (k + 1 + s) φ) (hv : v.le (k + 1)) (hψ : Wr M ψ)
    (h : BThm E A (ψ (.abs2 fun o x u y => φ (.var o x, .var u y, v.tm), w))) :
    BThm E A (ex (a := .fn2 a b) k fun f => ψ (.var k f, w)) :=
  negI (absurd' (wk h) (.mp hyp (wk (hC (.two k v w hφ hv hψ.neg)))))
/-- Extensionality for P and Q that have the same values for the arguments of every order, without a hypothesis. -/
theorem extE (h : E) (P Q : Tm V (.fn1 a)) {ψ : TEnv V (.fn1 a :: Γ) → BF V} (hψ : Wr M ψ) (v : TEnv V Γ)
    (k : ∀ o, BThm E A (.all o fun x => iff (.app1 P (.var o x)) (.app1 Q (.var o x)))) : BThm E A (imp (ψ (P, v)) (ψ (Q, v))) :=
  .mp (rfl1 (ψ (P, v))) (.ext1 h _ P Q hψ v fun o => .mp (k o) (k1 _ _))
/-- For functions of individuals extensionality is a formula: `φx ≡ₓ ψx . ⊃ . f(φẑ) ⊃ f(ψẑ)`, f being any formula written out. -/
theorem ext_ind (h : E) (P Q : Tm V (.fn1 .ind)) {ψ : TEnv V (.fn1 .ind :: Γ) → BF V} (hψ : Wr M ψ) (v : TEnv V Γ) :
    BThm E A (imp (.all (a := .ind) () fun x => iff (.app1 P (.var () x)) (.app1 Q (.var () x))) (imp (ψ (P, v)) (ψ (Q, v)))) :=
  .ext1 h _ P Q hψ v fun _ => rfl1 _
/-- And so for relations between individuals. -/
theorem ext_ind2 (h : E) (P Q : Tm V (.fn2 .ind .ind)) {ψ : TEnv V (.fn2 .ind .ind :: Γ) → BF V} (hψ : Wr M ψ) (v : TEnv V Γ) :
    BThm E A (imp (.all (a := .ind) () fun x => .all (a := .ind) () fun y => iff (.app2 P (.var () x) (.var () y))
      (.app2 Q (.var () x) (.var () y))) (imp (ψ (P, v)) (ψ (Q, v)))) :=
  .ext2 h _ P Q hψ v fun _ _ => rfl1 _
end
end AppendixB
end PM

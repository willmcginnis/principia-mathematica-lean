import PM.Complete
/-!
  A small system with the grammar of types that Gödel, Hazen and Landini find in Appendix B of the second edition (1925): a function
  of functions takes arguments of every order.

  The source for that grammar is Bernard Linsky, The Evolution of Principia Mathematica (2011), pp. 158 to 160. He quotes Gödel
  (1944): "any propositional function can take as an argument any function of appropriate type, whose extension is defined (no matter
  what order of quantifiers is used in the definition of this extension)" (p. 159). And Hazen (2004): "There is a BMT type i of
  individuals. For every non-individual type t . . . and every positive integer n, there is a BMT-type t/n of propositional functions
  (or propositions) of level n and simple type t", with the rule that F[a₁, …, aₙ] is a formula if the simple types fit (pp. 159, 160).
  We have not read the works of Hazen, Davoren and Landini on this grammar themselves. The systems here are ours, made after those
  quotations, and stand beside the types of PM/Quant.lean, which are those of the first edition.

  Types and orders. `STy` has the simple types: individuals, functions of one argument, and functions of two. A variable has a simple
  type and an order, and an individual has the order 0. `V (.fn1 a) k` are the variables for functions of the order k + 1 whose
  arguments are of the simple type a and of any order. In `.app1 f x` nothing is asked of the orders. That is the whole difference
  from PM/Quant.lean, where the order of the argument is a part of the type of the function.

  Theorems. `BThm A p`: p follows from the formulas A by ✱1·1 to ✱1·6, ✱10·1, ✱10·11 and ✱10·12, for variables of every type and
  order. What a system has besides is in A:
  - `Compr`, comprehension by orders. A formula determines a function of order n if its given variables are of order n at most and its
    apparent variables of lower order than n; the argument may be of any order. The function and the formula have the same values
    for arguments of all orders, as many as one likes at once (`allL`). `Compr 1` allows apparent variables of the order n too.
    `ComprOne` is `Compr 0` for arguments of one order at a time.
  - `Idn`, ✱13·101 for individuals, at formulas of every order.
  - `ExtLandini`, the principle of extensionality that Linsky reports from Landini (1996) (p. 166): functions of any two orders that have
    the same values for the arguments of some one order are interchangeable in every formula.
  - `ExtLow`, the same with one condition: that no variable of the formula is of higher order than those arguments. For functions of
    individuals the condition is empty.
  `Full` has `Compr 1`, `Idn` and `ExtLow`. The axiom of reducibility is in none of them.

  What is left out: propositional letters and variables for propositions; functions of three or more arguments; signs for functions or
  classes, x̂(φx), so that "η ∪ ι‘y ∈ μ" becomes "every ζ with the members of η, and y, is a μ"; the axiom of infinity.
-/
namespace PM
namespace AppendixB

set_option genInjectivity false in
/-- Simple types: individuals, and functions of one and of two arguments. -/
inductive STy where
  | ind : STy
  | fn1 : STy → STy
  | fn2 : STy → STy → STy
/-- The orders of a type: for functions k stands for the order k + 1, and individuals have one order. -/
@[reducible] def Ord : STy → Type
  | .ind => Unit
  | .fn1 _ => Nat
  | .fn2 _ _ => Nat
/-- The order as a number; it is 0 for individuals. -/
@[reducible] def lev : {a : STy} → Ord a → Nat
  | .ind, _ => 0
  | .fn1 _, k => k + 1
  | .fn2 _ _, k => k + 1
/-- Variables for each type and order. -/
abbrev Vars : Type 1 := (a : STy) → Ord a → Type

set_option genInjectivity false in
/-- Formulas. The argument of a function may be of any order. -/
inductive BF (V : Vars) where
  | app1 {a : STy} {k : Nat} {o : Ord a} : V (.fn1 a) k → V a o → BF V
  | app2 {a b : STy} {k : Nat} {o : Ord a} {u : Ord b} : V (.fn2 a b) k → V a o → V b u → BF V
  | neg : BF V → BF V
  | or : BF V → BF V → BF V
  | all {a : STy} {o : Ord a} : (V a o → BF V) → BF V

variable {V : Vars}
@[reducible] def imp (p q : BF V) : BF V := .or (.neg p) q                    -- ✱1·01
@[reducible] def and (p q : BF V) : BF V := .neg (.or (.neg p) (.neg q))      -- ✱3·01
@[reducible] def iff (p q : BF V) : BF V := and (imp p q) (imp q p)           -- ✱4·01
@[reducible] def ex {a : STy} {o : Ord a} (φ : V a o → BF V) : BF V := .neg (.all fun x => .neg (φ x))  -- ✱10·01

/-- What follows from the formulas A by the primitive propositions of ✱1 and ✱10. -/
inductive BThm (A : BF V → Prop) : BF V → Prop where
  | ax {p : BF V} : A p → BThm A p
  | mp {p q : BF V} : BThm A p → BThm A (imp p q) → BThm A q                       -- ✱1·1
  | taut (p : BF V) : BThm A (imp (.or p p) p)                                     -- ✱1·2
  | add (p q : BF V) : BThm A (imp q (.or p q))                                    -- ✱1·3
  | perm (p q : BF V) : BThm A (imp (.or p q) (.or q p))                           -- ✱1·4
  | assoc (p q r : BF V) : BThm A (imp (.or p (.or q r)) (.or q (.or p r)))        -- ✱1·5
  | sum (p q r : BF V) : BThm A (imp (imp q r) (imp (.or p q) (.or p r)))          -- ✱1·6
  | inst {a : STy} {o : Ord a} (φ : V a o → BF V) (y : V a o) : BThm A (imp (.all φ) (φ y))  -- ✱10·1
  | gen {a : STy} {o : Ord a} {φ : V a o → BF V} : (∀ y, BThm A (φ y)) → BThm A (.all φ)     -- ✱10·11
  | distrib {a : STy} {o : Ord a} (p : BF V) (φ : V a o → BF V) :
      BThm A (imp (.all fun x => .or p (φ x)) (.or p (.all φ)))                    -- ✱10·12

/-! ## Formulas written out -/
set_option genInjectivity false in
/-- A variable of the type a, of any order. -/
structure Any (V : Vars) (a : STy) where
  o : Ord a
  v : V a o
@[reducible] def ap1 {a : STy} (f : Any V (.fn1 a)) (x : Any V a) : BF V := .app1 (k := f.o) f.v x.v
@[reducible] def ap2 {a b : STy} (f : Any V (.fn2 a b)) (x : Any V a) (y : Any V b) : BF V := .app2 (k := f.o) f.v x.v y.v
/-- Variables for a list of types, each of any order. -/
@[reducible] def Env (V : Vars) : List STy → Type
  | [] => Unit
  | a :: Γ => Any V a × Env V Γ
set_option genInjectivity false in
/-- A place for a variable of the type a in the list. -/
inductive Plc : List STy → STy → Type where
  | z {a : STy} {Γ : List STy} : Plc (a :: Γ) a
  | s {a b : STy} {Γ : List STy} : Plc Γ a → Plc (b :: Γ) a
@[reducible] def Plc.get : {Γ : List STy} → {a : STy} → Plc Γ a → Env V Γ → Any V a
  | _, _, .z, v => v.1
  | _, _, .s i, v => Plc.get i v.2
/-- The variables are of order N at most. -/
def Env.le (N : Nat) : {Γ : List STy} → Env V Γ → Prop
  | [], _ => True
  | _ :: _, v => lev v.1.o ≤ N ∧ Env.le N v.2
/-- φ is a formula with places Γ in which every apparent variable is of order less than M. A place may be filled with a variable of
    any order. No clause compares variables. -/
inductive Wr (M : Nat) : {Γ : List STy} → (Env V Γ → BF V) → Prop where
  | app1 {Γ : List STy} {a : STy} (f : Plc Γ (.fn1 a)) (x : Plc Γ a) : Wr M fun v => ap1 (f.get v) (x.get v)
  | app2 {Γ : List STy} {a b : STy} (f : Plc Γ (.fn2 a b)) (x : Plc Γ a) (y : Plc Γ b) : Wr M fun v => ap2 (f.get v) (x.get v) (y.get v)
  | neg {Γ : List STy} {φ : Env V Γ → BF V} : Wr M φ → Wr M fun v => .neg (φ v)
  | or {Γ : List STy} {φ χ : Env V Γ → BF V} : Wr M φ → Wr M χ → Wr M fun v => .or (φ v) (χ v)
  | all {Γ : List STy} {a : STy} (o : Ord a) {φ : Env V (a :: Γ) → BF V} : lev o < M → Wr M φ →
      Wr M fun v => .all fun z : V a o => φ (⟨o, z⟩, v)
theorem Wr.mono {M M' : Nat} (hM : M ≤ M') {Γ : List STy} {φ : Env V Γ → BF V} (h : Wr M φ) : Wr M' φ := by
  induction h with
  | app1 f x => exact .app1 f x
  | app2 f x y => exact .app2 f x y
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all o h _ ih => exact .all o (Nat.lt_of_lt_of_le h hM) ih
theorem Wr.imp {M : Nat} {Γ : List STy} {φ χ : Env V Γ → BF V} (h : Wr M φ) (k : Wr M χ) : Wr M fun v => imp (φ v) (χ v) := h.neg.or k
theorem Wr.and {M : Nat} {Γ : List STy} {φ χ : Env V Γ → BF V} (h : Wr M φ) (k : Wr M χ) : Wr M fun v => and (φ v) (χ v) :=
  (h.neg.or k.neg).neg
theorem Wr.iff {M : Nat} {Γ : List STy} {φ χ : Env V Γ → BF V} (h : Wr M φ) (k : Wr M χ) : Wr M fun v => iff (φ v) (χ v) :=
  (h.imp k).and (k.imp h)
theorem Wr.ex {M : Nat} {Γ : List STy} {a : STy} (o : Ord a) {φ : Env V (a :: Γ) → BF V} (ho : lev o < M) (h : Wr M φ) :
    Wr M fun v => ex fun z : V a o => φ (⟨o, z⟩, v) := (Wr.all o ho h.neg).neg

/-! ## What a system may have besides -/
/-- `(x) . φx` for the x of the order o and of each order in the list. -/
@[reducible] def allL {a : STy} (o : Ord a) : List (Ord a) → (Any V a → BF V) → BF V
  | [], φ => .all fun x : V a o => φ ⟨o, x⟩
  | u :: L, φ => and (.all fun x : V a o => φ ⟨o, x⟩) (allL u L φ)
/-- Comprehension by orders: a formula ψ whose given variables v are of the order k + 1 at most, and whose apparent variables are of
    lower order than k + 1 + s, has the values of some function of the order k + 1, for arguments of any finite number of orders. -/
inductive Compr (s : Nat) : BF V → Prop where
  | one {a : STy} (k : Nat) {Γ : List STy} (ψ : Env V (a :: Γ) → BF V) (v : Env V Γ) (o : Ord a) (L : List (Ord a)) :
      Wr (k + 1 + s) ψ → v.le (k + 1) →
      Compr s (ex fun f : V (.fn1 a) k => allL o L fun x => iff (ψ (x, v)) (ap1 ⟨k, f⟩ x))
  | two {a b : STy} (k : Nat) {Γ : List STy} (ψ : Env V (a :: b :: Γ) → BF V) (v : Env V Γ) (o : Ord a) (L : List (Ord a)) (u : Ord b)
      (K : List (Ord b)) : Wr (k + 1 + s) ψ → v.le (k + 1) →
      Compr s (ex fun f : V (.fn2 a b) k => allL o L fun x => allL u K fun y => iff (ψ (x, y, v)) (ap2 ⟨k, f⟩ x y))
/-- The same for arguments of one order at a time, with apparent variables of lower order only. -/
inductive ComprOne : BF V → Prop where
  | one {a : STy} (k : Nat) {Γ : List STy} (ψ : Env V (a :: Γ) → BF V) (v : Env V Γ) (o : Ord a) : Wr (k + 1) ψ → v.le (k + 1) →
      ComprOne (ex fun f : V (.fn1 a) k => .all fun x : V a o => iff (ψ (⟨o, x⟩, v)) (.app1 f x))
  | two {a b : STy} (k : Nat) {Γ : List STy} (ψ : Env V (a :: b :: Γ) → BF V) (v : Env V Γ) (o : Ord a) (u : Ord b) :
      Wr (k + 1) ψ → v.le (k + 1) →
      ComprOne (ex fun f : V (.fn2 a b) k => .all fun x : V a o => .all fun y : V b u => iff (ψ (⟨o, x⟩, ⟨u, y⟩, v)) (.app2 f x y))
theorem ComprOne.compr {p : BF V} : ComprOne p → Compr 0 p
  | .one k ψ v o h hv => .one k ψ v o [] h hv
  | .two k ψ v o u h hv => .two k ψ v o [] u [] h hv
theorem Compr.zero {p : BF V} : Compr 0 p → Compr 1 p
  | .one k ψ v o L h hv => .one k ψ v o L (h.mono (Nat.le_succ _)) hv
  | .two k ψ v o L u K h hv => .two k ψ v o L u K (h.mono (Nat.le_succ _)) hv

/-- x = y for individuals (✱13·01), with functions of the first order. -/
abbrev ident (x y : V .ind ()) : BF V := .all fun φ : V (.fn1 .ind) 0 => imp (.app1 φ x) (.app1 φ y)
/-- ✱13·101 for individuals: `x = y . ⊃ . ψx ⊃ ψy` for every formula ψ written out, in variables of every order. -/
inductive Idn : BF V → Prop where
  | mk {Γ : List STy} {M : Nat} (ψ : Env V (.ind :: Γ) → BF V) (v : Env V Γ) (x y : V .ind ()) : Wr M ψ →
      Idn (imp (ident x y) (imp (ψ (⟨(), x⟩, v)) (ψ (⟨(), y⟩, v))))
/-- Extensionality in the form that Linsky reports from Landini (2011, p. 166): functions P and Q, of any two orders, that have the same
    values for the arguments of some one order, are interchangeable in every formula. -/
inductive ExtLandini : BF V → Prop where
  | one {a : STy} {k l : Nat} (o : Ord a) (P : V (.fn1 a) k) (Q : V (.fn1 a) l) {Γ : List STy} {M : Nat}
      (ψ : Env V (.fn1 a :: Γ) → BF V) (v : Env V Γ) : Wr M ψ →
      ExtLandini (imp (.all fun x : V a o => iff (.app1 P x) (.app1 Q x)) (imp (ψ (⟨k, P⟩, v)) (ψ (⟨l, Q⟩, v))))
  | two {a b : STy} {k l : Nat} (o : Ord a) (u : Ord b) (P : V (.fn2 a b) k) (Q : V (.fn2 a b) l) {Γ : List STy} {M : Nat}
      (ψ : Env V (.fn2 a b :: Γ) → BF V) (v : Env V Γ) : Wr M ψ →
      ExtLandini (imp (.all fun x : V a o => .all fun y : V b u => iff (.app2 P x y) (.app2 Q x y))
        (imp (ψ (⟨k, P⟩, v)) (ψ (⟨l, Q⟩, v))))
/-- The order o is N at least, or the type is that of individuals, which have one order. -/
@[reducible] def Top (N : Nat) : {a : STy} → Ord a → Prop
  | .ind, _ => True
  | .fn1 _, k => N ≤ k + 1
  | .fn2 _ _, k => N ≤ k + 1
/-- The same principle where no variable of the formula ψ(P, v), given or apparent, P and Q among them, is of higher order than the
    arguments x for which P and Q are compared; N is a bound for the orders of those variables. For functions of individuals N may be
    any number, so that for them this is all that `ExtLandini` has. -/
inductive ExtLow : BF V → Prop where
  | one {a : STy} {k l : Nat} (N : Nat) (o : Ord a) (P : V (.fn1 a) k) (Q : V (.fn1 a) l) {Γ : List STy}
      (ψ : Env V (.fn1 a :: Γ) → BF V) (v : Env V Γ) : Top N o → k + 1 ≤ N → l + 1 ≤ N → Wr (N + 1) ψ → v.le N →
      ExtLow (imp (.all fun x : V a o => iff (.app1 P x) (.app1 Q x)) (imp (ψ (⟨k, P⟩, v)) (ψ (⟨l, Q⟩, v))))
  | two {a b : STy} {k l : Nat} (N : Nat) (o : Ord a) (u : Ord b) (P : V (.fn2 a b) k) (Q : V (.fn2 a b) l) {Γ : List STy}
      (ψ : Env V (.fn2 a b :: Γ) → BF V) (v : Env V Γ) : Top N o → Top N u → k + 1 ≤ N → l + 1 ≤ N → Wr (N + 1) ψ → v.le N →
      ExtLow (imp (.all fun x : V a o => .all fun y : V b u => iff (.app2 P x y) (.app2 Q x y))
        (imp (ψ (⟨k, P⟩, v)) (ψ (⟨l, Q⟩, v))))

/-- Comprehension by orders, with apparent variables of the function's own order too, ✱13·101 for individuals, and extensionality with
    its condition. -/
inductive Full : BF V → Prop where
  | compr {p : BF V} : Compr 1 p → Full p
  | idn {p : BF V} : Idn p → Full p
  | ext {p : BF V} : ExtLow p → Full p

/-- A bound for the orders of the variables given. -/
def Env.top : {Γ : List STy} → Env V Γ → Nat
  | [], _ => 0
  | _ :: _, v => lev v.1.o + Env.top v.2
theorem Env.le_mono {N N' : Nat} (h : N ≤ N') : {Γ : List STy} → {v : Env V Γ} → v.le N → v.le N'
  | [], _, _ => trivial
  | _ :: _, _, hv => ⟨Nat.le_trans hv.1 h, Env.le_mono h hv.2⟩
theorem Env.le_top : {Γ : List STy} → (v : Env V Γ) → v.le v.top
  | [], _ => trivial
  | _ :: _, v => ⟨Nat.le_add_right _ _, Env.le_mono (Nat.le_add_left _ _) (Env.le_top v.2)⟩
/-- For functions of individuals the condition of `ExtLow` asks nothing: what `ExtLandini` says of them is in `ExtLow`. -/
theorem extLow_ind {k l : Nat} (P : V (.fn1 .ind) k) (Q : V (.fn1 .ind) l) {Γ : List STy} {M : Nat} {ψ : Env V (.fn1 .ind :: Γ) → BF V}
    (h : Wr M ψ) (v : Env V Γ) :
    ExtLow (imp (.all fun x : V .ind () => iff (.app1 P x) (.app1 Q x)) (imp (ψ (⟨k, P⟩, v)) (ψ (⟨l, Q⟩, v)))) :=
  .one (k + 1 + (l + 1) + M + v.top) () P Q ψ v trivial
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    (h.mono (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))))
    (Env.le_mono (Nat.le_add_left _ _) v.le_top)
/-- And so for relations between individuals. -/
theorem extLow_ind2 {k l : Nat} (P : V (.fn2 .ind .ind) k) (Q : V (.fn2 .ind .ind) l) {Γ : List STy} {M : Nat}
    {ψ : Env V (.fn2 .ind .ind :: Γ) → BF V} (h : Wr M ψ) (v : Env V Γ) :
    ExtLow (imp (.all fun x : V .ind () => .all fun y : V .ind () => iff (.app2 P x y) (.app2 Q x y))
      (imp (ψ (⟨k, P⟩, v)) (ψ (⟨l, Q⟩, v)))) :=
  .two (k + 1 + (l + 1) + M + v.top) () () P Q ψ v trivial trivial
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    (h.mono (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))))
    (Env.le_mono (Nat.le_add_left _ _) v.le_top)
end AppendixB
end PM

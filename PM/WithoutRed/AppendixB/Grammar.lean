import PM.Complete
/-!
  Two small systems of ours with a grammar of types like the one that by Linsky's account Gödel, Davoren and Hazen, and Landini find in
  the second edition (1925): a function of functions takes arguments of every order. They differ in one grant, ✱13·101 for functions of functions. With it mathematical
  induction holds for the properties of every order (PM/WithoutRed/AppendixB/Identity.lean), and in the smaller, without it, no order of classes
  is enough (PM/WithoutRed/AppendixB/Refuted.lean), for the propositions about R∗ and the inductive classes stated there. The grant is
  sufficient for induction; it does not follow from induction (`not_p13_101`, Support.lean). It has other consequences. A formula is
  derivable for the functions of every order exactly when one equation is, within bounds on its orders (AllOrders.lean). With the grant
  there are sums s‘λ of members of every order (Sums.lean), and Cantor's argument goes through for the classes of every order together
  (Cantor.lean). In both places the Introduction of 1925 speaks of classes of one order, for which the old inference fails (pp. xliii to
  xlv). Whether these sums give what is asked for there, ✱211·64, is not shown. No system here is put forward as the system of 1925. A third
  one, `sys90` in Inductive.lean, is the smaller with induction for a primitive proposition, by R∗ₘ for m from 2 up, and for R of order m at
  most.

  In the text of 1925 the plainest sentence for this grammar is on p. xlii: "“β ⊂ α” is significant when β is of higher order than α,
  provided its members are of the same type as those of α." Appendix B also has signs with an order on the variable marked by ^:
  κ = μ̂ₘ{R̆“μₘ ⊂ μₘ . x ∈ μₘ} (p. 650), and κ = α̂ₘ(R̆“αₘ ⊂ αₘ . x ∈ αₘ) beside λ = β̂ₘ(R“βₘ ⊂ βₘ . y ∈ βₘ) (p. 653), where the manuscript
  has β̂ without the index (Linsky, p. 284, note 14). The systems here have no such index: a class of classes takes members of every order,
  also when it is given by a sign. If the index restricts the members of κ to the order m, these systems do not render those pages, and the
  proof of induction in Identity.lean says nothing of them. The source for the rest is Bernard Linsky, The Evolution of Principia
  Mathematica (2011), pp. 158 to 160. He quotes Gödel (1944): "any propositional function can take as an argument any function of
  appropriate type, whose extension is defined (no matter what order of quantifiers is used in the definition of this extension)" (p.
  159). And Hazen (2004): "There is a BMT type i of individuals. For every non-individual type t . . . and every positive integer n, there
  is a BMT-type t/n of propositional functions (or propositions) of level n and simple type t", with the rule that F[a₁, …, aₙ] is a
  formula if the simple types fit (pp. 159, 160). Of the works on this grammar we have read Landini (1996) in part, and Hazen (2004) and
  Hazen and Davoren (2000) not at all, and do not know whether they have what is proved here (docs/APPENDIX_B_INDUCTION.md). The systems are ours,
  made after those quotations, and stand beside the types of PM/Quant.lean, which are those of the first edition.

  Types and orders. `STy` has the simple types: individuals, functions of one argument, and functions of two. A variable has a simple type
  and an order, and an individual has the order 0. `V (.fn1 a) k` are the variables for functions of the order k + 1 whose arguments are of
  the simple type a and of any order. An argument is a variable or a sign for a function, `x̂(Bx)` or `x̂ŷ(Bxy)` (`Ex V (.tm a)`). In
  `.app1 f x` the simple types have to fit and nothing is asked of the orders. That is the whole difference from PM/Quant.lean, where the
  order of the argument is a part of the type of the function.

  Theorems. `BThm E A p`: p follows from the formulas A by
  - ✱1·1 to ✱1·6, ✱10·1, ✱10·11 and ✱10·12, for variables of every type and order;
  - `(x̂(Bx))(t) . ≡ . Bt` (`conv1`, `conv2`), which ✱20·3 has for classes;
  - if E, extensionality (`ext1`, `ext2`): if it follows from p, for the arguments x of every order, that `Px ≡ Qx`, then it follows from p
    that whatever holds of P holds of Q. For functions of individuals that is the formula of the second edition,
    `φx ≡ₓ ψx . ⊃ . f(φẑ) ≡ f(ψẑ)` (p. xxxix), since individuals have one order. A formula speaks of the arguments of one order, or of a
    few; so for functions of functions this is a rule, with a premise for each order. In the proofs here one argument gives all the
    premises, as it does in PM where the type of a letter is left ambiguous. `ind_of_formula` (PM/WithoutRed/AppendixB/Identity.lean) does
    without the rule.
  What a system has besides is in A:
  - `Compr`, comprehension by orders. The sign x̂(Bx) is of order n if its given variables are of order n at most and its apparent variables
    of lower order than n; the variable marked by ^ is neither. What holds of every function of order n holds of it. `Compr 1` allows
    apparent variables of the order n too.
  - `LeibAt a`, ✱13·101 for the type a: if every function of order n that holds of s holds of t, whatever holds of s holds of t. For n = 1
    the hypothesis is `s = t` by ✱13·01. Here s and t are of order n at most; for terms of higher order nothing is granted.
  Both systems have `Compr 0`. The smaller, `sysInd`, has ✱13·101 for individuals, and the larger, `sysAll`, has it at every type. The
  axiom of reducibility is in neither. PM proves ✱13·101 from ✱12·1 (1910, p. 177). Without that axiom, "or some axiom equivalent in this
  connection", it says, identity could not be defined (p. 60), and strict identity would have to be a primitive idea, with ✱13·101 for a
  primitive proposition (p. 177). The larger system has such an axiom: it keeps the definition ✱13·01, and grants ✱13·101.

  For comparison there are
  - `ExtLandini`, the principle of extensionality that Linsky reports from Landini (1996) (p. 166): functions of any two orders that have
    the same values for the arguments of some one order are interchangeable in every formula;
  - `ExtAt d`, the same with a condition on the orders in the formula. For `ExtAt 1` every variable in it, given or apparent, is of lower
    order than those arguments; for `ExtAt 0` none is of higher order. For functions of individuals the condition asks nothing;
  - `wideInd` and `wideAll`, the two systems with `Compr 1` and with `ExtAt 0` and `ExtAt 1`. What is not a theorem of these is not one of
    `sysInd` and `sysAll`.

  What is left out: propositional letters and variables for propositions; functions of three or more arguments; the axiom of infinity, which
  PM/WithoutRed/AppendixB/Infinity.lean adds.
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
/-- What an expression is: a formula, or a term of some simple type. -/
inductive Kd where
  | fm : Kd
  | tm : STy → Kd
set_option genInjectivity false in
/-- Expressions. A term is a variable of any order, or a sign `x̂(Bx)`, `x̂ŷ(Bxy)`, where B gives a formula for x and y of every order. B
    may be any function of the variables, also one that asks which variable it is given and of which order, and then the expression is no
    formula or sign that could be written. The rules for signs and for extensionality, and all that is granted besides, are for
    expressions that are written out (`Wr`). -/
inductive Ex (V : Vars) : Kd → Type where
  | var {a : STy} (o : Ord a) : V a o → Ex V (.tm a)
  | abs1 {a : STy} : ((o : Ord a) → V a o → Ex V .fm) → Ex V (.tm (.fn1 a))
  | abs2 {a b : STy} : ((o : Ord a) → V a o → (u : Ord b) → V b u → Ex V .fm) → Ex V (.tm (.fn2 a b))
  | app1 {a : STy} : Ex V (.tm (.fn1 a)) → Ex V (.tm a) → Ex V .fm
  | app2 {a b : STy} : Ex V (.tm (.fn2 a b)) → Ex V (.tm a) → Ex V (.tm b) → Ex V .fm
  | neg : Ex V .fm → Ex V .fm
  | or : Ex V .fm → Ex V .fm → Ex V .fm
  | all {a : STy} (o : Ord a) : (V a o → Ex V .fm) → Ex V .fm
/-- Formulas, and terms of the simple type a. -/
abbrev BF (V : Vars) : Type := Ex V .fm
abbrev Tm (V : Vars) (a : STy) : Type := Ex V (.tm a)

variable {V : Vars}
@[reducible] def imp (p q : BF V) : BF V := .or (.neg p) q                    -- ✱1·01
@[reducible] def and (p q : BF V) : BF V := .neg (.or (.neg p) (.neg q))      -- ✱3·01
@[reducible] def iff (p q : BF V) : BF V := and (imp p q) (imp q p)           -- ✱4·01
@[reducible] def ex {a : STy} (o : Ord a) (φ : V a o → BF V) : BF V := .neg (.all o fun x => .neg (φ x))  -- ✱10·01

/-! ## Formulas written out -/
set_option genInjectivity false in
/-- A variable of the type a, of any order. -/
structure Any (V : Vars) (a : STy) where
  o : Ord a
  v : V a o
/-- Variables for a list of types, each of any order. -/
@[reducible] def Env (V : Vars) : List STy → Type
  | [] => Unit
  | a :: Γ => Any V a × Env V Γ
/-- Terms for a list of types. -/
@[reducible] def TEnv (V : Vars) : List STy → Type
  | [] => Unit
  | a :: Γ => Tm V a × TEnv V Γ
@[reducible] def Env.tm : {Γ : List STy} → Env V Γ → TEnv V Γ
  | [], _ => ()
  | _ :: _, v => (.var v.1.o v.1.v, Env.tm v.2)
/-- The variables are of order N at most. -/
def Env.le (N : Nat) : {Γ : List STy} → Env V Γ → Prop
  | [], _ => True
  | _ :: _, v => lev v.1.o ≤ N ∧ Env.le N v.2
set_option genInjectivity false in
/-- A place for a term of the type a in the list. -/
inductive Plc : List STy → STy → Type where
  | z {a : STy} {Γ : List STy} : Plc (a :: Γ) a
  | s {a b : STy} {Γ : List STy} : Plc Γ a → Plc (b :: Γ) a
@[reducible] def Plc.get : {Γ : List STy} → {a : STy} → Plc Γ a → TEnv V Γ → Tm V a
  | _, _, .z, v => v.1
  | _, _, .s i, v => Plc.get i v.2
/-- φ is an expression with places Γ in which every apparent variable is of order less than M. A place may be filled with a variable of
    any order or with a sign. No clause compares variables, and the variable marked by ^ in a sign is not counted. -/
inductive Wr (M : Nat) : {Γ : List STy} → {κ : Kd} → (TEnv V Γ → Ex V κ) → Prop where
  | plc {Γ : List STy} {a : STy} (i : Plc Γ a) : Wr M fun v => i.get v
  | abs1 {Γ : List STy} {a : STy} {φ : TEnv V (a :: Γ) → BF V} : Wr M φ → Wr M fun v => .abs1 fun o x => φ (.var o x, v)
  | abs2 {Γ : List STy} {a b : STy} {φ : TEnv V (a :: b :: Γ) → BF V} : Wr M φ →
      Wr M fun v => .abs2 fun o x u y => φ (.var o x, .var u y, v)
  | app1 {Γ : List STy} {a : STy} {f : TEnv V Γ → Tm V (.fn1 a)} {x : TEnv V Γ → Tm V a} : Wr M f → Wr M x → Wr M fun v => .app1 (f v) (x v)
  | app2 {Γ : List STy} {a b : STy} {f : TEnv V Γ → Tm V (.fn2 a b)} {x : TEnv V Γ → Tm V a} {y : TEnv V Γ → Tm V b} : Wr M f → Wr M x →
      Wr M y → Wr M fun v => .app2 (f v) (x v) (y v)
  | neg {Γ : List STy} {φ : TEnv V Γ → BF V} : Wr M φ → Wr M fun v => .neg (φ v)
  | or {Γ : List STy} {φ χ : TEnv V Γ → BF V} : Wr M φ → Wr M χ → Wr M fun v => .or (φ v) (χ v)
  | all {Γ : List STy} {a : STy} (o : Ord a) {φ : TEnv V (a :: Γ) → BF V} : lev o < M → Wr M φ →
      Wr M fun v => .all o fun z => φ (.var o z, v)
theorem Wr.mono {M M' : Nat} (hM : M ≤ M') {Γ : List STy} {κ : Kd} {φ : TEnv V Γ → Ex V κ} (h : Wr M φ) : Wr M' φ := by
  induction h with
  | plc i => exact .plc i
  | abs1 _ ih => exact .abs1 ih
  | abs2 _ ih => exact .abs2 ih
  | app1 _ _ ih1 ih2 => exact .app1 ih1 ih2
  | app2 _ _ _ ih1 ih2 ih3 => exact .app2 ih1 ih2 ih3
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all o h _ ih => exact .all o (Nat.lt_of_lt_of_le h hM) ih
section
variable {M : Nat} {Γ : List STy}
theorem Wr.imp {φ χ : TEnv V Γ → BF V} (h : Wr M φ) (k : Wr M χ) : Wr M fun v => imp (φ v) (χ v) := h.neg.or k
theorem Wr.and {φ χ : TEnv V Γ → BF V} (h : Wr M φ) (k : Wr M χ) : Wr M fun v => and (φ v) (χ v) := (h.neg.or k.neg).neg
theorem Wr.iff {φ χ : TEnv V Γ → BF V} (h : Wr M φ) (k : Wr M χ) : Wr M fun v => iff (φ v) (χ v) := (h.imp k).and (k.imp h)
theorem Wr.ex {a : STy} (o : Ord a) {φ : TEnv V (a :: Γ) → BF V} (ho : lev o < M) (h : Wr M φ) :
    Wr M fun v => ex o fun z => φ (.var o z, v) := (Wr.all o ho h.neg).neg
/-- The first places. -/
theorem Wr.v0 {a : STy} : Wr M fun v : TEnv V (a :: Γ) => v.1 := .plc .z
theorem Wr.v1 {a b : STy} : Wr M fun v : TEnv V (b :: a :: Γ) => v.2.1 := .plc (.s .z)
theorem Wr.v2 {a b c : STy} : Wr M fun v : TEnv V (c :: b :: a :: Γ) => v.2.2.1 := .plc (.s (.s .z))
theorem Wr.v3 {a b c d : STy} : Wr M fun v : TEnv V (d :: c :: b :: a :: Γ) => v.2.2.2.1 := .plc (.s (.s (.s .z)))
end

/-- A list of places Γ taken from the places Δ. -/
inductive Good (V : Vars) (Δ : List STy) : {Γ : List STy} → (TEnv V Δ → TEnv V Γ) → Prop where
  | nil : Good V Δ (Γ := []) fun _ => ()
  | cons {a : STy} {Γ : List STy} {ρ : TEnv V Δ → TEnv V Γ} (j : Plc Δ a) : Good V Δ ρ → Good V Δ (Γ := a :: Γ) fun v => (j.get v, ρ v)
theorem Good.wk {Δ Γ : List STy} {ρ : TEnv V Δ → TEnv V Γ} (h : Good V Δ ρ) (b : STy) : Good V (b :: Δ) fun v => ρ v.2 := by
  induction h with
  | nil => exact .nil
  | cons j _ ih => exact .cons (.s j) ih
theorem Good.lift {Δ Γ : List STy} {ρ : TEnv V Δ → TEnv V Γ} (h : Good V Δ ρ) (b : STy) : Good V (b :: Δ) (Γ := b :: Γ) fun v =>
    (v.1, ρ v.2) :=
  .cons .z (h.wk b)
theorem Good.plc {M : Nat} {Δ Γ : List STy} {ρ : TEnv V Δ → TEnv V Γ} (h : Good V Δ ρ) :
    ∀ {a : STy} (i : Plc Γ a), Wr M fun v => i.get (ρ v) := by
  induction h with
  | nil => exact fun i => nomatch i
  | cons j _ ih => exact fun
    | .z => .plc j
    | .s i => ih i
/-- An expression stays one when its places are filled from other places. -/
theorem Wr.ren {M : Nat} {Γ : List STy} {κ : Kd} {φ : TEnv V Γ → Ex V κ} (h : Wr M φ) :
    ∀ {Δ : List STy} {ρ : TEnv V Δ → TEnv V Γ}, Good V Δ ρ → Wr M fun v => φ (ρ v) := by
  induction h with
  | plc i => exact fun g => g.plc i
  | abs1 _ ih => exact fun g => .abs1 (ih (g.lift _))
  | abs2 _ ih => exact fun g => .abs2 (ih ((g.lift _).lift _))
  | app1 _ _ ih1 ih2 => exact fun g => .app1 (ih1 g) (ih2 g)
  | app2 _ _ _ ih1 ih2 ih3 => exact fun g => .app2 (ih1 g) (ih2 g) (ih3 g)
  | neg _ ih => exact fun g => .neg (ih g)
  | or _ _ ih1 ih2 => exact fun g => .or (ih1 g) (ih2 g)
  | all o h _ ih => exact fun g => .all o h (ih (g.lift _))
theorem Good.self : (Γ : List STy) → Good V Γ fun v => v
  | [] => .nil
  | b :: Γ => (Good.self Γ).lift b

/-! ## What follows from formulas A -/
/-- What follows from the formulas A by the primitive propositions of ✱1 and ✱10 and the law of signs, and, if E, by extensionality. -/
inductive BThm (E : Prop) (A : BF V → Prop) : BF V → Prop where
  | ax {p : BF V} : A p → BThm E A p
  | mp {p q : BF V} : BThm E A p → BThm E A (imp p q) → BThm E A q                     -- ✱1·1
  | taut (p : BF V) : BThm E A (imp (.or p p) p)                                       -- ✱1·2
  | add (p q : BF V) : BThm E A (imp q (.or p q))                                      -- ✱1·3
  | perm (p q : BF V) : BThm E A (imp (.or p q) (.or q p))                             -- ✱1·4
  | assoc (p q r : BF V) : BThm E A (imp (.or p (.or q r)) (.or q (.or p r)))          -- ✱1·5
  | sum (p q r : BF V) : BThm E A (imp (imp q r) (imp (.or p q) (.or p r)))            -- ✱1·6
  | inst {a : STy} {o : Ord a} (φ : V a o → BF V) (y : V a o) : BThm E A (imp (.all o φ) (φ y))  -- ✱10·1
  | gen {a : STy} {o : Ord a} {φ : V a o → BF V} : (∀ y, BThm E A (φ y)) → BThm E A (.all o φ)   -- ✱10·11
  | distrib {a : STy} {o : Ord a} (p : BF V) (φ : V a o → BF V) :
      BThm E A (imp (.all o fun x => .or p (φ x)) (.or p (.all o φ)))                  -- ✱10·12
  /-- `(x̂(φx))(t) . ≡ . φt`. -/
  | conv1 {Γ : List STy} {a : STy} {M : Nat} {φ : TEnv V (a :: Γ) → BF V} (h : Wr M φ) (v : TEnv V Γ) (t : Tm V a) :
      BThm E A (iff (.app1 (.abs1 fun o x => φ (.var o x, v)) t) (φ (t, v)))
  | conv2 {Γ : List STy} {a b : STy} {M : Nat} {φ : TEnv V (a :: b :: Γ) → BF V} (h : Wr M φ) (v : TEnv V Γ) (t : Tm V a) (s : Tm V b) :
      BThm E A (iff (.app2 (.abs2 fun o x u y => φ (.var o x, .var u y, v)) t s) (φ (t, s, v)))
  /-- Extensionality: P and Q with the same values, on the hypothesis p, for the arguments of every order. -/
  | ext1 (h : E) {Γ : List STy} {a : STy} {M : Nat} (p : BF V) (P Q : Tm V (.fn1 a)) {ψ : TEnv V (.fn1 a :: Γ) → BF V} (hψ : Wr M ψ)
      (v : TEnv V Γ) : (∀ o, BThm E A (imp p (.all o fun x => iff (.app1 P (.var o x)) (.app1 Q (.var o x))))) →
      BThm E A (imp p (imp (ψ (P, v)) (ψ (Q, v))))
  | ext2 (h : E) {Γ : List STy} {a b : STy} {M : Nat} (p : BF V) (P Q : Tm V (.fn2 a b)) {ψ : TEnv V (.fn2 a b :: Γ) → BF V} (hψ : Wr M ψ)
      (v : TEnv V Γ) : (∀ o u, BThm E A (imp p (.all o fun x => .all u fun y =>
        iff (.app2 P (.var o x) (.var u y)) (.app2 Q (.var o x) (.var u y))))) → BThm E A (imp p (imp (ψ (P, v)) (ψ (Q, v))))

/-! ## What a system may have besides -/
/-- Comprehension by orders. If the given variables v of φ are of the order k + 1 at most, and its apparent variables of lower order
    than k + 1 + s, then what holds of every function of the order k + 1 holds of x̂(φx). -/
inductive Compr (s : Nat) : BF V → Prop where
  | one {a : STy} (k : Nat) {Γ Δ : List STy} {M : Nat} {φ : TEnv V (a :: Γ) → BF V} (v : Env V Γ) {ψ : TEnv V (.fn1 a :: Δ) → BF V}
      (w : TEnv V Δ) : Wr (k + 1 + s) φ → v.le (k + 1) → Wr M ψ →
      Compr s (imp (.all (a := .fn1 a) k fun f => ψ (.var k f, w)) (ψ (.abs1 fun o x => φ (.var o x, v.tm), w)))
  | two {a b : STy} (k : Nat) {Γ Δ : List STy} {M : Nat} {φ : TEnv V (a :: b :: Γ) → BF V} (v : Env V Γ)
      {ψ : TEnv V (.fn2 a b :: Δ) → BF V} (w : TEnv V Δ) : Wr (k + 1 + s) φ → v.le (k + 1) → Wr M ψ →
      Compr s (imp (.all (a := .fn2 a b) k fun f => ψ (.var k f, w)) (ψ (.abs2 fun o x u y => φ (.var o x, .var u y, v.tm), w)))
/-- "Every function of the order k + 1 that holds of s holds of t". For k = 0 this is `s = t` as ✱13·01 defines it. -/
abbrev idn {a : STy} (k : Nat) (s t : Tm V a) : BF V := .all (a := .fn1 a) k fun H => imp (.app1 (.var k H) s) (.app1 (.var k H) t)
/-- ✱13·101 for terms s, t of the type a: `s = t . ⊃ . ψs ⊃ ψt` for every formula ψ written out, with functions of the order k + 1 in `=`,
    and s and t of that order at most. -/
inductive LeibAt (a : STy) (k : Nat) : BF V → Prop where
  | mk {Γ Δ : List STy} {M : Nat} {s t : TEnv V Γ → Tm V a} (v : Env V Γ) {ψ : TEnv V (a :: Δ) → BF V} (w : TEnv V Δ) :
      Wr (k + 1) s → Wr (k + 1) t → v.le (k + 1) → Wr M ψ →
      LeibAt a k (imp (idn k (s v.tm) (t v.tm)) (imp (ψ (s v.tm, w)) (ψ (t v.tm, w))))
/-- Comprehension, and ✱13·101 for the types in T. -/
inductive Sys (s : Nat) (T : STy → Prop) : BF V → Prop where
  | compr {p : BF V} : Compr s p → Sys s T p
  | leib {a : STy} {k : Nat} {p : BF V} : T a → LeibAt a k p → Sys s T p
/-- The smaller system: Russell's comprehension, and ✱13·101 for individuals. -/
abbrev sysInd : BF V → Prop := Sys 0 (· = .ind)
/-- The larger system: Russell's comprehension, and ✱13·101 at every type. -/
abbrev sysAll : BF V → Prop := Sys 0 fun _ => True
/-- p is a theorem of the system S: it follows, with extensionality, whatever the variables are, if every type and order has some. -/
def Provable (S : {V : Vars} → BF V → Prop) (p : (V : Vars) → BF V) : Prop :=
  ∀ V : Vars, (∀ a o, Nonempty (V a o)) → BThm True (S (V := V)) (p V)

/-! ## For comparison -/
/-- Extensionality in the form that Linsky reports from Landini (2011, p. 166): functions P and Q, variables or signs of any two orders,
    that have the same values for the arguments of some one order, are interchangeable in every formula. -/
inductive ExtLandini : BF V → Prop where
  | one {a : STy} (o : Ord a) (P Q : Tm V (.fn1 a)) {Δ : List STy} {M : Nat} {ψ : TEnv V (.fn1 a :: Δ) → BF V} (w : TEnv V Δ) : Wr M ψ →
      ExtLandini (imp (.all o fun x => iff (.app1 P (.var o x)) (.app1 Q (.var o x))) (imp (ψ (P, w)) (ψ (Q, w))))
  | two {a b : STy} (o : Ord a) (u : Ord b) (P Q : Tm V (.fn2 a b)) {Δ : List STy} {M : Nat} {ψ : TEnv V (.fn2 a b :: Δ) → BF V}
      (w : TEnv V Δ) : Wr M ψ →
      ExtLandini (imp (.all o fun x => .all u fun y => iff (.app2 P (.var o x) (.var u y)) (.app2 Q (.var o x) (.var u y)))
        (imp (ψ (P, w)) (ψ (Q, w))))
/-- The order o is N at least, or the type is that of individuals, which have one order. -/
@[reducible] def Top (N : Nat) : {a : STy} → Ord a → Prop
  | .ind, _ => True
  | .fn1 _, k => N ≤ k + 1
  | .fn2 _ _, k => N ≤ k + 1
/-- The same principle under a condition: no variable of P, Q and ψ, given or apparent, is of higher order than N, and the arguments x
    for which P and Q are compared are of the order N + d at least. For functions of individuals N may be any number, so that for them this
    is all that `ExtLandini` has. -/
inductive ExtAt (d : Nat) : BF V → Prop where
  | one {a : STy} (N : Nat) (o : Ord a) {Γ Δ : List STy} {P Q : TEnv V Γ → Tm V (.fn1 a)} (v : Env V Γ) {ψ : TEnv V (.fn1 a :: Δ) → BF V}
      (w : Env V Δ) : 1 ≤ N → Top (N + d) o → Wr (N + 1) P → Wr (N + 1) Q → v.le N → Wr (N + 1) ψ → w.le N →
      ExtAt d (imp (.all o fun x => iff (.app1 (P v.tm) (.var o x)) (.app1 (Q v.tm) (.var o x)))
        (imp (ψ (P v.tm, w.tm)) (ψ (Q v.tm, w.tm))))
  | two {a b : STy} (N : Nat) (o : Ord a) (u : Ord b) {Γ Δ : List STy} {P Q : TEnv V Γ → Tm V (.fn2 a b)} (v : Env V Γ)
      {ψ : TEnv V (.fn2 a b :: Δ) → BF V} (w : Env V Δ) : 1 ≤ N → Top (N + d) o → Top (N + d) u → Wr (N + 1) P → Wr (N + 1) Q → v.le N →
      Wr (N + 1) ψ → w.le N →
      ExtAt d (imp (.all o fun x => .all u fun y => iff (.app2 (P v.tm) (.var o x) (.var u y)) (.app2 (Q v.tm) (.var o x) (.var u y)))
        (imp (ψ (P v.tm, w.tm)) (ψ (Q v.tm, w.tm))))
/-- The smaller system with more: apparent variables of the function's own order, and `ExtAt 0`. -/
inductive wideInd : BF V → Prop where
  | sys {p : BF V} : Sys 1 (· = .ind) p → wideInd p
  | ext {p : BF V} : ExtAt 0 p → wideInd p
/-- The larger system with more: apparent variables of the function's own order, and `ExtAt 1`. -/
inductive wideAll : BF V → Prop where
  | sys {p : BF V} : Sys 1 (fun _ => True) p → wideAll p
  | ext {p : BF V} : ExtAt 1 p → wideAll p

theorem Compr.mono {s s' : Nat} (hs : s ≤ s') {p : BF V} : Compr s p → Compr s' p
  | .one k v w h hv hψ => .one k v w (h.mono (Nat.add_le_add_left hs _)) hv hψ
  | .two k v w h hv hψ => .two k v w (h.mono (Nat.add_le_add_left hs _)) hv hψ
theorem Sys.mono {s s' : Nat} (hs : s ≤ s') {T : STy → Prop} {p : BF V} : Sys s T p → Sys s' T p
  | .compr h => .compr (h.mono hs)
  | .leib ha h => .leib ha h
/-- What `sysInd` has, `sysAll` has. -/
theorem Sys.all {s : Nat} {T : STy → Prop} {p : BF V} : Sys s T p → Sys s (fun _ => True) p
  | .compr h => .compr h
  | .leib _ h => .leib trivial h
theorem Env.le_mono {N N' : Nat} (h : N ≤ N') : {Γ : List STy} → {v : Env V Γ} → v.le N → v.le N'
  | [], _, _ => trivial
  | _ :: _, _, hv => ⟨Nat.le_trans hv.1 h, Env.le_mono h hv.2⟩
end AppendixB
end PM

import PM.WithoutRed.Induction.NoDefinition
import PM.WithoutRed.Induction.Grant
/-!
  F!(φ!ẑ, x) as a function of x, with a value assigned to φ!ẑ. Two systems, for two accounts in PM; in neither is an order of classes
  enough for induction.

  "Predicative in x" means here: some predicative function of x has the same values (`Rep1`). PM's words are about the function itself. By
  ✱12·1 a function that is not predicative is formally equivalent to one that is (p. 174).

  PM, p. 55, of a second-order function of φ!ẑ and x: "As soon as x is assigned, we shall have a predicative function of φ!ẑ. If our
  function contains no first-order function as apparent variable, we shall obtain a predicative function of x if we assign a value to
  φ!ẑ." If it does contain one, the assignment "gives us a second-order function of x". P. 56: "(ψ) . f!(φ!ẑ, ψ!ẑ, x), where f is given, is
  a function of φ!ẑ and x, and is predicative. Thus it is of the form F!(φ!ẑ, x)." So on p. 56 F! may have a first-order function as
  apparent variable. The condition of p. 55 says for which of them F!(φ!ẑ, x) is predicative in x too.

  `sysOwn` is the system of comprehension by orders of PM/WithoutRed/Induction/Formulas.lean, which also admits apparent variables of the
  order of the function that is defined. It proves the following versions of these assertions.
  - When x is assigned, F!(φ!ẑ, x) is predicative in φ!ẑ, for every F! (`p55_left`).
  - A formula in φ!ẑ and x that meets the condition of p. 55 is predicative in the two, and in x when φ!ẑ is assigned, if besides the
    functions in it are of the order of φ! at most (`p55_own`). P. 55 does not ask that.
  - For every F! some function of x of the next order has the values of F!(φ!ẑ, x) (`p55_second`). Whether a predicative one has them
    is left open.
  - (ψ) . f(φ!ẑ, ψ!ẑ, x) is predicative in φ!ẑ and x if f is a formula of the right order (`p56_own`). On p. 56 f! is given, a function
    of three arguments.

  `sysOwn` also goes beyond p. 55. F!(φ!ẑ, x) can be predicative in x there although F! contains a first-order function as apparent
  variable, and so can x = c, a function that PM calls second-order and not predicative (pp. 54, 171): `own_beyond_55`. For a variable F!
  it is not a theorem that F!(φ!ẑ, x) is predicative in x (`own_not_grant`). In `sysOrders` every apparent variable has to be of lower
  order than the function. That is the rule of p. 56, and so this system keeps to pp. 55 and 56. What NoDefinition.lean says of `sysOwn`
  it says of `sysOrders` too (`orders_not_89`).

  `sys55` is for the other account, that of ✱12, where F! is a matrix (p. 172), and it too grants more. Its name is from the first half
  of p. 55, which it applies to every F!. F!(z, x) is always predicative in x there, and F!(x, z) likewise, for z of any type
  (`grant_55`). In return F! is limited: a formula counts for a predicative function of two arguments only if it is predicative in each
  of them when a value is assigned to the other. All matrices are such, as the map of docs/REDUCIBILITY_MAP.md has them
  (`matrices_55`). So are all formulas in predicative function variables that meet the condition of p. 55 (`proviso_55`), and all formulas
  of the right order if the two arguments are of one order, as in a relation between individuals (`two_same_55`). Not every function
  that p. 56 calls predicative is one there (`s55_not_orders`). The others may be functions of the next order (`two_55`). Functions of one
  argument have comprehension by orders (`orders_55`).

  `s55_not_89`: what NoDefinition.lean says of `sysOwn` holds of `sys55` too. So it does of `sysMatrices`, the map's system with
  comprehension for matrices alone (`sysMatrices_not_89`). With both grants at once, F! any function of its order and F!(φ!ẑ, x)
  always predicative in x, ✱12·1 returns (`grant_iff_red`, PM/WithoutRed/Induction/Grant.lean).
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type}
/-! ## Pages 55 and 56, in `sysOwn` -/
section
variable {a : Ty}
theorem ord_F55 : (Ty.pred1 a).ord ≤ (Ty.pred2 (Ty.pred1 a) a).ord := Nat.le_trans (le_max_left' _ a.ord) (Nat.le_succ _)
/-- "As soon as x is assigned, we shall have a predicative function of φ!ẑ" (p. 55): for every F!. -/
theorem p55_left (F : V (Ty.pred2 (Ty.pred1 a) a)) (x : V a) : Rep1 (sysOwn (V := V)) fun φ => .app2 F φ x :=
  .compr1 rfl _ (.app2 (.con F) (.plc .z) (.con x) (Nat.succ_le_succ (max_le' (Nat.le_refl _) (Nat.le_succ _))))
/-- "If our function contains no first-order function as apparent variable, we shall obtain a predicative function of x if we assign a value
    to φ!ẑ" (p. 55). The function ψ(φ!ẑ, x) is written out here in functions of the order of φ! at most, with no apparent variable of
    that order or a higher one. Then some predicative function of φ!ẑ and x has its values, and some predicative function of x for each φ!.
    P. 55 names only the condition on apparent variables. A function of higher order that is given in ψ may have any of its own. -/
theorem p55_own (ψ : V (Ty.pred1 a) → V a → QF V)
    (h : Wr (Ty.pred1 a).ord (Ty.pred1 a).ord (Γ := [Ty.pred1 a, a]) fun v => ψ v.1 v.2.1) :
    Rep2 (sysOwn (V := V)) ψ ∧ ∀ φ, Rep1 (sysOwn (V := V)) (ψ φ) :=
  ⟨.compr2 rfl _ (h.mono ord_F55 (Nat.le_succ_of_le ord_F55)).wide, fun φ =>
    .compr1 rfl _ ((h.wide.put (Δ := [a]) fun | _, .z => .con φ | _, .s .z => .plc .z).mono (Nat.le_refl _) (Nat.le_succ _))⟩
/-- If it does contain one, "the assignment of a value to φ!ẑ gives us a second-order function of x" (p. 55). Some function of x of the
    order next above the lowest has the values of F!(φ!ẑ, x), for every F!. That none of the lowest order has them does not follow
    (`own_beyond_55`). -/
theorem p55_second (F : V (Ty.pred2 (Ty.pred1 a) a)) (φ : V (Ty.pred1 a)) : RepAt (sysOwn (V := V)) 1 fun x => .app2 F φ x :=
  .compr1 rfl _ (.app2 (.con F) (.con φ) (.plc .z) (Nat.succ_le_succ (max_le' (Nat.le_refl _) (Nat.le_succ _))))
/-- "(ψ) . f!(φ!ẑ, ψ!ẑ, x), where f is given, is a function of φ!ẑ and x, and is predicative" (p. 56). In place of f!, a function of
    three arguments, any formula of its order: one written out in variables of the order of F! at most, with every apparent variable of
    lower order than F!. -/
theorem p56_own (f : V (Ty.pred1 a) → V (Ty.pred1 a) → V a → QF V)
    (h : Wr (Ty.pred2 (Ty.pred1 a) a).ord (Ty.pred2 (Ty.pred1 a) a).ord (Γ := [Ty.pred1 a, Ty.pred1 a, a]) fun v => f v.2.1 v.1 v.2.2.1) :
    Rep2 (sysOwn (V := V)) fun φ x => .all fun ψ => f φ ψ x :=
  .compr2 rfl _ (orders_own.two (j := 0) _ (.all (Nat.lt_succ_of_le (le_max_left' _ _)) h))
end
/-- `sysOwn` goes beyond p. 55. Take (ψ) : φ!x . ψ!x . ⊃ . ψ!c for F!(φ!ẑ, x). It contains the first-order function ψ! as apparent
    variable, so by p. 55 it is "a second-order function of x" when a value is assigned to φ!ẑ. In `sysOwn` some predicative function of x
    has its values, for every φ!. So it is with x = c too, that is, (φ) : φ!x . ⊃ . φ!c. PM says that this "is not a function of the form
    φ!x" (p. 54), and has it among those that "we shall not call predicative" (p. 171). -/
theorem own_beyond_55 (c : V .ind) :
    (Rep2 (sysOwn (V := V)) (fun (φ : V (Ty.pred1 .ind)) x => .all fun ψ : V (Ty.pred1 .ind) =>
        imp (QF.and (.app1 φ x) (.app1 ψ x)) (.app1 ψ c)) ∧
      ∀ φ : V (Ty.pred1 .ind), Rep1 (sysOwn (V := V)) fun x => .all fun ψ : V (Ty.pred1 .ind) =>
        imp (QF.and (.app1 φ x) (.app1 ψ x)) (.app1 ψ c)) ∧
    Rep1 (sysOwn (V := V)) fun x => ident x c :=
  have l1 : (Ty.pred1 Ty.ind).ord ≤ 1 := Nat.le_refl 1
  have l2 : (Ty.pred1 Ty.ind).ord ≤ 2 := Nat.le_succ 1
  ⟨⟨.compr2 rfl _ (.all (Nat.lt_succ_of_le l2) (((Wide.app1 (.plc (.s .z)) (.plc (.s (.s .z))) l2).and
      (.app1 (.plc .z) (.plc (.s (.s .z))) l2)).imp (.app1 (.plc .z) (.con c) l2))),
    fun φ => .compr1 rfl _ (.all (Nat.lt_succ_of_le l1) (((Wide.app1 (.con φ) (.plc (.s .z)) l1).and
      (.app1 (.plc .z) (.plc (.s .z)) l1)).imp (.app1 (.plc .z) (.con c) l1)))⟩,
   .compr1 rfl _ (.all (Nat.lt_succ_of_le l1) (.or (.neg (.app1 (.plc .z) (.plc (.s .z)) l1)) (.app1 (.plc .z) (.con c) l1)))⟩
/-- That F!(φ!ẑ, x) is predicative in x, for every F! and φ!, x an individual, is not a theorem of `sysOwn`: with it induction by classes
    of the first order would be induction by those of the second. -/
theorem own_not_grant : ¬ ∀ V, Grant (sysOwn (V := V)) (Ty.pred1 .ind) .ind := fun h =>
  not_reach (g := false) (N := 1) (Nat.lt_succ_self 0) (Nat.le_refl 1) (fun V => sysOwn (V := V)) (fun _ => below_own 1) fun V =>
    .base (q10_11 fun R => q10_11 fun x => q10_11 fun y => underE _ (collapse_reach orders_own (h V) R x y))

/-! ## F!(z, x) always predicative in x, and F! limited -/
/-- At every type, the formulas of `Wide true`: written out in variables of the type's order at most, with F!(z, x) for F! of every
    order besides. A formula for a predicative function of two arguments has to be one of the kind in each argument, a value being
    assigned to the other. -/
def style55 : Style V where
  adm1 {a} j ψ := Wide true (Ty.fn1 a j).ord ((Ty.fn1 a j).ord + 1) (Γ := [a]) fun v => ψ v.1
  adm2 {a b} j ψ := Wide true (Ty.fn2 a b j).ord ((Ty.fn2 a b j).ord + 1) (Γ := [a, b]) (fun v => ψ v.1 v.2.1) ∧
    (j = 0 → (∀ y, Wide true (Ty.pred1 a).ord ((Ty.pred1 a).ord + 1) (Γ := [a]) fun v => ψ v.1 y) ∧
      ∀ x, Wide true (Ty.pred1 b).ord ((Ty.pred1 b).ord + 1) (Γ := [b]) fun v => ψ x v.1)
abbrev sys55 : Sys V := Sys.predicative style55
theorem below_55 (N : Nat) : Below true N (sys55 (V := V)) where
  red := rfl
  out1 _ _ _ _ h := ⟨_, _, _, h⟩
  out2 _ _ _ _ _ h := ⟨_, _, _, h.1⟩
  one _ _ _ h _ k := k.mono h (Nat.succ_le_succ h)
  two _ _ _ _ h _ k := k.1.mono h (Nat.succ_le_succ h)
  left _ _ _ _ h _ k y := ((k.2 rfl).1 y).mono h (Nat.succ_le_succ h)
  right _ _ _ _ h _ k x := ((k.2 rfl).2 x).mono h (Nat.succ_le_succ h)

/-! What the system grants. -/
/-- Comprehension by orders for functions of one argument, so that what Ancestral.lean proves without the axiom holds in it. -/
theorem orders_55 : Orders1 (sys55 (V := V)) := ⟨rfl, fun _ h => (h.mono (Nat.le_refl _) (Nat.le_succ _)).wide⟩
/-- Comprehension by orders for the functions of two arguments that are not predicative. -/
theorem two_55 {a b : Ty} {j : Nat} (ψ : V a → V b → QF V)
    (h : Wr (Ty.fn2 a b (j + 1)).ord (Ty.fn2 a b (j + 1)).ord (Γ := [a, b]) fun v => ψ v.1 v.2.1) :
    (sys55 (V := V)).style.adm2 (j + 1) ψ := ⟨(h.mono (Nat.le_refl _) (Nat.le_succ _)).wide, nofun⟩
/-- F!(z, x) is predicative in x, for F! and z of every order: `Grant`, for every type of z. -/
theorem grant_55 {a b : Ty} (F : V (Ty.pred2 b a)) (z : V b) : Rep1 (sys55 (V := V)) fun x => .app2 F z x :=
  .compr1 rfl _ (.right F z (.plc .z) rfl (Nat.le_refl _))
/-- Comprehension by orders for the predicative functions of two arguments of the same order, so for the relations between
    individuals. -/
theorem two_same_55 {a b : Ty} (e : a.ord = b.ord) (ψ : V a → V b → QF V)
    (h : Wr (Ty.pred2 a b).ord (Ty.pred2 a b).ord (Γ := [a, b]) fun v => ψ v.1 v.2.1) : Rep2 (sys55 (V := V)) ψ :=
  have ea : (Ty.pred2 a b).ord ≤ (Ty.pred1 a).ord := Nat.succ_le_succ (max_le' (Nat.le_refl _) (Nat.le_of_eq e.symm))
  have eb : (Ty.pred2 a b).ord ≤ (Ty.pred1 b).ord := Nat.succ_le_succ (max_le' (Nat.le_of_eq e) (Nat.le_refl _))
  .compr2 rfl _ ⟨(h.mono (Nat.le_refl _) (Nat.le_succ _)).wide, fun _ =>
    ⟨fun y => (h.wide.put (Δ := [a]) fun | _, .z => .plc .z | _, .s .z => .con y).mono ea (Nat.le_succ_of_le ea),
     fun x => (h.wide.put (Δ := [b]) fun | _, .z => .con x | _, .s .z => .plc .z).mono eb (Nat.le_succ_of_le eb)⟩⟩

/-! Every formula in predicative function variables that meets the condition of p. 55 is admitted as F!(φ!ẑ, x). -/
/-- φ is written out in predicative function variables, of any orders, with every apparent variable of order less than M. -/
inductive PredVars (M : Nat) : {Γ : List Ty} → (Env V Γ → QF V) → Prop where
  | atom {Γ : List Ty} (P : String) (xs : List (Operand V Γ .ind)) : PredVars M fun v => .atom P (xs.map fun x => x.get v)
  | app1 {Γ : List Ty} {a : Ty} (f : Operand V Γ (Ty.pred1 a)) (x : Operand V Γ a) : PredVars M fun v => .app1 (f.get v) (x.get v)
  | app2 {Γ : List Ty} {a b : Ty} (f : Operand V Γ (Ty.pred2 a b)) (x : Operand V Γ a) (y : Operand V Γ b) :
      PredVars M fun v => .app2 (f.get v) (x.get v) (y.get v)
  | neg {Γ : List Ty} {φ : Env V Γ → QF V} : PredVars M φ → PredVars M fun v => .neg (φ v)
  | or {Γ : List Ty} {φ χ : Env V Γ → QF V} : PredVars M φ → PredVars M χ → PredVars M fun v => .or (φ v) (χ v)
  | all {Γ : List Ty} {τ : Ty} {φ : Env V (τ :: Γ) → QF V} : τ.ord < M → PredVars M φ → PredVars M fun v => .all fun z => φ (z, v)
theorem pred2_low {a b : Ty} : {N : Nat} → a.ord < N → b.ord < N → (Ty.pred2 a b).ord ≤ N
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, h, k => Nat.succ_le_succ (max_le' (Nat.le_of_lt_succ h) (Nat.le_of_lt_succ k))
/-- Where every place is of order less than N, an application of a predicative function, of whatever order, is of the kind `Wide true N`:
    if the function is of order above N, at most one argument is a place. -/
theorem wide_app1 {N M : Nat} {Γ : List Ty} (hΓ : ∀ τ, Plc Γ τ → τ.ord < N) {a : Ty} : (f : Operand V Γ (Ty.pred1 a)) → (x : Operand V Γ a) →
    Wide true N M fun v => .app1 (f.get v) (x.get v)
  | .plc i, x => .app1 (.plc i) x (Nat.le_of_lt (hΓ _ i))
  | .con f, .plc i => .app1 (.con f) (.plc i) (hΓ _ i)
  | .con f, .con x => .const (.app1 f x)
theorem wide_app2 {N M : Nat} {Γ : List Ty} (hΓ : ∀ τ, Plc Γ τ → τ.ord < N) {a b : Ty} : (f : Operand V Γ (Ty.pred2 a b)) →
    (x : Operand V Γ a) → (y : Operand V Γ b) →
    Wide true N M fun v => .app2 (f.get v) (x.get v) (y.get v)
  | .plc i, x, y => .app2 (.plc i) x y (Nat.le_of_lt (hΓ _ i))
  | .con f, .plc i, .plc k => .app2 (.con f) (.plc i) (.plc k) (pred2_low (hΓ _ i) (hΓ _ k))
  | .con f, .plc i, .con y => .left f (.plc i) y rfl (hΓ _ i)
  | .con f, .con x, .plc k => .right f x (.plc k) rfl (hΓ _ k)
  | .con f, .con x, .con y => .const (.app2 f x y)
theorem PredVars.put {M N : Nat} (hM : M ≤ N) {Γ : List Ty} {φ : Env V Γ → QF V} (h : PredVars M φ) :
    ∀ {Δ : List Ty} (σ : Put V Γ Δ), (∀ τ, Plc Δ τ → τ.ord < N) → Wide true N (N + 1) fun v => φ (putEnv σ v) := by
  induction h with
  | atom P xs => exact fun _ _ => .atom P _
  | app1 f x =>
    exact fun σ hΔ => .congr (fun v => congr (congrArg QF.app1 (putArg_get σ v f)) (putArg_get σ v x)) (wide_app1 hΔ (putArg σ f)
        (putArg σ x))
  | app2 f x y =>
    intro Δ σ hΔ
    exact .congr (fun v => congr (congr (congrArg QF.app2 (putArg_get σ v f)) (putArg_get σ v x)) (putArg_get σ v y))
      (wide_app2 hΔ (putArg σ f) (putArg σ x) (putArg σ y))
  | neg _ ih => exact fun σ hΔ => .neg (ih σ hΔ)
  | or _ _ ih1 ih2 => exact fun σ hΔ => .or (ih1 σ hΔ) (ih2 σ hΔ)
  | @all Γ τ φ hτ _ ih =>
    intro Δ σ hΔ
    exact .all (φ := fun v => φ (v.1, putEnv σ v.2)) (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hτ hM))
      (.congr (fun v => congrArg (fun w => φ (v.1, w)) (putEnv_shift v.1 v.2 σ).symm)
        (ih (under τ σ) fun | _, .z => Nat.lt_of_lt_of_le hτ hM | _, .s i => hΔ _ i))
/-- Let ψ(φ!ẑ, x) be written out in predicative function variables, with no function of the order of φ!, or of a higher order, as apparent
    variable: the condition of p. 55. Then it is a predicative function of φ!ẑ and x in `sys55`. For x an individual the condition is: no
    apparent variable but individuals. The condition is on a formula. Of an F! that is given, a variable, it says nothing. -/
theorem proviso_55 {a : Ty} (ψ : V (Ty.pred1 a) → V a → QF V) (h : PredVars (Ty.pred1 a).ord (Γ := [Ty.pred1 a, a]) fun v => ψ v.1 v.2.1) :
    Rep2 (sys55 (V := V)) ψ :=
  have l : (Ty.pred1 a).ord < (Ty.pred2 (Ty.pred1 a) a).ord := Nat.succ_le_succ (le_max_left' _ _)
  .compr2 rfl _ ⟨h.put (Nat.le_of_lt l) (fun _ i => .plc i) fun
      | _, .z => l
      | _, .s .z => Nat.lt_trans (Nat.lt_succ_self _) l,
    fun _ => ⟨fun x => h.put (N := (Ty.pred1 (Ty.pred1 a)).ord) (Nat.le_succ _) (Δ := [Ty.pred1 a]) (fun
        | _, .z => .plc .z
        | _, .s .z => .con x) fun | _, .z => Nat.lt_succ_self _,
      fun φ => h.put (N := (Ty.pred1 a).ord) (Nat.le_refl _) (Δ := [a]) (fun
        | _, .z => .con φ
        | _, .s .z => .plc .z) fun | _, .z => Nat.lt_succ_self _⟩⟩

/-! All matrices are admitted. -/
theorem written_wide' {N M : Nat} {q : Bool} {a : Ty} {ψ : V a → QF V} (h : Written q ψ) {Γ : List Ty} (i : Plc Γ a) :
    (Ty.pred1 a).ord ≤ N → q = false → Wide true N M fun v => ψ (i.get v) := by
  intro hN
  induction h with
  | const _ => exact fun _ => .const _
  | atom P xs => exact fun _ => .atom P _
  | app1 f => exact fun _ => .app1 (.con f) (.plc i) hN
  | left f z => exact fun _ => .left f (.plc i) z rfl hN
  | right f z => exact fun _ => .right f z (.plc i) rfl hN
  | both f => exact fun _ => .app2 (.con f) (.plc i) (.plc i) (Nat.le_trans (Nat.succ_le_succ (max_le' (Nat.le_refl _) (Nat.le_refl _))) hN)
  | arg1 z => exact fun _ => .app1 (.plc i) (.con z) (Nat.le_trans (Nat.le_succ _) hN)
  | arg2 z w => exact fun _ => .app2 (.plc i) (.con z) (.con w) (Nat.le_trans (Nat.le_succ _) hN)
  | neg _ ih => exact fun e => .neg (ih i hN e)
  | or _ _ ih1 ih2 => exact fun e => .or (ih1 i hN e) (ih2 i hN e)
  | all hq => exact fun e => nomatch hq.symm.trans e
theorem written_wide {N M : Nat} {a : Ty} {ψ : V a → QF V} (h : Written false ψ) (hN : (Ty.pred1 a).ord ≤ N) {Γ : List Ty} (i : Plc Γ a) :
    Wide true N M fun v => ψ (i.get v) := written_wide' h i hN rfl
theorem written2_wide' {q : Bool} {a b : Ty} {ψ : V a → V b → QF V} (h : Written2 q ψ) :
    q = false → Wide true (Ty.pred2 a b).ord ((Ty.pred2 a b).ord + 1) (Γ := [a, b]) fun v => ψ v.1 v.2.1 := by
    have la {a b : Ty} : (Ty.pred1 a).ord ≤ (Ty.pred2 a b).ord := Nat.succ_le_succ (le_max_left' _ _)
    have lb {a b : Ty} : (Ty.pred1 b).ord ≤ (Ty.pred2 a b).ord := Nat.succ_le_succ (le_max_right' _ _)
    induction h with
    | fst h => intro e; subst e; exact written_wide h la .z
    | snd h => intro e; subst e; exact written_wide h lb (.s .z)
    | atom P xs _ _ => exact fun _ => .atom P _
    | app2 f => exact fun _ => .app2 (.con f) (.plc .z) (.plc (.s .z)) (Nat.le_refl _)
    | swap f => exact fun _ => .app2 (.con f) (.plc (.s .z)) (.plc .z) (Nat.succ_le_succ (max_le' (le_max_right' _ _) (le_max_left' _ _)))
    | on1 => exact fun _ => .app1 (.plc .z) (.plc (.s .z)) (Nat.le_trans (Nat.le_succ _) la)
    | on1' => exact fun _ => .app1 (.plc (.s .z)) (.plc .z) (Nat.le_trans (Nat.le_succ _) lb)
    | onL w => exact fun _ => .app2 (.plc .z) (.plc (.s .z)) (.con w) (Nat.le_trans (Nat.le_succ _) la)
    | onR w => exact fun _ => .app2 (.plc .z) (.con w) (.plc (.s .z)) (Nat.le_trans (Nat.le_succ _) la)
    | onB => exact fun _ => .app2 (.plc .z) (.plc (.s .z)) (.plc (.s .z)) (Nat.le_trans (Nat.le_succ _) la)
    | onL' w => exact fun _ => .app2 (.plc (.s .z)) (.plc .z) (.con w) (Nat.le_trans (Nat.le_succ _) lb)
    | onR' w => exact fun _ => .app2 (.plc (.s .z)) (.con w) (.plc .z) (Nat.le_trans (Nat.le_succ _) lb)
    | onB' => exact fun _ => .app2 (.plc (.s .z)) (.plc .z) (.plc .z) (Nat.le_trans (Nat.le_succ _) lb)
    | neg _ ih => exact fun e => .neg (ih e)
    | or _ _ ih1 ih2 => exact fun e => .or (ih1 e) (ih2 e)
    | all hq => exact fun e => nomatch hq.symm.trans e
theorem written2_wide {a b : Ty} {ψ : V a → V b → QF V} (h : Written2 false ψ) :
    Wide true (Ty.pred2 a b).ord ((Ty.pred2 a b).ord + 1) (Γ := [a, b]) fun v => ψ v.1 v.2.1 := written2_wide' h rfl
theorem adm2_55 {a b : Ty} {ψ : V a → V b → QF V} (h : Written2 false ψ) : style55.adm2 0 ψ :=
  ⟨written2_wide h, fun _ => ⟨fun y => written_wide (h.sections.1 y) (Nat.le_refl _) .z, fun x => written_wide (h.sections.2 x)
      (Nat.le_refl _) .z⟩⟩
theorem matrices_55 : Matrices (sys55 (V := V)) :=
  ⟨rfl, fun _ h => written_wide h (Nat.le_refl _) .z, fun _ h => adm2_55 h⟩
theorem below_sysMatrices (N : Nat) : Below true N (sysMatrices (V := V)) :=
  have h1 {a : Ty} {j : Nat} (ψ : V a → QF V) (h : styleMatrices.adm1 j ψ) : style55.adm1 j ψ := h.1 ▸ written_wide h.2 (Nat.le_refl _) .z
  have h2 {a b : Ty} {j : Nat} (ψ : V a → V b → QF V) (h : styleMatrices.adm2 j ψ) : style55.adm2 j ψ := h.1 ▸ adm2_55 h.2
  { red := rfl
    out1 := fun hc _ _ ψ h => (below_55 N).out1 hc ψ (h1 ψ h)
    out2 := fun hc _ _ _ ψ h => (below_55 N).out2 hc ψ (h2 ψ h)
    one := fun hc _ _ l ψ h => (below_55 N).one hc l ψ (h1 ψ h)
    two := fun hc _ _ _ l ψ h => (below_55 N).two hc l ψ (h2 ψ h)
    left := fun hg hc _ _ l ψ h => (below_55 N).left hg hc l ψ (h2 ψ h)
    right := fun hg hc _ _ l ψ h => (below_55 N).right hg hc l ψ (h2 ψ h) }
end

/-! ## No order is enough -/
/-- `NoOrderEnough` of `sys55`: PM's ✱89·29, ✱89·33 and ✱89·34 are not theorems of it, whatever the numbers and for m > 0, and no formula
    T(R, x, y) has both of what `no_formula` says; also with ✱13·101 for functions of every order and extensionality. -/
theorem s55_not_89 : NoOrderEnough fun V => sys55 (V := V) := no_order_enough _ fun N _ => below_55 N
/-- The same of the map's system with comprehension for matrices alone. -/
theorem sysMatrices_not_89 : NoOrderEnough fun V => sysMatrices (V := V) := no_order_enough _ fun N _ => below_sysMatrices N
/-- `sys55` does not have a function of two arguments for every formula of the right order. As F!(φ!ẑ, x) is always predicative in x there,
    induction by classes of the first order would be induction by those of the second. -/
theorem s55_not_orders : ¬ ∀ V, Orders (sys55 (V := V)) := fun h =>
  not_reach (g := true) (N := 1) (Nat.lt_succ_self 0) (Nat.le_refl 1) (fun V => sys55 (V := V)) (fun _ => below_55 1) fun V =>
    .base (q10_11 fun R => q10_11 fun x => q10_11 fun y => underE _ (collapse_reach (h V) grant_55 R x y))
end WithoutRed
end PM

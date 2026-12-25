import PM.WithoutRed.Written
import PM.WithoutRed.Presupposed
/-!
  Formulas written out, with the orders of their variables: the comprehension of PM/WithoutRed/Induction/.

  `Wr N M φ` says by clauses that φ is a formula with places for finitely many variables, each of its type, in which every
  function variable that is applied, real or apparent, is of order N at most, and every apparent variable of order less than M.
  No clause compares variables, so a formula that does (PM/Exotic.lean) is not among them. Each argument is a place or a
  given variable; as an argument is of lower order than the function applied to it, all the variables of the formula are of
  order N at most (in an elementary proposition they are individuals).

  How orders are counted. Comprehension at a type of order N is for the formulas of `Wr N N`: every apparent variable in the
  formula is of lower order than the function that it defines, and a function that is given in it is of no higher order (`Wr.lvl`:
  such a formula passes the library's order check). These conventions are ours. PM's words are: "If the highest order of variable
  occurring in a function, whether as argument or as apparent variable, is a function of the nth order, then the function in which
  it occurs is of the n + 1th order" (p. 56). They do not say how a function counts that is given. That it counts at its own order
  is how PM's examples have it: with φ assigned, φ!x is a predicative function of x (p. 55), and (ψ) . f!(φ!ẑ, ψ!ẑ, x), "where f is
  given", a predicative function of φ!ẑ and x (p. 56). Russell's μₘ, "a variable class of the mth order" (1925, p. 650), is here a
  variable for functions of order m. There are variables, real and apparent, for functions of every order, which PM holds it can
  do without (pp. 56, 173).

  PM does not state this comprehension. ✱9·15 says that where there is a proposition φa there is a function φx̂ (p. 138), but not of what
  order. That PM has it apart from the axiom of reducibility is a reading (Landini 1998, p. 267, holds that its comprehension
  principles are its reducibility schemata). `Orders S`: the system S has at least this comprehension. It is
  what the theorems of Grant.lean assume; those of Ancestral.lean need the half of it that is about functions of one argument
  (`Orders1`).

  `Wide g N M` is wider, and is for what is refuted. A part without the places may be any formula of any order. With g = `true`
  it has besides F!(z, x) and F!(x, z), z given, for F! of every order. Of F!(φ!ẑ, x) PM says: "If our function contains
  no first-order function as apparent variable, we shall obtain a predicative function of x if we assign a value to φ!ẑ", and
  if it does contain one, the assignment "gives us a second-order function of x" (p. 55). So g = `true` goes with a condition on
  which F! there are (`Below.left`, `Below.right`); without one the axiom of reducibility returns
  (`grant_iff_red`, PM/WithoutRed/Induction/Grant.lean).

  `Below g N S` is the kind of system that is refuted: neither ✱12·1 nor ✱12·11, and at the types of order N at most only formulas
  of `Wide g N (N + 1)`. At the types of higher order it may have any formula written out. It has no other rules than those of
  PM/Quant.lean: a system with ✱89·33 as a rule is not one of this kind.
-/
namespace PM
namespace WithoutRed
open QF

/-- φ!ẑ, f!(φ̂!ẑ), …: the n-th of the types got from a by "predicative function of". -/
def tower (a : Ty) : Nat → Ty
  | 0 => a
  | n + 1 => Ty.pred1 (tower a n)
theorem tower_ord (a : Ty) : ∀ n, (tower a n).ord = a.ord + n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (tower_ord a n)

set_option genInjectivity false in
/-- A place for a variable of type τ in the list. -/
inductive Plc : List Ty → Ty → Type where
  | z {τ : Ty} {Γ : List Ty} : Plc (τ :: Γ) τ
  | s {τ σ : Ty} {Γ : List Ty} : Plc Γ τ → Plc (σ :: Γ) τ
def Plc.get {V : Ty → Type} : {Γ : List Ty} → {τ : Ty} → Plc Γ τ → Env V Γ → V τ
  | _, _, .z, v => v.1
  | _, _, .s i, v => Plc.get i v.2
set_option genInjectivity false in
/-- What may stand as an argument or be applied: a place, or a given variable. -/
inductive Operand (V : Ty → Type) (Γ : List Ty) (τ : Ty) : Type where
  | plc : Plc Γ τ → Operand V Γ τ
  | con : V τ → Operand V Γ τ
def Operand.get {V : Ty → Type} {Γ : List Ty} {τ : Ty} : Operand V Γ τ → Env V Γ → V τ
  | .plc i, v => i.get v
  | .con c, _ => c

section
variable {V : Ty → Type}
/-- φ is a formula with places Γ, each function variable applied in it being of order N at most and each apparent variable of
    order less than M. -/
inductive Wr (N M : Nat) : {Γ : List Ty} → (Env V Γ → QF V) → Prop where
  | atom {Γ : List Ty} (P : String) (xs : List (Operand V Γ .ind)) : Wr N M fun v => .atom P (xs.map fun x => x.get v)
  | app1 {Γ : List Ty} {a : Ty} {k : Nat} (f : Operand V Γ (.fn1 a k)) (x : Operand V Γ a) : (Ty.fn1 a k).ord ≤ N →
      Wr N M fun v => .app1 (f.get v) (x.get v)
  | app2 {Γ : List Ty} {a b : Ty} {k : Nat} (f : Operand V Γ (.fn2 a b k)) (x : Operand V Γ a) (y : Operand V Γ b) :
      (Ty.fn2 a b k).ord ≤ N → Wr N M fun v => .app2 (f.get v) (x.get v) (y.get v)
  | neg {Γ : List Ty} {φ : Env V Γ → QF V} : Wr N M φ → Wr N M fun v => .neg (φ v)
  | or {Γ : List Ty} {φ χ : Env V Γ → QF V} : Wr N M φ → Wr N M χ → Wr N M fun v => .or (φ v) (χ v)
  | all {Γ : List Ty} {τ : Ty} {φ : Env V (τ :: Γ) → QF V} : τ.ord < M → Wr N M φ → Wr N M fun v => .all fun z => φ (z, v)

theorem Wr.mono {N M N' M' : Nat} (hN : N ≤ N') (hM : M ≤ M') {Γ : List Ty} {φ : Env V Γ → QF V} (h : Wr N M φ) : Wr N' M' φ := by
  induction h with
  | atom P xs => exact .atom P xs
  | app1 f x h => exact .app1 f x (Nat.le_trans h hN)
  | app2 f x y h => exact .app2 f x y (Nat.le_trans h hN)
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all h _ ih => exact .all (Nat.lt_of_lt_of_le h hM) ih
theorem Wr.imp {N M : Nat} {Γ : List Ty} {φ χ : Env V Γ → QF V} (h : Wr N M φ) (k : Wr N M χ) : Wr N M fun v => imp (φ v) (χ v) :=
    h.neg.or k
theorem Wr.and {N M : Nat} {Γ : List Ty} {φ χ : Env V Γ → QF V} (h : Wr N M φ) (k : Wr N M χ) : Wr N M fun v => QF.and (φ v) (χ v) :=
  (h.neg.or k.neg).neg
theorem Wr.ex {N M : Nat} {Γ : List Ty} {τ : Ty} {φ : Env V (τ :: Γ) → QF V} (ht : τ.ord < M) (h : Wr N M φ) :
    Wr N M fun v => ex fun z => φ (z, v) := (Wr.all ht h.neg).neg
/-- A formula of `Wr N N` passes the library's order check at N, N > 0, with each real function variable at its own order. -/
theorem Wr.lvl {N : Nat} (hN : 0 < N) {Γ : List Ty} {φ : Env V Γ → QF V} (h : Wr N N φ) (v : Env V Γ) : Lvl (φ v) N := by
  induction h with
  | atom _ _ => exact .atom hN
  | app1 _ _ h => exact .app1 h
  | app2 _ _ _ h => exact .app2 h
  | neg _ ih => exact .neg (ih v)
  | or _ _ ih1 ih2 => exact .or (ih1 v) (ih2 v)
  | all h _ ih => exact .all h fun z => ih (z, v)

/-! ## Wider formulas, for what is refuted -/
/-- `Wr N M` with more: any formula p without the places, whatever its order; in an elementary proposition any terms; and, with
    g = `true`, F!(x, z) and F!(z, x) for a given z of any type and F! of any order, x standing where a predicative
    function of it is of order N at most. A formula that is the same as one of these at all values of the places is one too
    (`congr`). -/
inductive Wide (g : Bool) (N M : Nat) : {Γ : List Ty} → (Env V Γ → QF V) → Prop where
  | const {Γ : List Ty} (p : QF V) : Wide g N M (Γ := Γ) fun _ => p
  | atom {Γ : List Ty} (P : String) (xs : Env V Γ → List (V .ind)) : Wide g N M fun v => .atom P (xs v)
  | app1 {Γ : List Ty} {a : Ty} {k : Nat} (f : Operand V Γ (.fn1 a k)) (x : Operand V Γ a) : (Ty.fn1 a k).ord ≤ N →
      Wide g N M fun v => .app1 (f.get v) (x.get v)
  | app2 {Γ : List Ty} {a b : Ty} {k : Nat} (f : Operand V Γ (.fn2 a b k)) (x : Operand V Γ a) (y : Operand V Γ b) :
      (Ty.fn2 a b k).ord ≤ N → Wide g N M fun v => .app2 (f.get v) (x.get v) (y.get v)
  | left {Γ : List Ty} {a b : Ty} (F : V (Ty.pred2 a b)) (x : Operand V Γ a) (z : V b) : g = true → (Ty.pred1 a).ord ≤ N →
      Wide g N M fun v => .app2 F (x.get v) z
  | right {Γ : List Ty} {a b : Ty} (F : V (Ty.pred2 b a)) (z : V b) (x : Operand V Γ a) : g = true → (Ty.pred1 a).ord ≤ N →
      Wide g N M fun v => .app2 F z (x.get v)
  | neg {Γ : List Ty} {φ : Env V Γ → QF V} : Wide g N M φ → Wide g N M fun v => .neg (φ v)
  | or {Γ : List Ty} {φ χ : Env V Γ → QF V} : Wide g N M φ → Wide g N M χ → Wide g N M fun v => .or (φ v) (χ v)
  | all {Γ : List Ty} {τ : Ty} {φ : Env V (τ :: Γ) → QF V} : τ.ord < M → Wide g N M φ → Wide g N M fun v => .all fun z => φ (z, v)
  | congr {Γ : List Ty} {φ χ : Env V Γ → QF V} : (∀ v, χ v = φ v) → Wide g N M φ → Wide g N M χ
theorem Wide.mono {g : Bool} {N M N' M' : Nat} (hN : N ≤ N') (hM : M ≤ M') {Γ : List Ty} {φ : Env V Γ → QF V} (h : Wide g N M φ) :
    Wide g N' M' φ := by
  induction h with
  | const p => exact .const p
  | atom P xs => exact .atom P xs
  | app1 f x h => exact .app1 f x (Nat.le_trans h hN)
  | app2 f x y h => exact .app2 f x y (Nat.le_trans h hN)
  | left F x z e h => exact .left F x z e (Nat.le_trans h hN)
  | right F z x e h => exact .right F z x e (Nat.le_trans h hN)
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all h _ ih => exact .all (Nat.lt_of_lt_of_le h hM) ih
  | congr e _ ih => exact .congr e ih
theorem Wr.wide {g : Bool} {N M : Nat} {Γ : List Ty} {φ : Env V Γ → QF V} (h : Wr N M φ) : Wide g N M φ := by
  induction h with
  | atom P xs => exact .atom P _
  | app1 f x h => exact .app1 f x h
  | app2 f x y h => exact .app2 f x y h
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all h _ ih => exact .all h ih
theorem Wide.imp {g : Bool} {N M : Nat} {Γ : List Ty} {φ χ : Env V Γ → QF V} (h : Wide g N M φ) (k : Wide g N M χ) :
    Wide g N M fun v => imp (φ v) (χ v) := h.neg.or k
theorem Wide.and {g : Bool} {N M : Nat} {Γ : List Ty} {φ χ : Env V Γ → QF V} (h : Wide g N M φ) (k : Wide g N M χ) :
    Wide g N M fun v => QF.and (φ v) (χ v) := (h.neg.or k.neg).neg
theorem Wide.ex {g : Bool} {N M : Nat} {Γ : List Ty} {τ : Ty} {φ : Env V (τ :: Γ) → QF V} (ht : τ.ord < M) (h : Wide g N M φ) :
    Wide g N M fun v => ex fun z => φ (z, v) := (Wide.all ht h.neg).neg
/-- What g = `true` adds is an addition. -/
theorem Wide.any {g : Bool} {N M : Nat} {Γ : List Ty} {φ : Env V Γ → QF V} (h : Wide false N M φ) : Wide g N M φ := by
  induction h with
  | const p => exact .const p
  | atom P xs => exact .atom P xs
  | app1 f x h => exact .app1 f x h
  | app2 f x y h => exact .app2 f x y h
  | left _ _ _ e _ => cases e
  | right _ _ _ e _ => cases e
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all h _ ih => exact .all h ih
  | congr e _ ih => exact .congr e ih
/-- ψ is written out, as a function of x, in variables of whatever orders. -/
def Out1 {a : Ty} (ψ : V a → QF V) : Prop := ∃ g N M, Wide g N M (Γ := [a]) fun v => ψ v.1
/-- The same as a function of two variables. -/
def Out2 {a b : Ty} (ψ : V a → V b → QF V) : Prop := ∃ g N M, Wide g N M (Γ := [a, b]) fun v => ψ v.1 v.2.1

/-! ## Substitution -/
/-- Something put for each place: another place, or a given variable. -/
abbrev Put (V : Ty → Type) (Γ Δ : List Ty) : Type := ∀ τ, Plc Γ τ → Operand V Δ τ
def putEnv {Δ : List Ty} : {Γ : List Ty} → Put V Γ Δ → Env V Δ → Env V Γ
  | [], _, _ => ()
  | _ :: _, σ, v => ((σ _ .z).get v, putEnv (fun τ i => σ τ (.s i)) v)
theorem putEnv_get {Δ : List Ty} : {Γ : List Ty} → (σ : Put V Γ Δ) → (v : Env V Δ) → {τ : Ty} → (i : Plc Γ τ) →
    i.get (putEnv σ v) = (σ τ i).get v
  | _ :: _, _, _, _, .z => rfl
  | _ :: _, σ, v, _, .s i => putEnv_get (fun τ i => σ τ (.s i)) v i
def putArg {Γ Δ : List Ty} (σ : Put V Γ Δ) {τ : Ty} : Operand V Γ τ → Operand V Δ τ
  | .plc i => σ τ i
  | .con c => .con c
theorem putArg_get {Γ Δ : List Ty} (σ : Put V Γ Δ) (v : Env V Δ) {τ : Ty} : (x : Operand V Γ τ) → x.get (putEnv σ v) = (putArg σ x).get v
  | .plc i => putEnv_get σ v i
  | .con _ => rfl
def shift {Δ : List Ty} {τ ρ : Ty} : Operand V Δ τ → Operand V (ρ :: Δ) τ
  | .plc i => .plc (.s i)
  | .con c => .con c
def under {Γ Δ : List Ty} (ρ : Ty) (σ : Put V Γ Δ) : Put V (ρ :: Γ) (ρ :: Δ)
  | _, .z => .plc .z
  | τ, .s i => shift (σ τ i)
theorem shift_get {Δ : List Ty} {τ ρ : Ty} (z : V ρ) (v : Env V Δ) : (x : Operand V Δ τ) → (shift x).get (z, v) = x.get v
  | .plc _ => rfl
  | .con _ => rfl
theorem putEnv_shift {Δ : List Ty} {ρ : Ty} (z : V ρ) (v : Env V Δ) : {Γ : List Ty} → (σ : Put V Γ Δ) →
    putEnv (fun τ i => shift (σ τ i)) (z, v) = putEnv σ v
  | [], _ => rfl
  | _ :: _, σ => congr (congrArg Prod.mk (shift_get z v (σ _ .z))) (putEnv_shift z v fun τ i => σ τ (.s i))
theorem putEnv_eq {Δ : List Ty} {v : Env V Δ} : {Γ : List Ty} → (σ : Put V Γ Δ) → (w : Env V Γ) → (∀ τ i, (σ τ i).get v = i.get w) →
    putEnv σ v = w
  | [], _, _, _ => rfl
  | _ :: _, σ, w, h => congr (congrArg Prod.mk (h _ .z)) (putEnv_eq (fun τ i => σ τ (.s i)) w.2 fun τ i => h τ (.s i))
/-- What a formula of `Wide` becomes when other places or given variables are put for its places is one too. -/
theorem Wide.put {g : Bool} {N M : Nat} {Γ : List Ty} {φ : Env V Γ → QF V} (h : Wide g N M φ) :
    ∀ {Δ : List Ty} (σ : Put V Γ Δ), Wide g N M fun v => φ (putEnv σ v) := by
  induction h with
  | const p => exact fun _ => .const p
  | atom P xs => exact fun σ => .atom P fun v => xs (putEnv σ v)
  | app1 f x h =>
    exact fun σ => .congr (fun v => _root_.congr (congrArg QF.app1 (putArg_get σ v f)) (putArg_get σ v x))
      (.app1 (putArg σ f) (putArg σ x) h)
  | app2 f x y h =>
    exact fun σ => .congr (fun v => _root_.congr (_root_.congr (congrArg QF.app2 (putArg_get σ v f)) (putArg_get σ v x)) (putArg_get σ v y))
      (.app2 (putArg σ f) (putArg σ x) (putArg σ y) h)
  | left F x z e h => exact fun σ => .congr (fun v => congrArg (fun x => QF.app2 F x z) (putArg_get σ v x)) (.left F (putArg σ x) z e h)
  | right F z x e h => exact fun σ => .congr (fun v => congrArg (QF.app2 F z) (putArg_get σ v x)) (.right F z (putArg σ x) e h)
  | neg _ ih => exact fun σ => .neg (ih σ)
  | or _ _ ih1 ih2 => exact fun σ => .or (ih1 σ) (ih2 σ)
  | @all Γ τ φ hτ _ ih =>
    intro Δ σ
    exact .all (φ := fun v => φ (v.1, putEnv σ v.2)) hτ
      (.congr (fun v => congrArg (fun w => φ (v.1, w)) (putEnv_shift v.1 v.2 σ).symm) (ih (under τ σ)))
  | congr e _ ih => exact fun σ => .congr (fun v => e (putEnv σ v)) (ih σ)

/-! ## Systems -/
/-- The system has comprehension for functions of one argument at least for the formulas written out, at every type and order: a
    formula in which no function variable is of higher order than the type, and every apparent variable of lower. -/
structure Orders1 (S : Sys V) : Prop where
  compr : S.compr = true
  one : ∀ {a : Ty} {j : Nat} (ψ : V a → QF V), Wr (Ty.fn1 a j).ord (Ty.fn1 a j).ord (Γ := [a]) (fun v => ψ v.1) → S.style.adm1 j ψ
/-- The same for functions of one and of two arguments: comprehension by orders. -/
structure Orders (S : Sys V) : Prop extends Orders1 S where
  two : ∀ {a b : Ty} {j : Nat} (ψ : V a → V b → QF V), Wr (Ty.fn2 a b j).ord (Ty.fn2 a b j).ord (Γ := [a, b]) (fun v => ψ v.1 v.2.1) →
    S.style.adm2 j ψ
/-- The system has neither ✱12·1 nor ✱12·11. If it has comprehension, then every formula it admits is written out, and at the
    types of order N at most it is one of `Wide g N (N + 1)`. Nothing is asked about the orders below N among themselves: a
    formula in variables of order N may be admitted at order 1, which is the axiom of reducibility for functions of order N at
    most. If g = `true`, so that F!(z, x) counts as predicative in x, then F! has to be such that this is so (`left`, `right`): a
    formula admitted for a predicative function of two arguments is of `Wide g N (N + 1)` in the one, a value being assigned
    to the other, where a predicative function of the one is of order N at most. -/
structure Below (g : Bool) (N : Nat) (S : Sys V) : Prop where
  red : S.red = false
  out1 : S.compr = true → ∀ {a : Ty} {j : Nat} (ψ : V a → QF V), S.style.adm1 j ψ → Out1 ψ
  out2 : S.compr = true → ∀ {a b : Ty} {j : Nat} (ψ : V a → V b → QF V), S.style.adm2 j ψ → Out2 ψ
  one : S.compr = true → ∀ {a : Ty} {j : Nat}, (Ty.fn1 a j).ord ≤ N → ∀ ψ : V a → QF V, S.style.adm1 j ψ →
    Wide g N (N + 1) (Γ := [a]) fun v => ψ v.1
  two : S.compr = true → ∀ {a b : Ty} {j : Nat}, (Ty.fn2 a b j).ord ≤ N → ∀ ψ : V a → V b → QF V, S.style.adm2 j ψ →
    Wide g N (N + 1) (Γ := [a, b]) fun v => ψ v.1 v.2.1
  left : g = true → S.compr = true → ∀ {a b : Ty}, (Ty.pred1 a).ord ≤ N → ∀ ψ : V a → V b → QF V, S.style.adm2 0 ψ →
    ∀ y, Wide g N (N + 1) (Γ := [a]) fun v => ψ v.1 y
  right : g = true → S.compr = true → ∀ {a b : Ty}, (Ty.pred1 b).ord ≤ N → ∀ ψ : V a → V b → QF V, S.style.adm2 0 ψ →
    ∀ x, Wide g N (N + 1) (Γ := [b]) fun v => ψ x v.1

/-- Comprehension at every type for the formulas written out, with every apparent variable of lower order than the type, and no
    axiom of reducibility. That is the rule of p. 56, by the conventions above. F!(φ!ẑ, x) is not counted as predicative in x: F! may
    contain first-order functions as apparent variables, as in the function (ψ) . f!(φ!ẑ, ψ!ẑ, x) of φ!ẑ and x, which PM calls
    predicative on p. 56. -/
def styleOrders : Style V where
  adm1 {a} j ψ := Wr (Ty.fn1 a j).ord (Ty.fn1 a j).ord (Γ := [a]) fun v => ψ v.1
  adm2 {a b} j ψ := Wr (Ty.fn2 a b j).ord (Ty.fn2 a b j).ord (Γ := [a, b]) fun v => ψ v.1 v.2.1
abbrev sysOrders : Sys V := Sys.predicative styleOrders
theorem orders_sys : Orders (sysOrders (V := V)) := { compr := rfl, one := fun _ h => h, two := fun _ h => h }
/-- That one system is of the kind `Below false N` for every N. -/
theorem below_sys (N : Nat) : Below false N (sysOrders (V := V)) where
  red := rfl
  out1 _ _ _ _ h := ⟨false, _, _, h.wide⟩
  out2 _ _ _ _ _ h := ⟨false, _, _, h.wide⟩
  one _ _ _ h _ k := (k.mono h (Nat.le_succ_of_le h)).wide
  two _ _ _ _ h _ k := (k.mono h (Nat.le_succ_of_le h)).wide
  left := nofun
  right := nofun
/-- The same with apparent variables of the type's own order admitted, and with any formula as a part without places. That is more than
    the rule of p. 56 allows: x = a has a predicative equivalent here (`own_beyond_55`, PM/WithoutRed/Induction/Page55.lean). -/
def styleOwn : Style V where
  adm1 {a} j ψ := Wide false (Ty.fn1 a j).ord ((Ty.fn1 a j).ord + 1) (Γ := [a]) fun v => ψ v.1
  adm2 {a b} j ψ := Wide false (Ty.fn2 a b j).ord ((Ty.fn2 a b j).ord + 1) (Γ := [a, b]) fun v => ψ v.1 v.2.1
abbrev sysOwn : Sys V := Sys.predicative styleOwn
theorem orders_own : Orders (sysOwn (V := V)) :=
  { compr := rfl, one := fun _ h => (h.mono (Nat.le_refl _) (Nat.le_succ _)).wide,
    two := fun _ h => (h.mono (Nat.le_refl _) (Nat.le_succ _)).wide }
theorem below_own (N : Nat) : Below false N (sysOwn (V := V)) where
  red := rfl
  out1 _ _ _ _ h := ⟨_, _, _, h⟩
  out2 _ _ _ _ _ h := ⟨_, _, _, h⟩
  one _ _ _ h _ k := k.mono h (Nat.succ_le_succ h)
  two _ _ _ _ h _ k := k.mono h (Nat.succ_le_succ h)
  left := nofun
  right := nofun
/-- The widest style of the kind `Below false N`: at a type of order N at most every formula of `Wide false N (N + 1)`, and at a
    type of higher order every formula written out. -/
def styleGap (N : Nat) : Style V where
  adm1 {a} j ψ := Out1 ψ ∧ ((Ty.fn1 a j).ord ≤ N → Wide false N (N + 1) (Γ := [a]) fun v => ψ v.1)
  adm2 {a b} j ψ := Out2 ψ ∧ ((Ty.fn2 a b j).ord ≤ N → Wide false N (N + 1) (Γ := [a, b]) fun v => ψ v.1 v.2.1)
abbrev sysGap (N : Nat) : Sys V := Sys.predicative (styleGap N)
theorem orders_gap (N : Nat) : Orders (sysGap (V := V) N) :=
  { compr := rfl, one := fun _ h => ⟨⟨false, _, _, h.wide⟩, fun k => (h.mono k (Nat.le_succ_of_le k)).wide⟩,
    two := fun _ h => ⟨⟨false, _, _, h.wide⟩, fun k => (h.mono k (Nat.le_succ_of_le k)).wide⟩ }
theorem below_gap (N : Nat) : Below false N (sysGap (V := V) N) where
  red := rfl
  out1 _ _ _ _ h := h.1
  out2 _ _ _ _ _ h := h.1
  one _ _ _ h _ k := k.2 h
  two _ _ _ _ h _ k := k.2 h
  left := nofun
  right := nofun
/-- For functions of one argument, the widest style of the kind `Below g N`; for functions of two, nothing. What is proved in it
    is true wherever one of the systems of this kind is. -/
def styleOne (g : Bool) (N : Nat) : Style V where
  adm1 {a} j ψ := Out1 ψ ∧ ((Ty.fn1 a j).ord ≤ N → Wide g N (N + 1) (Γ := [a]) fun v => ψ v.1)
  adm2 _ _ := False
abbrev sysOne (g : Bool) (N : Nat) : Sys V := Sys.predicative (styleOne g N)
theorem orders_one (g : Bool) (N : Nat) : Orders1 (sysOne (V := V) g N) :=
  ⟨rfl, fun _ h => ⟨⟨g, _, _, h.wide⟩, fun k => (h.mono k (Nat.le_succ_of_le k)).wide⟩⟩
theorem below_one (g : Bool) (N : Nat) : Below g N (sysOne (V := V) g N) where
  red := rfl
  out1 _ _ _ _ h := h.1
  out2 _ _ _ _ _ h := h.elim
  one _ _ _ h _ k := k.2 h
  two _ _ _ _ _ _ k := k.elim
  left _ _ _ _ _ _ k := k.elim
  right _ _ _ _ _ _ k := k.elim
/-- A system with no comprehension and without ✱12·1, ✱12·11 is of the kind `Below g N`. -/
theorem below_base (st : Style V) (g : Bool) (N : Nat) : Below g N (Sys.base st) :=
  ⟨rfl, nofun, nofun, nofun, nofun, fun _ => nofun, fun _ => nofun⟩
end
end WithoutRed
end PM

import PM.WithoutRed.OneStep.Deduction
import PM.WithoutRed.Induction.Refuted
/-!
  Relative products that are given: single instances of ✱12·11, one step down.

  By ✱34·01 the relative product P | Q is `x̂ẑ{(∃y) . xPy . yQz}`. Where P is a relation of members of a type a to relations between such
  members, and Q goes back, both being predicative, the function `(∃S) . P!(x, S) . Q!(S, y)` of x and y is of the order next above the
  lowest that x and y allow. `LAt a` says that for all such P and Q some predicative function of x and y has its values. That is ✱12·11 at
  one kind of function (`prodAt_red`), and nothing else: with comprehension by orders it is equivalent to ✱12·11 for all functions of x and y
  of the order next above the lowest (`lAt_iff_step`, PM/WithoutRed/OneStep/Product.lean).

  `LU` is `LAt` at individuals: relations of individuals to relations of individuals. `LB` is `LAt` at the type of relations between
  individuals. So one theorem about `LAt a` for every type a is a theorem about both.

  Which systems. The theorems are about every system S that grants what the third reading grants, `Presupposes .presupposed S`
  (PM/WithoutRed/Presupposed.lean): the apparent variables that an argument presupposes (p. 57). They have the form `⊢ : LAt a . ⊃ . …`, so ✱12·1
  and ✱12·11 enter only as the supposition written out. The systems with comprehension by orders (p. 56) of PM/WithoutRed/Induction/ grant
  that much and more (`Orders.presupposes`); where a theorem needs the more, it says `Orders S` or `Presupposes .orders S`.
-/
namespace PM
namespace WithoutRed
open QF

section statements
variable {V : Ty → Type} {a b c : Ty}
/-- The relations between members of a -/
abbrev Rl (a : Ty) : Ty := Ty.pred2 a a
/-- `(∃S) . P!(x, S) . Q!(S, y)`, the body of P | Q (✱34·01) -/
abbrev relProd (P : V (Ty.pred2 a c)) (Q : V (Ty.pred2 c b)) (x : V a) (y : V b) : QF V := ex fun S => QF.and (.app2 P x S) (.app2 Q S y)
/-- ✱12·11 at the function ψ: `(∃f) : ψ(x, y) . ≡ₓ,ᵧ . f!(x, y)` -/
abbrev red2At (ψ : V a → V b → QF V) : QF V := ex fun f : V (Ty.pred2 a b) => fiff2 ψ fun x y => .app2 f x y
/-- For all predicative P and Q some predicative relation agrees with P | Q. -/
abbrev prodAt (a c b : Ty) : QF V := .all fun P : V (Ty.pred2 a c) => .all fun Q : V (Ty.pred2 c b) => red2At (relProd P Q)
/-- The same with relations between members of a in the middle -/
abbrev LAt (a : Ty) : QF V := prodAt a (Rl a) a
/-- at individuals, -/
abbrev LU : QF V := LAt .ind
/-- and at relations between individuals -/
abbrev LB : QF V := LAt (Rl .ind)
/-- ✱12·11 for all functions of x and y whose order is k above the lowest -/
abbrev red2For (a b : Ty) (k : Nat) : QF V := .all fun F : V (.fn2 a b k) => red2At fun x y => .app2 F x y
end statements

variable {V : Ty → Type} {S : Sys V} {a b c : Ty}
/-- With ✱12·11 it is a theorem, at any three types: ✱12·11 at one function, for all P and Q. -/
theorem prodAt_red [Reducibility S] (a c b : Ty) : QThm S (prodAt a c b) := q10_11 fun P => q10_11 fun Q => q12_11 (relProd P Q)
theorem lu_red [Reducibility S] : QThm S LU := prodAt_red _ _ _
theorem lb_red [Reducibility S] : QThm S LB := prodAt_red _ _ _
/-- P | Q is written out with variables of the order of its middle type, and is of the order next above. -/
theorem relProd_wr {N M : Nat} (P : V (Ty.pred2 a c)) (Q : V (Ty.pred2 c b)) (hP : (Ty.pred2 a c).ord ≤ N) (hQ : (Ty.pred2 c b).ord ≤ N)
    (hc : c.ord < M) :
    Wr N M (Γ := [a, b]) fun v => relProd P Q v.1 v.2.1 :=
  .ex hc (.and (.app2 (.con P) (.plc (.s .z)) (.plc .z) hP) (.app2 (.con Q) (.plc .z) (.plc (.s (.s .z))) hQ))

/-! ## What the third reading grants is granted by comprehension by orders -/
def Place.plc {Γ : List Ty} {τ : Ty} : Place Γ τ → Plc Γ τ
  | .z => .z
  | .s i => .s i.plc
theorem Place.plc_get {τ : Ty} : {Γ : List Ty} → (i : Place Γ τ) → (fun e : Env V Γ => i.get e) = fun e => i.plc.get e
  | _, .z => rfl
  | σ :: Γ, .s i => congrArg (fun (g : Env V Γ → V τ) (e : Env V (σ :: Γ)) => g e.2) i.plc_get
def Term.arg {Γ : List Ty} {τ : Ty} : Term V Γ τ → Operand V Γ τ
  | .place i => .plc i.plc
  | .var c => .con c
theorem Term.arg_get {Γ : List Ty} {τ : Ty} : (t : Term V Γ τ) → (fun e : Env V Γ => t.get e) = fun e => t.arg.get e
  | .place i => i.plc_get
  | .var _ => rfl
theorem Term.args_get {Γ : List Ty} {τ : Ty} (xs : List (Term V Γ τ)) :
    (fun e : Env V Γ => xs.map (·.get e)) = fun e => (xs.map Term.arg).map (·.get e) := by
  induction xs with
  | nil => rfl
  | cons t xs ih => exact congr (congrArg (fun g h => fun e => g e :: h e) t.arg_get) ih
theorem app1_eq {E : Type} {k : Nat} {f f' : E → V (.fn1 a k)} {x x' : E → V a} (h : f = f') (h' : x = x') :
    (fun e => QF.app1 (f e) (x e)) = fun e => .app1 (f' e) (x' e) := by cases h; cases h'; rfl
theorem app2_eq {E : Type} {k : Nat} {f f' : E → V (.fn2 a b k)} {x x' : E → V a} {y y' : E → V b} (h : f = f') (h' : x = x') (h'' : y = y') :
    (fun e => QF.app2 (f e) (x e) (y e)) = fun e => .app2 (f' e) (x' e) (y' e) := by cases h; cases h'; cases h''; rfl
theorem Wr.of_eq {N M : Nat} {Γ : List Ty} {φ χ : Env V Γ → QF V} (e : φ = χ) (h : Wr N M χ) : Wr N M φ := e ▸ h
/-- A formula of `Frm`, as one of `Wr` -/
theorem Frm.wr {P : Ty → Bool} {n M : Nat} (hP : ∀ τ, P τ = true → τ.ord < M) : {Γ : List Ty} → (A : Frm V Γ) → A.Ok P n → Wr (n + 1) M A.den
  | _, .atom p xs, _ => .of_eq (congrArg (fun g => fun e => QF.atom p (g e)) (Term.args_get xs)) (.atom p _)
  | _, .app1 f x, h => .of_eq (app1_eq f.arg_get x.arg_get) (.app1 f.arg x.arg h.1)
  | _, .app2 f x y, h =>
    .of_eq (app2_eq f.arg_get x.arg_get y.arg_get) (.app2 f.arg x.arg y.arg h.1)
  | _, .neg A, h => .neg (wr hP A h)
  | _, .or A B, h => .or (wr hP A h.1) (wr hP B h.2)
  | _, .all τ A, h => .all (hP τ h.1) (wr hP A h.2)
theorem Within.wr {w : Apparent} {ψ : V a → QF V} : Within w ψ → Wr (Ty.pred1 a).ord (Ty.pred1 a).ord (Γ := [a]) fun v => ψ v.1
  | ⟨A, h, e⟩ => e ▸ A.wr (fun _ k => Nat.lt_succ_of_le (w.ord k)) h
theorem Within2.wr {w : Apparent} {ψ : V a → V b → QF V} : Within2 w ψ → Wr (Ty.pred2 a b).ord (Ty.pred2 a b).ord (Γ := [a, b]) fun v => ψ v.1 v.2.1
  | ⟨A, h, e⟩ => e ▸ A.wr (fun _ k => Nat.lt_succ_of_le (w.ord2 k)) h
/-- Comprehension by orders grants what the third reading grants, and more widely what goes by order. -/
theorem Orders.presupposes (hS : Orders S) (w : Apparent) : Presupposes w S := ⟨hS.compr, fun ψ h => hS.one ψ h.wr, fun ψ h => hS.two ψ h.wr⟩
end WithoutRed
end PM

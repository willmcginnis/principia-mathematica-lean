import PM.WithoutRed.Induction.Forcing
import PM.WithoutRed.Induction.Formulas
import PM.Reducibility.Extension
/-!
  ✱13·101 for functions of every order, and extensionality, as further primitive propositions (`Ext`), and structures in which
  both are true.

  Without the axiom of reducibility two terms that are identical by ✱13·01 may differ in a function that is not predicative (PM,
  p. 177), and two functions with the same values need not be identical. A structure in which that happens could refute a
  proposition for that reason alone. So both are granted, and the refutations of PM/WithoutRed/Induction/ are for the systems with these
  added (`QThmWith S Ext`, PM/Reducibility/Extension.lean: what follows by ✱1·1 and ✱10·11 from the theorems of S and these formulas):
  - `x = y . ⊃ . ψx ⊃ ψy` for every formula ψ written out, in variables for functions of every order. PM proves this by ✱12·1 (✱13·101),
    and says that without the axiom it "would have to be a primitive proposition" (p. 177);
  - `φx ≡ₓ χx . ⊃ . φẑ = χẑ` for functions φ, χ of any one type, and likewise for functions of two arguments. The second edition
    has this formula (p. xxxix). Here φ and χ are of one type.

  Together they give `φx ≡ₓ χx . ⊃ . f(φẑ) ≡ f(χẑ)` for every function f of functions, of every order (`ext_functions`); "all
  functions of functions are extensional" (p. xxxix), inside one type. They do not carry anything from one order to another:
  here functions of different orders are not arguments of the same function.

  `Equality M` is an equality for the values of a structure M that its functions respect, and that holds of two functions if they
  have the same values. Where there is one, identity by ✱13·01 is that equality (`ident_iff`), every formula written out respects
  it (`wide_resp`), and the formulas of `Ext` are true (`ext_true`).
-/
namespace PM
namespace WithoutRed
open QF

section
variable {V : Ty → Type}
/-- ✱13·101 at every formula written out, and extensionality at every type of functions. -/
inductive Ext : QF V → Prop where
  | ident {a : Ty} (ψ : V a → QF V) (h : Out1 ψ) (x y : V a) : Ext (imp (ident x y) (imp (ψ x) (ψ y)))
  | one {a : Ty} {j : Nat} (φ χ : V (.fn1 a j)) : Ext (imp (fiff (fun x => .app1 φ x) fun x => .app1 χ x) (ident φ χ))
  | two {a b : Ty} {j : Nat} (φ χ : V (.fn2 a b j)) : Ext (imp (fiff2 (fun x y => .app2 φ x y) fun x y => .app2 χ x y) (ident φ χ))
theorem syllW {S : Sys V} {A : QF V → Prop} {p q r : QF V} (h : QThmWith S A (imp p q)) (k : QThmWith S A (imp q r)) :
    QThmWith S A (imp p r) := .mp k (.mp h (.base (QL.t2_06 _ _ _)))
/-- `φx ≡ₓ χx . ⊃ . f(φẑ) ⊃ f(χẑ)`, for φ and χ of any one type and f of any order: functions of functions are extensional. As φ and χ
    may change places, the last may be read as an equivalence. -/
theorem ext_functions (S : Sys V) {a : Ty} {j k : Nat} (φ χ : V (.fn1 a j)) (f : V (.fn1 (.fn1 a j) k)) :
    QThmWith S Ext (imp (fiff (fun x => .app1 φ x) fun x => .app1 χ x) (imp (.app1 f φ) (.app1 f χ))) :=
  syllW (.ax (.one φ χ)) (.ax (.ident (fun φ => .app1 f φ) ⟨false, _, 0, .app1 (.con f) (.plc .z) (Nat.le_refl _)⟩ φ χ))
end

/-! ## Structures with an equality -/
set_option genInjectivity false in
/-- "x and y are equal at the condition s", for the values of the structure M. -/
structure Equality {P : Conds} (M : FStruct P) where
  eq : {τ : Ty} → M.den τ → M.den τ → P.C → Prop
  refl : ∀ {τ : Ty} (x : M.den τ) (s : P.C), eq x x s
  /-- Every function has the same truth value at equal arguments. -/
  resp1 : ∀ {a : Ty} {k : Nat} (f : M.den (.fn1 a k)) {x x' : M.den a} {s : P.C}, eq x x' s → FV.EqAt s (M.ap1 f x) (M.ap1 f x')
  resp2 : ∀ {a b : Ty} {k : Nat} (f : M.den (.fn2 a b k)) {x x' : M.den a} {y y' : M.den b} {s : P.C}, eq x x' s → eq y y' s →
    FV.EqAt s (M.ap2 f x y) (M.ap2 f x' y')
  /-- Two functions are equal if and only if they have the same values. -/
  ext1 : ∀ {a : Ty} {k : Nat} {f h : M.den (.fn1 a k)} {s : P.C}, eq f h s ↔ ∀ x, FV.EqAt s (M.ap1 f x) (M.ap1 h x)
  ext2 : ∀ {a b : Ty} {k : Nat} {f h : M.den (.fn2 a b k)} {s : P.C}, eq f h s ↔ ∀ x y, FV.EqAt s (M.ap2 f x y) (M.ap2 h x y)
  /-- "Equal to x" is a predicative function. -/
  eqTo : ∀ {a : Ty} (x : M.den a), ∃ f : M.den (Ty.pred1 a), ∀ y s, (M.ap1 f y).val s ↔ eq x y s

namespace Equality
variable {P : Conds} {M : FStruct P} (E : Equality M)
/-- Identity by ✱13·01, "every predicative function that holds of x holds of y", is equality in the structure. -/
theorem ident_iff {a : Ty} {x y : M.den a} {s : P.C} : (M.eval (ident x y)).val s ↔ E.eq x y s :=
  ⟨fun h => have ⟨f, k⟩ := E.eqTo x
    (k y s).mp (FV.imp_elim (h f) (P.refl s) ((k x s).mpr (E.refl x s))),
   fun h f => FV.imp_intro fun t ht k => (E.resp1 f h t ht).mp k⟩

def EnvEq (s : P.C) : {Γ : List Ty} → Env M.den Γ → Env M.den Γ → Prop
  | [], _, _ => True
  | _ :: _, v, w => E.eq v.1 w.1 s ∧ EnvEq s v.2 w.2
theorem plc_eq {s : P.C} : {Γ : List Ty} → {τ : Ty} → (i : Plc Γ τ) → {v w : Env M.den Γ} → E.EnvEq s v w → E.eq (i.get v) (i.get w) s
  | _, _, .z, _, _, h => h.1
  | _, _, .s i, _, _, h => plc_eq i h.2
theorem arg_eq {s : P.C} {Γ : List Ty} {τ : Ty} : (x : Operand M.den Γ τ) → {v w : Env M.den Γ} → E.EnvEq s v w → E.eq (x.get v) (x.get w) s
  | .plc i, _, _, h => E.plc_eq i h
  | .con c, _, _, _ => E.refl c s
/-- A formula written out, in variables of any orders, has the same truth value at equal values of its variables. -/
theorem wide_resp {q : Bool} {K L : Nat} {Γ : List Ty} {φ : Env M.den Γ → QF M.den} (h : Wide q K L φ) {s : P.C} :
    ∀ {v w}, E.EnvEq s v w → FV.EqAt s (M.eval (φ v)) (M.eval (φ w)) := by
  induction h with
  | const p => exact fun _ => .refl _
  | atom P xs => exact fun _ => .refl _
  | app1 f x _ => exact fun e => (E.ext1.mp (E.arg_eq f e) _).trans (E.resp1 _ (E.arg_eq x e))
  | app2 f x y _ => exact fun e => (E.ext2.mp (E.arg_eq f e) _ _).trans (E.resp2 _ (E.arg_eq x e) (E.arg_eq y e))
  | left F x z _ _ => exact fun e => E.resp2 F (E.arg_eq x e) (E.refl z s)
  | right F z x _ _ => exact fun e => E.resp2 F (E.refl z s) (E.arg_eq x e)
  | neg _ ih => exact fun e => (ih e).neg
  | or _ _ ih1 ih2 => exact fun e => (ih1 e).or (ih2 e)
  | all _ _ ih => exact fun e => .all fun d => ih ⟨E.refl d s, e⟩
  | congr l _ ih => exact fun {v w} e => (FV.EqAt.rw (congrArg _ (l v)) (congrArg _ (l w))).mpr (ih e)
theorem out1_resp {a : Ty} {ψ : M.den a → QF M.den} : Out1 ψ → ∀ {x x' : M.den a} {s : P.C}, E.eq x x' s →
    FV.EqAt s (M.eval (ψ x)) (M.eval (ψ x'))
  | ⟨_, _, _, h⟩, x, x', _, e => E.wide_resp h (v := (x, ())) (w := (x', ())) ⟨e, trivial⟩
theorem out2_resp {a b : Ty} {ψ : M.den a → M.den b → QF M.den} : Out2 ψ → ∀ {x x' : M.den a} {y y' : M.den b} {s : P.C},
    E.eq x x' s → E.eq y y' s → FV.EqAt s (M.eval (ψ x y)) (M.eval (ψ x' y'))
  | ⟨_, _, _, h⟩, x, x', y, y', _, e, k => E.wide_resp h (v := (x, y, ())) (w := (x', y', ())) ⟨e, k, trivial⟩

include E in
/-- ✱13·101 for functions of every order, and extensionality, are true. -/
theorem ext_true {p : QF M.den} (h : Ext p) : (M.eval p).Valid := by
  cases h with
  | ident ψ h x y => exact FV.valid_imp fun _ e => FV.imp_intro fun t ht => (E.out1_resp h (E.ident_iff.mp e) t ht).mp
  | one φ χ => exact FV.valid_imp fun _ e => E.ident_iff.mpr (E.ext1.mpr fun x => M.iff_elim (e x))
  | two φ χ => exact FV.valid_imp fun _ e => E.ident_iff.mpr (E.ext2.mpr fun x y => M.iff_elim (e x y))
end Equality
/-- What follows from true theorems and true formulas is true. -/
theorem FStruct.with_sound {P : Conds} (M : FStruct P) {S : Sys M.den} {A : QF M.den → Prop} (hS : ∀ {p}, QThm S p → (M.eval p).Valid)
    (hA : ∀ {p}, A p → (M.eval p).Valid) {p : QF M.den} (h : QThmWith S A p) : (M.eval p).Valid := by
  induction h with
  | base h => exact hS h
  | ax h => exact hA h
  | mp _ _ ih1 ih2 => exact FV.valid_mp ih1 ih2
  | gen _ ih => exact FV.valid_all ih
end WithoutRed
end PM

import PM.WithoutRed.Induction.Structure
/-!
  ✱13·101 for functions of every order, and extensionality, as further primitive propositions.

  Without the axiom of reducibility two terms that are identical by ✱13·01 may differ in a function that is not predicative (PM,
  p. 177), and two functions with the same values need not be identical. A structure in which that happens could refute a
  proposition for that reason alone. So both are granted here (`Ext`), and the refutations of
  PM/WithoutRed/Induction/Refuted.lean are for the systems with these added (`From S Ext`):
  - `x = y . ⊃ . ψx ⊃ ψy` (✱13·101) for every formula ψ written out, in variables for functions of every order;
  - `φx ≡ₓ χx . ⊃ . φẑ = χẑ` for functions φ, χ of any one type, and likewise for functions of two arguments.

  Together they give `φx ≡ₓ χx . ⊃ . f(φẑ) ≡ f(χẑ)` for every function f of functions, of every order (`ext_functions`). In 1925 Russell
  assumes that a function occurs in a proposition only through its values (p. xiv); this is that assumption inside one type. It does not
  carry anything from one order to another: here functions of different orders are not arguments of the same function.

  Both are true in the structure of PM/WithoutRed/Induction/Structure.lean (`ext_true`), so what is derived with them in a system of
  the kind `Below g N` is true there too (`from_sound`).
-/
namespace PM
namespace WithoutRed
open QF

section
variable {V : Ty → Type}
/-- What follows by ✱1·1 and ✱10·11 from the theorems of S and the formulas of A: the theorems of the system S with the
    formulas of A as further primitive propositions. -/
inductive From (S : Sys V) (A : QF V → Prop) : QF V → Prop where
  | thm {p : QF V} : QThm S p → From S A p
  | ax {p : QF V} : A p → From S A p
  | mp {p q : QF V} : From S A p → From S A (imp p q) → From S A q
  | gen {τ : Ty} {φ : V τ → QF V} : (∀ y, From S A (φ y)) → From S A (.all φ)
/-- ✱13·101 at every formula written out, and extensionality at every type of functions. -/
inductive Ext : QF V → Prop where
  | ident {a : Ty} (ψ : V a → QF V) (h : Out1 ψ) (x y : V a) : Ext (imp (ident x y) (imp (ψ x) (ψ y)))
  | one {a : Ty} {j : Nat} (φ χ : V (.fn1 a j)) : Ext (imp (fiff (fun x => .app1 φ x) fun x => .app1 χ x) (ident φ χ))
  | two {a b : Ty} {j : Nat} (φ χ : V (.fn2 a b j)) : Ext (imp (fiff2 (fun x y => .app2 φ x y) fun x y => .app2 χ x y) (ident φ χ))
theorem From.syll {S : Sys V} {A : QF V → Prop} {p q r : QF V} (h : From S A (imp p q)) (k : From S A (imp q r)) : From S A (imp p r) :=
  .mp k (.mp h (.thm (QL.t2_06 _ _ _)))
/-- `φx ≡ₓ χx . ⊃ . f(φẑ) ⊃ f(χẑ)`, for φ and χ of any one type and f of any order: functions of functions are extensional. As φ and χ
    may change places, the last may be read as an equivalence. -/
theorem ext_functions (S : Sys V) {a : Ty} {j k : Nat} (φ χ : V (.fn1 a j)) (f : V (.fn1 (.fn1 a j) k)) :
    From S Ext (imp (fiff (fun x => .app1 φ x) fun x => .app1 χ x) (imp (.app1 f φ) (.app1 f χ))) :=
  .syll (.ax (.one φ χ)) (.ax (.ident (fun φ => .app1 f φ) ⟨false, _, 0, .app1 (.con f) (.plc .z) (Nat.le_refl _)⟩ φ χ))
end

variable {g : Bool} {N : Nat}
theorem ext_true {p : QF (denC g N)} (h : Ext p) : ((chains g N).eval p).Valid := by
  cases h with
  | ident ψ h x y => exact FV.valid_imp fun _ e => FV.imp_intro fun t ht => (out1_resp h x y _ (ident_iff.mp e) t ht).mp
  | one φ χ => exact FV.valid_imp fun _ e => ident_iff.mpr (eqS1.mpr fun x => (chains g N).iff_elim (e x))
  | two φ χ => exact FV.valid_imp fun _ e => ident_iff.mpr (eqS2.mpr fun x y => (chains g N).iff_elim (e x y))
/-- What follows from the theorems of a system of the kind `Below g N` with ✱13·101 for functions of every order and with
    extensionality, is true in the structure. -/
theorem from_sound {S : Sys (denC g N)} (hS : Below g N S) {p : QF (denC g N)} (h : From S Ext p) : ((chains g N).eval p).Valid := by
  induction h with
  | thm h => exact chains_sound hS h
  | ax h => exact ext_true h
  | mp _ _ ih1 ih2 => exact FV.valid_mp ih1 ih2
  | gen _ ih => exact FV.valid_all ih
end WithoutRed
end PM

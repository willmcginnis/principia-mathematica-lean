import PM.WithoutRed.Presupposed
/-!
  Implication, conjunction, equivalence and ∃ for formulas written out (`Frm`, PM/WithoutRed/Presupposed.lean), from ∼, ∨ and (x) as in PM (✱1·01, ✱3·01, ✱4·01, ✱10·01); and that
  each type counts as brought by itself (`brings`).
-/
namespace PM
namespace WithoutRed
section
variable {V : Ty → Type} {Γ : List Ty}
abbrev Frm.imp (A B : Frm V Γ) : Frm V Γ := .or (.neg A) B
abbrev Frm.and (A B : Frm V Γ) : Frm V Γ := .neg (.or (.neg A) (.neg B))
abbrev Frm.iff (A B : Frm V Γ) : Frm V Γ := .and (.imp A B) (.imp B A)
abbrev Frm.ex (τ : Ty) (A : Frm V (τ :: Γ)) : Frm V Γ := .neg (.all τ (.neg A))
end
theorem brings_self : (τ : Ty) → brings τ τ = true
  | .ind => rfl
  | .fn1 a k => by show (decide (Ty.fn1 a k = Ty.fn1 a k) || brings a (Ty.fn1 a k)) = true; rw [decide_eq_true rfl]; rfl
  | .fn2 a b k => by show (decide (Ty.fn2 a b k = Ty.fn2 a b k) || (brings a (Ty.fn2 a b k) || brings b (Ty.fn2 a b k))) = true; rw [decide_eq_true rfl]; rfl
end WithoutRed
end PM

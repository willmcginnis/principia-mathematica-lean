import PM.WithoutRed.ReadSymbols
/-!
  More of what PM/WithoutRed/Reader.lean uses, for the chapters from ✱70 on. By ✱70·01 a relation R is of 1 → Cls if each class R⃗‘y, y being in the converse domain, is a unit class. So its definition has
  a class for apparent variable: `(α) : (∃y) . (∃x) xRy . α = R⃗‘y . ⊃ . α ∈ 1`. Where the classes R⃗‘y are given, the class can be put away (`allTab`, `allEx`), and then the unit class too (`unit`):
  what is left is `xRy . x′Ry . ⊃ . x = x′`, with variables for individuals alone, and that the third reading grants as a function of R.
-/
namespace PM
namespace WithoutRed
namespace Sem
variable {M : PStruct}
namespace Tidy
/-- `(a) : Ba . a has the table . ⊃ . Qa`, where there is such an a -/
theorem allTab {D : Type} {P C B Q : D → Prop} {B' Q' : Prop} (hP : ∀ a, P a ↔ B a ∧ C a) (ex : ∃ a, C a) (hB : ∀ a, C a → (B a ↔ B')) (hQ : ∀ a, C a → (Q a ↔ Q')) :
    (∀ a, P a → Q a) ↔ (B' → Q') :=
  ⟨fun h b => have ⟨a, c⟩ := ex; (hQ a c).mp (h a ((hP a).mpr ⟨(hB a c).mpr b, c⟩)), fun h a p => have ⟨b, c⟩ := (hP a).mp p; (hQ a c).mpr (h ((hB a c).mp b))⟩
theorem exTab {D : Type} {P C B : D → Prop} {B' : Prop} (hP : ∀ a, P a ↔ B a ∧ C a) (ex : ∃ a, C a) (hB : ∀ a, C a → (B a ↔ B')) : (∃ a, P a) ↔ B' :=
  ⟨fun ⟨a, p⟩ => have ⟨b, c⟩ := (hP a).mp p; (hB a c).mp b, fun b => have ⟨a, c⟩ := ex; ⟨a, (hP a).mpr ⟨(hB a c).mpr b, c⟩⟩⟩
theorem allEx {D E : Type} {P : D → Prop} {R : E → D → Prop} {Q : D → Prop} (h : ∀ a, P a ↔ ∃ z, R z a) : (∀ a, P a → Q a) ↔ ∀ z a, R z a → Q a :=
  ⟨fun k z a r => k a ((h a).mpr ⟨z, r⟩), fun k a p => have ⟨z, r⟩ := (h a).mp p; k z a r⟩
theorem exEx {D E : Type} {P : D → Prop} {R : E → D → Prop} (h : ∀ a, P a ↔ ∃ z, R z a) : (∃ a, P a) ↔ ∃ z a, R z a :=
  ⟨fun ⟨a, p⟩ => have ⟨z, r⟩ := (h a).mp p; ⟨z, a, r⟩, fun ⟨z, a, r⟩ => ⟨a, (h a).mpr ⟨z, r⟩⟩⟩
theorem partL {p B C : Prop} (q : Prop) (h : p ↔ B ∧ C) : p ∧ q ↔ (B ∧ q) ∧ C := ⟨fun ⟨a, b⟩ => have ⟨c, d⟩ := h.mp a; ⟨⟨c, b⟩, d⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨h.mpr ⟨a, c⟩, b⟩⟩
theorem partR (p : Prop) {q B C : Prop} (h : q ↔ B ∧ C) : p ∧ q ↔ (p ∧ B) ∧ C := ⟨fun ⟨a, b⟩ => have ⟨c, d⟩ := h.mp b; ⟨⟨a, c⟩, d⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, h.mpr ⟨b, c⟩⟩⟩
theorem exL {E : Type} {p : Prop} {R : E → Prop} (q : Prop) (h : p ↔ ∃ z, R z) : p ∧ q ↔ ∃ z, R z ∧ q := ⟨fun ⟨a, b⟩ => have ⟨z, r⟩ := h.mp a; ⟨z, r, b⟩, fun ⟨z, r, b⟩ => ⟨h.mpr ⟨z, r⟩, b⟩⟩
theorem exR {E : Type} (p : Prop) {q : Prop} {R : E → Prop} (h : q ↔ ∃ z, R z) : p ∧ q ↔ ∃ z, p ∧ R z := ⟨fun ⟨a, b⟩ => have ⟨z, r⟩ := h.mp b; ⟨z, a, r⟩, fun ⟨z, a, r⟩ => ⟨a, h.mpr ⟨z, r⟩⟩⟩
theorem emptyU {D : Type} (P : D → Prop) : ((∃ x, P x) → ∀ x, ¬ P x) ↔ ∀ x, ¬ P x := ⟨fun h x p => h ⟨x, p⟩ x p, fun h _ => h⟩
theorem curry {p q r : Prop} : (p ∧ q → r) ↔ (p → q → r) := ⟨fun h a b => h ⟨a, b⟩, fun h ⟨a, b⟩ => h a b⟩
end Tidy
/-- What P is true of, if of anything, makes a unit class: any two are the same. -/
theorem unit (g : Good M) (k : Arg) (P : M.den k.ty → Prop) (h : ∀ x y, Same k x y → (P x ↔ P y)) : ((∃ x, P x) → ∃ y, ∀ x, P x ↔ Same k x y) ↔ ∀ x y, P x → P y → Same k x y :=
  ⟨fun u x y p q => have ⟨_, u⟩ := u ⟨x, p⟩; same_trans ((u x).mp p) (same_symm g ((u y).mp q)), fun u ⟨y, q⟩ => ⟨y, fun x => ⟨fun p => u x y p q, fun s => (h x y s).mpr q⟩⟩⟩
theorem some1 (g : Good M) (a : Ty) : ∃ _ : M.den (Ty.pred1 a), True := have ⟨f, _⟩ := Read.ex.mp (g.c1 (a := a) (.atom "p" []) rfl); ⟨f, trivial⟩
theorem some2 (g : Good M) (a b : Ty) : ∃ _ : M.den (Ty.pred2 a b), True := have ⟨f, _⟩ := Read.ex.mp (g.c2 (a := a) (b := b) (.atom "p" []) rfl); ⟨f, trivial⟩
/-- A function of one argument may have, beside the types that this presupposes, a type b of apparent variable that another argument would presuppose, if b is of no higher order: take the function of the
    two, in which the second argument is idle, and put some letter for the second. So the clause of p. 57 of the Introduction asks no more here than that the order be right. -/
theorem idle1 (g : Good M) {k : Arg} {b : Ty} (hb : ∃ _ : M.den b, True) (A : Frm M.den [k.ty, b])
    (ok : A.ok (fun τ => Apparent.presupposed.at_ k.ty τ || Apparent.presupposed.at_ b τ) (max k.ty.ord b.ord) = true)
    (ok1 : ∀ (f : M.den (Ty.pred2 k.ty b)) (y : M.den b), (Frm.app2 (.var f) (.place .z) (.var y) : Frm M.den [k.ty]).ok (Apparent.presupposed.at_ k.ty) k.ty.ord = true)
    {P : M.den k.ty → Prop} (h : ∀ χ ζ, M.holds (A.den (χ, ζ, ())) ↔ P χ) (r : ∀ χ ζ, Same k χ ζ → (P χ ↔ P ζ)) : ∃ φ, ∀ χ, In k φ χ ↔ P χ :=
  have ⟨y, _⟩ := hb
  have ⟨f, e⟩ := Read.ex.mp (g.c2 A ok)
  have ⟨φ, e'⟩ := Read.ex.mp (g.c1 (.app2 (.var f) (.place .z) (.var y)) (ok1 f y))
  ⟨φ, in_of_table k (fun χ => (Read.app1.symm.trans (Read.iff.mp (Read.all.mp e' χ)).symm).trans ((Read.iff.mp (Read.all.mp (Read.all.mp e χ) y)).symm.trans (h χ y))) r⟩
end Sem
end WithoutRed
end PM

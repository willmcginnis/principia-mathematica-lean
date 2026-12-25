import PM.WithoutRed.FromModels
import PM.KindUnits
/-!
  What the symbols for classes and relations come to in a structure that has a predicative function for each formula that the third reading grants (`Good`, PM/WithoutRed/FromModels.lean),
  for every kind of argument at once. PM/WithoutRed/Symbols.lean does this for structures in which identity is identity; here `x = y` is what ✱13·01 makes of it, and nothing more is
  known of it than that it is an equivalence and that no predicative function tells x and y apart.

  `Same k φ θ`: the predicative functions φ and θ give the same thing of the kind k. `In k φ χ`: what χ gives is a member of the class that φ gives; `Ho k l ρ χ ζ` likewise for a relation.
  `Gv k X φ`: φ gives the symbol X, and `Gn k X`: some φ does. The proofs use the excluded middle of Lean, and are here to be made into derivations.
-/
namespace PM
namespace WithoutRed
open QF
namespace Sem
open Arg (Sym)
variable {M : PStruct}
/-- φ is true of χ, or, if χ is a function, of one that gives the same thing -/
def InOf : (k : Arg) → (M.den k.ty → M.den k.ty → Prop) → M.den (Ty.pred1 k.ty) → M.den k.ty → Prop
  | .ind _, _, φ, x => M.ap1 φ x
  | .cls _, R, φ, x => ∃ z, R x z ∧ M.ap1 φ z
  | .rel _ _, R, φ, x => ∃ z, R x z ∧ M.ap1 φ z
def HoOf : (k l : Arg) → (M.den k.ty → M.den k.ty → Prop) → (M.den l.ty → M.den l.ty → Prop) → M.den (Ty.pred2 k.ty l.ty) → M.den k.ty → M.den l.ty → Prop
  | .ind _, .ind _, _, _, ρ, x, y => M.ap2 ρ x y
  | .ind _, .cls _, _, T, ρ, x, y => ∃ w, T y w ∧ M.ap2 ρ x w
  | .ind _, .rel _ _, _, T, ρ, x, y => ∃ w, T y w ∧ M.ap2 ρ x w
  | .cls _, .ind _, R, _, ρ, x, y => ∃ z, R x z ∧ M.ap2 ρ z y
  | .rel _ _, .ind _, R, _, ρ, x, y => ∃ z, R x z ∧ M.ap2 ρ z y
  | .cls _, .cls _, R, T, ρ, x, y => ∃ z, R x z ∧ ∃ w, T y w ∧ M.ap2 ρ z w
  | .cls _, .rel _ _, R, T, ρ, x, y => ∃ z, R x z ∧ ∃ w, T y w ∧ M.ap2 ρ z w
  | .rel _ _, .cls _, R, T, ρ, x, y => ∃ z, R x z ∧ ∃ w, T y w ∧ M.ap2 ρ z w
  | .rel _ _, .rel _ _, R, T, ρ, x, y => ∃ z, R x z ∧ ∃ w, T y w ∧ M.ap2 ρ z w
def Same : (k : Arg) → M.den k.ty → M.den k.ty → Prop
  | .ind _, x, y => M.holds (ident x y)
  | .cls k, φ, θ => ∀ χ, InOf k (Same k) φ χ ↔ InOf k (Same k) θ χ
  | .rel k l, φ, θ => ∀ χ ζ, HoOf k l (Same k) (Same l) φ χ ζ ↔ HoOf k l (Same k) (Same l) θ χ ζ
def In (k : Arg) (φ : M.den (Ty.pred1 k.ty)) (χ : M.den k.ty) : Prop := InOf k (Same k) φ χ
def Ho (k l : Arg) (ρ : M.den (Ty.pred2 k.ty l.ty)) (χ : M.den k.ty) (ζ : M.den l.ty) : Prop := HoOf k l (Same k) (Same l) ρ χ ζ
/-- between individuals: identity, membership and relation -/
scoped notation:50 x:51 " ≈ " y:51 => Same (Arg.ind Ty.ind) x y
scoped notation:50 x:51 " ε " φ:51 => In (Arg.ind Ty.ind) φ x
scoped notation:max ρ:max "⟪" x ", " y "⟫" => Ho (Arg.ind Ty.ind) (Arg.ind Ty.ind) ρ x y
/-- a class is a member of a class of classes, and a relation of a class of relations -/
scoped notation:50 x:51 " ε₁ " φ:51 => In (Arg.cls (Arg.ind Ty.ind)) φ x
scoped notation:50 x:51 " ε₂ " φ:51 => In (Arg.rel (Arg.ind Ty.ind) (Arg.ind Ty.ind)) φ x
def Gv : (k : Arg) → Sym M.den k → M.den k.ty → Prop
  | .ind _, X, φ => M.holds (ident X φ)
  | .cls k, X, φ => ∀ χ, M.holds (X (Arg.app k χ)) ↔ In k φ χ
  | .rel k l, X, φ => ∀ χ ζ, M.holds (X (Arg.app k χ) (Arg.app l ζ)) ↔ Ho k l φ χ ζ
def Gn (k : Arg) (X : Sym M.den k) : Prop := ∃ φ, Gv k X φ

/-! ## Identity -/
theorem id_refl {τ : Ty} (x : M.den τ) : M.holds (ident x x) := fun _ => Read.imp.mpr fun h => h
theorem id_app {τ : Ty} {x y : M.den τ} (h : M.holds (ident x y)) (f : M.den (Ty.pred1 τ)) : M.ap1 f x → M.ap1 f y := fun k =>
  Read.app1.mp (Read.imp.mp (h f) (Read.app1.mpr k))
theorem ble_self (n : Nat) : Nat.ble n n = true := Nat.ble_eq_true_of_le (Nat.le_refl n)
theorem id_symm (g : Good M) {τ : Ty} {x y : M.den τ} (h : M.holds (ident x y)) : M.holds (ident y x) := fun f =>
  Read.imp.mpr fun k => Classical.byContradiction fun c => by
    have hx := g.c1 (a := τ) (.neg (.app1 (.var f) (.place .z))) (by
      show (Nat.ble (τ.ord + 1) (τ.ord + 1) && true) = true
      rw [ble_self]; rfl)
    obtain ⟨n, hn⟩ := Read.ex.mp hx
    have h1 := Read.iff.mp (Read.all.mp hn x)
    have h2 := Read.iff.mp (Read.all.mp hn y)
    exact Read.neg.mp (h2.mpr (Read.app1.mpr (id_app h n (Read.app1.mp (h1.mp (Read.neg.mpr c)))))) k
theorem id_app' (g : Good M) {τ : Ty} {x y : M.den τ} (h : M.holds (ident x y)) (f : M.den (Ty.pred1 τ)) : M.ap1 f x ↔ M.ap1 f y := ⟨id_app h f, id_app (id_symm g h) f⟩
theorem id_trans {τ : Ty} {x y z : M.den τ} (h : M.holds (ident x y)) (k : M.holds (ident y z)) : M.holds (ident x z) := fun f =>
  Read.imp.mpr fun u => Read.imp.mp (k f) (Read.imp.mp (h f) u)
theorem max_l {a b : Nat} (h : b ≤ a) : max a b = a := Nat.le_antisymm (max_le' (Nat.le_refl a) h) (le_max_left' a b)
theorem max_r {a b : Nat} (h : a ≤ b) : max a b = b := Nat.le_antisymm (max_le' h (Nat.le_refl b)) (le_max_right' a b)
/-- a relation of an x to a y -/
theorem id_left (g : Good M) {a b : Ty} {x x' : M.den a} (h : M.holds (ident x x')) (f : M.den (Ty.pred2 a b)) (y : M.den b) (hb : b.ord ≤ a.ord) : M.ap2 f x y ↔ M.ap2 f x' y := by
  have hx := g.c1 (a := a) (.app2 (.var f) (.place .z) (.var y)) (by
    show (Nat.ble (max a.ord b.ord + 1) (a.ord + 1) && true) = true
    rw [max_l hb, ble_self]; rfl)
  obtain ⟨n, hn⟩ := Read.ex.mp hx
  exact (Read.app2.symm.trans ((Read.iff.mp (Read.all.mp hn x)).trans Read.app1)).trans ((id_app' g h n).trans
    (Read.app2.symm.trans ((Read.iff.mp (Read.all.mp hn x')).trans Read.app1)).symm)
theorem id_right (g : Good M) {a b : Ty} {y y' : M.den b} (h : M.holds (ident y y')) (f : M.den (Ty.pred2 a b)) (x : M.den a) (hb : a.ord ≤ b.ord) : M.ap2 f x y ↔ M.ap2 f x y' := by
  have hx := g.c1 (a := b) (.app2 (.var f) (.var x) (.place .z)) (by
    show (Nat.ble (max a.ord b.ord + 1) (b.ord + 1) && true) = true
    rw [max_r hb, ble_self]; rfl)
  obtain ⟨n, hn⟩ := Read.ex.mp hx
  exact (Read.app2.symm.trans ((Read.iff.mp (Read.all.mp hn y)).trans Read.app1)).trans ((id_app' g h n).trans
    (Read.app2.symm.trans ((Read.iff.mp (Read.all.mp hn y')).trans Read.app1)).symm)
/-- identical functions are true of the same things -/
theorem id_fn1 (g : Good M) {a : Ty} {φ θ : M.den (Ty.pred1 a)} (h : M.holds (ident φ θ)) (x : M.den a) : M.ap1 φ x ↔ M.ap1 θ x := by
  have hx := g.c1 (a := Ty.pred1 a) (.app1 (.place .z) (.var x)) (by
    show (Nat.ble (a.ord + 1) (a.ord + 1 + 1) && true) = true
    rw [Nat.ble_eq_true_of_le (Nat.le_succ _)]; rfl)
  obtain ⟨n, hn⟩ := Read.ex.mp hx
  exact (Read.app1.symm.trans ((Read.iff.mp (Read.all.mp hn φ)).trans Read.app1)).trans ((id_app' g h n).trans
    (Read.app1.symm.trans ((Read.iff.mp (Read.all.mp hn θ)).trans Read.app1)).symm)
theorem id_fn2 (g : Good M) {a b : Ty} {φ θ : M.den (Ty.pred2 a b)} (h : M.holds (ident φ θ)) (x : M.den a) (y : M.den b) : M.ap2 φ x y ↔ M.ap2 θ x y := by
  have hx := g.c1 (a := Ty.pred2 a b) (.app2 (.place .z) (.var x) (.var y)) (by
    show (Nat.ble (max a.ord b.ord + 1) (max a.ord b.ord + 1 + 1) && true) = true
    rw [Nat.ble_eq_true_of_le (Nat.le_succ _)]; rfl)
  obtain ⟨n, hn⟩ := Read.ex.mp hx
  exact (Read.app2.symm.trans ((Read.iff.mp (Read.all.mp hn φ)).trans Read.app1)).trans ((id_app' g h n).trans
    (Read.app2.symm.trans ((Read.iff.mp (Read.all.mp hn θ)).trans Read.app1)).symm)

/-! ## The same thing -/
theorem same_refl : (k : Arg) → (φ : M.den k.ty) → Same k φ φ
  | .ind _, x => id_refl x
  | .cls _, _ => fun _ => Iff.rfl
  | .rel _ _, _ => fun _ _ => Iff.rfl
theorem same_symm (g : Good M) : {k : Arg} → {φ θ : M.den k.ty} → Same k φ θ → Same k θ φ
  | .ind _, _, _, h => id_symm g h
  | .cls _, _, _, h => fun χ => (h χ).symm
  | .rel _ _, _, _, h => fun χ ζ => (h χ ζ).symm
theorem same_trans : {k : Arg} → {φ θ χ : M.den k.ty} → Same k φ θ → Same k θ χ → Same k φ χ
  | .ind _, _, _, _, h, h' => id_trans h h'
  | .cls _, _, _, _, h, h' => fun χ => (h χ).trans (h' χ)
  | .rel _ _, _, _, _, h, h' => fun χ ζ => (h χ ζ).trans (h' χ ζ)
theorem same_id (g : Good M) : {k : Arg} → {φ θ : M.den k.ty} → M.holds (ident φ θ) → Same k φ θ
  | .ind _, _, _, h => h
  | .cls (.ind _), _, _, h => fun χ => id_fn1 g h χ
  | .cls (.cls _), _, _, h => fun _ => ⟨fun ⟨z, r, k⟩ => ⟨z, r, (id_fn1 g h z).mp k⟩, fun ⟨z, r, k⟩ => ⟨z, r, (id_fn1 g h z).mpr k⟩⟩
  | .cls (.rel _ _), _, _, h => fun _ => ⟨fun ⟨z, r, k⟩ => ⟨z, r, (id_fn1 g h z).mp k⟩, fun ⟨z, r, k⟩ => ⟨z, r, (id_fn1 g h z).mpr k⟩⟩
  | .rel (.ind _) (.ind _), _, _, h => fun χ ζ => id_fn2 g h χ ζ
  | .rel (.ind _) (.cls _), _, _, h => fun χ _ => ⟨fun ⟨z, r, k⟩ => ⟨z, r, (id_fn2 g h χ z).mp k⟩, fun ⟨z, r, k⟩ => ⟨z, r, (id_fn2 g h χ z).mpr k⟩⟩
  | .rel (.ind _) (.rel _ _), _, _, h => fun χ _ => ⟨fun ⟨z, r, k⟩ => ⟨z, r, (id_fn2 g h χ z).mp k⟩, fun ⟨z, r, k⟩ => ⟨z, r, (id_fn2 g h χ z).mpr k⟩⟩
  | .rel (.cls _) (.ind _), _, _, h => fun _ χ => ⟨fun ⟨z, r, k⟩ => ⟨z, r, (id_fn2 g h z χ).mp k⟩, fun ⟨z, r, k⟩ => ⟨z, r, (id_fn2 g h z χ).mpr k⟩⟩
  | .rel (.rel _ _) (.ind _), _, _, h => fun _ χ => ⟨fun ⟨z, r, k⟩ => ⟨z, r, (id_fn2 g h z χ).mp k⟩, fun ⟨z, r, k⟩ => ⟨z, r, (id_fn2 g h z χ).mpr k⟩⟩
  | .rel (.cls _) (.cls _), _, _, h => fun _ _ => ⟨fun ⟨z, r, w, s, k⟩ => ⟨z, r, w, s, (id_fn2 g h z w).mp k⟩, fun ⟨z, r, w, s, k⟩ => ⟨z, r, w, s, (id_fn2 g h z w).mpr k⟩⟩
  | .rel (.cls _) (.rel _ _), _, _, h => fun _ _ => ⟨fun ⟨z, r, w, s, k⟩ => ⟨z, r, w, s, (id_fn2 g h z w).mp k⟩, fun ⟨z, r, w, s, k⟩ => ⟨z, r, w, s, (id_fn2 g h z w).mpr k⟩⟩
  | .rel (.rel _ _) (.cls _), _, _, h => fun _ _ => ⟨fun ⟨z, r, w, s, k⟩ => ⟨z, r, w, s, (id_fn2 g h z w).mp k⟩, fun ⟨z, r, w, s, k⟩ => ⟨z, r, w, s, (id_fn2 g h z w).mpr k⟩⟩
  | .rel (.rel _ _) (.rel _ _), _, _, h => fun _ _ => ⟨fun ⟨z, r, w, s, k⟩ => ⟨z, r, w, s, (id_fn2 g h z w).mp k⟩, fun ⟨z, r, w, s, k⟩ => ⟨z, r, w, s, (id_fn2 g h z w).mpr k⟩⟩
/-- a class has the same thing for a member under any name -/
theorem in_congr (g : Good M) : {k : Arg} → (φ : M.den (Ty.pred1 k.ty)) → {χ ζ : M.den k.ty} → Same k χ ζ → (In k φ χ ↔ In k φ ζ)
  | .ind _, φ, _, _, h => id_app' g h φ
  | .cls _, _, _, _, h => ⟨fun ⟨z, r, k⟩ => ⟨z, same_trans (same_symm g h) r, k⟩, fun ⟨z, r, k⟩ => ⟨z, same_trans h r, k⟩⟩
  | .rel _ _, _, _, _, h => ⟨fun ⟨z, r, k⟩ => ⟨z, same_trans (same_symm g h) r, k⟩, fun ⟨z, r, k⟩ => ⟨z, same_trans h r, k⟩⟩
theorem in_of_ap : {k : Arg} → {φ : M.den (Ty.pred1 k.ty)} → {χ : M.den k.ty} → M.ap1 φ χ → In k φ χ
  | .ind _, _, _, h => h
  | .cls _, _, χ, h => ⟨χ, same_refl _ _, h⟩
  | .rel _ _, _, χ, h => ⟨χ, same_refl _ _, h⟩
theorem ap_of_in : {k : Arg} → {φ : M.den (Ty.pred1 k.ty)} → {χ : M.den k.ty} → In k φ χ → ∃ ζ, Same k χ ζ ∧ M.ap1 φ ζ
  | .ind _, _, χ, h => ⟨χ, id_refl χ, h⟩
  | .cls _, _, _, h => h
  | .rel _ _, _, _, h => h
/-- a function whose values do not depend on the name of the argument is one of the kind -/
theorem in_of_table (k : Arg) {φ : M.den (Ty.pred1 k.ty)} {P : M.den k.ty → Prop} (h : ∀ χ, M.ap1 φ χ ↔ P χ) (r : ∀ χ ζ, Same k χ ζ → (P χ ↔ P ζ)) (χ : M.den k.ty) : In k φ χ ↔ P χ :=
  ⟨fun i => have ⟨ζ, s, a⟩ := ap_of_in i; (r χ ζ s).mpr ((h ζ).mp a), fun p => in_of_ap ((h χ).mpr p)⟩
theorem ho_of_ap : {k l : Arg} → {ρ : M.den (Ty.pred2 k.ty l.ty)} → {χ : M.den k.ty} → {ζ : M.den l.ty} → M.ap2 ρ χ ζ → Ho k l ρ χ ζ
  | .ind _, .ind _, _, _, _, h => h
  | .ind _, .cls _, _, _, ζ, h => ⟨ζ, same_refl _ _, h⟩
  | .ind _, .rel _ _, _, _, ζ, h => ⟨ζ, same_refl _ _, h⟩
  | .cls _, .ind _, _, χ, _, h => ⟨χ, same_refl _ _, h⟩
  | .rel _ _, .ind _, _, χ, _, h => ⟨χ, same_refl _ _, h⟩
  | .cls _, .cls _, _, χ, ζ, h => ⟨χ, same_refl _ _, ζ, same_refl _ _, h⟩
  | .cls _, .rel _ _, _, χ, ζ, h => ⟨χ, same_refl _ _, ζ, same_refl _ _, h⟩
  | .rel _ _, .cls _, _, χ, ζ, h => ⟨χ, same_refl _ _, ζ, same_refl _ _, h⟩
  | .rel _ _, .rel _ _, _, χ, ζ, h => ⟨χ, same_refl _ _, ζ, same_refl _ _, h⟩
theorem ap_of_ho : {k l : Arg} → {ρ : M.den (Ty.pred2 k.ty l.ty)} → {χ : M.den k.ty} → {ζ : M.den l.ty} → Ho k l ρ χ ζ → ∃ χ' ζ', Same k χ χ' ∧ Same l ζ ζ' ∧ M.ap2 ρ χ' ζ'
  | .ind _, .ind _, _, χ, ζ, h => ⟨χ, ζ, id_refl _, id_refl _, h⟩
  | .ind _, .cls _, _, χ, _, ⟨w, s, h⟩ => ⟨χ, w, id_refl _, s, h⟩
  | .ind _, .rel _ _, _, χ, _, ⟨w, s, h⟩ => ⟨χ, w, id_refl _, s, h⟩
  | .cls _, .ind _, _, _, ζ, ⟨w, s, h⟩ => ⟨w, ζ, s, id_refl _, h⟩
  | .rel _ _, .ind _, _, _, ζ, ⟨w, s, h⟩ => ⟨w, ζ, s, id_refl _, h⟩
  | .cls _, .cls _, _, _, _, ⟨w, s, w', s', h⟩ => ⟨w, w', s, s', h⟩
  | .cls _, .rel _ _, _, _, _, ⟨w, s, w', s', h⟩ => ⟨w, w', s, s', h⟩
  | .rel _ _, .cls _, _, _, _, ⟨w, s, w', s', h⟩ => ⟨w, w', s, s', h⟩
  | .rel _ _, .rel _ _, _, _, _, ⟨w, s, w', s', h⟩ => ⟨w, w', s, s', h⟩
theorem ho_of_table (k l : Arg) {ρ : M.den (Ty.pred2 k.ty l.ty)} {P : M.den k.ty → M.den l.ty → Prop} (h : ∀ χ ζ, M.ap2 ρ χ ζ ↔ P χ ζ)
    (r : ∀ χ χ' ζ ζ', Same k χ χ' → Same l ζ ζ' → (P χ ζ ↔ P χ' ζ')) (χ : M.den k.ty) (ζ : M.den l.ty) : Ho k l ρ χ ζ ↔ P χ ζ :=
  ⟨fun i => have ⟨χ', ζ', s, s', a⟩ := ap_of_ho i; (r χ χ' ζ ζ' s s').mpr ((h χ' ζ').mp a), fun p => ho_of_ap ((h χ ζ).mpr p)⟩

/-! ## The symbols -/
/-- the condition on f that f{X} is said of what X is: for an individual, that f does not tell identical ones apart -/
def Cong : (k : Arg) → (M.den k.ty → QF M.den) → Prop
  | .ind _, f => ∀ x y, M.holds (ident x y) → (M.holds (f x) ↔ M.holds (f y))
  | _, _ => True
/-- of a kind k: what `Arg.app k φ` is; what f{X} comes to; and what it is to be a member of the class that φ gives -/
def GA (M : PStruct) (k : Arg) : Prop := ∀ φ θ : M.den k.ty, Gv k (Arg.app k φ) θ ↔ Same k φ θ
def EL (M : PStruct) (k : Arg) : Prop := ∀ (X : Sym M.den k) (f : M.den k.ty → QF M.den), Cong k f → (M.holds (Arg.el k X f) ↔ ∃ φ, Gv k X φ ∧ M.holds (f φ))
def AC (M : PStruct) (k : Arg) : Prop := ∀ (φ : M.den (Ty.pred1 k.ty)) (χ : M.den k.ty), M.holds (Arg.app (.cls k) φ (Arg.app k χ)) ↔ In k φ χ
def AR (M : PStruct) (k l : Arg) : Prop := ∀ (ρ : M.den (Ty.pred2 k.ty l.ty)) (χ : M.den k.ty) (ζ : M.den l.ty), M.holds (Arg.app (.rel k l) ρ (Arg.app k χ) (Arg.app l ζ)) ↔ Ho k l ρ χ ζ
theorem ac_step : (k : Arg) → GA M k → EL M k → AC M k
  | .ind _, _, _ => fun _ _ => Read.app1
  | .cls _, a, e => fun _ χ => (e _ _ trivial).trans (exists_congr fun z => and_congr (a χ z) Read.app1)
  | .rel _ _, a, e => fun _ χ => (e _ _ trivial).trans (exists_congr fun z => and_congr (a χ z) Read.app1)
theorem ar_step : (k l : Arg) → GA M k → EL M k → GA M l → EL M l → AR M k l
  | .ind _, .ind _, _, _, _, _ => fun _ _ _ => Read.app2
  | .ind _, .cls _, _, _, b, f => fun _ _ ζ => (f _ _ trivial).trans (exists_congr fun z => and_congr (b ζ z) Read.app2)
  | .ind _, .rel _ _, _, _, b, f => fun _ _ ζ => (f _ _ trivial).trans (exists_congr fun z => and_congr (b ζ z) Read.app2)
  | .cls _, .ind _, a, e, _, _ => fun _ χ _ => (e _ _ trivial).trans (exists_congr fun z => and_congr (a χ z) Read.app2)
  | .rel _ _, .ind _, a, e, _, _ => fun _ χ _ => (e _ _ trivial).trans (exists_congr fun z => and_congr (a χ z) Read.app2)
  | .cls _, .cls _, a, e, b, f => fun _ χ ζ => (e _ _ trivial).trans (exists_congr fun z => and_congr (a χ z) ((f _ _ trivial).trans (exists_congr fun w => and_congr (b ζ w) Read.app2)))
  | .cls _, .rel _ _, a, e, b, f => fun _ χ ζ => (e _ _ trivial).trans (exists_congr fun z => and_congr (a χ z) ((f _ _ trivial).trans (exists_congr fun w => and_congr (b ζ w) Read.app2)))
  | .rel _ _, .cls _, a, e, b, f => fun _ χ ζ => (e _ _ trivial).trans (exists_congr fun z => and_congr (a χ z) ((f _ _ trivial).trans (exists_congr fun w => and_congr (b ζ w) Read.app2)))
  | .rel _ _, .rel _ _, a, e, b, f => fun _ χ ζ => (e _ _ trivial).trans (exists_congr fun z => and_congr (a χ z) ((f _ _ trivial).trans (exists_congr fun w => and_congr (b ζ w) Read.app2)))
theorem el_cls : (k : Arg) → AC M k → EL M (.cls k)
  | .ind _, _ => fun _ _ _ => Read.ex.trans (exists_congr fun _ => Read.and.trans (and_congr (Read.all.trans (forall_congr' fun _ => Read.iff.trans
      ⟨fun h => h.symm.trans Read.app1, fun h => (h.trans Read.app1.symm).symm⟩)) Iff.rfl))
  | .cls _, c => fun _ _ _ => Read.ex.trans (exists_congr fun φ => Read.and.trans (and_congr (Read.all.trans (forall_congr' fun x => Read.iff.trans (iff_congr Iff.rfl (c φ x)))) Iff.rfl))
  | .rel _ _, c => fun _ _ _ => Read.ex.trans (exists_congr fun φ => Read.and.trans (and_congr (Read.all.trans (forall_congr' fun x => Read.iff.trans (iff_congr Iff.rfl (c φ x)))) Iff.rfl))
theorem el_rel : (k l : Arg) → AR M k l → EL M (.rel k l)
  | .ind _, .ind _, _ => fun _ _ _ => Read.ex.trans (exists_congr fun _ => Read.and.trans (and_congr (Read.all.trans (forall_congr' fun _ => Read.all.trans (forall_congr' fun _ => Read.iff.trans
      ⟨fun h => h.symm.trans Read.app2, fun h => (h.trans Read.app2.symm).symm⟩))) Iff.rfl))
  | .ind _, .cls _, c => fun _ _ _ => Read.ex.trans (exists_congr fun φ => Read.and.trans (and_congr (Read.all.trans (forall_congr' fun x => Read.all.trans (forall_congr' fun y => Read.iff.trans (iff_congr Iff.rfl (c φ x y))))) Iff.rfl))
  | .ind _, .rel _ _, c => fun _ _ _ => Read.ex.trans (exists_congr fun φ => Read.and.trans (and_congr (Read.all.trans (forall_congr' fun x => Read.all.trans (forall_congr' fun y => Read.iff.trans (iff_congr Iff.rfl (c φ x y))))) Iff.rfl))
  | .cls _, _, c => fun _ _ _ => Read.ex.trans (exists_congr fun φ => Read.and.trans (and_congr (Read.all.trans (forall_congr' fun x => Read.all.trans (forall_congr' fun y => Read.iff.trans (iff_congr Iff.rfl (c φ x y))))) Iff.rfl))
  | .rel _ _, _, c => fun _ _ _ => Read.ex.trans (exists_congr fun φ => Read.and.trans (and_congr (Read.all.trans (forall_congr' fun x => Read.all.trans (forall_congr' fun y => Read.iff.trans (iff_congr Iff.rfl (c φ x y))))) Iff.rfl))
theorem kinds (k : Arg) : GA M k ∧ EL M k := by
  induction k with
  | ind a => exact ⟨fun _ _ => Iff.rfl, fun X _ c => ⟨fun h => ⟨X, id_refl X, h⟩, fun ⟨_, e, h⟩ => (c _ _ e).mpr h⟩⟩
  | cls k ih => exact ⟨fun φ θ => forall_congr' fun χ => iff_congr (ac_step k ih.1 ih.2 φ χ) Iff.rfl, el_cls k (ac_step k ih.1 ih.2)⟩
  | rel k l ih ih' => exact ⟨fun φ θ => forall_congr' fun χ => forall_congr' fun ζ => iff_congr (ar_step k l ih.1 ih.2 ih'.1 ih'.2 φ χ ζ) Iff.rfl, el_rel k l (ar_step k l ih.1 ih.2 ih'.1 ih'.2)⟩
theorem gv_app {k : Arg} (φ θ : M.den k.ty) : Gv k (Arg.app k φ) θ ↔ Same k φ θ := (kinds k).1 φ θ
theorem el_iff {k : Arg} (X : Sym M.den k) (f : M.den k.ty → QF M.den) (c : Cong k f) : M.holds (Arg.el k X f) ↔ ∃ φ, Gv k X φ ∧ M.holds (f φ) := (kinds k).2 X f c
theorem app_cls {k : Arg} (φ : M.den (Ty.pred1 k.ty)) (χ : M.den k.ty) : M.holds (Arg.app (.cls k) φ (Arg.app k χ)) ↔ In k φ χ := ac_step k (kinds k).1 (kinds k).2 φ χ
theorem app_rel {k l : Arg} (ρ : M.den (Ty.pred2 k.ty l.ty)) (χ : M.den k.ty) (ζ : M.den l.ty) : M.holds (Arg.app (.rel k l) ρ (Arg.app k χ) (Arg.app l ζ)) ↔ Ho k l ρ χ ζ :=
  ar_step k l (kinds k).1 (kinds k).2 (kinds l).1 (kinds l).2 ρ χ ζ

theorem Gv.trans : {k : Arg} → {X : Sym M.den k} → {φ θ : M.den k.ty} → Gv k X φ → Same k φ θ → Gv k X θ
  | .ind _, _, _, _, h, s => id_trans h s
  | .cls _, _, _, _, h, s => fun χ => (h χ).trans (s χ)
  | .rel _ _, _, _, _, h, s => fun χ ζ => (h χ ζ).trans (s χ ζ)
theorem Gv.both (g : Good M) : {k : Arg} → {X : Sym M.den k} → {φ θ : M.den k.ty} → Gv k X φ → Gv k X θ → Same k φ θ
  | .ind _, _, _, _, h, s => id_trans (id_symm g h) s
  | .cls _, _, _, _, h, s => fun χ => (h χ).symm.trans (s χ)
  | .rel _ _, _, _, _, h, s => fun χ ζ => (h χ ζ).symm.trans (s χ ζ)
theorem gv_self {k : Arg} (φ : M.den k.ty) : Gv k (Arg.app k φ) φ := (gv_app φ φ).mpr (same_refl k φ)
theorem gn_self {k : Arg} (φ : M.den k.ty) : Gn k (Arg.app k φ) := ⟨φ, gv_self φ⟩
/-- the two symbols are true of the same things -/
def Eqv : (k : Arg) → Sym M.den k → Sym M.den k → Prop
  | .ind _, X, Y => M.holds (ident X Y)
  | .cls k, X, Y => ∀ χ, M.holds (X (Arg.app k χ)) ↔ M.holds (Y (Arg.app k χ))
  | .rel k l, X, Y => ∀ χ ζ, M.holds (X (Arg.app k χ) (Arg.app l ζ)) ↔ M.holds (Y (Arg.app k χ) (Arg.app l ζ))
theorem Gv.eqv (g : Good M) : {k : Arg} → {X Y : Sym M.den k} → {φ : M.den k.ty} → Gv k X φ → (Gv k Y φ ↔ Eqv k X Y)
  | .ind _, _, _, _, h => ⟨fun h' => id_trans h (id_symm g h'), fun e => id_trans (id_symm g e) h⟩
  | .cls _, _, _, _, h => ⟨fun h' χ => (h χ).trans (h' χ).symm, fun e χ => (e χ).symm.trans (h χ)⟩
  | .rel _ _, _, _, _, h => ⟨fun h' χ ζ => (h χ ζ).trans (h' χ ζ).symm, fun e χ ζ => (e χ ζ).symm.trans (h χ ζ)⟩
theorem cong_ident (g : Good M) : (k : Arg) → (φ : M.den k.ty) → Cong k fun θ => ident φ θ
  | .ind _, _ => fun _ _ e => ⟨fun h => id_trans h e, fun h => id_trans h (id_symm g e)⟩
  | .cls _, _ => trivial
  | .rel _ _, _ => trivial
theorem eq_ex (g : Good M) : {k : Arg} → (X Y : Sym M.den k) → (M.holds (symEq X Y) ↔ ∃ φ, Gv k X φ ∧ Gv k Y φ)
  | .ind _, X, Y => ⟨fun h => ⟨Y, h, id_refl Y⟩, fun ⟨_, h, h'⟩ => id_trans h (id_symm g h')⟩
  | .cls k, X, Y => (el_iff (k := .cls k) X _ trivial).trans (exists_congr fun φ => and_congr Iff.rfl ((el_iff (k := .cls k) Y _ trivial).trans
      ⟨fun ⟨_, h, e⟩ => Gv.trans h (same_symm g (same_id g (k := .cls k) e)), fun h => ⟨φ, h, id_refl φ⟩⟩))
  | .rel k l, X, Y => (el_iff (k := .rel k l) X _ trivial).trans (exists_congr fun φ => and_congr Iff.rfl ((el_iff (k := .rel k l) Y _ trivial).trans
      ⟨fun ⟨_, h, e⟩ => Gv.trans h (same_symm g (same_id g (k := .rel k l) e)), fun h => ⟨φ, h, id_refl φ⟩⟩))
theorem eq_sym (g : Good M) {k : Arg} (X Y : Sym M.den k) : M.holds (symEq X Y) ↔ Gn k X ∧ Eqv k X Y :=
  (eq_ex g X Y).trans ⟨fun ⟨φ, h, h'⟩ => ⟨⟨φ, h⟩, (h.eqv g).mp h'⟩, fun ⟨⟨φ, h⟩, e⟩ => ⟨φ, h, (h.eqv g).mpr e⟩⟩
theorem eqv_symm (g : Good M) : {k : Arg} → {X Y : Sym M.den k} → Eqv k X Y → Eqv k Y X
  | .ind _, _, _, h => id_symm g h
  | .cls _, _, _, h => fun χ => (h χ).symm
  | .rel _ _, _, _, h => fun χ ζ => (h χ ζ).symm
/-- X = Y, if X is given, or Y -/
theorem eq_left (g : Good M) {k : Arg} {X : Sym M.den k} (h : Gn k X) (Y : Sym M.den k) : M.holds (symEq X Y) ↔ Eqv k X Y := (eq_sym g X Y).trans ⟨fun h => h.2, fun e => ⟨h, e⟩⟩
theorem eq_right (g : Good M) {k : Arg} (X : Sym M.den k) {Y : Sym M.den k} (h : Gn k Y) : M.holds (symEq X Y) ↔ Eqv k X Y :=
  (eq_sym g X Y).trans ⟨fun h => h.2, fun e => ⟨have ⟨φ, h⟩ := h; ⟨φ, (h.eqv g).mpr (eqv_symm g e)⟩, e⟩⟩
theorem eq_app (g : Good M) {k : Arg} (φ θ : M.den k.ty) : M.holds (symEq (Arg.app k φ) (Arg.app k θ)) ↔ Same k φ θ :=
  (eq_ex g _ _).trans ⟨fun ⟨_, h, h'⟩ => same_trans ((gv_app _ _).mp h) (same_symm g ((gv_app _ _).mp h')), fun h => ⟨θ, (gv_app _ _).mpr h, gv_self θ⟩⟩
theorem given_iff (g : Good M) {k : Arg} (X : Sym M.den k) : M.holds (symGiven X) ↔ Gn k X :=
  Read.ex.trans (exists_congr fun φ => (eq_ex g X _).trans ⟨fun ⟨_, h, h'⟩ => Gv.trans h (same_symm g ((gv_app _ _).mp h')), fun h => ⟨φ, h, gv_self φ⟩⟩)
/-- X ∈ α -/
theorem mem_ex (g : Good M) : {k : Arg} → (X : Sym M.den k) → (α : Sym M.den (.cls k)) → (M.holds (symMem X α) ↔ Gn (.cls k) α ∧ ∃ χ, Gv k X χ ∧ M.holds (α (Arg.app k χ)))
  | .ind _, X, α => (el_iff (k := .cls (.ind _)) α _ trivial).trans ⟨fun ⟨φ, h, a⟩ => ⟨⟨φ, h⟩, X, id_refl X, (h X).mpr (Read.app1.mp a)⟩,
      fun ⟨⟨φ, h⟩, χ, e, a⟩ => ⟨φ, h, Read.app1.mpr ((id_app' g e φ).mpr ((h χ).mp a))⟩⟩
  | .cls k, X, α => (el_iff (k := .cls (.cls k)) α _ trivial).trans ⟨fun ⟨φ, h, a⟩ => have ⟨χ, e, a⟩ := (el_iff (k := .cls k) X _ trivial).mp a; ⟨⟨φ, h⟩, χ, e, (h χ).mpr (in_of_ap (Read.app1.mp a))⟩,
      fun ⟨⟨φ, h⟩, χ, e, a⟩ => have ⟨ζ, s, a⟩ := ap_of_in ((h χ).mp a); ⟨φ, h, (el_iff (k := .cls k) X _ trivial).mpr ⟨ζ, Gv.trans e s, Read.app1.mpr a⟩⟩⟩
  | .rel k l, X, α => (el_iff (k := .cls (.rel k l)) α _ trivial).trans ⟨fun ⟨φ, h, a⟩ => have ⟨χ, e, a⟩ := (el_iff (k := .rel k l) X _ trivial).mp a; ⟨⟨φ, h⟩, χ, e, (h χ).mpr (in_of_ap (Read.app1.mp a))⟩,
      fun ⟨⟨φ, h⟩, χ, e, a⟩ => have ⟨ζ, s, a⟩ := ap_of_in ((h χ).mp a); ⟨φ, h, (el_iff (k := .rel k l) X _ trivial).mpr ⟨ζ, Gv.trans e s, Read.app1.mpr a⟩⟩⟩
theorem mem_app (g : Good M) {k : Arg} (χ : M.den k.ty) (α : Sym M.den (.cls k)) : M.holds (symMem (Arg.app k χ) α) ↔ Gn (.cls k) α ∧ M.holds (α (Arg.app k χ)) :=
  (mem_ex g _ _).trans ⟨fun ⟨⟨φ, h⟩, ζ, e, a⟩ => ⟨⟨φ, h⟩, (h χ).mpr ((in_congr g φ ((gv_app _ _).mp e)).mpr ((h ζ).mp a))⟩, fun ⟨h, a⟩ => ⟨h, χ, gv_self χ, a⟩⟩
theorem mem_let (g : Good M) {k : Arg} (X : Sym M.den k) (φ : M.den (Ty.pred1 k.ty)) : M.holds (symMem X (Arg.app (.cls k) φ)) ↔ ∃ χ, Gv k X χ ∧ In k φ χ :=
  (mem_ex g _ _).trans ⟨fun ⟨_, χ, e, a⟩ => ⟨χ, e, (app_cls φ χ).mp a⟩, fun ⟨χ, e, a⟩ => ⟨gn_self (k := .cls k) φ, χ, e, (app_cls φ χ).mpr a⟩⟩
theorem mem_both (g : Good M) {k : Arg} (χ : M.den k.ty) (φ : M.den (Ty.pred1 k.ty)) : M.holds (symMem (Arg.app k χ) (Arg.app (.cls k) φ)) ↔ In k φ χ :=
  (mem_app g _ _).trans ⟨fun h => (app_cls φ χ).mp h.2, fun h => ⟨gn_self (k := .cls k) φ, (app_cls φ χ).mpr h⟩⟩
/-- not the kind of the individuals -/
def Fn : Arg → Prop
  | .ind _ => False
  | _ => True
theorem el_fn : {k : Arg} → Fn k → (X : Sym M.den k) → (f : M.den k.ty → QF M.den) → (M.holds (Arg.el k X f) ↔ ∃ φ, Gv k X φ ∧ M.holds (f φ))
  | .ind _, h, _, _ => h.elim
  | .cls _, _, X, f => el_iff (k := .cls _) X f trivial
  | .rel _ _, _, X, f => el_iff (k := .rel _ _) X f trivial
theorem el_ex {k : Arg} (h : Fn k) (X : Sym M.den k) (f : M.den k.ty → QF M.den) : (∃ χ, Gv k X χ ∧ M.holds (f χ)) ↔ ∃ χ, Gv k X χ ∧ M.holds (Arg.el k (Arg.app k χ) f) :=
  ⟨fun ⟨χ, e, a⟩ => ⟨χ, e, (el_fn h _ f).mpr ⟨χ, gv_self χ, a⟩⟩, fun ⟨_, e, a⟩ => have ⟨ζ, e', a⟩ := (el_fn h _ f).mp a; ⟨ζ, Gv.trans e ((gv_app _ _).mp e'), a⟩⟩
theorem hol_el {k l : Arg} (X : Sym M.den k) (R : Sym M.den (.rel k l)) (Y : Sym M.den l) :
    M.holds (symHolds X R Y) ↔ ∃ φ, Gv (.rel k l) R φ ∧ M.holds (Arg.el k X fun χ => Arg.el l Y fun θ => .app2 φ χ θ) := el_iff (k := .rel k l) R _ trivial
/-- XRY -/
theorem hol_app {k l : Arg} (χ : M.den k.ty) (R : Sym M.den (.rel k l)) (ζ : M.den l.ty) :
    M.holds (symHolds (Arg.app k χ) R (Arg.app l ζ)) ↔ Gn (.rel k l) R ∧ M.holds (R (Arg.app k χ) (Arg.app l ζ)) :=
  (hol_el _ _ _).trans ⟨fun ⟨φ, h, a⟩ => ⟨⟨φ, h⟩, (h χ ζ).mpr ((app_rel φ χ ζ).mp a)⟩, fun ⟨⟨φ, h⟩, a⟩ => ⟨φ, h, (app_rel φ χ ζ).mpr ((h χ ζ).mp a)⟩⟩
theorem hol_l {k l : Arg} (hk : Fn k) (X : Sym M.den k) (R : Sym M.den (.rel k l)) (ζ : M.den l.ty) :
    M.holds (symHolds X R (Arg.app l ζ)) ↔ Gn (.rel k l) R ∧ ∃ χ, Gv k X χ ∧ M.holds (R (Arg.app k χ) (Arg.app l ζ)) :=
  (hol_el _ _ _).trans ⟨fun ⟨φ, h, a⟩ => have ⟨χ, e, a⟩ := (el_ex hk X _).mp ((el_fn hk X _).mp a); ⟨⟨φ, h⟩, χ, e, (h χ ζ).mpr ((app_rel φ χ ζ).mp a)⟩,
    fun ⟨⟨φ, h⟩, χ, e, a⟩ => ⟨φ, h, (el_fn hk X _).mpr ((el_ex hk X _).mpr ⟨χ, e, (app_rel φ χ ζ).mpr ((h χ ζ).mp a)⟩)⟩⟩
theorem el_right : (k : Arg) → {l : Arg} → Fn l → (χ : M.den k.ty) → (Y : Sym M.den l) → (φ : M.den (Ty.pred2 k.ty l.ty)) →
    (M.holds (Arg.el k (Arg.app k χ) fun χ => Arg.el l Y fun θ => .app2 φ χ θ) ↔ ∃ ζ, Gv l Y ζ ∧ M.holds (Arg.app (.rel k l) φ (Arg.app k χ) (Arg.app l ζ)))
  | .ind _, _, hl, _, Y, _ => (el_fn hl Y _).trans (el_ex hl Y _)
  | .cls k, l, hl, χ, Y, φ => (el_fn (k := .cls k) trivial _ _).trans ⟨fun ⟨χ', e, a⟩ => have ⟨ζ, e', a⟩ := (el_ex hl Y _).mp ((el_fn hl Y _).mp a); ⟨ζ, e', (el_fn (k := .cls k) trivial _ _).mpr ⟨χ', e, a⟩⟩,
      fun ⟨ζ, e', a⟩ => have ⟨χ', e, a⟩ := (el_fn (k := .cls k) trivial _ _).mp a; ⟨χ', e, (el_fn hl Y _).mpr ((el_ex hl Y _).mpr ⟨ζ, e', a⟩)⟩⟩
  | .rel k k', l, hl, χ, Y, φ => (el_fn (k := .rel k k') trivial _ _).trans ⟨fun ⟨χ', e, a⟩ => have ⟨ζ, e', a⟩ := (el_ex hl Y _).mp ((el_fn hl Y _).mp a); ⟨ζ, e', (el_fn (k := .rel k k') trivial _ _).mpr ⟨χ', e, a⟩⟩,
      fun ⟨ζ, e', a⟩ => have ⟨χ', e, a⟩ := (el_fn (k := .rel k k') trivial _ _).mp a; ⟨χ', e, (el_fn hl Y _).mpr ((el_ex hl Y _).mpr ⟨ζ, e', a⟩)⟩⟩
theorem hol_r {k l : Arg} (hl : Fn l) (χ : M.den k.ty) (R : Sym M.den (.rel k l)) (Y : Sym M.den l) :
    M.holds (symHolds (Arg.app k χ) R Y) ↔ Gn (.rel k l) R ∧ ∃ ζ, Gv l Y ζ ∧ M.holds (R (Arg.app k χ) (Arg.app l ζ)) :=
  (hol_el _ _ _).trans ⟨fun ⟨φ, h, a⟩ => have ⟨ζ, e, a⟩ := (el_right k hl χ Y φ).mp a; ⟨⟨φ, h⟩, ζ, e, (h χ ζ).mpr ((app_rel φ χ ζ).mp a)⟩,
    fun ⟨⟨φ, h⟩, ζ, e, a⟩ => ⟨φ, h, (el_right k hl χ Y φ).mpr ⟨ζ, e, (app_rel φ χ ζ).mpr ((h χ ζ).mp a)⟩⟩⟩
theorem hol_lr {k l : Arg} (hk : Fn k) (hl : Fn l) (X : Sym M.den k) (R : Sym M.den (.rel k l)) (Y : Sym M.den l) :
    M.holds (symHolds X R Y) ↔ Gn (.rel k l) R ∧ ∃ χ, Gv k X χ ∧ ∃ ζ, Gv l Y ζ ∧ M.holds (R (Arg.app k χ) (Arg.app l ζ)) :=
  (hol_el _ _ _).trans ⟨fun ⟨φ, h, a⟩ => have ⟨χ, e, a⟩ := (el_ex hk X _).mp ((el_fn hk X _).mp a); have ⟨ζ, e', a⟩ := (el_right k hl χ Y φ).mp a; ⟨⟨φ, h⟩, χ, e, ζ, e', (h χ ζ).mpr ((app_rel φ χ ζ).mp a)⟩,
    fun ⟨⟨φ, h⟩, χ, e, ζ, e', a⟩ => ⟨φ, h, (el_fn hk X _).mpr ((el_ex hk X _).mpr ⟨χ, e, (el_right k hl χ Y φ).mpr ⟨ζ, e', (app_rel φ χ ζ).mpr ((h χ ζ).mp a)⟩⟩)⟩⟩
theorem desc_iff (g : Good M) {k : Arg} (Φ G : Sym M.den k → QF M.den) :
    M.holds (symDesc Φ G) ↔ ∃ θ, (∀ χ, M.holds (Φ (Arg.app k χ)) ↔ Same k χ θ) ∧ M.holds (G (Arg.app k θ)) :=
  Read.ex.trans (exists_congr fun θ => Read.and.trans (and_congr (Read.all.trans (forall_congr' fun χ => Read.iff.trans (iff_congr Iff.rfl (eq_app g χ θ)))) Iff.rfl))
theorem e_iff (g : Good M) {k : Arg} (Φ : Sym M.den k → QF M.den) : M.holds (symE Φ) ↔ ∃ θ, ∀ χ, M.holds (Φ (Arg.app k χ)) ↔ Same k χ θ :=
  Read.ex.trans (exists_congr fun θ => Read.all.trans (forall_congr' fun χ => Read.iff.trans (iff_congr Iff.rfl (eq_app g χ θ))))
/-- Where Φχ comes to `A . χ = X`, a description is the thing that X is, if there is such a thing and A holds. -/
theorem only (g : Good M) {k : Arg} {Φ : M.den k.ty → Prop} {A : Prop} (X : Sym M.den k) (h : ∀ χ, Φ χ ↔ (A ∧ Gv k X χ)) (θ : M.den k.ty) : (∀ χ, Φ χ ↔ Same k χ θ) ↔ (A ∧ Gv k X θ) :=
  ⟨fun e => (h θ).mp ((e θ).mpr (same_refl k θ)), fun ⟨a, e⟩ χ => (h χ).trans ⟨fun h => Gv.both g h.2 e, fun s => ⟨a, Gv.trans e (same_symm g s)⟩⟩⟩
/-- the symbol of a class of which membership is P, in a structure -/
def OfP1 (k : Arg) (P : M.den k.ty → Prop) (φ : M.den (Ty.pred1 k.ty)) : Prop := ∀ u, In k φ u ↔ P u
theorem only1 {k : Arg} {Φ : M.den (Ty.pred1 k.ty) → Prop} {A : Prop} {P : M.den k.ty → Prop} (h : ∀ χ, Φ χ ↔ (A ∧ ∀ u, In k χ u ↔ P u)) (θ : M.den (Ty.pred1 k.ty)) :
    (∀ χ, Φ χ ↔ Same (.cls k) χ θ) ↔ (A ∧ ∀ u, In k θ u ↔ P u) :=
  ⟨fun e => (h θ).mp ((e θ).mpr (same_refl (.cls k) θ)), fun ⟨a, e⟩ χ => (h χ).trans ⟨fun h u => (h.2 u).trans (e u).symm, fun s => ⟨a, fun u => (s u).trans (e u)⟩⟩⟩
theorem only2 {k l : Arg} {Φ : M.den (Ty.pred2 k.ty l.ty) → Prop} {A : Prop} {P : M.den k.ty → M.den l.ty → Prop} (h : ∀ χ, Φ χ ↔ (A ∧ ∀ u v, Ho k l χ u v ↔ P u v)) (θ : M.den (Ty.pred2 k.ty l.ty)) :
    (∀ χ, Φ χ ↔ Same (.rel k l) χ θ) ↔ (A ∧ ∀ u v, Ho k l θ u v ↔ P u v) :=
  ⟨fun e => (h θ).mp ((e θ).mpr (same_refl (.rel k l) θ)), fun ⟨a, e⟩ χ => (h χ).trans ⟨fun h u v => (h.2 u v).trans (e u v).symm, fun s => ⟨a, fun u v => (s u v).trans (e u v)⟩⟩⟩
theorem only0 (g : Good M) {a : Ty} {Φ : M.den a → Prop} {A : Prop} {e : M.den a} (h : ∀ χ, Φ χ ↔ (A ∧ Same (.ind a) χ e)) (θ : M.den a) :
    (∀ χ, Φ χ ↔ Same (.ind a) χ θ) ↔ (A ∧ Same (.ind a) θ e) :=
  ⟨fun i => (h θ).mp ((i θ).mpr (id_refl θ)), fun ⟨a, i⟩ χ => (h χ).trans ⟨fun h => id_trans h.2 (id_symm g i), fun s => ⟨a, id_trans s i⟩⟩⟩

/-! ## A thing of which only its values are used -/
theorem ex_tab {T : Type} {C Q : T → Prop} {Q' : Prop} (h : ∀ θ, C θ → (Q θ ↔ Q')) : (∃ θ, C θ ∧ Q θ) ↔ ((∃ θ, C θ) ∧ Q') :=
  ⟨fun ⟨θ, c, q⟩ => ⟨⟨θ, c⟩, (h θ c).mp q⟩, fun ⟨⟨θ, c⟩, q⟩ => ⟨θ, c, (h θ c).mpr q⟩⟩
theorem ex_pt {a : Ty} {e : M.den a} {Q : M.den a → Prop} (h : ∀ θ, Same (.ind a) θ e → (Q θ ↔ Q e)) : (∃ θ, Same (.ind a) θ e ∧ Q θ) ↔ Q e :=
  ⟨fun ⟨θ, c, q⟩ => (h θ c).mp q, fun q => ⟨e, id_refl e, q⟩⟩
/-- what has the same values gives the same -/
theorem same1 {k : Arg} {P : M.den k.ty → Prop} {θ ζ : M.den (Ty.pred1 k.ty)} (h : ∀ u, In k θ u ↔ P u) (h' : ∀ u, In k ζ u ↔ P u) : Same (.cls k) θ ζ := fun u => (h u).trans (h' u).symm
theorem same2 {k l : Arg} {P : M.den k.ty → M.den l.ty → Prop} {θ ζ : M.den (Ty.pred2 k.ty l.ty)} (h : ∀ u v, Ho k l θ u v ↔ P u v) (h' : ∀ u v, Ho k l ζ u v ↔ P u v) : Same (.rel k l) θ ζ :=
  fun u v => (h u v).trans (h' u v).symm
theorem in_tab1 (g : Good M) {k : Arg} (κ : M.den (Ty.pred1 (Ty.pred1 k.ty))) {P : M.den k.ty → Prop} {θ : M.den (Ty.pred1 k.ty)} (h : ∀ u, In k θ u ↔ P u) :
    In (.cls k) κ θ ↔ ∃ ζ, (∀ u, In k ζ u ↔ P u) ∧ In (.cls k) κ ζ :=
  ⟨fun i => ⟨θ, h, i⟩, fun ⟨_, h', i⟩ => (in_congr g (k := .cls k) κ (same1 h' h)).mp i⟩
theorem in_tab2 (g : Good M) {k l : Arg} (κ : M.den (Ty.pred1 (Ty.pred2 k.ty l.ty))) {P : M.den k.ty → M.den l.ty → Prop} {θ : M.den (Ty.pred2 k.ty l.ty)} (h : ∀ u v, Ho k l θ u v ↔ P u v) :
    In (.rel k l) κ θ ↔ ∃ ζ, (∀ u v, Ho k l ζ u v ↔ P u v) ∧ In (.rel k l) κ ζ :=
  ⟨fun i => ⟨θ, h, i⟩, fun ⟨_, h', i⟩ => (in_congr g (k := .rel k l) κ (same2 h' h)).mp i⟩
theorem ho_l (g : Good M) : {k l : Arg} → Fn k → (ρ : M.den (Ty.pred2 k.ty l.ty)) → {χ χ' : M.den k.ty} → (ζ : M.den l.ty) → Same k χ χ' → (Ho k l ρ χ ζ ↔ Ho k l ρ χ' ζ)
  | .ind _, _, h, _, _, _, _, _ => h.elim
  | .cls _, .ind _, _, _, _, _, _, s => ⟨fun ⟨z, r, a⟩ => ⟨z, same_trans (same_symm g s) r, a⟩, fun ⟨z, r, a⟩ => ⟨z, same_trans s r, a⟩⟩
  | .cls _, .cls _, _, _, _, _, _, s => ⟨fun ⟨z, r, a⟩ => ⟨z, same_trans (same_symm g s) r, a⟩, fun ⟨z, r, a⟩ => ⟨z, same_trans s r, a⟩⟩
  | .cls _, .rel _ _, _, _, _, _, _, s => ⟨fun ⟨z, r, a⟩ => ⟨z, same_trans (same_symm g s) r, a⟩, fun ⟨z, r, a⟩ => ⟨z, same_trans s r, a⟩⟩
  | .rel _ _, .ind _, _, _, _, _, _, s => ⟨fun ⟨z, r, a⟩ => ⟨z, same_trans (same_symm g s) r, a⟩, fun ⟨z, r, a⟩ => ⟨z, same_trans s r, a⟩⟩
  | .rel _ _, .cls _, _, _, _, _, _, s => ⟨fun ⟨z, r, a⟩ => ⟨z, same_trans (same_symm g s) r, a⟩, fun ⟨z, r, a⟩ => ⟨z, same_trans s r, a⟩⟩
  | .rel _ _, .rel _ _, _, _, _, _, _, s => ⟨fun ⟨z, r, a⟩ => ⟨z, same_trans (same_symm g s) r, a⟩, fun ⟨z, r, a⟩ => ⟨z, same_trans s r, a⟩⟩
theorem ho_r (g : Good M) : {k l : Arg} → Fn l → (ρ : M.den (Ty.pred2 k.ty l.ty)) → (χ : M.den k.ty) → {ζ ζ' : M.den l.ty} → Same l ζ ζ' → (Ho k l ρ χ ζ ↔ Ho k l ρ χ ζ')
  | _, .ind _, h, _, _, _, _, _ => h.elim
  | .ind _, .cls _, _, _, _, _, _, s => ⟨fun ⟨z, r, a⟩ => ⟨z, same_trans (same_symm g s) r, a⟩, fun ⟨z, r, a⟩ => ⟨z, same_trans s r, a⟩⟩
  | .ind _, .rel _ _, _, _, _, _, _, s => ⟨fun ⟨z, r, a⟩ => ⟨z, same_trans (same_symm g s) r, a⟩, fun ⟨z, r, a⟩ => ⟨z, same_trans s r, a⟩⟩
  | .cls _, .cls _, _, _, _, _, _, s => ⟨fun ⟨w, t, z, r, a⟩ => ⟨w, t, z, same_trans (same_symm g s) r, a⟩, fun ⟨w, t, z, r, a⟩ => ⟨w, t, z, same_trans s r, a⟩⟩
  | .cls _, .rel _ _, _, _, _, _, _, s => ⟨fun ⟨w, t, z, r, a⟩ => ⟨w, t, z, same_trans (same_symm g s) r, a⟩, fun ⟨w, t, z, r, a⟩ => ⟨w, t, z, same_trans s r, a⟩⟩
  | .rel _ _, .cls _, _, _, _, _, _, s => ⟨fun ⟨w, t, z, r, a⟩ => ⟨w, t, z, same_trans (same_symm g s) r, a⟩, fun ⟨w, t, z, r, a⟩ => ⟨w, t, z, same_trans s r, a⟩⟩
  | .rel _ _, .rel _ _, _, _, _, _, _, s => ⟨fun ⟨w, t, z, r, a⟩ => ⟨w, t, z, same_trans (same_symm g s) r, a⟩, fun ⟨w, t, z, r, a⟩ => ⟨w, t, z, same_trans s r, a⟩⟩
/-- identical individuals are related to the same individuals -/
theorem ho_id (g : Good M) {a : Ty} (ρ : M.den (Ty.pred2 a a)) {x x' y y' : M.den a} (h : Same (.ind a) x x') (h' : Same (.ind a) y y') : Ho (.ind a) (.ind a) ρ x y ↔ Ho (.ind a) (.ind a) ρ x' y' :=
  (id_left g h ρ y (Nat.le_refl _)).trans (id_right g h' ρ x' (Nat.le_refl _))
/-- Identity between individuals is predicative: some predicative function of x and y agrees with x = y. -/
def Idt (M : PStruct) : Prop := ∃ i : M.den (Ty.pred2 .ind .ind), ∀ x y, Ho (.ind .ind) (.ind .ind) i x y ↔ Same (.ind .ind) x y
end Sem
end WithoutRed
end PM

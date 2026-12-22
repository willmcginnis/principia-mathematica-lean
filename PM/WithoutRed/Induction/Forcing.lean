import PM.WithoutRed.Struct
/-!
  Truth values from any set of conditions, and structures that take their truth values there.

  PM/Models/Cohen.lean has these truth values for one set of conditions, the finite lists of Booleans, and
  PM/WithoutRed/Struct.lean has the structures (`TStruct`) and their soundness for those truth values. Of "extends" the
  proofs use only that it is reflexive and transitive, so here the conditions are a parameter (`Conds`), and the laws
  are stated again for it, with the same proofs. The soundness theorem (`FStruct.sound`) asks less of comprehension than the older
  one: an admitted formula needs a function with its values at densely many conditions only.
  PM/WithoutRed/Induction/Structure.lean uses them with the infinite sets of numbers for conditions. `Cohen.TV` and
  `TStruct` are the case of `cohenConds`; the older files are left as they are.
-/
namespace PM
namespace WithoutRed
open QF

set_option genInjectivity false in
/-- Conditions, and when one extends another. -/
structure Conds where
  C : Type
  Ext : C → C → Prop
  refl : ∀ s, Ext s s
  trans : ∀ {r t s : C}, Ext t s → Ext r t → Ext r s

/-- The conditions of PM/Models/Cohen.lean. -/
def cohenConds : Conds := ⟨List Bool, Cohen.Ext, Cohen.Ext.refl, Cohen.Ext.trans⟩
/-- One condition: the truth values are then those of ordinary logic, up to a double negation. -/
def unitConds : Conds := ⟨Unit, fun _ _ => True, fun _ => trivial, fun _ _ => trivial⟩

set_option genInjectivity false in
/-- A truth value: a set of conditions closed under extension and regular, that is, a condition is in it if none of its
    extensions has all of its own extensions outside it. -/
structure FV (P : Conds) where
  val : P.C → Prop
  mono : ∀ {s t : P.C}, P.Ext t s → val s → val t
  reg : ∀ {s : P.C}, (∀ t, P.Ext t s → ¬ ∀ r, P.Ext r t → ¬ val r) → val s

namespace FV
variable {P : Conds}
/-- Falsehood: no condition. -/
def bot : FV P where
  val _ := False
  mono _ h := h
  reg h := h _ (P.refl _) fun _ _ h => h
/-- Negation: the conditions no extension of which is in x. -/
def neg (x : FV P) : FV P where
  val s := ∀ t, P.Ext t s → ¬ x.val t
  mono hst h r hr := h r (P.trans hst hr)
  reg h t ht hx := h t ht fun r hr hn => hn r (P.refl r) (x.mono hr hx)
/-- Conjunction: the common conditions. -/
def and (x y : FV P) : FV P where
  val s := x.val s ∧ y.val s
  mono h hs := ⟨x.mono h hs.1, y.mono h hs.2⟩
  reg h := ⟨x.reg fun t ht hn => h t ht fun r hr hxy => hn r hr hxy.1,
            y.reg fun t ht hn => h t ht fun r hr hxy => hn r hr hxy.2⟩
/-- Disjunction, from negation and conjunction. -/
def or (x y : FV P) : FV P := (x.neg.and y.neg).neg
/-- The universal quantifier: the conditions in every truth value of the family. -/
def all {α : Type} (f : α → FV P) : FV P where
  val s := ∀ d, (f d).val s
  mono h hs d := (f d).mono h (hs d)
  reg h d := (f d).reg fun t ht hn => h t ht fun r hr hf => hn r hr (hf d)
/-- Valid: every condition is in it. -/
def Valid (x : FV P) : Prop := ∀ s, x.val s

theorem negneg_elim {x : FV P} {s : P.C} (h : x.neg.neg.val s) : x.val s := x.reg h
theorem negneg_intro {x : FV P} {s : P.C} (h : x.val s) : x.neg.neg.val s := fun t ht hn => hn t (P.refl t) (x.mono ht h)
/-- Implication (✱1·01) holds at s when every extension of s in x is in y. -/
theorem imp_intro {x y : FV P} {s : P.C} (h : ∀ t, P.Ext t s → x.val t → y.val t) : (x.neg.or y).val s :=
  fun t ht hxy => hxy.2 t (P.refl t) (h t ht (negneg_elim hxy.1))
theorem imp_elim {x y : FV P} {s : P.C} (h : (x.neg.or y).val s) {t : P.C} (ht : P.Ext t s) (hx : x.val t) : y.val t :=
  y.reg fun t' ht' hny => h t' (P.trans ht ht') ⟨negneg_intro (x.mono ht' hx), hny⟩
theorem valid_imp {x y : FV P} (h : ∀ s, x.val s → y.val s) : (x.neg.or y).Valid := fun _ => imp_intro fun t _ hx => h t hx
theorem valid_mp {x y : FV P} (hx : x.Valid) (h : (x.neg.or y).Valid) : y.Valid := fun s => imp_elim (h s) (P.refl s) (hx s)
theorem valid_all {α : Type} {f : α → FV P} (h : ∀ d, (f d).Valid) : (all f).Valid := fun s d => h d s
/-- An existential (✱10·01) with a valid instance is valid. -/
theorem valid_ex {α : Type} {f : α → FV P} (d : α) (h : (f d).Valid) : (all fun x => (f x).neg).neg.Valid :=
  fun _ t _ hall => hall d t (P.refl t) (h t)
/-- `x ≡ y` (✱4·01 with ✱3·01) is valid when x and y hold at the same conditions. -/
theorem valid_iff {x y : FV P} (h : ∀ s, x.val s ↔ y.val s) :
    (((x.neg.or y).neg.neg.and (y.neg.or x).neg.neg).neg).neg.Valid :=
  fun _ => negneg_intro ⟨negneg_intro (imp_intro fun t _ hx => (h t).mp hx),
    negneg_intro (imp_intro fun t _ hy => (h t).mpr hy)⟩

/-- The truth value of a proposition at one condition. -/
def pv (p : Prop) : FV unitConds := ⟨fun _ => ¬¬p, fun _ h => h, fun h n => h () trivial fun _ _ k => k n⟩
theorem pv_val {p : FV unitConds} : ∀ s, p.val s ↔ (pv (p.val ())).val s := fun _ =>
  ⟨fun h n => n h, fun h => p.reg fun _ _ k => h fun hv => k () trivial hv⟩

/-! The primitive propositions of ✱1 and ✱10·12, as inclusions of truth values. -/
theorem ax_taut {p : FV P} {s : P.C} (h : (p.or p).val s) : p.val s := p.reg fun t ht hn => h t ht ⟨hn, hn⟩
theorem ax_add {p q : FV P} {s : P.C} (h : q.val s) : (p.or q).val s := fun t ht hpq => hpq.2 t (P.refl t) (q.mono ht h)
theorem ax_perm {p q : FV P} {s : P.C} (h : (p.or q).val s) : (q.or p).val s := fun t ht hqp => h t ht ⟨hqp.2, hqp.1⟩
theorem ax_assoc {p q r : FV P} {s : P.C} (h : (p.or (q.or r)).val s) : (q.or (p.or r)).val s :=
  fun t ht hqpr =>
    have hpr := negneg_elim hqpr.2
    h t ht ⟨hpr.1, negneg_intro ⟨hqpr.1, hpr.2⟩⟩
theorem ax_sum {p q r : FV P} {s : P.C} (h : (q.neg.or r).val s) : ((p.or q).neg.or (p.or r)).val s :=
  imp_intro fun _ ht hpq t' ht' hpr =>
    hpq t' ht' ⟨hpr.1, fun r' hr' hq => hpr.2 r' hr' (imp_elim h (P.trans ht (P.trans ht' hr')) hq)⟩
theorem ax_distrib {α : Type} {p : FV P} {f : α → FV P} {s : P.C} (h : (all fun d => p.or (f d)).val s) :
    (p.or (all f)).val s :=
  fun t ht hpa => hpa.2 t (P.refl t) fun d =>
    (f d).reg fun t' ht' hn => h d t' (P.trans ht ht') ⟨p.neg.mono ht' hpa.1, hn⟩

/-- Two truth values that hold at the same conditions. -/
def Eqv (x y : FV P) : Prop := ∀ s, x.val s ↔ y.val s
theorem Eqv.refl (x : FV P) : Eqv x x := fun _ => Iff.rfl
theorem Eqv.of_eq {x y : FV P} (h : x = y) : Eqv x y := h ▸ Eqv.refl x
theorem Eqv.symm {x y : FV P} (h : Eqv x y) : Eqv y x := fun s => (h s).symm
theorem Eqv.trans {x y z : FV P} (h : Eqv x y) (k : Eqv y z) : Eqv x z := fun s => (h s).trans (k s)
theorem Eqv.neg {x y : FV P} (h : Eqv x y) : Eqv x.neg y.neg :=
  fun _ => ⟨fun k t ht hy => k t ht ((h t).mpr hy), fun k t ht hx => k t ht ((h t).mp hx)⟩
theorem Eqv.and {x y z w : FV P} (h : Eqv x y) (k : Eqv z w) : Eqv (x.and z) (y.and w) :=
  fun s => ⟨fun a => ⟨(h s).mp a.1, (k s).mp a.2⟩, fun a => ⟨(h s).mpr a.1, (k s).mpr a.2⟩⟩
theorem Eqv.or {x y z w : FV P} (h : Eqv x y) (k : Eqv z w) : Eqv (x.or z) (y.or w) := (h.neg.and k.neg).neg
theorem Eqv.all {α : Type} {f g : α → FV P} (h : ∀ d, Eqv (f d) (g d)) : Eqv (FV.all f) (FV.all g) :=
  fun s => ⟨fun k d => (h d s).mp (k d), fun k d => (h d s).mpr (k d)⟩

/-- Two truth values that hold at the same extensions of s. -/
def EqAt (s : P.C) (x y : FV P) : Prop := ∀ t, P.Ext t s → (x.val t ↔ y.val t)
section
variable {s t : P.C} {x y z w : FV P}
theorem Eqv.at (h : Eqv x y) : EqAt s x y := fun t _ => h t
theorem EqAt.rw {s : P.C} {x x' y y' : FV P} (h : x = x') (k : y = y') : EqAt s x y ↔ EqAt s x' y' := h ▸ k ▸ Iff.rfl
theorem EqAt.refl (x : FV P) : EqAt s x x := fun _ _ => Iff.rfl
theorem EqAt.mono (hs : P.Ext t s) (h : EqAt s x y) : EqAt t x y := fun r hr => h r (P.trans hs hr)
theorem EqAt.symm (h : EqAt s x y) : EqAt s y x := fun t ht => (h t ht).symm
theorem EqAt.trans (h : EqAt s x y) (k : EqAt s y z) : EqAt s x z := fun t ht => (h t ht).trans (k t ht)
theorem EqAt.neg (h : EqAt s x y) : EqAt s x.neg y.neg := fun _ ht =>
  ⟨fun k r hr hy => k r hr ((h r (P.trans ht hr)).mpr hy), fun k r hr hx => k r hr ((h r (P.trans ht hr)).mp hx)⟩
theorem EqAt.and (h : EqAt s x y) (k : EqAt s z w) : EqAt s (x.and z) (y.and w) := fun t ht =>
  ⟨fun a => ⟨(h t ht).mp a.1, (k t ht).mp a.2⟩, fun a => ⟨(h t ht).mpr a.1, (k t ht).mpr a.2⟩⟩
theorem EqAt.or (h : EqAt s x y) (k : EqAt s z w) : EqAt s (x.or z) (y.or w) := (h.neg.and k.neg).neg
theorem EqAt.all {α : Type} {f g : α → FV P} (h : ∀ d, EqAt s (f d) (g d)) : EqAt s (FV.all f) (FV.all g) :=
  fun t ht => ⟨fun k d => (h d t ht).mp (k d), fun k d => (h d t ht).mpr (k d)⟩
/-- "x and y are equivalent" as a truth value. -/
def same (x y : FV P) : FV P := (x.neg.or y).and (y.neg.or x)
theorem same_iff : (same x y).val s ↔ EqAt s x y :=
  ⟨fun h _ ht => ⟨imp_elim h.1 ht, imp_elim h.2 ht⟩, fun h => ⟨imp_intro fun t ht => (h t ht).mp, imp_intro fun t ht => (h t ht).mpr⟩⟩
end
/-- At densely many conditions, in the negative sense: none has all its extensions outside p. -/
def Dense (p : P.C → Prop) : Prop := ∀ s, ¬ ∀ t, P.Ext t s → ¬ p t
theorem Dense.of {p : P.C → Prop} (h : ∀ s, p s) : Dense p := fun s k => k s (P.refl s) (h s)
/-- An existential is valid if at densely many conditions some instance holds. -/
theorem dense_ex {α : Type} {f : α → FV P} (h : Dense fun t => ∃ d, (f d).val t) : (FV.all fun x => (f x).neg).neg.Valid :=
  fun _ t _ hall => h t fun r hr ⟨d, hd⟩ => hall d r hr hd
end FV

set_option genInjectivity false in
/-- Values for each type, and the truth value of each application of a function. -/
structure FStruct (P : Conds) where
  den : Ty → Type
  ap1 : {a : Ty} → {k : Nat} → den (.fn1 a k) → den a → FV P
  ap2 : {a b : Ty} → {k : Nat} → den (.fn2 a b k) → den a → den b → FV P

namespace FStruct
variable {P : Conds} (M : FStruct P)
/-- The truth value of a formula at the structure's own variables. No elementary proposition is true. -/
def eval : QF M.den → FV P
  | .atom _ _ => FV.bot
  | .app1 f x => M.ap1 f x
  | .app2 f x y => M.ap2 f x y
  | .neg p => (eval p).neg
  | .or p q => (eval p).or (eval q)
  | @QF.all _ τ φ => FV.all fun d : M.den τ => eval (φ d)

/-! The value of a conjunction at a condition. -/
theorem and_elim {p q : QF M.den} {s : P.C} (h : (M.eval (QF.and p q)).val s) : (M.eval p).val s ∧ (M.eval q).val s :=
  have h := FV.negneg_elim h
  ⟨FV.negneg_elim h.1, FV.negneg_elim h.2⟩
theorem and_intro {p q : QF M.den} {s : P.C} (h : (M.eval p).val s) (k : (M.eval q).val s) : (M.eval (QF.and p q)).val s :=
  FV.negneg_intro ⟨FV.negneg_intro h, FV.negneg_intro k⟩
theorem iff_intro {p q : QF M.den} {s : P.C} (h : FV.EqAt s (M.eval p) (M.eval q)) : (M.eval (iff p q)).val s :=
  M.and_intro (FV.imp_intro fun t ht => (h t ht).mp) (FV.imp_intro fun t ht => (h t ht).mpr)
theorem iff_elim {p q : QF M.den} {s : P.C} (h : (M.eval (iff p q)).val s) : FV.EqAt s (M.eval p) (M.eval q) :=
  have h := M.and_elim h
  FV.same_iff.mp ⟨h.1, h.2⟩

/-- The theorems of a system without ✱12·1, ✱12·11 are true in a structure in which each formula admitted by
    comprehension has, at densely many conditions, the values of a function there. -/
theorem sound {S : Sys M.den} (red : S.red = false)
    (w1 : S.compr = true → ∀ {a : Ty} {k : Nat} (ψ : M.den a → QF M.den), S.style.adm1 k ψ →
      FV.Dense fun s => ∃ f : M.den (.fn1 a k), ∀ x, FV.EqAt s (M.eval (ψ x)) (M.ap1 f x))
    (w2 : S.compr = true → ∀ {a b : Ty} {k : Nat} (ψ : M.den a → M.den b → QF M.den), S.style.adm2 k ψ →
      FV.Dense fun s => ∃ f : M.den (.fn2 a b k), ∀ x y, FV.EqAt s (M.eval (ψ x y)) (M.ap2 f x y))
    {p : QF M.den} (h : QThm S p) : (M.eval p).Valid := by
  induction h with
  | mp _ _ ih1 ih2 => exact FV.valid_mp ih1 ih2
  | taut p => exact FV.valid_imp fun _ h => FV.ax_taut h
  | add p q => exact FV.valid_imp fun _ h => FV.ax_add h
  | perm p q => exact FV.valid_imp fun _ h => FV.ax_perm h
  | assoc p q r => exact FV.valid_imp fun _ h => FV.ax_assoc h
  | sum p q r => exact FV.valid_imp fun _ h => FV.ax_sum h
  | inst φ y => exact FV.valid_imp fun _ h => h y
  | gen _ ih => exact FV.valid_all ih
  | distrib p φ => exact FV.valid_imp fun _ h => FV.ax_distrib h
  | @compr1 a k hc ψ hψ =>
    exact FV.dense_ex (f := fun f : M.den (.fn1 a k) => M.eval (fiff ψ fun x => .app1 f x)) fun s n =>
      w1 hc ψ hψ s fun t ht ⟨f, h⟩ => n t ht ⟨f, fun x => M.iff_intro (h x)⟩
  | @compr2 a b k hc ψ hψ =>
    exact FV.dense_ex (f := fun f : M.den (.fn2 a b k) => M.eval (.all fun x => .all fun y => iff (ψ x y) (.app2 f x y))) fun s n =>
      w2 hc ψ hψ s fun t ht ⟨f, h⟩ => n t ht ⟨f, fun x y => M.iff_intro (h x y)⟩
  | red1 h => rw [red] at h; cases h
  | red2 h => rw [red] at h; cases h
end FStruct
end WithoutRed
end PM

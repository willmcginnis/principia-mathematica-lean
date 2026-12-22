import PM.Models.Cohen
import PM.Star21
/-!
  Infinite structures for systems without ✱12·1, ✱12·11 (docs/REDUCIBILITY_MAP.md): what the two of
  PM/WithoutRed/Periodic.lean and PM/WithoutRed/Entries.lean have in common.

  A `TStruct` gives each type its values, and each application of a function its truth value. Truth values are those of
  PM/Models/Cohen.lean, where the rules of ✱1 and ✱10 are proved for them without an axiom of Lean; a reader may take
  them for truth and falsehood. No elementary proposition is true.

  `TStruct.sound`: the theorems of a system without ✱12·1, ✱12·11 are true in a structure in which every formula that
  the system's comprehension admits has the values of a function of the structure.

  Both structures leave out predicative functions by one kind of condition, `Local1` and `Local2`: a predicative
  function does not tell apart two values that are near enough. What "near" means is given for each type by a `Dom`. For
  most types it is "the same" (`rigid`), and then the condition says nothing.
-/
namespace PM
namespace WithoutRed
open QF Cohen

/-! ## Truth values -/
/-- two truth values that hold at the same conditions -/
def Same (x y : TV) : Prop := ∀ s, x.val s ↔ y.val s
theorem Same.refl (x : TV) : Same x x := fun _ => Iff.rfl
theorem Same.symm {x y : TV} (h : Same x y) : Same y x := fun s => (h s).symm
theorem Same.trans {x y z : TV} (h : Same x y) (k : Same y z) : Same x z := fun s => (h s).trans (k s)
theorem Same.neg {x y : TV} (h : Same x y) : Same x.neg y.neg :=
  fun _ => ⟨fun k t ht hy => k t ht ((h t).mpr hy), fun k t ht hx => k t ht ((h t).mp hx)⟩
theorem Same.or {x y z w : TV} (h : Same x y) (k : Same z w) : Same (x.or z) (y.or w) :=
  Same.neg fun s => ⟨fun a => ⟨(h.neg s).mp a.1, (k.neg s).mp a.2⟩, fun a => ⟨(h.neg s).mpr a.1, (k.neg s).mpr a.2⟩⟩
theorem Same.all {α : Type} {f g : α → TV} (h : ∀ d, Same (f d) (g d)) : Same (TV.all f) (TV.all g) :=
  fun s => ⟨fun k d => (h d s).mp (k d), fun k d => (h d s).mpr (k d)⟩

/-- The truth value of a proposition of Lean: it holds at every condition if ∼∼P. -/
def ofProp (P : Prop) : TV where
  val _ := ¬¬P
  mono _ h := h
  reg h hn := h _ (Ext.refl _) fun _ _ hr => hr hn
theorem Same.ofProp {P Q : Prop} (h : P ↔ Q) : Same (ofProp P) (ofProp Q) := fun _ => not_congr (not_congr h)

/-! ## Structures -/
-- No injectivity lemmas are generated for the structures here: none is used, and Lean's would use `propext`.
set_option genInjectivity false in
/-- Values for each type, and the truth value of each application of a function. -/
structure TStruct where
  den : Ty → Type
  ap1 : {a : Ty} → {k : Nat} → den (.fn1 a k) → den a → TV
  ap2 : {a b : Ty} → {k : Nat} → den (.fn2 a b k) → den a → den b → TV

namespace TStruct
variable (M : TStruct)
/-- The truth value of a formula at the structure's own variables. No elementary proposition is true. -/
def eval : QF M.den → TV
  | .atom _ _ => TV.bot
  | .app1 f x => M.ap1 f x
  | .app2 f x y => M.ap2 f x y
  | .neg p => (eval p).neg
  | .or p q => (eval p).or (eval q)
  | @QF.all _ τ φ => TV.all fun d : M.den τ => eval (φ d)

/-- Soundness for a structure in which each formula admitted by comprehension has the values of a function there. -/
theorem sound {S : Sys M.den} (red : S.red = false)
    (w1 : S.compr = true → ∀ {a : Ty} {k : Nat} (ψ : M.den a → QF M.den), S.style.adm1 k ψ →
      ∃ f : M.den (.fn1 a k), ∀ x, Same (M.eval (ψ x)) (M.ap1 f x))
    (w2 : S.compr = true → ∀ {a b : Ty} {k : Nat} (ψ : M.den a → M.den b → QF M.den), S.style.adm2 k ψ →
      ∃ f : M.den (.fn2 a b k), ∀ x y, Same (M.eval (ψ x y)) (M.ap2 f x y))
    {p : QF M.den} (h : QThm S p) : (M.eval p).Valid := by
  induction h with
  | mp _ _ ih1 ih2 => exact TV.valid_mp ih1 ih2
  | taut p => exact TV.valid_imp fun _ h => TV.ax_taut h
  | add p q => exact TV.valid_imp fun _ h => TV.ax_add h
  | perm p q => exact TV.valid_imp fun _ h => TV.ax_perm h
  | assoc p q r => exact TV.valid_imp fun _ h => TV.ax_assoc h
  | sum p q r => exact TV.valid_imp fun _ h => TV.ax_sum h
  | inst φ y => exact TV.valid_imp fun _ h => h y
  | gen _ ih => exact TV.valid_all ih
  | distrib p φ => exact TV.valid_imp fun _ h => TV.ax_distrib h
  | @compr1 a k hc ψ hψ =>
    have ⟨f, h⟩ := w1 hc ψ hψ
    exact TV.valid_ex (f := fun f : M.den (.fn1 a k) => M.eval (fiff ψ fun x => .app1 f x)) f
      (TV.valid_all fun x => TV.valid_iff (h x))
  | @compr2 a b k hc ψ hψ =>
    have ⟨f, h⟩ := w2 hc ψ hψ
    exact TV.valid_ex (f := fun f : M.den (.fn2 a b k) => M.eval (.all fun x => .all fun y => iff (ψ x y) (.app2 f x y))) f
      (TV.valid_all fun x => TV.valid_all fun y => TV.valid_iff (h x y))
  | red1 h => rw [red] at h; cases h
  | red2 h => rw [red] at h; cases h

theorem same_and {p p' q q' : QF M.den} (h : Same (M.eval p) (M.eval p')) (k : Same (M.eval q) (M.eval q')) :
    Same (M.eval (QF.and p q)) (M.eval (QF.and p' q')) := (h.neg.or k.neg).neg
theorem same_iff {p p' q q' : QF M.den} (h : Same (M.eval p) (M.eval p')) (k : Same (M.eval q) (M.eval q')) :
    Same (M.eval (iff p q)) (M.eval (iff p' q')) := M.same_and (h.neg.or k) (k.neg.or h)
theorem same_all {τ : Ty} {φ ψ : M.den τ → QF M.den} (h : ∀ d, Same (M.eval (φ d)) (M.eval (ψ d))) :
    Same (M.eval (.all φ)) (M.eval (.all ψ)) := Same.all h
theorem same_ex {τ : Ty} {φ ψ : M.den τ → QF M.den} (h : ∀ d, Same (M.eval (φ d)) (M.eval (ψ d))) :
    Same (M.eval (ex φ)) (M.eval (ex ψ)) := (Same.all fun d => (h d).neg).neg
/-- A class context has the same truth value for two defining functions that have the same values. -/
theorem same_cls {a : Ty} {ψ χ : M.den a → QF M.den} (g : M.den (Ty.pred1 a) → QF M.den)
    (h : ∀ x, Same (M.eval (ψ x)) (M.eval (χ x))) : Same (M.eval (cls ψ g)) (M.eval (cls χ g)) :=
  M.same_ex fun _ => M.same_and (M.same_all fun x => M.same_iff (Same.refl _) (h x)) (Same.refl _)
/-! The value of an equivalence, a conjunction and an existential at a condition. -/
theorem iff_val {p q : QF M.den} {s : List Bool} :
    (M.eval (iff p q)).val s ↔ ∀ t, Ext t s → ((M.eval p).val t ↔ (M.eval q).val t) :=
  ⟨fun h _ ht => have ⟨h1, h2⟩ := TV.iff_elim h; ⟨TV.imp_elim h1 ht, TV.imp_elim h2 ht⟩,
   fun h => TV.negneg_intro ⟨TV.negneg_intro (TV.imp_intro fun t ht => (h t ht).mp), TV.negneg_intro (TV.imp_intro fun t ht => (h t ht).mpr)⟩⟩
theorem and_elim {p q : QF M.den} {s : List Bool} (h : (M.eval (QF.and p q)).val s) : (M.eval p).val s ∧ (M.eval q).val s :=
  have h := TV.negneg_elim h
  ⟨TV.negneg_elim h.1, TV.negneg_elim h.2⟩
theorem and_intro {p q : QF M.den} {s : List Bool} (h : (M.eval p).val s) (k : (M.eval q).val s) : (M.eval (QF.and p q)).val s :=
  TV.negneg_intro ⟨TV.negneg_intro h, TV.negneg_intro k⟩
theorem ex_intro {τ : Ty} {φ : M.den τ → QF M.den} {s : List Bool} (d : M.den τ) (h : (M.eval (φ d)).val s) :
    (M.eval (ex φ)).val s := fun t ht k => k d t (Ext.refl t) ((M.eval (φ d)).mono ht h)
/-- An existential is not true at a condition below which no instance is. -/
theorem ex_absurd {τ : Ty} {φ : M.den τ → QF M.den} {s : List Bool} (h : (M.eval (ex φ)).val s)
    (k : ∀ d t, Ext t s → (M.eval (φ d)).val t → False) : False := h s (Ext.refl s) fun d t ht hd => k d t ht hd
/-- `(∃φ) . Aφ . p` is p, where some value satisfies A. -/
theorem ex_idle {τ : Ty} {A : M.den τ → QF M.den} (d : M.den τ) (hA : (M.eval (A d)).Valid) {p : QF M.den} {s : List Bool} :
    (M.eval (ex fun φ => QF.and (A φ) p)).val s ↔ (M.eval p).val s :=
  ⟨fun h => TV.negneg_elim fun _ ht hn => M.ex_absurd ((M.eval (ex fun φ => QF.and (A φ) p)).mono ht h)
    fun _ r hr k => hn r hr (M.and_elim k).2, fun h => M.ex_intro d (M.and_intro (hA s) h)⟩
theorem fiff_refl {a : Ty} (φ : M.den a → QF M.den) : (M.eval (fiff φ φ)).Valid :=
  TV.valid_all fun _ => TV.valid_iff fun _ => Iff.rfl
theorem fiff2_refl {a b : Ty} (φ : M.den a → M.den b → QF M.den) : (M.eval (fiff2 φ φ)).Valid :=
  TV.valid_all fun _ => TV.valid_all fun _ => TV.valid_iff fun _ => Iff.rfl
theorem valid_and {p q : QF M.den} (h : (M.eval p).Valid) (k : (M.eval q).Valid) : (M.eval (QF.and p q)).Valid :=
  fun _ t _ ho => ho t (Ext.refl t) ⟨TV.negneg_intro (h t), TV.negneg_intro (k t)⟩
/-- What a formula p ⊃ ∼q, p and q valid, comes to. -/
theorem absurd {p q : QF M.den} (h : (M.eval (imp p (.neg q))).Valid) (hp : (M.eval p).Valid) (hq : (M.eval q).Valid) : False :=
  TV.valid_mp hp h [] [] (Ext.refl []) (hq [])
end TStruct

/-! ## Which functions a structure leaves out -/
set_option genInjectivity false in
/-- The values of a type, and which of them a predicative function may fail to tell apart: `near x₀ n x y` when x and y
    are near x₀, to the degree n. -/
structure Dom where
  T : Type
  near : T → Nat → T → T → Prop
/-- Near x₀ is x₀ alone. -/
def rigid (T : Type) : Dom := ⟨T, fun x₀ _ x y => x = x₀ ∧ y = x₀⟩
/-- Around each value, f does not tell apart what is near to some degree. -/
def Local1 (A : Dom) (f : A.T → TV) : Prop := ∀ x₀, ∃ n, ∀ x x', A.near x₀ n x x' → Same (f x) (f x')
/-- The same for two arguments, with one degree for both. -/
def Local2 (A B : Dom) (f : A.T → B.T → TV) : Prop :=
  ∀ x₀ y₀, ∃ n, ∀ x x' y y', A.near x₀ n x x' → B.near y₀ n y y' → Same (f x y) (f x' y')
theorem local1_rigid {T : Type} (f : T → TV) : Local1 (rigid T) f :=
  fun _ => ⟨0, fun _ _ h => h.1 ▸ h.2 ▸ Same.refl _⟩
/-- Where the condition says nothing of one argument, it is a condition on the other at each value of the one. -/
theorem local2_left {A : Dom} {T : Type} {f : A.T → T → TV} (h : ∀ y, Local1 A fun x => f x y) : Local2 A (rigid T) f :=
  fun x₀ y₀ => have ⟨n, k⟩ := h y₀ x₀; ⟨n, fun x x' _ _ hx hy => hy.1.symm ▸ hy.2.symm ▸ k x x' hx⟩
theorem local2_right {B : Dom} {T : Type} {f : T → B.T → TV} (h : ∀ x, Local1 B (f x)) : Local2 (rigid T) B f :=
  fun x₀ y₀ => have ⟨n, k⟩ := h x₀ y₀; ⟨n, fun _ _ y y' hx hy => hx.1.symm ▸ hx.2.symm ▸ k y y' hy⟩

/-- A type is that of individuals or it is not. -/
theorem ind_or : (a : Ty) → a = .ind ∨ a ≠ .ind
  | .ind => .inl rfl
  | .fn1 _ _ => .inr fun h => nomatch h
  | .fn2 _ _ _ => .inr fun h => nomatch h
end WithoutRed
end PM

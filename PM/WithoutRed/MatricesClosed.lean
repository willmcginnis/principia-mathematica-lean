import PM.WithoutRed.NoImage
import PM.WithoutRed.SumsNotGiven
import PM.WithoutRed.MatricesStar40
/-!
  ✱40·8 and ✱40·81 are no theorems when comprehension is granted for matrices only, those for functions of an individual included, whatever functions of
  functions are granted (docs/REDUCIBILITY_MAP_RELATIONS.md). Where a function of an individual may presuppose apparent individuals they are theorems
  (PM/WithoutRed/HoldsClosed.lean).

  Their premiss says that every member α of κ contains R̆‘‘α. If R̆‘‘α is not given, it has no members, and the premiss is true of α whatever R is. In the structure
  of PM/WithoutRed/NoImage.lean a class of individuals is given if it has c and all aₖ from some k on, or none of these.

  For ✱40·8 let R be the relation of bₙ to aₙ for each n, and of each of c, a₁, a₂, … to each of them, and let κ have two members: the class of all bₙ, and that of c, a₁, a₂, …
  The class of all aₙ, which is R̆‘‘α for the first, is not given; the second is its own R̆‘‘α. The sum s‘κ is given, and R̆‘‘s‘κ is the class of c and all aₙ. It
  has the member a₀, and s‘κ has not.

  For ✱40·81 let R be the relation of bₙ to aₙ alone, and let the members of κ be the class of the bₙ with n even, and that of b₀ and the bₙ with n odd. Neither R̆‘‘α is given.
  The product p‘κ has the one member b₀, and R̆‘‘p‘κ the one member a₀.
-/
namespace PM
namespace WithoutRed
open QF
open PStruct (Given Lacks given_app rel_of_given mem_of_given holds_el and_of)
open Far (Eqv)
open Limit (Pt)
open Arg (Sym)
namespace NoImage
open Closed
abbrev I : Arg := .ind .ind
abbrev Kc : Arg := .cls I
abbrev Lr : Arg := .rel I I
abbrev D : Ty → Type := den false C
/-! ## Classes and relations of individuals -/
theorem mem_one {X : Sym D Kc} {χ : Pt → Prop} (h : ∀ x : D .ind, holds (X x) ↔ ¬¬ χ x.1) (hχ : C.one χ) (x : D .ind) : holds (symMem (k := I) x X) ↔ ¬¬ χ x.1 :=
  have g : Given (M := struct false C) Kc X (cl χ hχ) := h
  (mem_of_given g (given_app I x)).trans (h x)
theorem lacks_one {X : Sym D Kc} {χ : Pt → Prop} (h : ∀ x : D .ind, holds (X x) ↔ ¬¬ χ x.1) (hχ : ¬ C.one χ) : Lacks (M := struct false C) Kc X := fun φ g =>
  hχ (fit.congr1 (fun x => Eqv.of_nn ((g (pt x)).symm.trans (h (pt x)))) (one_to (one_fn φ)))
/-- A class that has aₖ for a member for some k beyond each n, and not c, is not predicative. -/
theorem not_one' {χ : Pt → Prop} (h : ∀ n, ∃ k, n ≤ k ∧ χ (.a k)) (hc : ¬ χ .c) : ¬ C.one χ := fun k => Far.Local1.far k fun ⟨n, k⟩ =>
  have ⟨m, hm, h⟩ := h n; (k (.a m) .c hm trivial).mpr hc h
theorem mem_app (α : D Kc.ty) (x : D .ind) : holds (symMem (k := I) x (Arg.app Kc α)) ↔ ¬¬ α.1 x.1 := mem_of_given (given_app Kc α) (given_app I x)
theorem conv_at (R : D Lr.ty) (y x : D .ind) : holds (symHolds (k := I) (l := I) y (Arg.app Lr R)̆ₖ x) ↔ ¬¬ R.1 x.1 y.1 :=
  have e (y x : D .ind) : holds ((Arg.app Lr R)̆ₖ y x) ↔ ¬¬ R.1 x.1 y.1 := rel_of_given (k := I) (l := I) (given_app Lr R) (given_app I x) (given_app I y)
  (rel_of_given (k := I) (l := I) (ρ := re fit (fun y x => R.1 x y) (fit.swap (two_to (two_fn R)))) e (given_app I y) (given_app I x)).trans (e y x)
/-- the members of R̆‘‘Y, for a class Y with the members χ -/
theorem conv_img (R : D Lr.ty) {Y : Sym D Kc} {χ : Pt → Prop} (h : ∀ x : D .ind, holds (symMem (k := I) x Y) ↔ ¬¬ χ x.1) (y : D .ind) : holds (((Arg.app Lr R)̆ₖ ʻʻₖ Y) y) ↔ ¬¬ ∃ x, χ x ∧ R.1 x y.1 :=
  ex_at (P := fun x => χ x ∧ R.1 x y.1) fun x => and_of (h x) (conv_at R y x)
/-! ## A class κ with two members -/
section
variable (X Y : D Kc.ty)
def two1 (θ : Pt → Prop) : Prop := (∀ x, Eqv (θ x) (X.1 x)) ∨ ∀ x, Eqv (θ x) (Y.1 x)
abbrev kap : D (Arg.cls Kc).ty := ⟨two1 X Y, fun _ => One.any (a := Kc.ty) (fun e => nomatch e) _⟩
theorem mem_kap (α : D Kc.ty) : holds (Arg.app Kc α ∈ₖ Arg.app (.cls Kc) (kap X Y)) ↔ ¬¬ two1 X Y α.1 :=
  (mem_of_given (given_app (.cls Kc) (kap X Y)) (given_app Kc α)).trans ((holds_el Kc _ _).trans
    ⟨fun h c => h fun ⟨_, g, h⟩ => h fun h => c (h.imp (fun h x => (Eqv.of_nn (g (pt x))).trans (h x)) fun h x => (Eqv.of_nn (g (pt x))).trans (h x)),
     fun h c => c ⟨α, given_app Kc α, h⟩⟩)
theorem sum_kap (x : D .ind) : holds ((sʻArg.app (.cls Kc) (kap X Y)) x) ↔ ¬¬ (X.1 x.1 ∨ Y.1 x.1) := (struct false C).holds_ex.trans
  ⟨fun h c => h fun ⟨α, h⟩ => have h := (struct false C).holds_and.mp h; (mem_kap X Y α).mp h.1 fun k => (mem_app α x).mp h.2 fun a =>
      k.elim (fun k => (k x.1).mpr (fun h => c (.inl h)) a) fun k => (k x.1).mpr (fun h => c (.inr h)) a,
   fun h c => h fun h => h.elim
     (fun h => c ⟨X, (struct false C).holds_and.mpr ⟨(mem_kap X Y X).mpr fun c => c (.inl fun _ => Eqv.refl _), (mem_app X x).mpr fun c => c h⟩⟩)
     fun h => c ⟨Y, (struct false C).holds_and.mpr ⟨(mem_kap X Y Y).mpr fun c => c (.inr fun _ => Eqv.refl _), (mem_app Y x).mpr fun c => c h⟩⟩⟩
theorem product_kap (x : D .ind) : holds ((pʻArg.app (.cls Kc) (kap X Y)) x) ↔ ¬¬ (X.1 x.1 ∧ Y.1 x.1) :=
  ⟨fun h c => (mem_app X x).mp ((struct false C).holds_imp.mp (h X) ((mem_kap X Y X).mpr fun c => c (.inl fun _ => Eqv.refl _))) fun hX =>
      (mem_app Y x).mp ((struct false C).holds_imp.mp (h Y) ((mem_kap X Y Y).mpr fun c => c (.inr fun _ => Eqv.refl _))) fun hY => c ⟨hX, hY⟩,
   fun h α => (struct false C).holds_imp.mpr fun k => (mem_app α x).mpr fun c => (mem_kap X Y α).mp k fun k => h fun h => k.elim (fun k => (k x.1).mp c h.1) fun k => (k x.1).mp c h.2⟩
/-- The premiss is true if for each of the two classes α the class R̆‘‘α is contained in α or is not given. -/
theorem premiss (R : D Lr.ty) (h : ∀ Z : D Kc.ty, Z = X ∨ Z = Y → (∀ x y, Z.1 x → R.1 x y → ¬¬ Z.1 y) ∨ ¬ C.one fun y => ∃ x, Z.1 x ∧ R.1 x y) :
    holds (symAll fun α => imp (α ∈ₖ Arg.app (.cls Kc) (kap X Y)) ((Arg.app Lr R)̆ₖ ʻʻₖ α ⊂ₖ α)) := fun α => (struct false C).holds_imp.mpr fun k y => (struct false C).holds_imp.mpr fun m =>
  (mem_app α y).mpr fun c => (mem_kap X Y α).mp k fun k =>
    have go (Z : D Kc.ty) (hZ : Z = X ∨ Z = Y) (e : ∀ x, Eqv (α.1 x) (Z.1 x)) : False := (h Z hZ).elim
      (fun h => PStruct.holds_mem.mp m fun ⟨_, _, _, g, m⟩ => ((conv_img R (mem_app α) _).mp m) fun ⟨x, a, r⟩ => (e x).mpr (fun z => h x _ z r fun z => (e _).mp (fun a => c ((congrArg (fun y : D .ind => α.1 y.1) (show y = _ from g)).mpr a)) z) a)
      fun h => (lacks_one (conv_img R (mem_app α)) fun k => h (fit.congr1 (fun _ => Far.Eqv.ex fun x => (e x).and (Eqv.refl _)) k)).no_mem m
    k.elim (go X (.inl rfl)) (go Y (.inr rfl))
end
/-! ## The two relations and the classes -/
/-- bₙ to aₙ -/
def N1 : Pt → Pt → Prop
  | .b n, .a k => n = k
  | .b _, .b _ => False
  | .b _, .c => False
  | .a _, _ => False
  | .c, _ => False
theorem two_N1 : C.two N1 := two_of
  (fun | .a _ => one_of ⟨0, fun _ _ => Iff.rfl⟩ | .b _ => one_of ⟨0, fun _ _ => Iff.rfl⟩ | .c => one_of ⟨0, fun _ _ => Iff.rfl⟩)
  (fun | .a _ => one_of ⟨0, fun _ _ => Iff.rfl⟩ | .b n => one_of ⟨n + 1, fun _ hk => ⟨fun h => (not_a hk (Eq.symm h)).elim, False.elim⟩⟩ | .c => one_of ⟨0, fun _ _ => Iff.rfl⟩)
  ⟨0, fun _ _ _ _ => Iff.rfl⟩ ⟨0, fun _ _ => Iff.rfl⟩ ⟨0, fun _ _ => Iff.rfl⟩
/-- c, a₁, a₂, … -/
def late : Pt → Prop
  | .a n => n ≠ 0
  | .b _ => False
  | .c => True
theorem one_late : C.one late := one_of ⟨1, fun _ h => ⟨fun _ => trivial, fun _ => Nat.ne_of_gt h⟩⟩
/-- bₙ to aₙ, and each of c, a₁, a₂, … to each of them -/
def N2 : Pt → Pt → Prop := fun x y => ¬ (¬ N1 x y ∧ ¬ (late x ∧ late y))
theorem two_N2 : C.two N2 := fit.neg2 (fit.and2 (fit.neg2 two_N1) (fit.neg2 (fit.and2 (fit.fst one_late) (fit.swap (fit.fst one_late)))))
abbrev R1 : D Lr.ty := re fit N1 two_N1
abbrev R2 : D Lr.ty := re fit N2 two_N2
/-- bₙ for the n with P -/
def bs (P : Nat → Prop) : Pt → Prop
  | .b n => P n
  | .a _ => False
  | .c => False
theorem one_bs (P : Nat → Prop) : C.one (bs P) := one_of ⟨0, fun _ _ => Iff.rfl⟩
abbrev Bs (P : Nat → Prop) : D Kc.ty := cl (bs P) (one_bs P)
abbrev Late : D Kc.ty := cl late one_late
/-- If P is true of numbers beyond every n, the class of the aₙ with P, which is R̆‘‘α for that of the bₙ with P, is not given. -/
theorem img_bs {P : Nat → Prop} (h : ∀ n, ∃ k, n ≤ k ∧ P k) : ¬ C.one fun y => ∃ x, bs P x ∧ N1 x y := not_one' (fun n => have ⟨k, hk, p⟩ := h n; ⟨k, hk, .b k, p, rfl⟩)
  fun ⟨x, h, k⟩ => match x, h, k with
    | .b _, _, k => k
theorem img_all : ¬ C.one fun y => ∃ x, bs (fun _ => True) x ∧ N2 x y := fun k => not_one (χ := fun y => ¬¬ ∃ x, bs (fun _ => True) x ∧ N2 x y)
  (fun n c => c ⟨.b n, trivial, fun c => c.1 rfl⟩) (fun c => c fun ⟨x, h, k⟩ => match x, h, k with
    | .b _, _, k => k ⟨id, fun h => h.1⟩) (fit.neg1 (fit.neg1 k))
end NoImage

open NoImage Closed
section
variable (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatrixIndividuals (Sf V))
include hS
/-- ✱40·8 `α ∈ κ . ⊃_α . R̆‘‘α ⊂ α : ⊃ . R̆‘‘s‘κ ⊂ s‘κ` -/
theorem not_40_8_individuals : ¬ ∀ (V : Ty → Type) (R : V Lr.ty) (κ : V (Arg.cls Kc).ty), QThm (Sf V)
    (imp (symAll fun α => imp (α ∈ₖ Arg.app (.cls Kc) κ) ((Arg.app Lr R)̆ₖ ʻʻₖ α ⊂ₖ α)) ((Arg.app Lr R)̆ₖ ʻʻₖ sʻArg.app (.cls Kc) κ ⊂ₖ sʻArg.app (.cls Kc) κ)) := fun h =>
  have one_s : C.one fun x => bs (fun _ => True) x ∨ late x := NoImage.one_of ⟨1, fun _ h => ⟨fun _ => .inr trivial, fun _ => .inr (Nat.ne_of_gt h)⟩⟩
  have ms := mem_one (sum_kap (Bs fun _ => True) Late) one_s
  have t := (struct false C).holds_imp.mp (Closed.sound fit (hS _) (h _ R2 (kap (Bs fun _ => True) Late))) (premiss _ _ R2 fun _ h => h.elim (fun e => e ▸ .inr img_all)
    fun e => e ▸ .inl fun x _ a r c => r ⟨fun n => match x, a, n with
      | .a _, _, n => n
      | .c, _, n => n, fun h => c h.2⟩)
  have i := mem_one (χ := fun y => ∃ x, (bs (fun _ => True) x ∨ late x) ∧ N2 x y) (conv_img R2 ms) (NoImage.one_of ⟨0, fun k _ => ⟨fun _ => ⟨.c, .inr trivial, fun c => c.2 ⟨trivial, trivial⟩⟩, fun _ => ⟨.b k, .inl trivial, fun c => c.1 rfl⟩⟩⟩)
  (ms (pt (.a 0))).mp ((struct false C).holds_imp.mp (t (pt (.a 0))) ((i _).mpr fun c => c ⟨.b 0, .inl trivial, fun c => c.1 rfl⟩)) fun h => h.elim id fun h => h rfl
/-- ✱40·81 `α ∈ κ . ⊃_α . R̆‘‘α ⊂ α : ⊃ . R̆‘‘p‘κ ⊂ p‘κ` -/
theorem not_40_81_individuals : ¬ ∀ (V : Ty → Type) (R : V Lr.ty) (κ : V (Arg.cls Kc).ty), QThm (Sf V)
    (imp (symAll fun α => imp (α ∈ₖ Arg.app (.cls Kc) κ) ((Arg.app Lr R)̆ₖ ʻʻₖ α ⊂ₖ α)) ((Arg.app Lr R)̆ₖ ʻʻₖ pʻArg.app (.cls Kc) κ ⊂ₖ pʻArg.app (.cls Kc) κ)) := fun h =>
  let P (n : Nat) : Prop := Far.evb n = true
  let Q (n : Nat) : Prop := n = 0 ∨ Far.evb n = false
  have mp := mem_one (χ := fun x => bs P x ∧ bs Q x) (product_kap (Bs P) (Bs Q)) (NoImage.one_of ⟨0, fun _ _ => Iff.rfl⟩)
  have t := (struct false C).holds_imp.mp (Closed.sound fit (hS _) (h _ R1 (kap (Bs P) (Bs Q)))) (premiss _ _ R1 fun _ h => h.elim (fun e => e ▸ .inr (img_bs fun n => Far.ev_beyond n true))
    fun e => e ▸ .inr (img_bs fun n => have ⟨k, hk, e⟩ := Far.ev_beyond n false; ⟨k, hk, .inr e⟩))
  have i := mem_one (χ := fun y => ∃ x, (bs P x ∧ bs Q x) ∧ N1 x y) (conv_img R1 mp) (NoImage.one_of ⟨1, fun k hk => ⟨fun ⟨x, h, r⟩ => match x, h, r with
      | .b n, h, r => h.2.elim (fun e => (not_a hk ((r : n = k).symm.trans e)).elim) fun e => (nomatch h.1.symm.trans e),
    fun ⟨x, h, r⟩ => match x, h, r with
      | .b _, _, r => r.elim⟩⟩)
  (mp (pt (.a 0))).mp ((struct false C).holds_imp.mp (t (pt (.a 0))) ((i _).mpr fun c => c ⟨.b 0, ⟨rfl, .inl rfl⟩, rfl⟩)) fun h => h.1
end
end WithoutRed
end PM

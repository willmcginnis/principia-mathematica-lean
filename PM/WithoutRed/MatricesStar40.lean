import PM.WithoutRed.FarSymbols
/-!
  Propositions of ✱40 about R⃗‘‘β and R⃖‘‘β that are no theorems when comprehension is granted for matrices only, whatever functions of individuals
  are granted (docs/REDUCIBILITY_MAP_RELATIONS.md). Where the argument may presuppose apparent individuals they are theorems
  (PM/WithoutRed/HoldsStar40.lean).

  In structure B of PM/WithoutRed/NotGivenClasses.lean R⃗ is not given if R⃗‘y is the class of 0 alone for some y, and R⃖ not if R⃖‘x is that class for some x.
  Let R be the relation of 0 to 0 alone. Then neither is given, so R⃗‘‘β and R⃖‘‘β are Λ for every β, their sums are Λ and their products V. Nor is C
  given, since C‘R is the class of 0 alone. That refutes ✱40·5 to ✱40·55 and ✱40·61 to ✱40·69, but for ✱40·63 to ✱40·65, whose premiss uses ᗡ‘R, D‘R or
  C‘R.

  For these three the classes {m} are far out, and Λ is not. Then D, ᗡ, C, R⃗ and R⃖ are all given. But let R be identity among the even numbers: then the class of all
  R⃗‘y has the member {m} if m is even and not if m is odd. So it is not given, and its product is V.
-/
namespace PM
namespace WithoutRed
open QF
open PStruct (Given Lacks given_app rel_of_given)
open Arg (Sym)
namespace Far

/-! ## B with the relation of 0 to 0 alone -/
abbrev R0 : den B (Ty.pred2 .ind .ind) := re fitB (pair 0 0)
theorem col_R0 : Is (col (pair 0 0) 0) (one 0) := fun _ => Eqv.of ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
theorem row_R0 : Is (row (pair 0 0) 0) (one 0) := fun _ => Eqv.of ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
theorem lacks_to : Lacks (M := struct B) (.rel K I) (Arg.app L R0)⃗ₖ := lacks_of fitB (B_noTo (pair 0 0) 0 col_R0)
theorem lacks_from : Lacks (M := struct B) (.rel K I) (Arg.app L R0)⃖ₖ := lacks_of fitB (B_noFrom (pair 0 0) 0 row_R0)
theorem lacks_fld : Lacks (M := struct B) (.rel K L) 𝐂ₖ := lacks_of fitB (X := 𝐂ₖ) fun h => (givenC fitB).mp h (not_left R0 (B_not (χ := fd (pair 0 0)) fun _ =>
  Eqv.of ⟨fun ⟨_, h⟩ => h.elim (·.1) (·.2), fun h => ⟨0, .inl ⟨h, rfl⟩⟩⟩))
theorem r00 : ¬¬ R0.1 (num (F := B) 0).1 (num (F := B) 0).1 := fun n => n ⟨rfl, rfl⟩
theorem r1y (y : den B .ind) : ¬¬¬ R0.1 (num (F := B) 1).1 y.1 := fun n => n fun h => nomatch h.1
theorem ry1 (y : den B .ind) : ¬¬¬ R0.1 y.1 (num (F := B) 1).1 := fun n => n fun h => nomatch h.2
theorem inW (x : den B .ind) : holds (Arg.app K W1 x) := fun n => n trivial
theorem memW (x : den B .ind) : holds (symMem (k := I) x (Arg.app K W1)) := (mem_ind fitB _ x).mpr (inW x)
theorem someW : holds (∃!ₖ Arg.app K W1) := (some_ind fitB).mpr fun c => c ⟨num 0, inW _⟩
/-- every individual is a member of p‘R⃗‘‘β and of p‘R⃖‘‘β; -/
theorem all_to (Y : Sym (den B) K) (x : den B .ind) : holds ((pʻ(Arg.app L R0)⃗ₖ ʻʻₖ Y) x) := product_empty (no_image lacks_to Y) x
theorem all_from (Y : Sym (den B) K) (x : den B .ind) : holds ((pʻ(Arg.app L R0)⃖ₖ ʻʻₖ Y) x) := product_empty (no_image lacks_from Y) x
/-- 1 is in no R‘‘β and no R̆‘‘β, and is not related to every member of V. -/
theorem no_img1 (Y : Sym (den B) K) : ¬ holds ((Arg.app L R0 ʻʻₖ Y) (num 1)) := fun h => (img_ind fitB R0 _ _).mp h fun ⟨y, _, r⟩ => r1y y r
theorem no_conv1 (Y : Sym (den B) K) : ¬ holds (((Arg.app L R0)̆ₖ ʻʻₖ Y) (num 1)) := fun h => (img_conv fitB R0 _ _).mp h fun ⟨y, _, r⟩ => ry1 y r
theorem someR0 : holds (∃̇!ₖ Arg.app L R0) := hex (num 0) (hex (num 0) ((rel2 (k := I) (l := I) R0 _ _).mpr r00))
theorem rel_R0 {x y : den B .ind} (h : holds (symHolds (k := I) (l := I) x (Arg.app L R0) y)) : ¬¬ R0.1 x.1 y.1 := (rel2 (k := I) (l := I) R0 x y).mp h

/-! ## The classes {m} far out, and identity among the even numbers -/
def evb : Nat → Bool
  | 0 => true
  | n + 1 => !evb n
theorem ev_beyond (n : Nat) (b : Bool) : ∃ m, n ≤ m ∧ evb m = b :=
  match h : evb n, b with
  | true, true => ⟨n, Nat.le_refl n, h⟩
  | false, false => ⟨n, Nat.le_refl n, h⟩
  | true, false => ⟨n + 1, Nat.le_succ n, show (!evb n) = false by rw [h]; rfl⟩
  | false, true => ⟨n + 1, Nat.le_succ n, show (!evb n) = true by rw [h]; rfl⟩
/-- the classes of m alone, m ≥ n; Λ is not among them, nor any other class for every n -/
def U : Out := out (Tail (fun _ => False) one) nil nil
theorem fitU : Fit U := out_fit (tail_down _ _) nil_down nil_down (fun _ => Tail.none (fun _ e => e.elim) fun _ _ h k => h.symm.trans k) (fun _ _ => nil_same) (fun _ => nil_same) fun _ _ _ h => h.elim
theorem U_end (χ : Nat → Prop) : ¬¬ ∃ n, ∀ α α' : den U K.ty, Beyond n α → Beyond n α' → Eqv (Is χ α.1) (Is χ α'.1) :=
  Beyond.of (F := U) (a := K.ty) (P := fun α => Is χ α) (Tail.none (fun _ e => e.elim) fun m m' h k => @Decidable.of_not_not _ (Nat.decEq m m') fun n => h.back (x := m) rfl fun hx => k.at_ hx n)
/-- D, ᗡ and C are given, and R⃗ and R⃖ for every R. -/
theorem U_fn (Φ : (Nat → Nat → Prop) → Nat → Prop) (e : ∀ {R R' : den U L.ty}, Same R R' → Is (Φ R.1) (Φ R'.1)) :
    Local2 (Same (F := U)) (Beyond (a := K.ty)) (Same (F := U)) (Beyond (a := L.ty)) fun α R => Is (Φ R.1) α.1 :=
  ⟨fun h k => Eqv.of (Is.congr (e k) (Is.of_same h)), fun R => U_end (Φ R.1), fun _ c => c ⟨0, fun _ _ h => h.elim⟩, fun c => c ⟨0, fun _ _ _ _ _ _ h => h.elim⟩⟩
theorem U_D : ¬¬ ∃ ρ, Given (M := struct U) (.rel K L) 𝐃ₖ ρ := (el_T fitU _).mp ((givenD fitU).mpr fun c => c (U_fn dm dm_same))
theorem U_convD : ¬¬ ∃ ρ, Given (M := struct U) (.rel K L) ᗡₖ ρ := (el_T fitU _).mp ((givenConvD fitU).mpr fun c => c (U_fn cd cd_same))
theorem U_C : ¬¬ ∃ ρ, Given (M := struct U) (.rel K L) 𝐂ₖ ρ := (el_T fitU _).mp ((givenC fitU).mpr fun c => c (U_fn fd fd_same))
abbrev Ev : den U L.ty := re fitU fun x y => x = y ∧ evb x = true
abbrev all : den U K.ty := cl fitU all1'
theorem U_to (ρ : Nat → Nat → Prop) : ¬¬ ∃ σ, Given (M := struct U) (.rel K I) (Arg.app L (re fitU ρ))⃗ₖ σ := (el_T fitU _).mp ((givenTo fitU _).mpr fun c =>
  c (of_ind fitU (g := fun y (α : den U K.ty) => Is (col ρ y.1) α.1) (fun _ _ _ k => Eqv.of (Is.congr (fun _ => Eqv.refl _) (Is.of_same k))) fun y => U_end (col ρ y.1)).swap)
theorem U_from (ρ : Nat → Nat → Prop) : ¬¬ ∃ σ, Given (M := struct U) (.rel K I) (Arg.app L (re fitU ρ))⃖ₖ σ := (el_T fitU _).mp ((givenFrom fitU _).mpr fun c =>
  c (of_ind fitU (g := fun x (α : den U K.ty) => Is (row ρ x.1) α.1) (fun _ _ _ k => Eqv.of (Is.congr (fun _ => Eqv.refl _) (Is.of_same k))) fun x => U_end (row ρ x.1)).swap)
/-- If Q assigns {m} to m for even m, and to the others a class without m, the image of V by Q is not given. -/
theorem lacks_image {Q : Sym (den U) (.rel K I)} (g : ¬¬ ∃ σ, Given (M := struct U) (.rel K I) Q σ) {Φ : Nat → Nat → Prop}
    (h : ∀ (α : den U K.ty) (y : den U .ind), holds (Q (Arg.app K α) y) ↔ Is (Φ y.1) α.1) (e : ∀ y x, Φ y x ↔ x = y ∧ evb x = true) : Lacks (M := struct U) (.cls K) (Q ʻʻₖ Arg.app K all) := fun φ i => g fun ⟨_, g⟩ => (ok1 φ).far fun ⟨n, far⟩ =>
  have ⟨m, hm, em⟩ := ev_beyond n true; have ⟨m', hm', em'⟩ := ev_beyond n false
  have at_ (α : den U K.ty) : holds ((Q ʻʻₖ Arg.app K all) (Arg.app K α)) ↔ ¬¬ ∃ y : den U .ind, Is (Φ y.1) α.1 :=
    (struct U).holds_ex.trans (not_congr (not_congr (exists_congr fun y => (struct U).holds_and.trans
      ⟨fun k => (h α y).mp ((rel_of_given g (given_app K α) (given_app I y)).mp k.2), fun k => ⟨(mem_ind fitU _ y).mpr fun n => n trivial, (rel_of_given g (given_app K α) (given_app I y)).mpr ((h α y).mpr k)⟩⟩)))
  have k := (far (cl fitU (one m)) (cl fitU (one m')) (.inr ⟨m, hm, rfl⟩) (.inr ⟨m', hm', rfl⟩)).nn.mp ((given1.mp i _).mp ((at_ _).mpr fun c => c ⟨num m, fun x =>
    Eqv.of ((e m x).trans ⟨fun h => h.1, fun h => ⟨h, h.symm ▸ em⟩⟩)⟩))
  (at_ (cl fitU (one m'))).mp ((given1.mp i _).mpr k) fun ⟨y, k⟩ => k.back (x := m') rfl fun k => nomatch em'.symm.trans ((e y.1 m').mp k).2
theorem lacks_cols : Lacks (M := struct U) (.cls K) ((Arg.app L Ev)⃗ₖ ʻʻₖ Arg.app K all) := lacks_image (U_to _) (Φ := col fun x y => x = y ∧ evb x = true)
  (fun α y => cls_is fitU α fun x => holds_letter Ev x y) fun _ _ => Iff.rfl
theorem lacks_rows : Lacks (M := struct U) (.cls K) ((Arg.app L Ev)⃖ₖ ʻʻₖ Arg.app K all) := lacks_image (U_from _) (Φ := row fun x y => x = y ∧ evb x = true)
  (fun α x => cls_is fitU α fun y => holds_letter Ev x y) fun _ _ => ⟨fun h => ⟨h.1.symm, h.1 ▸ h.2⟩, fun h => ⟨h.1.symm, h.1 ▸ h.2⟩⟩
/-- 1 is a member of V and of none of D‘R, ᗡ‘R and C‘R. -/
theorem rest1 {χ : Nat → Prop} (h : ¬ χ 1) : holds (∃!ₖ (Arg.app K all) −ₖ Arg.app K (cl fitU χ)) := (some_ind fitU).mpr fun c => c ⟨num 1, (and_ind fitU _).mpr
  ⟨fun n => n trivial, (not_ind fitU _).mpr fun k => k h⟩⟩
theorem null_not {Y : Sym (den U) K} (h : ∀ x, holds (Y x)) (t : holds (Y =ₖ Λₖ)) : False := no_null fitU _ (((eq_ind fitU).mp t (num 0)).mp (h _))
end Far

open Far (I K L)
section
variable (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatricesOnly (Sf V))
open Far
include hS
/-- ✱40·5 `s‘R⃗‘‘β = R‘‘β` -/
theorem not_40_5_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (β : V K.ty), QThm (Sf V)
    (sʻ(Arg.app L R)⃗ₖ ʻʻₖ Arg.app K β =ₖ Arg.app L R ʻʻₖ Arg.app K β) := fun h =>
  have t := Far.sound fitB (hS _) (h _ R0 W1)
  (sum_empty (no_image lacks_to _) (num 0)) (((eq_ind fitB).mp t (num 0)).mpr ((img_ind fitB R0 _ _).mpr fun c => c ⟨num 0, inW _, r00⟩))
/-- ✱40·51 `p‘R⃗‘‘β = x̂(y ∈ β . ⊃_y . xRy)` -/
theorem not_40_51_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (β : V K.ty), QThm (Sf V)
    (pʻ(Arg.app L R)⃗ₖ ʻʻₖ Arg.app K β =ₖ fun x => symAll fun y => imp (y ∈ₖ Arg.app K β) (symHolds x (Arg.app L R) y)) := fun h =>
  have t := Far.sound fitB (hS _) (h _ R0 W1)
  r1y (num 0) (rel_R0 ((struct B).holds_imp.mp (((eq_ind fitB).mp t (num 1)).mp (all_to _ _) (num 0)) (memW _)))
/-- ✱40·52 `s‘R⃖‘‘α = R̆‘‘α` -/
theorem not_40_52_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (β : V K.ty), QThm (Sf V)
    (sʻ(Arg.app L R)⃖ₖ ʻʻₖ Arg.app K β =ₖ (Arg.app L R)̆ₖ ʻʻₖ Arg.app K β) := fun h =>
  have t := Far.sound fitB (hS _) (h _ R0 W1)
  (sum_empty (no_image lacks_from _) (num 0)) (((eq_ind fitB).mp t (num 0)).mpr ((img_conv fitB R0 _ _).mpr fun c => c ⟨num 0, inW _, r00⟩))
/-- ✱40·53 `p‘R⃖‘‘α = ŷ(x ∈ α . ⊃_x . xRy)` -/
theorem not_40_53_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (β : V K.ty), QThm (Sf V)
    (pʻ(Arg.app L R)⃖ₖ ʻʻₖ Arg.app K β =ₖ fun y => symAll fun x => imp (x ∈ₖ Arg.app K β) (symHolds x (Arg.app L R) y)) := fun h =>
  have t := Far.sound fitB (hS _) (h _ R0 W1)
  ry1 (num 0) (rel_R0 ((struct B).holds_imp.mp (((eq_ind fitB).mp t (num 1)).mp (all_from _ _) (num 0)) (memW _)))
/-- ✱40·54 `p‘R⃗‘‘β = x̂(β ⊂ R⃖‘x)`: there is no R⃖‘x -/
theorem not_40_54_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (β : V K.ty), QThm (Sf V)
    (pʻ(Arg.app L R)⃗ₖ ʻʻₖ Arg.app K β =ₖ fun x => symDesc ((Arg.app L R)⃖ₖ ʻₖ x) fun γ => Arg.app K β ⊂ₖ γ) := fun h =>
  have t := Far.sound fitB (hS _) (h _ R0 W1)
  no_fn_far fitB lacks_from (((eq_ind fitB).mp t (num 1)).mp (all_to _ _))
/-- ✱40·55 `p‘R⃖‘‘α = ŷ(α ⊂ R⃗‘y)`: there is no R⃗‘y -/
theorem not_40_55_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (β : V K.ty), QThm (Sf V)
    (pʻ(Arg.app L R)⃖ₖ ʻʻₖ Arg.app K β =ₖ fun y => symDesc ((Arg.app L R)⃗ₖ ʻₖ y) fun γ => Arg.app K β ⊂ₖ γ) := fun h =>
  have t := Far.sound fitB (hS _) (h _ R0 W1)
  no_fn_far fitB lacks_to (((eq_ind fitB).mp t (num 1)).mp (all_from _ _))
/-- ✱40·61 `∃!β . ⊃ . p‘R⃗‘‘β ⊂ R‘‘β . p‘R⃖‘‘β ⊂ R̆‘‘β` -/
theorem not_40_61_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (β : V K.ty), QThm (Sf V)
    (imp (∃!ₖ Arg.app K β) (QF.and (pʻ(Arg.app L R)⃗ₖ ʻʻₖ Arg.app K β ⊂ₖ Arg.app L R ʻʻₖ Arg.app K β) (pʻ(Arg.app L R)⃖ₖ ʻʻₖ Arg.app K β ⊂ₖ (Arg.app L R)̆ₖ ʻʻₖ Arg.app K β))) := fun h =>
  have t := Far.sound fitB (hS _) (h _ R0 W1)
  no_img1 _ ((sub_ind fitB).mp ((struct B).holds_and.mp ((struct B).holds_imp.mp t someW)).1 (num 1) (all_to _ _))
/-- ✱40·62 `∃!β . ⊃ . p‘R⃗‘‘β ⊂ C‘R . p‘R⃖‘‘β ⊂ C‘R`: there is no C‘R -/
theorem not_40_62_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (_ : QThm (Sf V) (symGiven (Arg.app L R))) (β : V K.ty), QThm (Sf V)
    (imp (∃!ₖ Arg.app K β) (QF.and (symDesc (𝐂ₖ ʻₖ Arg.app L R) fun γ => pʻ(Arg.app L R)⃗ₖ ʻʻₖ Arg.app K β ⊂ₖ γ) (symDesc (𝐂ₖ ʻₖ Arg.app L R) fun γ => pʻ(Arg.app L R)⃖ₖ ʻʻₖ Arg.app K β ⊂ₖ γ))) := fun h =>
  have t := Far.sound fitB (hS _) (h _ R0 (symGiven_app _ _) W1)
  no_fn_far fitB lacks_fld ((struct B).holds_and.mp ((struct B).holds_imp.mp t someW)).1
/-- ✱40·63 `∃!β − ᗡ‘R . ⊃ . p‘R⃗‘‘β = Λ` -/
theorem not_40_63_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (β : V K.ty), QThm (Sf V)
    (imp (symDesc (ᗡₖ ʻₖ Arg.app L R) fun γ => ∃!ₖ (Arg.app K β) −ₖ γ) (pʻ(Arg.app L R)⃗ₖ ʻʻₖ Arg.app K β =ₖ Λₖ)) := fun h =>
  have t := Far.sound fitU (hS _) (h _ Ev all)
  null_not (product_empty fun _ => lacks_cols.no_mem) ((struct Far.U).holds_imp.mp t (desc_there fitU U_convD (fun α => cls_is fitU α (holds_cd Ev)) (rest1 fun ⟨_, h⟩ => nomatch (h.1 ▸ h.2 : evb 1 = true))))
/-- ✱40·64 `∃!α − D‘R . ⊃ . p‘R⃖‘‘α = Λ` -/
theorem not_40_64_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (β : V K.ty), QThm (Sf V)
    (imp (symDesc (𝐃ₖ ʻₖ Arg.app L R) fun γ => ∃!ₖ (Arg.app K β) −ₖ γ) (pʻ(Arg.app L R)⃖ₖ ʻʻₖ Arg.app K β =ₖ Λₖ)) := fun h =>
  have t := Far.sound fitU (hS _) (h _ Ev all)
  null_not (product_empty fun _ => lacks_rows.no_mem) ((struct Far.U).holds_imp.mp t (desc_there fitU U_D (fun α => cls_is fitU α (holds_dm Ev)) (rest1 fun ⟨_, h⟩ => nomatch (h.2 : evb 1 = true))))
/-- ✱40·65 `∃!α − C‘R . ⊃ . p‘R⃗‘‘α = Λ . p‘R⃖‘‘α = Λ` -/
theorem not_40_65_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (β : V K.ty), QThm (Sf V)
    (imp (symDesc (𝐂ₖ ʻₖ Arg.app L R) fun γ => ∃!ₖ (Arg.app K β) −ₖ γ) (QF.and (pʻ(Arg.app L R)⃗ₖ ʻʻₖ Arg.app K β =ₖ Λₖ) (pʻ(Arg.app L R)⃖ₖ ʻʻₖ Arg.app K β =ₖ Λₖ))) := fun h =>
  have t := Far.sound fitU (hS _) (h _ Ev all)
  null_not (product_empty fun _ => lacks_cols.no_mem) ((struct Far.U).holds_and.mp ((struct Far.U).holds_imp.mp t (desc_there fitU U_C (fun α => cls_is fitU α (holds_fd Ev)) (rest1 fun ⟨_, h⟩ => h.elim (fun h => nomatch (h.2 : evb 1 = true)) fun h => nomatch (h.1 ▸ h.2 : evb 1 = true))))).1
/-- ✱40·66 `α ⊂ p‘R⃗‘‘β . ≡ : x ∈ α . y ∈ β . ⊃_{x,y} . xRy` -/
theorem not_40_66_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (α β : V K.ty), QThm (Sf V)
    (iff (Arg.app K α ⊂ₖ pʻ(Arg.app L R)⃗ₖ ʻʻₖ Arg.app K β) (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ Arg.app K α) (y ∈ₖ Arg.app K β)) (symHolds x (Arg.app L R) y))) := fun h =>
  have t := Far.sound fitB (hS _) (h _ R0 W1 W1)
  r1y (num 0) (rel_R0 ((struct B).holds_imp.mp (((struct B).holds_iff.mp t).mp ((sub_ind fitB).mpr fun x _ => all_to _ x) (num 1) (num 0)) ((struct B).holds_and.mpr ⟨memW _, memW _⟩)))
/-- ✱40·67 `β ⊂ p‘R⃖‘‘α . ≡ : x ∈ α . y ∈ β . ⊃_{x,y} . xRy : ≡ . α ⊂ p‘R⃗‘‘β` -/
theorem not_40_67_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (α β : V K.ty), QThm (Sf V)
    (QF.and (iff (Arg.app K β ⊂ₖ pʻ(Arg.app L R)⃖ₖ ʻʻₖ Arg.app K α) (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ Arg.app K α) (y ∈ₖ Arg.app K β)) (symHolds x (Arg.app L R) y)))
      (iff (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ Arg.app K α) (y ∈ₖ Arg.app K β)) (symHolds x (Arg.app L R) y)) (Arg.app K α ⊂ₖ pʻ(Arg.app L R)⃗ₖ ʻʻₖ Arg.app K β))) := fun h =>
  have t := Far.sound fitB (hS _) (h _ R0 W1 W1)
  r1y (num 0) (rel_R0 ((struct B).holds_imp.mp (((struct B).holds_iff.mp ((struct B).holds_and.mp t).1).mp ((sub_ind fitB).mpr fun x _ => all_from _ x) (num 1) (num 0)) ((struct B).holds_and.mpr ⟨memW _, memW _⟩)))
/-- ✱40·68 `α ∩ p‘P⃖‘‘α ⊂ P̆‘‘p‘P⃖‘‘α` -/
theorem not_40_68_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (β : V K.ty), QThm (Sf V)
    (Arg.app K β ∩ₖ pʻ(Arg.app L R)⃖ₖ ʻʻₖ Arg.app K β ⊂ₖ (Arg.app L R)̆ₖ ʻʻₖ pʻ(Arg.app L R)⃖ₖ ʻʻₖ Arg.app K β) := fun h =>
  have t := Far.sound fitB (hS _) (h _ R0 W1)
  no_conv1 _ ((sub_ind fitB).mp t (num 1) ((and_ind fitB _).mpr ⟨inW _, all_from _ _⟩))
/-- ✱40·681 `α ∩ p‘P⃗‘‘α ⊂ P‘‘p‘P⃗‘‘α` -/
theorem not_40_681_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (β : V K.ty), QThm (Sf V)
    (Arg.app K β ∩ₖ pʻ(Arg.app L R)⃗ₖ ʻʻₖ Arg.app K β ⊂ₖ Arg.app L R ʻʻₖ pʻ(Arg.app L R)⃗ₖ ʻʻₖ Arg.app K β) := fun h =>
  have t := Far.sound fitB (hS _) (h _ R0 W1)
  no_img1 _ ((sub_ind fitB).mp t (num 1) ((and_ind fitB _).mpr ⟨inW _, all_to _ _⟩))
/-- ✱40·682 `∃!α ∩ p‘P⃖‘‘β . ⊃ . β ⊂ P‘‘α` -/
theorem not_40_682_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (α β : V K.ty), QThm (Sf V)
    (imp (∃!ₖ Arg.app K α ∩ₖ pʻ(Arg.app L R)⃖ₖ ʻʻₖ Arg.app K β) (Arg.app K β ⊂ₖ Arg.app L R ʻʻₖ Arg.app K α)) := fun h =>
  have t := Far.sound fitB (hS _) (h _ R0 W1 W1)
  no_img1 _ ((sub_ind fitB).mp ((struct B).holds_imp.mp t ((some_ind fitB).mpr fun c => c ⟨num 0, (and_ind fitB _).mpr ⟨inW _, all_from _ _⟩⟩)) (num 1) (inW _))
/-- ✱40·69 `∃!C‘P ∩ p‘P⃖‘‘α . ≡ . ∃!P . ∃!p‘P⃖‘‘α`: there is no C‘P -/
theorem not_40_69_functions : ¬ ∀ (V : Ty → Type) (R : V L.ty) (β : V K.ty), QThm (Sf V)
    (iff (symDesc (𝐂ₖ ʻₖ Arg.app L R) fun γ => ∃!ₖ γ ∩ₖ pʻ(Arg.app L R)⃖ₖ ʻʻₖ Arg.app K β) (QF.and (∃̇!ₖ Arg.app L R) (∃!ₖ pʻ(Arg.app L R)⃖ₖ ʻʻₖ Arg.app K β))) := fun h =>
  have t := Far.sound fitB (hS _) (h _ R0 W1)
  no_fn_far fitB lacks_fld (((struct B).holds_iff.mp t).mpr ((struct B).holds_and.mpr ⟨someR0, (some_ind fitB).mpr fun c => c ⟨num 0, all_from _ _⟩⟩))
end
end WithoutRed
end PM

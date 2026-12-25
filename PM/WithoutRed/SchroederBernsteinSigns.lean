import PM.WithoutRed.SchroederBernsteinPredicativeClasses
/-!
  ✱73·88 with the definitions of ✱70·01, ✱33·01·02, ✱20·01 and ✱21·01 taken as they stand, for relations of any order (docs/SCHROEDER_BERNSTEIN.md).

  In PM/WithoutRed/SchroederBernsteinAnyOrder.lean and PM/WithoutRed/UnitClasses.lean it is written out for each x and y what a one-one relation is, as in ✱70·11. Here nothing is written out. ✱73·03 has R ∈ α s̄m̄ β if and only
  if R ∈ 1 → 1 . α = D‘R . β = ᗡ‘R. For R we take x̂ŷ(φ(x, y)), φ being a function of any order (`relOfAny`), and eliminate the signs by their definitions, each with the smallest scope, as the library does everywhere (`bySigns`). 1 → 1 is then the class of ✱70·01, by the
  two inclusions of R⃗‘‘ᗡ‘R and R⃖‘‘D‘R in 1.

  By ✱21·01 a proposition about x̂ŷ(φ(x, y)) says something of a predicative relation that has the extension of φ. So of a φ that has the extension of no predicative relation neither R ∈ 1 → 1 nor α = D‘R is true, of whatever order φ is, and nothing is gained by
  allowing a higher order: in a structure that satisfies `Alike`, `SimSigns` and `SimClasses`, the right side of ✱73·03 comes to this, that a predicative relation correlates α with β, and R has its extension (`PStruct.holds_bySigns`). Therefore ✱73·88 fails for these relations as it does for predicative ones,
  whatever the orders of R, S and of the relation that is asserted to exist (`signs_fail`, `signs_fail_orders`, `signs_fail_assigned`). It fails also if R ∈ 1 → 1 is replaced by the two inclusions themselves, without the class sign (`byInclusions`): for α = D‘R and β = ᗡ‘R say by themselves that a
  predicative relation has the extension of R.

  The pointwise reading of ✱70·11 that retains ✱20·01 for each fibre and unit class (`oneOneP`, PM/WithoutRed/UnitClasses.lean) does not ask for a predicative relation, and with it ✱73·88 is a theorem from the second order on (`pointwise_order_kept`). At the first order it fails with that reading too (`pointwise_fails`). With reducibility, ✱70·11 holds for every relation between terms (`check_star70_terms`).

  The signs and their definitions are PM's, of 1910. That a relation of higher order may stand for R in them is our extension of the question: in ✱73·1 the variable R is by ✱21·071 one for predicative relations. If ✱20·01 is changed to admit functions of the order in question, and the pointwise condition of ✱70·11 is used, with no representative asked for of 1 and 1 → 1, the result is from the second order on that of the correlation written out (last section).
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)

/-! ## The propositions -/
section
variable {V : Ty → Type}
local notation "I" => Arg.ind Ty.ind
/-- x̂ŷ(φ(x, y)), φ being of any order -/
@[reducible] def relOfAny {k : Nat} (φ : V (.fn2 .ind .ind k)) : Sym V (.rel I I) := fun x y => .app2 φ x y
/-- R ∈ 1 → 1 . α = D‘R . β = ᗡ‘R, the right side of ✱73·03 -/
@[reducible] def bySigns (R : Sym V (.rel I I)) (α β : V (Ty.pred1 .ind)) : QF V :=
  QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => Arg.app (.cls I) α =ₖ γ)) (symDesc (ᗡₖ ʻₖ R) fun γ => Arg.app (.cls I) β =ₖ γ)
/-- R⃗‘‘ᗡ‘R ⊂ 1 . R⃖‘‘D‘R ⊂ 1 : α = D‘R . β = ᗡ‘R, with the definiens of ✱70·01 in the place of R ∈ 1 → 1 -/
@[reducible] def byInclusions (R : Sym V (.rel I I)) (α β : V (Ty.pred1 .ind)) : QF V :=
  QF.and (QF.and ((𝟏ₖ ⟶ₖ 𝟏ₖ : Sym V (.cls (.rel I I))) R) (symDesc (𝐃ₖ ʻₖ R) fun γ => Arg.app (.cls I) α =ₖ γ)) (symDesc (ᗡₖ ʻₖ R) fun γ => Arg.app (.cls I) β =ₖ γ)
/-- ✱73·88, C(R, α, β) being "R correlates α with β": if R does so with α and γ, and S with β and δ, and γ ⊂ β . δ ⊂ α, then there is a U that does so with α and β. The orders of R, S and U are i, j and m, counted from 0 for the predicative ones. -/
@[reducible] def raised_73_88 (C : Sym V (.rel I I) → V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V) (m : Nat) {i j : Nat} (R : V (.fn2 .ind .ind i)) (T : V (.fn2 .ind .ind j)) (α β γ δ : V (Ty.pred1 .ind)) : QF V :=
  imp (QF.and (QF.and (QF.and (C (relOfAny R) α γ) (C (relOfAny T) β δ)) (Arg.app (.cls I) γ ⊂ₖ Arg.app (.cls I) β)) (Arg.app (.cls I) δ ⊂ₖ Arg.app (.cls I) α))
    (ex fun U : V (.fn2 .ind .ind m) => C (relOfAny U) α β)
end

/-! ## What they come to, where the signs are given -/
namespace PStruct
variable {M : PStruct} {k l : Arg}
theorem Like.symm {X Y : Sym M.den k} (h : Like X Y) : Like Y X := fun φ => (h φ).symm
/-- A symbol and the predicative function that gives it are given by the same functions. -/
theorem like_of_given {X : Sym M.den (.rel k l)} {ρ : M.den (Ty.pred2 k.ty l.ty)} (h : Given (.rel k l) X ρ) : Like X (Arg.app (.rel k l) ρ) := fun _ => ⟨fun e => h.both e, fun e => h.trans e⟩
theorem like_rel {X Y : Sym M.den (.rel k l)} (h : ∀ θ η, M.holds (X (Arg.app k θ) (Arg.app l η)) ↔ M.holds (Y (Arg.app k θ) (Arg.app l η))) : Like X Y :=
  fun _ => ⟨fun k θ η => (h θ η).symm.trans (k θ η), fun k θ η => (h θ η).trans (k θ η)⟩
private theorem hall {τ : Ty} {p q : M.den τ → QF M.den} (h : ∀ x, M.holds (p x) ↔ M.holds (q x)) : M.holds (.all p) ↔ M.holds (.all q) := forall_congr' h
private theorem hex {τ : Ty} {p q : M.den τ → QF M.den} (h : ∀ x, M.holds (p x) ↔ M.holds (q x)) : M.holds (ex p) ↔ M.holds (ex q) :=
  M.holds_ex.trans ((not_congr (not_congr (exists_congr h))).trans M.holds_ex.symm)
private theorem hand {p q p' q' : QF M.den} (h : M.holds p ↔ M.holds p') (k : M.holds q ↔ M.holds q') : M.holds (QF.and p q) ↔ M.holds (QF.and p' q') :=
  M.holds_and.trans ((and_congr h k).trans M.holds_and.symm)
private theorem himp {p q p' q' : QF M.den} (h : M.holds p ↔ M.holds p') (k : M.holds q ↔ M.holds q') : M.holds (imp p q) ↔ M.holds (imp p' q') :=
  M.holds_imp.trans ((imp_congr h k).trans M.holds_imp.symm)
private theorem hiff {p q p' q' : QF M.den} (h : M.holds p ↔ M.holds p') (k : M.holds q ↔ M.holds q') : M.holds (iff p q) ↔ M.holds (iff p' q') :=
  M.holds_iff.trans ((iff_both h k).trans M.holds_iff.symm)
/-- What is said of A‘X is also said of A‘Y, if the same functions give X and Y; -/
theorem desc_like {A : Sym M.den (.rel k l)} {X Y : Sym M.den l} (h : Like X Y) {F G : Sym M.den k → QF M.den} (g : ∀ θ, M.holds (F (Arg.app k θ)) ↔ M.holds (G (Arg.app k θ))) :
    M.holds (symDesc (symFn A X) F) ↔ M.holds (symDesc (symFn A Y) G) :=
  hex fun θ => hand (hall fun _ => hiff (holds_likeR h A _) Iff.rfl) (g θ)
/-- and X ∈ α and X ∈ β say the same, if the same functions give α and β. -/
theorem memR_like {α β : Sym M.den (.cls k)} (h : Like α β) (X : Sym M.den k) : M.holds (symMem X α) ↔ M.holds (symMem X β) := el_like (k := .cls k) h _
variable [M.Alike]
theorem refs_like {X Y : Sym M.den L} (h : Like X Y) (γ : Sym M.den K) : Like (symImg (symReferents X) γ) (symImg (symReferents Y) γ) :=
  like_cls fun _ => hex fun _ => hand Iff.rfl (holds_likeRel (like_rel (k := K) (l := I) fun _ y => eq_like .cls (Like.refl _) (like_cls (k := I) fun x => holds_likeRel h (l := I) (k := I) x y)) _ _)
theorem relas_like {X Y : Sym M.den L} (h : Like X Y) (γ : Sym M.den K) : Like (symImg (symRelata X) γ) (symImg (symRelata Y) γ) :=
  like_cls fun _ => hex fun _ => hand Iff.rfl (holds_likeRel (like_rel (k := K) (l := I) fun _ x => eq_like .cls (Like.refl _) (like_cls (k := I) fun y => holds_likeRel h (l := I) (k := I) x y)) _ _)
/-- The definiens of ✱70·01 says the same of X and of Y, if the same functions give them. -/
theorem inclusions_like {X Y : Sym M.den L} (h : Like X Y) : M.holds ((𝟏ₖ ⟶ₖ 𝟏ₖ : Sym M.den (.cls L)) X) ↔ M.holds ((𝟏ₖ ⟶ₖ 𝟏ₖ : Sym M.den (.cls L)) Y) :=
  hand (desc_like h fun _ => hall fun _ => himp (memR_like (refs_like h _) _) Iff.rfl) (desc_like h fun _ => hall fun _ => himp (memR_like (relas_like h _) _) Iff.rfl)
/-- α = A‘X, A‘X being the class Z where a predicative ρ gives X, says that some predicative relation gives X, and that for it α is that class. -/
theorem at_sign {A : Sym M.den (.rel K L)} {Is : M.den (Ty.pred2 .ind .ind) → M.den (Ty.pred1 .ind) → Prop} (st : ∀ ρ α, ¬¬ Is ρ α → Is ρ α) (like : ∀ ρ α θ, Is ρ θ → Given K (Arg.app K α) θ → Is ρ α)
    (at_ : ∀ ρ (G : Sym M.den K → QF M.den), M.holds (symDesc (symFn A (Arg.app L ρ)) G) ↔ ¬¬ ∃ θ, Is ρ θ ∧ M.holds (G (Arg.app K θ))) (X : Sym M.den L) (α : M.den (Ty.pred1 .ind)) :
    M.holds (symDesc (symFn A X) fun γ => symEq (Arg.app K α) γ) ↔ ¬¬ ∃ ρ, Given L X ρ ∧ Is ρ α :=
  have at' (ρ) : M.holds (symDesc (symFn A (Arg.app L ρ)) fun γ => symEq (Arg.app K α) γ) ↔ Is ρ α := (at_ ρ _).trans
    ⟨fun h => st ρ α fun c => h fun ⟨θ, i, e⟩ => (holds_symEq .cls).mp e fun ⟨_, e, e'⟩ => c (like ρ α θ i fun ζ => (e ζ).trans (e' ζ).symm),
     fun h c => c ⟨α, h, (holds_symEq .cls).mpr fun c => c ⟨α, given_app _ _, given_app _ _⟩⟩⟩
  ⟨fun h c => M.holds_ex.mp h fun ⟨θ, h'⟩ => holds_rel.mp ((M.holds_iff.mp ((M.holds_and.mp h').1 θ)).mpr ((holds_symEq .cls).mpr fun c => c ⟨θ, given_app _ _, given_app _ _⟩))
      fun ⟨_, _, ρ, _, _, e, _⟩ => c ⟨ρ, e, (at' ρ).mp ((desc_like (like_of_given e) fun _ => Iff.rfl).mp h)⟩,
   fun h => M.stable _ fun c => h fun ⟨ρ, e, h⟩ => c ((desc_like (like_of_given e) fun _ => Iff.rfl).mpr ((at' ρ).mpr h))⟩
/-- α = D‘X: some predicative relation gives X, and α is its domain; -/
theorem at_domain (g : SimSigns M) (X : Sym M.den L) (α : M.den (Ty.pred1 .ind)) :
    M.holds (symDesc (𝐃ₖ ʻₖ X) fun γ => Arg.app K α =ₖ γ) ↔ ¬¬ ∃ ρ, Given L X ρ ∧ IsDom ρ α :=
  at_sign (fun _ _ h x => ⟨fun k c => h fun h => (h x).mp k c, fun k c => h fun h => (h x).mpr k c⟩) (fun _ _ _ i e x => (e x).trans (i x)) (at_dom g) X α
/-- α = ᗡ‘X: and α is its converse domain. -/
theorem at_codomain (g : SimSigns M) (X : Sym M.den L) (α : M.den (Ty.pred1 .ind)) :
    M.holds (symDesc (ᗡₖ ʻₖ X) fun γ => Arg.app K α =ₖ γ) ↔ ¬¬ ∃ ρ, Given L X ρ ∧ IsCdom ρ α :=
  at_sign (fun _ _ h x => ⟨fun k c => h fun h => (h x).mp k c, fun k c => h fun h => (h x).mpr k c⟩) (fun _ _ _ i e x => (e x).trans (i x)) (at_cdom g) X α
/-- X ∈ 1 → 1 . α = D‘X . β = ᗡ‘X: some predicative relation gives X, and correlates α with β. It is so whether R ∈ 1 → 1 is said by the class sign (`mem`) or by the two inclusions. -/
theorem holds_by {P : Sym M.den L → QF M.den} (like : ∀ {X Y : Sym M.den L}, Like X Y → (M.holds (P X) ↔ M.holds (P Y)))
    (val : ∀ ρ, M.holds (P (Arg.app L ρ)) ↔ ((¬¬ ∃ γ, IsCdom ρ γ) ∧ OneL ρ) ∧ ((¬¬ ∃ γ, IsDom ρ γ) ∧ OneR ρ)) (g : SimSigns M) (X : Sym M.den L) (α β : M.den (Ty.pred1 .ind)) :
    M.holds (QF.and (QF.and (P X) (symDesc (𝐃ₖ ʻₖ X) fun γ => Arg.app K α =ₖ γ)) (symDesc (ᗡₖ ʻₖ X) fun γ => Arg.app K β =ₖ γ)) ↔ ¬¬ ∃ ρ, Given L X ρ ∧ Corr ρ α β :=
  ⟨fun h c => (at_domain g X α).mp (M.holds_and.mp (M.holds_and.mp h).1).2 fun ⟨ρ, e, d⟩ => (at_codomain g X β).mp (M.holds_and.mp h).2 fun ⟨σ, e', d'⟩ =>
      have o := (val ρ).mp ((like (like_of_given e)).mp (M.holds_and.mp (M.holds_and.mp h).1).1)
      have same (x y) : Rel σ x y ↔ Rel ρ x y := (e' x y).symm.trans (e x y)
      c ⟨ρ, e, o.1.2, o.2.2, d, fun y => (d' y).trans (not_congr (not_congr (exists_congr fun x => same x y)))⟩,
   fun h => M.stable _ fun c => h fun ⟨ρ, e, k⟩ => c (M.holds_and.mpr ⟨M.holds_and.mpr ⟨(like (like_of_given e)).mpr ((val ρ).mpr k.oneOne),
      (at_domain g X α).mpr fun c => c ⟨ρ, e, k.dom⟩⟩, (at_codomain g X β).mpr fun c => c ⟨ρ, e, k.cdom⟩⟩)⟩
theorem holds_bySigns (g : SimSigns M) (s : SimClasses M) (X : Sym M.den L) (α β : M.den (Ty.pred1 .ind)) :
    M.holds (bySigns (V := M.den) X α β) ↔ ¬¬ ∃ ρ, Given L X ρ ∧ Corr ρ α β :=
  have ⟨_, o⟩ := s.oneOne
  holds_by (P := fun X => symMem X (𝟏ₖ ⟶ₖ 𝟏ₖ)) (fun h => mem_like h _) (fun ρ => (mem_of_given o (given_app L ρ)).trans (g.holds_oneOne ρ)) g X α β
theorem holds_byInclusions (g : SimSigns M) (X : Sym M.den L) (α β : M.den (Ty.pred1 .ind)) :
    M.holds (byInclusions (V := M.den) X α β) ↔ ¬¬ ∃ ρ, Given L X ρ ∧ Corr ρ α β :=
  holds_by (P := fun X => (𝟏ₖ ⟶ₖ 𝟏ₖ : Sym M.den (.cls L)) X) inclusions_like g.holds_oneOne g X α β
end PStruct

/-! ## The two rows -/
namespace Rows
variable {r : Reading}
/-- a predicative relation, as a value of a variable of any order -/
def raise (k : Nat) (ρ : den r (Ty.pred2 .ind .ind)) : den r (.fn2 .ind .ind k) := ⟨ρ.1, fun _ => ρ.2 rfl⟩
/-- ✱73·88 is false there for R and S of any orders i and j, and U of any order m, if "R correlates α with β" comes to what `holds_bySigns` says. -/
theorem raised_false {C : Sym (den r) PStruct.L → den r (Ty.pred1 .ind) → den r (Ty.pred1 .ind) → QF (den r)}
    (hC : ∀ X α β, holds (C X α β) ↔ ¬¬ ∃ ρ, PStruct.Given (M := struct r) PStruct.L X ρ ∧ PStruct.Corr (M := struct r) ρ α β) (i j m : Nat) :
    ¬ holds (raised_73_88 (V := den r) C m (raise i nextRel) (raise j sameRel) all most later most) := fun h =>
  (struct r).holds_ex.mp ((struct r).holds_imp.mp h ((struct r).holds_and.mpr ⟨(struct r).holds_and.mpr ⟨(struct r).holds_and.mpr
      ⟨(hC _ _ _).mpr fun c => c ⟨nextRel, fun _ _ => Iff.rfl, corr_next⟩, (hC _ _ _).mpr fun c => c ⟨sameRel, fun _ _ => Iff.rfl, corr_same⟩⟩,
      (PStruct.holds_sub (M := struct r) _ _).mpr later_most⟩, (PStruct.holds_sub (M := struct r) _ _).mpr fun x _ => mem_all x⟩))
    fun ⟨_, h⟩ => (hC _ _ _).mp h fun ⟨ρ, _, k⟩ => no_correlation ρ k
end Rows

/-! ## What is not a theorem -/
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualsOnly r (Sf V)) (i j m : Nat)
include hS
/-- With the signs 1 → 1, D and ᗡ, ✱73·88 is not a theorem for relations of any orders i, j and m, in any system of the bound of PM/WithoutRed/SchroederBernstein.lean. -/
theorem signs_fail : ¬ ∀ (V : Ty → Type) (R : V (.fn2 .ind .ind i)) (T : V (.fn2 .ind .ind j)) (α β γ δ : V (Ty.pred1 .ind)), QThm (Sf V) (raised_73_88 bySigns m R T α β γ δ) := fun h =>
  Rows.raised_false (r := r) (PStruct.holds_bySigns Rows.signs Rows.classes) i j m (Rows.sound (hS _) (h (Rows.den r) _ _ Rows.all Rows.most Rows.later Rows.most))
/-- Neither is it if the two inclusions of ✱70·01 are put for R ∈ 1 → 1. -/
theorem inclusions_fail : ¬ ∀ (V : Ty → Type) (R : V (.fn2 .ind .ind i)) (T : V (.fn2 .ind .ind j)) (α β γ δ : V (Ty.pred1 .ind)), QThm (Sf V) (raised_73_88 byInclusions m R T α β γ δ) := fun h =>
  Rows.raised_false (r := r) (PStruct.holds_byInclusions Rows.signs) i j m (Rows.sound (hS _) (h (Rows.den r) _ _ Rows.all Rows.most Rows.later Rows.most))
end
/-- So it is in the system of orders, whatever the orders of R, S and U: with the class sign, -/
theorem signs_fail_orders (i j m : Nat) : ¬ ∀ (V : Ty → Type) (R : V (.fn2 .ind .ind i)) (T : V (.fn2 .ind .ind j)) (α β γ δ : V (Ty.pred1 .ind)), QThm (sysOrdersFrm (V := V)) (raised_73_88 bySigns m R T α β γ δ) :=
  signs_fail .second _ (fun _ => individualsOnly_orders) i j m
/-- and with the inclusions; -/
theorem inclusions_fail_orders (i j m : Nat) : ¬ ∀ (V : Ty → Type) (R : V (.fn2 .ind .ind i)) (T : V (.fn2 .ind .ind j)) (α β γ δ : V (Ty.pred1 .ind)), QThm (sysOrdersFrm (V := V)) (raised_73_88 byInclusions m R T α β γ δ) :=
  inclusions_fail .second _ (fun _ => individualsOnly_orders) i j m
/-- and in the one with sections of the predicative functions that contain no variable but individuals. -/
theorem signs_fail_assigned (i j m : Nat) : ¬ ∀ (V : Ty → Type) (R : V (.fn2 .ind .ind i)) (T : V (.fn2 .ind .ind j)) (α β γ δ : V (Ty.pred1 .ind)), QThm (sysOrdersAssigned (V := V)) (raised_73_88 bySigns m R T α β γ δ) :=
  signs_fail _ _ (fun _ => individualsOnly_ordersAssigned) i j m

/-! ## The pointwise reading, at the first order -/
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualsOnly r (Sf V)) (hL : ∀ V, Low false (Sf V))
include hS hL
/-- In the two rows every unit class is predicative, and so a predicative relation correlates two classes by the pointwise reading if it does. -/
theorem Rows.holds_pointwise (U : Rows.den r (Ty.pred2 .ind .ind)) (α β : Rows.den r (Ty.pred1 .ind)) :
    Rows.holds (oneOneP (V := Rows.den r) (a := .ind) (b := .ind) (fun x y => .app2 U x y) (fun x => .app1 α x) fun y => .app1 β y) ↔ PStruct.Corr (M := Rows.struct r) U α β :=
  have im {p q : QF (Rows.den r)} : Rows.holds (imp p q) ↔ (Rows.holds p → Rows.holds q) := (Rows.struct r).holds_imp
  have an {p q : QF (Rows.den r)} : Rows.holds (QF.and p q) ↔ (Rows.holds p ∧ Rows.holds q) := (Rows.struct r).holds_and
  have unit (x : Rows.den r .ind) : Rows.holds (unitGiven (V := Rows.den r) (a := .ind) x) :=
    (Rows.struct r).holds_ex.mpr fun c => c ⟨⟨fun z : Rows.den r .ind => z = x, fun _ => Rows.inv_eq x⟩, fun _ => (Rows.struct r).holds_iff.mpr Rows.holds_ident.symm⟩
  have c := (Rows.struct r).holds_iff.mp (Rows.sound (hS _) (correlates_iff (hL _) U α β))
  Iff.trans ⟨fun h => c.mpr (an.mp (im.mp (Rows.sound (hS _) (pointwise_gives (hL _) _ _ _)) h)).1,
    fun h => im.mp (Rows.sound (hS _) (gives_pointwise (S := Sf _) _ _ _)) (an.mpr ⟨c.mp h, an.mpr ⟨fun x => im.mpr fun _ => unit x, fun x => im.mpr fun _ => unit x⟩⟩)⟩
    (PStruct.holds_correlates Rows.holds_ident U α β)
/-- For given correlations of the first order there need be none of the first by the pointwise reading, in a system of the bound in which matrices are granted. -/
theorem pointwise_fails : ¬ ∀ (V : Ty → Type) (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)), QThm (Sf V)
    (imp (crossedP (fun x y => .app2 R x y) (fun y x => .app2 T y x) (fun x => .app1 α x) (fun x => .app1 δ x) (fun x => .app1 β x) fun x => .app1 γ x)
      (ex fun U : V (Ty.pred2 .ind .ind) => oneOneP (fun x y => .app2 U x y) (fun x => .app1 α x) fun x => .app1 β x)) := fun h =>
  have k := Rows.holds_pointwise r Sf hS hL
  have im {p q : QF (Rows.den r)} : Rows.holds (imp p q) ↔ (Rows.holds p → Rows.holds q) := (Rows.struct r).holds_imp
  have an {p q : QF (Rows.den r)} : Rows.holds (QF.and p q) ↔ (Rows.holds p ∧ Rows.holds q) := (Rows.struct r).holds_and
  (Rows.struct r).holds_ex.mp (im.mp (Rows.sound (hS _) (h (Rows.den r) Rows.nextRel Rows.sameRel Rows.all Rows.most Rows.later Rows.most))
    (an.mpr ⟨an.mpr ⟨an.mpr ⟨(k _ _ _).mpr Rows.corr_next, (k _ _ _).mpr Rows.corr_same⟩, fun x => im.mpr (Rows.later_most x)⟩, fun x => im.mpr fun _ => Rows.mem_all x⟩))
    fun ⟨ρ, h⟩ => Rows.no_correlation ρ ((k ρ _ _).mp h)
end
theorem pointwise_fails_orders : ¬ ∀ (V : Ty → Type) (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)), QThm (sysOrdersFrm (V := V))
    (imp (crossedP (fun x y => .app2 R x y) (fun y x => .app2 T y x) (fun x => .app1 α x) (fun x => .app1 δ x) (fun x => .app1 β x) fun x => .app1 γ x)
      (ex fun U : V (Ty.pred2 .ind .ind) => oneOneP (fun x y => .app2 U x y) (fun x => .app1 α x) fun x => .app1 β x)) :=
  pointwise_fails .second _ (fun _ => individualsOnly_orders) fun _ => low_orders
/-! ## If ✱20·01 is changed in the pointwise reading

  In place of "some predicative function has the extension" let ✱20·01 say "some function of order m + 1 has it" (`eqOf`), m + 1 being the order of the relations. Said for each x and y, as in ✱70·11, "R ∈ 1 → 1 . α = D‘R . β = ᗡ‘R" then says, from the second order on, what it says written out (`oneOneOf_iff`):
  ι‘c, D‘R and ᗡ‘R have functions of that order. R is a letter of the order or of a lower one, and so by ✱21·01, changed in the same way, nothing is asked of it. The signs 1 and 1 → 1 are read through the condition on their members; that a function of classes or of relations agrees with them is not asked. So for relations of
  one order throughout ✱73·88 is not a theorem for the second order (`redefined_fails`), and is one from the third on (`redefined_kept`).
-/
section
variable {V : Ty → Type} {a : Ty}
/-- `x̂ψx = x̂χx`, by ✱13·01 and by ✱20·01 so changed that a proposition about a class says something of some function of the order of `fn1 a m`, and not of a predicative one, with the extension of the class -/
@[reducible] def eqOf (m : Nat) (ψ χ : V a → QF V) : QF V :=
  ex fun φ : V (.fn1 a m) => QF.and (fiff (fun x => .app1 φ x) ψ) (ex fun θ : V (.fn1 a m) => QF.and (fiff (fun x => .app1 θ x) χ) (ident φ θ))
/-- Some function of that order has the extension of ψ. -/
@[reducible] def givenOf (m : Nat) (ψ : V a → QF V) : QF V := ex fun φ : V (.fn1 a m) => fiff ψ fun x => .app1 φ x
theorem eqOf_1 {S : Sys V} {m : Nat} (F : V (.fn1 a m) → V (.fn1 a m) → QF V) (ψ χ : V a → QF V) (x : V a) : QThm S (imp (.all fun φ : V (.fn1 a m) => .all fun θ : V (.fn1 a m) => .all fun x => imp (F φ θ) (iff (.app1 φ x) (.app1 θ x)))
    (imp (ex fun φ : V (.fn1 a m) => QF.and (fiff (fun x => .app1 φ x) ψ) (ex fun θ : V (.fn1 a m) => QF.and (fiff (fun x => .app1 θ x) χ) (F φ θ))) (iff (ψ x) (χ x)))) := byLogic% 60000
theorem eqOf_2 {S : Sys V} {m : Nat} (F : V (.fn1 a m) → V (.fn1 a m) → QF V) (ψ χ : V a → QF V) : QThm S (imp (.all fun φ : V (.fn1 a m) => F φ φ) (imp (givenOf m χ) (imp (fiff ψ χ)
    (ex fun φ : V (.fn1 a m) => QF.and (fiff (fun x => .app1 φ x) ψ) (ex fun θ : V (.fn1 a m) => QF.and (fiff (fun x => .app1 θ x) χ) (F φ θ)))))) := byLogic% 60000
/-- If some function of that order has the extension of χ, the identity so defined is identity of extension. -/
theorem eqOf_iff (m : Nat) (ψ χ : V a → QF V) (h : QThm sysOrdersFrm (givenOf m χ)) : QThm sysOrdersFrm (iff (eqOf m ψ χ) (fiff ψ χ)) :=
  have app (x : V a) : Rep1 (sysOrdersFrm (V := V)) fun φ : V (.fn1 a m) => .app1 φ x :=
    .compr1 (k := 0) rfl _ ⟨.app1 (.place .z) (.var x), ⟨trivial, Nat.le_succ _⟩, rfl⟩
  have pw : QThm sysOrdersFrm (.all fun φ : V (.fn1 a m) => .all fun θ : V (.fn1 a m) => .all fun x : V a => imp (ident φ θ) (iff (.app1 φ x) (.app1 θ x))) :=
    q10_11 fun φ => q10_11 fun θ => q10_11 fun x => qcomp (mono_rep (fun φ : V (.fn1 a m) => .app1 φ x) (app x) φ θ)
      (qsyl (ident_sym low_orders φ θ) (mono_rep (fun φ : V (.fn1 a m) => .app1 φ x) (app x) θ φ))
  have refl : QThm sysOrdersFrm (.all fun φ : V (.fn1 a m) => ident φ φ) := q10_11 fun _ => q10_11 fun _ => QL.t2_08 _
  qiffI (q10_11_21 fun x => QThm.mp pw (eqOf_1 ident ψ χ x)) (QThm.mp h (QThm.mp refl (eqOf_2 ident ψ χ)))
/-- From the second order on, some function of the order has the extension of ι‘c. -/
theorem unit_givenOf {m : Nat} (hm : 1 ≤ m) (c : V a) : QThm sysOrdersFrm (givenOf m fun z => ident z c) :=
  .compr1 (k := m) rfl _ ⟨.all (Ty.pred1 a) (.imp (.app1 (.place .z) (.place (.s .z))) (.app1 (.place .z) (.var c))),
    ⟨⟨Nat.add_lt_add_left (show 0 < m from hm) _, trivial, trivial⟩, ⟨Nat.add_le_add_left (Nat.zero_le m) _, Nat.add_le_add_left (Nat.zero_le m) _⟩⟩, rfl⟩
end
section
variable {V : Ty → Type}
/-- U ∈ 1 → 1 . α = D‘U . β = ᗡ‘U, pointwise as in ✱70·11, with ✱20·01 so changed: the class of what has U to y, if x has, is identical with some ι‘c, and so on the other side; α is identical with D‘U, and β with ᗡ‘U -/
@[reducible] def oneOneOf (m : Nat) (U : V .ind → V .ind → QF V) (α β : V .ind → QF V) : QF V :=
  QF.and (QF.and (QF.and (.all fun x => .all fun y => imp (U x y) (ex fun c => eqOf m (fun x' => U x' y) fun z => ident z c)) (.all fun x => .all fun y => imp (U x y) (ex fun c => eqOf m (fun y' => U x y') fun z => ident z c)))
    (eqOf m α fun x => ex fun y => U x y)) (eqOf m β fun y => ex fun x => U x y)
/-- For a relation of any order from the second on, it says what `oneOne` says. -/
theorem oneOneOf_iff {m : Nat} (hm : 1 ≤ m) {k : Nat} (hk : k ≤ m) (U : V (.fn2 .ind .ind k)) (α β : V .ind → QF V) :
    QThm sysOrdersFrm (iff (oneOneOf m (fun x y => .app2 U x y) α β) (oneOne (fun x y => .app2 U x y) α β)) :=
  have ho : (Ty.fn2 .ind .ind k).ord ≤ (Ty.fn1 .ind m).ord := Nat.add_le_add_left hk _
  have pos : (Ty.ind).ord < (Ty.fn1 .ind m).ord := Nat.lt_of_lt_of_le (Nat.zero_lt_one) (Nat.le_add_right 1 m)
  have dom : QThm sysOrdersFrm (givenOf m fun x => ex fun y => .app2 U x y) :=
    .compr1 (k := m) rfl _ ⟨.neg (.all .ind (.neg (.app2 (.var U) (.place (.s .z)) (.place .z)))), ⟨⟨pos, trivial⟩, ho⟩, rfl⟩
  have cdom : QThm sysOrdersFrm (givenOf m fun y => ex fun x => .app2 U x y) :=
    .compr1 (k := m) rfl _ ⟨.neg (.all .ind (.neg (.app2 (.var U) (.place .z) (.place (.s .z))))), ⟨⟨pos, trivial⟩, ho⟩, rfl⟩
  have l1 (u : QF V) (P Q : V .ind → QF V) : QThm sysOrdersFrm (imp (.all fun c => iff (P c) (Q c)) (iff (imp u (ex P)) (imp u (ex Q)))) := byLogic% 20000
  have l2 (P Q : V .ind → V .ind → QF V) : QThm sysOrdersFrm (imp (.all fun x => .all fun y => iff (P x y) (Q x y)) (iff (.all fun x => .all fun y => P x y) (.all fun x => .all fun y => Q x y))) := byLogic% 20000
  have side (F : V .ind → V .ind → V .ind → QF V) : QThm sysOrdersFrm (iff (.all fun x => .all fun y => imp (.app2 U x y) (ex fun c => eqOf m (F x y) fun z => ident z c))
      (.all fun x => .all fun y => imp (.app2 U x y) (ex fun c => .all fun z => iff (F x y z) (ident z c)))) :=
    QThm.mp (q10_11 fun _ => q10_11 fun _ => QThm.mp (q10_11 fun c => eqOf_iff m _ _ (unit_givenOf hm c)) (l1 _ _ _)) (l2 _ _)
  qandIffCongr (qandIffCongr (qandIffCongr (side fun _ y x' => .app2 U x' y) (side fun x _ y' => .app2 U x y')) (eqOf_iff m _ _ dom)) (eqOf_iff m _ _ cdom)
/-- ✱73·88 for one order throughout, that of `fn2 .ind .ind m`, C(R, α, β) being "R correlates α with β" -/
@[reducible] def one_order_73_88 (C : (V .ind → V .ind → QF V) → (V .ind → QF V) → (V .ind → QF V) → QF V) (m : Nat) (R T : V (.fn2 .ind .ind m)) (α β γ δ : V (Ty.pred1 .ind)) : QF V :=
  imp (QF.and (QF.and (QF.and (C (fun x y => .app2 R x y) (fun x => .app1 α x) fun x => .app1 γ x) (C (fun x y => .app2 T x y) (fun x => .app1 β x) fun x => .app1 δ x)) (.all fun x => imp (.app1 γ x) (.app1 β x)))
    (.all fun x => imp (.app1 δ x) (.app1 α x))) (ex fun U : V (.fn2 .ind .ind m) => C (fun x y => .app2 U x y) (fun x => .app1 α x) fun x => .app1 β x)
/-- So from the second order on, on this pointwise reading with ✱20·01 changed for the order of the relations, ✱73·88 says what it says with the correlations written out. -/
theorem redefined_iff_written {m : Nat} (hm : 1 ≤ m) (R T : V (.fn2 .ind .ind m)) (α β γ δ : V (Ty.pred1 .ind)) :
    QThm sysOrdersFrm (iff (one_order_73_88 (oneOneOf m) m R T α β γ δ) (one_order_73_88 oneOne m R T α β γ δ)) :=
  have k (U : V (.fn2 .ind .ind m)) (α β : V .ind → QF V) := oneOneOf_iff hm (Nat.le_refl m) U α β
  have l (p q r s c d : QF V) (F G : V (.fn2 .ind .ind m) → QF V) : QThm sysOrdersFrm (imp (iff p q) (imp (iff r s) (imp (.all fun U => iff (F U) (G U))
      (iff (imp (QF.and (QF.and (QF.and p r) c) d) (ex F)) (imp (QF.and (QF.and (QF.and q s) c) d) (ex G)))))) := byLogic% 60000
  QThm.mp (q10_11 fun U => k U _ _) (QThm.mp (k T _ _) (QThm.mp (k R _ _) (l _ _ _ _ _ _ _ _)))
/-- It is a theorem from the third order on, -/
theorem redefined_kept {m : Nat} (hm : 2 ≤ m) (R T : V (.fn2 .ind .ind m)) (α β γ δ : V (Ty.pred1 .ind)) : QThm sysOrdersFrm (one_order_73_88 (oneOneOf m) m R T α β γ δ) :=
  QThm.mp (order_kept (Nat.le_refl m) (Nat.le_refl m) hm R T _ _ _ _) (qiffMpr (redefined_iff_written (Nat.le_trans (by decide) hm) R T α β γ δ))
end
/-- and not for the second. -/
theorem redefined_fails : ¬ ∀ (V : Ty → Type) (R T : V (.fn2 .ind .ind 1)) (α β γ δ : V (Ty.pred1 .ind)), QThm sysOrdersFrm (one_order_73_88 (oneOneOf 1) 1 R T α β γ δ) := fun h =>
  second_order_fails_predicative fun V R T α β γ δ => QThm.mp (h V R T α β γ δ) (qiffMp (redefined_iff_written (Nat.le_refl 1) R T α β γ δ))
end WithoutRed
end PM

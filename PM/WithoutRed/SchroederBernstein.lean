import PM.WithoutRed.Rows
import PM.WithoutRed.EveryReading
/-!
  The Schröder-Bernstein theorem, ✱73·88 `α sm γ . β sm δ . γ ⊂ β . δ ⊂ α . ⊃ . α sm β`, without the axioms of reducibility
  (docs/SCHROEDER_BERNSTEIN.md).

  In no system within the bound `IndividualsOnly r` is it a theorem for classes of individuals (`fails_73_88`). Such a system has neither ✱12·1 nor ✱12·11. In a formula with places for one or two individuals, an apparent variable in whose scope a place stands counts as a place too. The bound is this. What the system grants as a predicative function of one or two individuals is a formula in
  which each such apparent variable is an individual, and each function letter that is applied to a place is predicative; a part without places may be any formula (`Fi`, PM/WithoutRed/Periodic.lean).
  And F!(φ!ẑ, x), for a given φ, is no exception, nor is F!(x, φ!ẑ): either it is not granted as a function of x (r = `.second`), or it may be, and then what is granted as a function of an individual and a function is limited in the same way for each value of the
  function (r = `.first`). Without this proviso the refutation for the written form (`fails_written`) would fail (`assigned_73_88`, PM/WithoutRed/SchroederBernsteinAssigned.lean). What is granted for functions of functions only is not limited. The systems of the three readings of "predicative" that
  docs/REDUCIBILITY_MAP_RELATIONS.md compares are within it (`first_reading`, `second_reading`, `third_reading`).

  The structure is that of PM/WithoutRed/Rows.lean, with the individuals a₀, a₁, a₂, … and b₀, b₁, b₂, …. For α take all of them, and for β all but b₀. The relation of each individual to the next
  one of its row correlates α with a part of β, and identity correlates β with a part of α, namely β itself. But no predicative relation correlates α with β (`no_correlation`,
  from `Rows.no_bijection`). So the theorem fails already where one of the two classes is a part of the other, and with one member less.

  The same structure and relations refute ✱73·85 and ✱73·87, from which PM has ✱73·88 (`fails_73_85`, `fails_73_87`). `fails_written` is ✱73·88 with no sign that is defined from ✱20 on: from predicative
  one-one relations between α and a part of β and between β and a part of α it does not follow that there is a predicative one-one relation between α and β.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)

/-! ## The propositions -/
section
variable {V : Ty → Type} {S : Sys V}
local notation "I" => Arg.ind Ty.ind
/-- ✱73·88 for predicative classes of individuals, α sm γ . β sm δ . γ ⊂ β . δ ⊂ α . ⊃ . α sm β, as the library states it -/
@[reducible] def prop_73_88 (α β γ δ : V (Ty.pred1 .ind)) : QF V :=
  imp (QF.and (QF.and (QF.and (symHolds (Arg.app (.cls I) α) 𝐬𝐦ₖ (Arg.app (.cls I) γ)) (symHolds (Arg.app (.cls I) β) 𝐬𝐦ₖ (Arg.app (.cls I) δ)))
    (Arg.app (.cls I) γ ⊂ₖ Arg.app (.cls I) β)) (Arg.app (.cls I) δ ⊂ₖ Arg.app (.cls I) α)) (symHolds (Arg.app (.cls I) α) 𝐬𝐦ₖ (Arg.app (.cls I) β))
/-- ✱73·87, R, S ∈ 1 → 1 . ᗡ‘R ⊂ D‘S . ᗡ‘S ⊂ D‘R . ⊃ . D‘R sm D‘S, for predicative relations between individuals -/
@[reducible] def prop_73_87 (R T : V (Ty.pred2 .ind .ind)) : QF V :=
  imp (QF.and (QF.and (QF.and (Arg.app (.rel I I) R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Arg.app (.rel I I) T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
    (symDesc (ᗡₖ ʻₖ Arg.app (.rel I I) R) fun γ => symDesc (𝐃ₖ ʻₖ Arg.app (.rel I I) T) fun δ => γ ⊂ₖ δ))
    (symDesc (ᗡₖ ʻₖ Arg.app (.rel I I) T) fun γ => symDesc (𝐃ₖ ʻₖ Arg.app (.rel I I) R) fun δ => γ ⊂ₖ δ))
    (symDesc (𝐃ₖ ʻₖ Arg.app (.rel I I) R) fun γ => symDesc (𝐃ₖ ʻₖ Arg.app (.rel I I) T) fun δ => symHolds γ 𝐬𝐦ₖ δ)
/-- ✱73·85, R ∈ 1 → 1 . ᗡ‘R ⊂ β . β ⊂ D‘R . ⊃ . β sm ᗡ‘R . β sm D‘R, for predicative classes of individuals and relations between them -/
@[reducible] def prop_73_85 (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) : QF V :=
  imp (QF.and (QF.and (Arg.app (.rel I I) R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Arg.app (.rel I I) R) fun γ => γ ⊂ₖ Arg.app (.cls I) β))
    (symDesc (𝐃ₖ ʻₖ Arg.app (.rel I I) R) fun γ => Arg.app (.cls I) β ⊂ₖ γ))
    (QF.and (symDesc (ᗡₖ ʻₖ Arg.app (.rel I I) R) fun γ => symHolds (Arg.app (.cls I) β) 𝐬𝐦ₖ γ) (symDesc (𝐃ₖ ʻₖ Arg.app (.rel I I) R) fun γ => symHolds (Arg.app (.cls I) β) 𝐬𝐦ₖ γ))
/-- With the axioms they are the theorems of PM/Star73.lean. -/
theorem with_axiom_73_88 [Reducibility S] (α β γ δ : V (Ty.pred1 .ind)) : QThm S (prop_73_88 α β γ δ) := q73_88 _ _ _ _
theorem with_axiom_73_87 [Reducibility S] (R T : V (Ty.pred2 .ind .ind)) : QThm S (prop_73_87 R T) := q73_87 _ _
theorem with_axiom_73_85 [Reducibility S] (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) : QThm S (prop_73_85 R β) := q73_85 _ ((Arg.isKind (.cls I)).red_p β)

/-- R is one-one, α is its domain and β its converse domain, written with no sign defined from ✱20 on -/
@[reducible] def correlates (R : V (Ty.pred2 .ind .ind)) (α β : V (Ty.pred1 .ind)) : QF V :=
  QF.and (QF.and (QF.and (.all fun x => .all fun x' => .all fun y => imp (.app2 R x y) (imp (.app2 R x' y) (ident x x')))
    (.all fun x => .all fun y => .all fun y' => imp (.app2 R x y) (imp (.app2 R x y') (ident y y'))))
    (.all fun x => iff (.app1 α x) (ex fun y => .app2 R x y))) (.all fun y => iff (.app1 β y) (ex fun x => .app2 R x y))
/-- ✱73·88 written so: if R correlates α with γ, and S correlates β with δ, and γ ⊂ β and δ ⊂ α, then some predicative relation correlates α with β. -/
@[reducible] def written_73_88 (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)) : QF V :=
  imp (QF.and (QF.and (QF.and (correlates R α γ) (correlates T β δ)) (.all fun x => imp (.app1 γ x) (.app1 β x))) (.all fun x => imp (.app1 δ x) (.app1 α x)))
    (ex fun U => correlates U α β)
end

/-! ## A counterexample, in any structure -/
namespace PStruct
variable {M : PStruct}
/-- What is said of D‘R is said of a function that gives the domain of R, -/
theorem at_dom [M.Alike] (g : SimSigns M) (R : M.den (Ty.pred2 .ind .ind)) (G : Sym M.den K → QF M.den) :
    M.holds (symDesc (𝐃ₖ ʻₖ Arg.app L R) G) ↔ ¬¬ ∃ θ, IsDom R θ ∧ M.holds (G (Arg.app K θ)) :=
  (holds_desc G fun θ => (g.holds_dom θ R).trans (given_dom R θ).symm).trans (not_congr (not_congr (exists_congr fun θ => and_congr (given_dom R θ) Iff.rfl)))
/-- and the same of ᗡ‘R and the converse domain. -/
theorem at_cdom [M.Alike] (g : SimSigns M) (R : M.den (Ty.pred2 .ind .ind)) (G : Sym M.den K → QF M.den) :
    M.holds (symDesc (ᗡₖ ʻₖ Arg.app L R) G) ↔ ¬¬ ∃ θ, IsCdom R θ ∧ M.holds (G (Arg.app K θ)) :=
  (holds_desc G fun θ => (g.holds_cdom θ R).trans (given_cdom R θ).symm).trans (not_congr (not_congr (exists_congr fun θ => and_congr (given_cdom R θ) Iff.rfl)))
/-- R ∈ 1 → 1, for an R that correlates two classes -/
theorem mem_oneOne [M.Alike] (g : SimSigns M) (s : SimClasses M) {R : M.den (Ty.pred2 .ind .ind)} {α β : M.den (Ty.pred1 .ind)} (h : Corr R α β) :
    M.holds (Arg.app L R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  have ⟨_, o⟩ := s.oneOne
  (mem_of_given o (given_app L R)).mpr ((g.holds_oneOne R).mpr h.oneOne)
theorem holds_sub (α β : M.den (Ty.pred1 .ind)) : M.holds (Arg.app K α ⊂ₖ Arg.app K β) ↔ ∀ x, Mem α x → Mem β x :=
  forall_congr' fun x => M.holds_imp.trans (imp_congr (mem_app α x) (mem_app β x))
theorem holds_correlates (ident : ∀ {x y : M.den .ind}, M.holds (ident x y) ↔ ¬¬ x = y) (R : M.den (Ty.pred2 .ind .ind)) (α β : M.den (Ty.pred1 .ind)) :
    M.holds (correlates (V := M.den) R α β) ↔ Corr R α β :=
  have im {p q : QF M.den} : M.holds (imp p q) ↔ (M.holds p → M.holds q) := M.holds_imp
  have l : M.holds (.all fun x => .all fun x' => .all fun y => imp (.app2 R x y) (imp (.app2 R x' y) (QF.ident x x'))) ↔ OneL R :=
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => im.trans (imp_congr Iff.rfl (im.trans (imp_congr Iff.rfl ident)))
  have o : M.holds (.all fun x => .all fun y => .all fun y' => imp (.app2 R x y) (imp (.app2 R x y') (QF.ident y y'))) ↔ OneR R :=
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => im.trans (imp_congr Iff.rfl (im.trans (imp_congr Iff.rfl ident)))
  have d : M.holds (.all fun x => iff (.app1 α x) (ex fun y => .app2 R x y)) ↔ IsDom R α := forall_congr' fun _ => M.holds_iff.trans (iff_both Iff.rfl M.holds_ex)
  have e : M.holds (.all fun y => iff (.app1 β y) (ex fun x => .app2 R x y)) ↔ IsCdom R β := forall_congr' fun _ => M.holds_iff.trans (iff_both Iff.rfl M.holds_ex)
  ⟨fun h => have h := M.holds_and.mp h; have h' := M.holds_and.mp h.1; have h'' := M.holds_and.mp h'.1
      ⟨l.mp h''.1, o.mp h''.2, d.mp h'.2, e.mp h.2⟩,
   fun h => M.holds_and.mpr ⟨M.holds_and.mpr ⟨M.holds_and.mpr ⟨l.mpr h.left, o.mpr h.right⟩, d.mpr h.dom⟩, e.mpr h.cdom⟩⟩
/-- The signs are given; R correlates α with a part γ of β, and T correlates β, a part of α, with itself; and nothing correlates α with β. -/
structure Counterexample (M : PStruct) (α β γ : M.den (Ty.pred1 .ind)) (R T : M.den (Ty.pred2 .ind .ind)) : Prop where
  signs : SimSigns M
  classes : SimClasses M
  sim : ∃ φ, Given (.rel K K) (𝐬𝐦ₖ : Sym M.den (.rel K K)) φ
  first : Corr R α γ
  second : Corr T β β
  part : ∀ x, Mem γ x → Mem β x
  part' : ∀ x, Mem β x → Mem α x
  none : ∀ ρ, ¬ Corr ρ α β
  none' : ∀ ρ, ¬ Corr ρ β α
section
variable {α β γ : M.den (Ty.pred1 .ind)} {R T : M.den (Ty.pred2 .ind .ind)} (c : Counterexample M α β γ R T)
include c
theorem Counterexample.false_73_88 [M.Alike] : ¬ M.holds (prop_73_88 α β γ β) := fun h =>
  have s := holds_sim c.signs c.classes c.sim
  (s α β).mp (M.holds_imp.mp h (M.holds_and.mpr ⟨M.holds_and.mpr ⟨M.holds_and.mpr ⟨(s α γ).mpr fun k => k ⟨R, c.first⟩, (s β β).mpr fun k => k ⟨T, c.second⟩⟩,
    (holds_sub _ _).mpr c.part⟩, (holds_sub _ _).mpr c.part'⟩)) fun ⟨ρ, h⟩ => c.none ρ h
theorem Counterexample.false_73_87 [M.Alike] : ¬ M.holds (prop_73_87 R T) := fun h =>
  (at_dom c.signs _ _).mp (M.holds_imp.mp h (M.holds_and.mpr ⟨M.holds_and.mpr ⟨M.holds_and.mpr ⟨mem_oneOne c.signs c.classes c.first, mem_oneOne c.signs c.classes c.second⟩,
      (at_cdom c.signs _ _).mpr fun k => k ⟨γ, c.first.cdom, (at_dom c.signs _ _).mpr fun k => k ⟨β, c.second.dom, (holds_sub _ _).mpr c.part⟩⟩⟩,
      (at_cdom c.signs _ _).mpr fun k => k ⟨β, c.second.cdom, (at_dom c.signs _ _).mpr fun k => k ⟨α, c.first.dom, (holds_sub _ _).mpr c.part'⟩⟩⟩))
    fun ⟨_, hα, h⟩ => (at_dom c.signs _ _).mp h fun ⟨_, hβ, h⟩ => (holds_sim c.signs c.classes c.sim _ _).mp h fun ⟨ρ, h⟩ =>
      c.none ρ (h.of (fun x => (hα x).trans (c.first.dom x).symm) fun x => (hβ x).trans (c.second.dom x).symm)
theorem Counterexample.false_73_85 [M.Alike] : ¬ M.holds (prop_73_85 R β) := fun h =>
  (at_dom c.signs _ _).mp (M.holds_and.mp (M.holds_imp.mp h (M.holds_and.mpr ⟨M.holds_and.mpr ⟨mem_oneOne c.signs c.classes c.first,
      (at_cdom c.signs _ _).mpr fun k => k ⟨γ, c.first.cdom, (holds_sub _ _).mpr c.part⟩⟩,
      (at_dom c.signs _ _).mpr fun k => k ⟨α, c.first.dom, (holds_sub _ _).mpr c.part'⟩⟩))).2
    fun ⟨_, hα, h⟩ => (holds_sim c.signs c.classes c.sim _ _).mp h fun ⟨ρ, h⟩ => c.none' ρ (h.of (fun _ => Iff.rfl) fun x => (hα x).trans (c.first.dom x).symm)
theorem Counterexample.false_written : ¬ M.holds (written_73_88 R T α β γ β) := fun h =>
  have k := holds_correlates c.signs.ident
  M.holds_ex.mp (M.holds_imp.mp h (M.holds_and.mpr ⟨M.holds_and.mpr ⟨M.holds_and.mpr ⟨(k _ _ _).mpr c.first, (k _ _ _).mpr c.second⟩,
    fun x => M.holds_imp.mpr (c.part x)⟩, fun x => M.holds_imp.mpr (c.part' x)⟩)) fun ⟨ρ, h⟩ => c.none ρ ((k _ _ _).mp h)
end
end PStruct

namespace Rows
variable {r : Reading}
/-! ## The classes and the relations -/
/-- x has it to the next individual in its row. -/
def nextRel : den r (Ty.pred2 .ind .ind) := ⟨fun x y => (y : Pt) = next x, fun _ => fun c => c ⟨1, fun p _ x x' y y' h h' => by
  rw [h.2, h'.2]
  exact not_congr (not_congr (next_even h'.1))⟩⟩
theorem not_b0 {n p : Nat} (hp : 1 ≤ p) {x y : Pt} (h : Moved n p x y) : x ≠ .b 0 ↔ y ≠ .b 0 := not_congr (moved_eq (d := .b 0) hp h)
/-- identity, between individuals other than b₀ -/
def sameRel : den r (Ty.pred2 .ind .ind) := ⟨fun x y => (x : Pt) = y ∧ (x : Pt) ≠ .b 0, fun _ => fun c => c ⟨1, fun p hp x x' y y' h h' => not_congr (not_congr (and_congr (by
  rw [h.2, h'.2]
  exact cut_eq) (not_b0 hp h)))⟩⟩
/-- all the individuals; -/
def all : den r (Ty.pred1 .ind) := ⟨fun _ => True, fun _ c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩⟩
/-- all but b₀; -/
def most : den r (Ty.pred1 .ind) := ⟨fun x => (x : Pt) ≠ .b 0, fun _ c => c ⟨1, fun _ hp _ _ h => not_congr (not_congr (not_b0 hp h))⟩⟩
/-- all but a₀ and b₀ -/
def later : den r (Ty.pred1 .ind) := ⟨fun x => ht x ≠ 0, fun _ c => c ⟨0, fun p _ x _ h => not_congr (not_congr (not_congr (iff_of_eq (congrArg (· = 0) ((congrArg ht h.2).trans (ht_cut p x)).symm))))⟩⟩
theorem mem_all (x : Pt) : PStruct.Mem (M := struct r) all x := fun c => c trivial
/-- The relation to the next one correlates all individuals with all but a₀ and b₀; -/
theorem corr_next : PStruct.Corr (M := struct r) nextRel all later := ⟨next_correlates.left, next_correlates.right, next_correlates.dom, next_correlates.cdom⟩
/-- and identity correlates all but b₀ with themselves. -/
theorem corr_same : PStruct.Corr (M := struct r) sameRel most most := ⟨same_correlates.left, same_correlates.right, same_correlates.dom, same_correlates.cdom⟩
theorem later_most (x : Pt) (h : PStruct.Mem (M := struct r) later x) : PStruct.Mem (M := struct r) most x := fun c => h fun h => c fun e => h (e ▸ rfl)
theorem even_rel (ρ : den r (Ty.pred2 .ind .ind)) : Even2 fun x y : Pt => PStruct.Rel (M := struct r) ρ x y :=
  fun c => prop2 ρ fun ⟨n, k⟩ => c ⟨n, fun p hp x y hx hy => k p hp x (cut p x) y (cut p y) ⟨hx, rfl⟩ ⟨hy, rfl⟩⟩
/-- No predicative relation correlates all the individuals with all but b₀, in either direction. -/
theorem no_correlation (ρ : den r (Ty.pred2 .ind .ind)) : ¬ PStruct.Corr (M := struct r) ρ all most := fun h => not_correlates (even_rel ρ) ⟨h.left, h.right, h.dom, h.cdom⟩
theorem no_correlation' (ρ : den r (Ty.pred2 .ind .ind)) : ¬ PStruct.Corr (M := struct r) ρ most all := fun h => not_correlates' (even_rel ρ) ⟨h.left, h.right, h.dom, h.cdom⟩

/-! ## The propositions are false there -/
theorem counterexample : PStruct.Counterexample (struct r) all most later nextRel sameRel :=
  ⟨signs, classes, given_sim, corr_next, corr_same, later_most, fun x _ => mem_all x, no_correlation, no_correlation'⟩
end Rows

/-! ## What is not a theorem -/
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualsOnly r (Sf V))
include hS
/-- ✱73·88, the Schröder-Bernstein theorem, is not a theorem for predicative classes of individuals. -/
theorem fails_73_88 : ¬ ∀ (V : Ty → Type) (α β γ δ : V (Ty.pred1 .ind)), QThm (Sf V) (prop_73_88 α β γ δ) := fun h =>
  (Rows.counterexample (r := r)).false_73_88 (Rows.sound (hS _) (h (Rows.den r) Rows.all Rows.most Rows.later Rows.most))
/-- Neither is ✱73·87, -/
theorem fails_73_87 : ¬ ∀ (V : Ty → Type) (R T : V (Ty.pred2 .ind .ind)), QThm (Sf V) (prop_73_87 R T) := fun h =>
  (Rows.counterexample (r := r)).false_73_87 (Rows.sound (hS _) (h (Rows.den r) Rows.nextRel Rows.sameRel))
/-- nor ✱73·85, -/
theorem fails_73_85 : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)), QThm (Sf V) (prop_73_85 R β) := fun h =>
  (Rows.counterexample (r := r)).false_73_85 (Rows.sound (hS _) (h (Rows.den r) Rows.nextRel Rows.most))
/-- nor ✱73·88 with the correlations written out, which does not need that any sign be given. -/
theorem fails_written : ¬ ∀ (V : Ty → Type) (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)), QThm (Sf V) (written_73_88 R T α β γ δ) := fun h =>
  (Rows.counterexample (r := r)).false_written (Rows.sound (hS _) (h (Rows.den r) Rows.nextRel Rows.sameRel Rows.all Rows.most Rows.later Rows.most))
end

/-! ## The three readings -/
/-- The first reading: what is predicative is a matrix. -/
theorem first_reading : ¬ ∀ (V : Ty → Type) (α β γ δ : V (Ty.pred1 .ind)), QThm (sysMatrices (V := V)) (prop_73_88 α β γ δ) :=
  fails_73_88 .first _ fun _ => individualsOnly_matrices
/-- The second: for functions of individuals, a function whose apparent variables are individuals; for others, a matrix. -/
theorem second_reading : ¬ ∀ (V : Ty → Type) (α β γ δ : V (Ty.pred1 .ind)), QThm (sysOnIndividuals (V := V)) (prop_73_88 α β γ δ) :=
  fails_73_88 .first _ fun _ => individualsOnly_onIndividuals
/-- The third: a function whose apparent variables its arguments presuppose; and also where these may be of any order not above that of an argument. -/
theorem third_reading (w : Apparent) : ¬ ∀ (V : Ty → Type) (α β γ δ : V (Ty.pred1 .ind)), QThm (sysWithin (V := V) w) (prop_73_88 α β γ δ) :=
  fails_73_88 .second _ fun _ => individualsOnly_within w
end WithoutRed
end PM

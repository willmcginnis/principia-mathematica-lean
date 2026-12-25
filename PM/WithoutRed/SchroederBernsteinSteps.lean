import PM.WithoutRed.SchroederBernstein
/-!
  The steps of PM's proof of the Schröder-Bernstein theorem, without the axioms of reducibility (docs/SCHROEDER_BERNSTEIN.md).

  PM's hypothesis in ✱73·8 to ✱73·841 is ᗡ‘R ⊂ β . β ⊂ D‘R . κ = α̂(α ⊂ D‘R . β − ᗡ‘R ⊂ α . R̆‘‘α ⊂ α). In the structure of PM/WithoutRed/Rows.lean let R be the relation of each individual to the
  next one of its row, and β all individuals but b₀. Then β − ᗡ‘R consists of a₀, and κ is the class of the predicative classes that have a₀ for a member, and the next individual with each member. What is common to
  all of them is a₀, a₁, a₂, … (`holds_product`). No predicative function is true of these alone, for far enough out it does not tell the rows apart; so p‘κ is not given (`product_not_given`), and
  every proposition fails that says, of this p‘κ, that something is a member of it or that it is identical with something. These are ✱73·801, ✱73·81, ✱73·82, ✱73·83 and ✱73·84; and ✱73·841 fails because
  ✱73·85 does (`fails_73_801` and so on).

  This is so because p‘κ has no predicative function, not because the steps are wrong. Let κ be written out, and p‘κ be replaced by the function that defines it (`Common`), and let two classes be identical if they have
  the same members. Then ✱73·801, ✱73·81, ✱73·82, ✱73·83 and ✱73·84 are true in the structure, for any predicative R and β with ᗡ‘R ⊂ β . β ⊂ D‘R (`written_steps`).
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)

/-! ## The propositions -/
section
variable {V : Ty → Type} {S : Sys V}
local notation "I" => Arg.ind Ty.ind
local notation "K" => Arg.cls I
local notation "L" => Arg.rel I I
variable (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))) (x : V .ind)
/-- "Hp ✱73·8" for predicative letters -/
@[reducible] def hyp_73_8 : QF V := symHpChains (Arg.app L R) (Arg.app K β) (Arg.app (.cls K) κ)
@[reducible] def prop_73_801 : QF V := imp (hyp_73_8 R β κ) (symDesc (ᗡₖ ʻₖ Arg.app L R) fun γ => (Arg.app K β) −ₖ γ ⊂ₖ pʻ(Arg.app (.cls K) κ))
@[reducible] def prop_73_81 : QF V := imp (hyp_73_8 R β κ) (pʻ(Arg.app (.cls K) κ) ∈ₖ Arg.app (.cls K) κ)
@[reducible] def prop_73_82 : QF V := imp (QF.and (hyp_73_8 R β κ) (symDesc (ᗡₖ ʻₖ Arg.app L R) fun γ => Arg.app I x ∼∈ₖ ((Arg.app K β) −ₖ γ) ∪ₖ (Arg.app L R)̆ₖ ʻʻₖ pʻ(Arg.app (.cls K) κ)))
  (QF.and (symDesc (ιₖ ʻₖ Arg.app I x) fun γ => (pʻ(Arg.app (.cls K) κ)) −ₖ γ =ₖ pʻ(Arg.app (.cls K) κ)) (Arg.app I x ∼∈ₖ pʻ(Arg.app (.cls K) κ)))
@[reducible] def prop_73_83 : QF V := imp (hyp_73_8 R β κ) (QF.and (symDesc (ᗡₖ ʻₖ Arg.app L R) fun γ => (pʻ(Arg.app (.cls K) κ)) −ₖ ((Arg.app K β) −ₖ γ) =ₖ (Arg.app L R)̆ₖ ʻʻₖ pʻ(Arg.app (.cls K) κ))
  (symDesc (ᗡₖ ʻₖ Arg.app L R) fun γ => pʻ(Arg.app (.cls K) κ) =ₖ ((Arg.app K β) −ₖ γ) ∪ₖ (Arg.app L R)̆ₖ ʻʻₖ pʻ(Arg.app (.cls K) κ)))
@[reducible] def prop_73_84 : QF V := imp (hyp_73_8 R β κ) (symDesc (ᗡₖ ʻₖ Arg.app L R) fun γ => Arg.app K β =ₖ pʻ(Arg.app (.cls K) κ) ∪ₖ (γ −ₖ (Arg.app L R)̆ₖ ʻʻₖ pʻ(Arg.app (.cls K) κ)))
@[reducible] def prop_73_841 : QF V := imp (QF.and (hyp_73_8 R β κ) (Arg.app L R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
  (QF.and (symDesc (ᗡₖ ʻₖ Arg.app L R) fun γ => symHolds (Arg.app K β) 𝐬𝐦ₖ γ) (symDesc (𝐃ₖ ʻₖ Arg.app L R) fun γ => symHolds (Arg.app K β) 𝐬𝐦ₖ γ))
/-- With the axioms they are the theorems of PM/Star73.lean. -/
theorem with_axiom_73_801 [Reducibility S] : QThm S (prop_73_801 R β κ) := q73_801 _ _ _
theorem with_axiom_73_81 [Reducibility S] : QThm S (prop_73_81 R β κ) := q73_81 _ _ _
theorem with_axiom_73_82 [Reducibility S] : QThm S (prop_73_82 R β κ x) := q73_82 _ _ _ ((Arg.isKind I).red_p x)
theorem with_axiom_73_83 [Reducibility S] : QThm S (prop_73_83 R β κ) := q73_83 _ _ _
theorem with_axiom_73_84 [Reducibility S] : QThm S (prop_73_84 R β κ) := q73_84 _ ((Arg.isKind (.cls I)).red_p β) _
theorem with_axiom_73_841 [Reducibility S] : QThm S (prop_73_841 R β κ) := q73_841 _ ((Arg.isKind (.cls I)).red_p β) _
end

namespace Rows
open PStruct (Given given_app eq_app holds_mem mem_app mem_of_given rel_app rel_of_given Mem Rel I K L IsDom IsCdom at_dom at_cdom holds_sub)
variable {r : Reading}
/-! ## The class κ and what is common to its members -/
/-- what a formula without other apparent variables than individuals defines is given -/
theorem given_fi (X : Sym (den r) K) (ψ : den r .ind → QF (den r)) (h : Fi r 1 fun v => ψ v.1) (e : ∀ x, holds (X x) ↔ holds (ψ x)) : ∃ φ, Given (M := struct r) K X φ :=
  ⟨⟨fun x : Pt => holds (ψ x), fun _ => inv_one (fi_firm h)⟩, fun x => (e x).trans ⟨fun h c => c h, (struct r).stable _⟩⟩
theorem holds_compl (γ : den r (Ty.pred1 .ind)) (x : Pt) : holds (symMem (k := I) x (symCompl (Arg.app K γ))) ↔ ¬ Mem (M := struct r) γ x :=
  have ⟨_, g⟩ := given_fi (symCompl (Arg.app K γ)) (fun x => .neg (.app1 γ x)) (.neg (.app1 γ .z)) fun x => not_congr (mem_app (M := struct r) γ x)
  (mem_of_given (k := I) (χ := x) g rfl).trans (not_congr (mem_app (M := struct r) γ x))
theorem holds_less (β γ : den r (Ty.pred1 .ind)) (x : Pt) : holds (symMem (k := I) x ((Arg.app K β) −ₖ Arg.app K γ)) ↔ Mem (M := struct r) β x ∧ ¬ Mem (M := struct r) γ x :=
  have v (x : Pt) : holds (((Arg.app K β) −ₖ Arg.app K γ) x) ↔ Mem (M := struct r) β x ∧ ¬ Mem (M := struct r) γ x := (struct r).holds_and.trans (and_congr (mem_app (M := struct r) β x) (holds_compl γ x))
  have ⟨_, g⟩ := given_fi ((Arg.app K β) −ₖ Arg.app K γ) (fun x => QF.and (.app1 β x) (.neg (.app1 γ x))) (.neg (.or (.neg (.app1 β .z)) (.neg (.neg (.app1 γ .z)))))
    fun x => (v x).trans (show holds (QF.and (.app1 β x) (.neg (.app1 γ x))) ↔ Mem (M := struct r) β x ∧ ¬ Mem (M := struct r) γ x from (struct r).holds_and).symm
  (mem_of_given (k := I) (χ := x) g rfl).trans (v x)
theorem holds_turn (R : den r (Ty.pred2 .ind .ind)) (φ : den r (Ty.pred1 .ind)) (x : Pt) :
    holds (symMem (k := I) x ((Arg.app L R)̆ₖ ʻʻₖ Arg.app K φ)) ↔ ¬¬ ∃ y : Pt, Mem (M := struct r) φ y ∧ Rel (M := struct r) R y x :=
  have c : Given (M := struct r) L (Arg.app L R)̆ₖ ⟨fun x y => holds (.app2 R y x), fun _ => inv_two (ψ := fun x y => .app2 R y x) (fi_firm (.app2 R (.s .z) .z))⟩ :=
    fun x y => (rel_app (M := struct r) R y x).trans ⟨fun h c => c h, (struct r).stable _⟩
  have v (x : Pt) : holds (((Arg.app L R)̆ₖ ʻʻₖ Arg.app K φ) x) ↔ ¬¬ ∃ y : Pt, Mem (M := struct r) φ y ∧ Rel (M := struct r) R y x :=
    (struct r).holds_ex.trans (not_congr (not_congr (exists_congr fun y => (struct r).holds_and.trans (and_congr (mem_app (M := struct r) φ y)
      ((rel_of_given (k := I) (l := I) (χ := x) (η := y) c rfl rfl).trans (rel_app (M := struct r) R y x))))))
  have ⟨_, g⟩ := given_fi ((Arg.app L R)̆ₖ ʻʻₖ Arg.app K φ) (fun x => ex fun y => QF.and (.app1 φ y) (.app2 R y x)) (.neg (.all (.neg (.neg (.or (.neg (.app1 φ .z)) (.neg (.app2 R .z (.s .z))))))))
    fun x => (v x).trans (show holds (ex fun y => QF.and (.app1 φ y) (.app2 R y x)) ↔ ¬¬ ∃ y : Pt, Mem (M := struct r) φ y ∧ Rel (M := struct r) R y x from
      (struct r).holds_ex.trans (not_congr (not_congr (exists_congr fun _ => (struct r).holds_and)))).symm
  (mem_of_given (k := I) (χ := x) g rfl).trans (v x)
/-- a₀ is in φ, and with each member the next individual. -/
def Chained (φ : den r (Ty.pred1 .ind)) : Prop := Mem (M := struct r) φ (.a 0 : Pt) ∧ ∀ x : Pt, Mem (M := struct r) φ x → Mem (M := struct r) φ (next x)
theorem holds_chains (φ : den r (Ty.pred1 .ind)) : holds (symChains (Arg.app L nextRel) (Arg.app K most) (Arg.app K φ)) ↔ Chained φ :=
  have one : holds (symDesc (𝐃ₖ ʻₖ Arg.app L nextRel) fun γ => Arg.app K φ ⊂ₖ γ) := (at_dom signs _ _).mpr fun c => c ⟨all, corr_next.dom, (holds_sub _ _).mpr fun x _ => mem_all x⟩
  have in_later {γ : den r (Ty.pred1 .ind)} (h : IsCdom (M := struct r) nextRel γ) (x : Pt) : Mem (M := struct r) γ x ↔ Mem (M := struct r) later x := (h x).trans (corr_next.cdom x).symm
  have two : holds (symDesc (ᗡₖ ʻₖ Arg.app L nextRel) fun γ => (Arg.app K most) −ₖ γ ⊂ₖ Arg.app K φ) ↔ Mem (M := struct r) φ (.a 0 : Pt) := (at_cdom signs _ _).trans
    ⟨fun h c => h fun ⟨γ, i, h⟩ => (mem_app (M := struct r) φ (.a 0 : Pt)).mp ((struct r).holds_imp.mp (h (.a 0 : Pt)) ((holds_less most γ (.a 0)).mpr
        ⟨fun c => c nofun, fun h => (in_later i (.a 0)).mp h fun h => h rfl⟩)) c,
     fun h c => c ⟨later, corr_next.cdom, fun x => (struct r).holds_imp.mpr fun i => (mem_app (M := struct r) φ x).mpr (match x, (holds_less most later x).mp i with
      | .a 0, _ => h
      | .b 0, i => (i.1 fun h => h rfl).elim
      | .a (_ + 1), i => (i.2 fun c => c nofun).elim
      | .b (_ + 1), i => (i.2 fun c => c nofun).elim)⟩⟩
  have three : holds ((Arg.app L nextRel)̆ₖ ʻʻₖ Arg.app K φ ⊂ₖ Arg.app K φ) ↔ ∀ x : Pt, Mem (M := struct r) φ x → Mem (M := struct r) φ (next x) :=
    ⟨fun h x i => (mem_app (M := struct r) φ (next x)).mp ((struct r).holds_imp.mp (h (next x)) ((holds_turn nextRel φ (next x)).mpr fun c => c ⟨x, i, fun c => c rfl⟩)),
     fun h x => (struct r).holds_imp.mpr fun i => (mem_app (M := struct r) φ x).mpr fun c => (holds_turn nextRel φ x).mp i fun ⟨y, m, e⟩ => e fun e => h y m (e ▸ c)⟩
  (struct r).holds_and.trans (Iff.trans (and_congr (struct r).holds_and Iff.rfl) ⟨fun h => ⟨two.mp h.1.2, three.mp h.2⟩, fun h => ⟨⟨one, two.mpr h.1⟩, three.mpr h.2⟩⟩)
def chains : den r (Ty.pred1 (Ty.pred1 .ind)) := ⟨fun φ => Chained φ, fun _ => inv_fn _⟩
theorem given_chains : Given (M := struct r) (.cls K) (symChains (Arg.app L nextRel) (Arg.app K most)) chains :=
  have st {φ : den r (Ty.pred1 .ind)} : ¬¬ Chained φ → Chained φ := fun h => ⟨fun c => h fun h => h.1 c, fun x i c => h fun h => h.2 x i c⟩
  PStruct.given_cls fun θ _ h => (holds_chains θ).trans
    ⟨fun k c => c ⟨(h (.a 0 : Pt)).mp k.1, fun x i => (h (next x)).mp (k.2 x ((h x).mpr i))⟩, fun k => have k := st k; ⟨(h (.a 0 : Pt)).mpr k.1, fun x i => (h (next x)).mpr (k.2 x ((h x).mp i))⟩⟩
theorem mem_chains (φ : den r (Ty.pred1 .ind)) : holds (Arg.app K φ ∈ₖ Arg.app (.cls K) chains) ↔ Chained φ :=
  (mem_of_given (given_app (.cls K) chains) (given_app K φ)).trans ((given_chains φ).symm.trans (holds_chains φ))
/-- all the individuals but b₀, …, bₙ -/
def but (n : Nat) : den r (Ty.pred1 .ind) := ⟨fun x => ∀ m, m ≤ n → (x : Pt) ≠ .b m, fun _ c => c ⟨n + 1, fun _ hp _ _ h => not_congr (not_congr (forall_congr' fun _ =>
  forall_congr' fun hm => not_congr (moved_eq (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hm) hp) h)))⟩⟩
theorem chained_but (n : Nat) : Chained (r := r) (but n) := ⟨fun c => c fun _ _ => nofun, fun x h c => h fun h => c fun
  | 0, _, e => nomatch x, e
  | m + 1, hm, e => h m (Nat.le_of_succ_le hm) (next_inj (y := .b m) e)⟩
/-- What is common to the members of κ: the individuals of the first row -/
theorem holds_product (x : Pt) : holds ((pʻ(Arg.app (.cls K) (chains (r := r)))) x) ↔ ∃ n, x = .a n := by
  constructor
  · intro h
    match x, h with
    | .a n, _ => exact ⟨n, rfl⟩
    | .b n, h => exact (((mem_app (M := struct r) (but n) (.b n : Pt)).mp ((struct r).holds_imp.mp (h (but n)) ((mem_chains _).mpr (chained_but n)))) fun h => h n (Nat.le_refl n) rfl).elim
  · intro ⟨n, e⟩ φ
    subst e
    exact (struct r).holds_imp.mpr fun h => (mem_app (M := struct r) φ (.a n : Pt)).mpr (by
      have ⟨h, k⟩ := (mem_chains φ).mp h
      induction n with
      | zero => exact h
      | succ n ih => exact k _ ih)
/-- No predicative function is true of these alone. -/
theorem product_not_given (ψ : den r (Ty.pred1 .ind)) : ¬ Given (M := struct r) K (pʻ(Arg.app (.cls K) chains)) ψ := fun h => prop1 ψ fun ⟨n, k⟩ =>
  have a : Mem (M := struct r) ψ (.a (n + n) : Pt) := (h (.a (n + n) : Pt)).mp ((holds_product _).mpr ⟨_, rfl⟩)
  have b := (k n (Nat.le_refl n) (.a (n + n)) (.b (n + n)) ⟨.inr (Nat.le_refl _), (cut_ge (x := .a (n + n)) (Nat.le_add_right n n)).symm⟩).mp a
  have ⟨_, e⟩ := (holds_product _).mp ((h (.b (n + n) : Pt)).mpr b)
  nomatch e
theorem nothing_in (x : Pt) : ¬ holds (symMem (k := I) x (pʻ(Arg.app (.cls K) (chains (r := r))))) := fun h => holds_mem.mp h fun ⟨φ, _, g, _⟩ => product_not_given φ g

/-! ## The propositions are false there -/
theorem holds_hyp : holds (hyp_73_8 (V := den r) nextRel most chains) := (struct r).holds_and.mpr ⟨(struct r).holds_and.mpr
  ⟨(at_cdom signs _ _).mpr fun c => c ⟨later, corr_next.cdom, (holds_sub _ _).mpr later_most⟩, (at_dom signs _ _).mpr fun c => c ⟨all, corr_next.dom, (holds_sub _ _).mpr fun x _ => mem_all x⟩⟩,
  eq_app.mpr given_chains⟩
theorem a0_not {γ : den r (Ty.pred1 .ind)} (h : IsCdom (M := struct r) nextRel γ) : ¬ Mem (M := struct r) γ (.a 0 : Pt) := fun k => (corr_next.cdom _).mpr ((h (.a 0 : Pt)).mp k) fun h => h rfl
theorem false_73_801 : ¬ holds (prop_73_801 (V := den r) nextRel most chains) := fun h => (at_cdom signs _ _).mp ((struct r).holds_imp.mp h holds_hyp) fun ⟨γ, i, h⟩ =>
  nothing_in _ ((struct r).holds_imp.mp (h (.a 0 : Pt)) ((holds_less most γ (.a 0)).mpr ⟨fun c => c nofun, a0_not i⟩))
theorem false_73_81 : ¬ holds (prop_73_81 (V := den r) nextRel most chains) := fun h => holds_mem.mp ((struct r).holds_imp.mp h holds_hyp) fun ⟨_, χ, _, g, _⟩ => product_not_given χ g
theorem no_eqL {X : Sym (den r) K} : ¬ holds (pʻ(Arg.app (.cls K) chains) =ₖ X) := fun h => (PStruct.holds_symEq .cls).mp h fun ⟨φ, g, _⟩ => product_not_given φ g
theorem no_eqR {X : Sym (den r) K} : ¬ holds (X =ₖ pʻ(Arg.app (.cls K) chains)) := fun h => (PStruct.holds_symEq .cls).mp h fun ⟨φ, _, g⟩ => product_not_given φ g
theorem false_73_82 : ¬ holds (prop_73_82 (V := den r) nextRel most chains (.b 1 : Pt)) := fun h =>
  (struct r).holds_ex.mp ((struct r).holds_and.mp ((struct r).holds_imp.mp h ((struct r).holds_and.mpr ⟨holds_hyp, (at_cdom signs _ _).mpr fun c => c ⟨later, corr_next.cdom, fun m =>
    holds_mem.mp m fun ⟨_, χ, _, (e : (.b 1 : Pt) = χ), m⟩ => m ⟨fun m => ((holds_less most later χ).mp m).2 (e ▸ fun c => c nofun),
      fun m => holds_mem.mp m fun ⟨_, _, _, _, m⟩ => (struct r).holds_ex.mp m fun ⟨y, m⟩ => nothing_in y ((struct r).holds_and.mp m).1⟩⟩⟩))).1
    fun ⟨_, h⟩ => no_eqR ((struct r).holds_and.mp h).2
theorem false_73_83 : ¬ holds (prop_73_83 (V := den r) nextRel most chains) := fun h => (at_cdom signs _ _).mp ((struct r).holds_and.mp ((struct r).holds_imp.mp h holds_hyp)).2 fun ⟨_, _, h⟩ => no_eqL h
theorem false_73_84 : ¬ holds (prop_73_84 (V := den r) nextRel most chains) := fun h => (at_cdom signs _ _).mp ((struct r).holds_imp.mp h holds_hyp) fun ⟨γ, i, h⟩ =>
  (eq_app.mp h (.a 0 : Pt)).mpr (show holds (Arg.app K most (.a 0 : Pt)) from fun c => c nofun) ⟨nothing_in _, fun m => holds_mem.mp m fun ⟨_, χ, _, (e : (.a 0 : Pt) = χ), m⟩ =>
    a0_not i (e ▸ (mem_app (M := struct r) γ χ).mp ((struct r).holds_and.mp m).1)⟩
theorem false_73_841 : ¬ holds (prop_73_841 (V := den r) nextRel most chains) := fun h =>
  (at_dom signs _ _).mp ((struct r).holds_and.mp ((struct r).holds_imp.mp h ((struct r).holds_and.mpr ⟨holds_hyp, PStruct.mem_oneOne signs classes corr_next⟩))).2
    fun ⟨_, hα, h⟩ => (sim _ _).mp h fun ⟨ρ, h⟩ => no_correlation' ρ (h.of (fun _ => Iff.rfl) fun x => (hα x).trans (corr_next.dom x).symm)

/-! ## Five of them written out are true -/
/-- What `φ ∈ κ` comes to in ✱73·8 for predicative R and β: φ ⊂ D‘R . β − ᗡ‘R ⊂ φ . R̆‘‘φ ⊂ φ -/
structure InKappa (R : den r (Ty.pred2 .ind .ind)) (β φ : den r (Ty.pred1 .ind)) : Prop where
  dom : ∀ x, Mem (M := struct r) φ x → ¬¬ ∃ y, Rel (M := struct r) R x y
  first : ∀ x, Mem (M := struct r) β x → (¬ ∃ y, Rel (M := struct r) R y x) → Mem (M := struct r) φ x
  next : ∀ x y, Mem (M := struct r) φ x → Rel (M := struct r) R x y → Mem (M := struct r) φ y
/-- What the function by which ✱40·01 defines p‘κ says of x -/
def Common (R : den r (Ty.pred2 .ind .ind)) (β : den r (Ty.pred1 .ind)) (x : Pt) : Prop := ∀ φ, InKappa R β φ → Mem (M := struct r) φ x
section
variable {R : den r (Ty.pred2 .ind .ind)} {β : den r (Ty.pred1 .ind)}
theorem Common.stable {x : Pt} (h : ¬¬ Common R β x) : Common R β x := fun φ k c => h fun h => h φ k c
theorem Common.next {x y : Pt} (h : Common R β x) (k : Rel (M := struct r) R x y) : Common R β y := fun φ i => i.next x y (h φ i) k
/-- D‘R is a member of κ. -/
theorem kappa_dom (hc : ∀ y, (∃ x, Rel (M := struct r) R x y) → Mem (M := struct r) β y) (hd : ∀ x, Mem (M := struct r) β x → ¬¬ ∃ y, Rel (M := struct r) R x y) :
    ∃ μ, InKappa R β μ :=
  ⟨⟨fun x => holds (ex fun y => .app2 R x y), fun _ => inv_one (ψ := fun x => ex fun y => .app2 R x y) (fi_firm (.neg (.all (.neg (.app2 R (.s .z) .z)))))⟩,
    fun _ h c => h fun h => (struct r).holds_ex.mp h c, fun x h _ c => c ((struct r).holds_ex.mpr (hd x h)),
    fun x y _ k c => c ((struct r).holds_ex.mpr (hd y (hc y ⟨x, k⟩)))⟩
/-- Of a member μ of κ there is a part, a member too, that z belongs to only if z is common to all members. -/
theorem kappa_at {μ : den r (Ty.pred1 .ind)} (h : InKappa R β μ) (z : Pt) :
    ¬¬ ∃ ν, InKappa R β ν ∧ (∀ x, Mem (M := struct r) ν x → Mem (M := struct r) μ x) ∧ (Mem (M := struct r) ν z → Common R β z) := fun c =>
  c ⟨μ, h, fun _ => id, fun _ φ k n =>
    have e {x : Pt} : ¬¬ holds (QF.and (QF.app1 μ x) (QF.app1 φ x)) ↔ Mem (M := struct r) μ x ∧ Mem (M := struct r) φ x :=
      ⟨fun h => ⟨fun c => h fun h => ((struct r).holds_and.mp h).1 c, fun c => h fun h => ((struct r).holds_and.mp h).2 c⟩, fun h c => c ((struct r).holds_and.mpr h)⟩
    c ⟨⟨fun x => holds (QF.and (.app1 μ x) (.app1 φ x)), fun _ =>
      inv_one (ψ := fun x => QF.and (.app1 μ x) (.app1 φ x)) (fi_firm (.neg (.or (.neg (.app1 μ .z)) (.neg (.app1 φ .z)))))⟩,
    ⟨fun x i => h.dom x (e.mp i).1, fun x i j => e.mpr ⟨h.first x i j, k.first x i j⟩, fun x y i j => e.mpr ⟨h.next x y (e.mp i).1 j, k.next x y (e.mp i).2 j⟩⟩,
    fun _ i => (e.mp i).1, fun i => ((e.mp i).2 n).elim⟩⟩
/-- So some member of κ has, among the individuals with a number below N, only those that are common to all. -/
theorem kappa_below (hc : ∀ y, (∃ x, Rel (M := struct r) R x y) → Mem (M := struct r) β y) (hd : ∀ x, Mem (M := struct r) β x → ¬¬ ∃ y, Rel (M := struct r) R x y) :
    ∀ N, ¬¬ ∃ μ, InKappa R β μ ∧ ∀ z : Pt, ht z < N → Mem (M := struct r) μ z → Common R β z
  | 0 => fun c => have ⟨μ, h⟩ := kappa_dom hc hd; c ⟨μ, h, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | N + 1 => fun c => kappa_below hc hd N fun ⟨_, h, k⟩ => kappa_at h (.a N) fun ⟨_, h', s, a⟩ => kappa_at h' (.b N) fun ⟨ν, h'', s', b⟩ =>
    c ⟨ν, h'', fun z hz m => match Nat.lt_or_ge (ht z) N with
      | .inl l => k z l (s z (s' z m))
      | .inr l => match z, Nat.le_antisymm (Nat.le_of_lt_succ hz) l, m with
        | .a _, rfl, m => a (s' _ m)
        | .b _, rfl, m => b m⟩
/-- If xRy, and x is far enough out, the other individual with the number of x has R to y or to the other with the number of y. -/
theorem rel_other {n : Nat} (h : ∀ p, n ≤ p → ∀ x x' y y', Moved n p x x' → Moved n p y y' → (Rel (M := struct r) R x y ↔ Rel (M := struct r) R x' y')) {x y : Pt}
    (hx : n + n + n ≤ ht x) (k : Rel (M := struct r) R x y) : Rel (M := struct r) R (other x) y ∨ Rel (M := struct r) R (other x) (other y) :=
  match Nat.lt_or_ge (ht y) (n + n) with
  | .inl l => .inl ((h (n + n) (Nat.le_add_right _ _) x _ y _ ⟨.inr hx, (cut_ge (Nat.le_trans (Nat.le_add_right _ _) hx)).symm⟩ (.self l)).mp k)
  | .inr l => have hx' : n + n ≤ ht x := Nat.le_trans (Nat.le_add_right _ _) hx
    .inr ((h n (Nat.le_refl _) x _ y _ ⟨.inr hx', (cut_ge (Nat.le_trans (Nat.le_add_right _ _) hx')).symm⟩ ⟨.inr l, (cut_ge (Nat.le_trans (Nat.le_add_right _ _) l)).symm⟩).mp k)
/-- "x or the other individual with its number" does not change under the exchange. -/
theorem either_row {P : Pt → Prop} (p : Nat) (x : Pt) : (P x ∨ P (other x)) ↔ (P (cut p x) ∨ P (other (cut p x))) := match Nat.lt_or_ge (ht x) p with
  | .inl l => (cut_lt l).symm ▸ Iff.rfl
  | .inr l => (cut_ge l).symm ▸ (other_other x).symm ▸ ⟨Or.symm, Or.symm⟩
/-- ✱73·82: what is neither in β − ᗡ‘R nor in R̆‘‘p‘κ is not common to all the members of κ. PM takes x away from p‘κ. Here it is taken away from a member μ of κ that has, up to a great number,
    only what is common to all, and of what is further out only what is common to all or has in the other row something that is. That is a predicative class, although p‘κ need not be one. -/
theorem written_82 (hc : ∀ y, (∃ x, Rel (M := struct r) R x y) → Mem (M := struct r) β y) (hd : ∀ x, Mem (M := struct r) β x → ¬¬ ∃ y, Rel (M := struct r) R x y) {x : Pt}
    (he : ¬ (Mem (M := struct r) β x ∧ ¬ ∃ y, Rel (M := struct r) R y x)) (hr : ¬ ∃ y, Common R β y ∧ Rel (M := struct r) R y x) : ¬ Common R β x := fun hx =>
  prop2 R fun ⟨n, h⟩ => kappa_below hc hd (n + n + n + (ht x + 1 + n)) fun ⟨μ, m, low⟩ =>
    have far {z : Pt} (hz : n + n + n + (ht x + 1 + n) ≤ ht z) (k : Rel (M := struct r) R z x) : Rel (M := struct r) R (other z) x :=
      have hz' : n + (ht x + 1) + n ≤ ht z := Nat.le_trans (by rw [Nat.add_assoc n]; exact Nat.add_le_add_right (Nat.le_add_left n (n + n)) _) hz
      (h (n + (ht x + 1)) (Nat.le_add_right _ _) z _ x _ ⟨.inr hz', (cut_ge (Nat.le_trans (Nat.le_add_right _ _) hz')).symm⟩ (.self (Nat.le_add_left _ _))).mp k
    let ν : den r (Ty.pred1 .ind) := ⟨fun z : Pt => Mem (M := struct r) μ z ∧ (¬¬ (Common R β z ∨ Common R β (other z))) ∧ z ≠ x, fun _ c => prop1 μ fun ⟨m, k⟩ => c ⟨m + (ht x + 1), fun p hp u v i =>
      have hm := k p (Nat.le_trans (Nat.le_add_right _ _) hp) u v (i.less (Nat.le_add_right _ _))
      not_congr (not_congr (and_congr hm (and_congr (not_congr (not_congr (i.2 ▸ either_row p u))) (not_congr (moved_eq (Nat.le_trans (Nat.le_add_left _ _) hp) i)))))⟩⟩
    have out {z : Pt} (i : ¬¬ (Mem (M := struct r) μ z ∧ (¬¬ (Common R β z ∨ Common R β (other z))) ∧ z ≠ x)) (k : Rel (M := struct r) R z x) : False := i fun ⟨a, b, _⟩ => b fun
      | .inl b => hr ⟨z, b, k⟩
      | .inr b => match Nat.lt_or_ge (ht z) (n + n + n + (ht x + 1 + n)) with
        | .inl l => hr ⟨z, low z l a, k⟩
        | .inr l => hr ⟨_, b, far l k⟩
    have hν : InKappa R β ν := ⟨fun z i c => i fun i => m.dom z i.1 c,
      fun z i j c => c ⟨m.first z i j, fun c => c (.inl fun φ k => k.first z i j), fun e => he ⟨e ▸ i, e ▸ j⟩⟩,
      fun z w i k c => i fun ⟨a, b, _⟩ => b fun b => c ⟨m.next z w a k,
        match b with
        | .inl b => fun c => c (.inl (b.next k))
        | .inr b => match Nat.lt_or_ge (ht z) (n + n + n + (ht x + 1 + n)) with
          | .inl l => fun c => c (.inl ((low z l a).next k))
          | .inr l => fun c => c ((rel_other h (Nat.le_trans (Nat.le_add_right _ _) l) k).imp b.next b.next),
        fun e => out i (e ▸ k)⟩⟩
    hx ν hν fun i => i.2.2 rfl
/-- ✱73·801·81·82·83·84 are true for any predicative R and β with ᗡ‘R ⊂ β . β ⊂ D‘R, if they are written out: `Common R β x` for x ∈ p‘κ, and "the same members" for the identity of classes. -/
theorem written_steps (hc : ∀ y, (∃ x, Rel (M := struct r) R x y) → Mem (M := struct r) β y) (hd : ∀ x, Mem (M := struct r) β x → ¬¬ ∃ y, Rel (M := struct r) R x y) :
    let E (x : Pt) := Mem (M := struct r) β x ∧ ¬ ∃ y, Rel (M := struct r) R y x
    let N (x : Pt) := ¬¬ ∃ y, Common R β y ∧ Rel (M := struct r) R y x
    (∀ x, E x → Common R β x) ∧
    ((∀ x, Common R β x → ¬¬ ∃ y, Rel (M := struct r) R x y) ∧ (∀ x, E x → Common R β x) ∧ ∀ x y, Common R β x → Rel (M := struct r) R x y → Common R β y) ∧
    (∀ x, ¬ (E x ∨ N x) → (∀ z, Common R β z ∧ z ≠ x ↔ Common R β z) ∧ ¬ Common R β x) ∧
    ((∀ x, Common R β x ∧ ¬ E x ↔ N x) ∧ ∀ x, Common R β x ↔ ¬¬ (E x ∨ N x)) ∧
    ∀ x, Mem (M := struct r) β x ↔ ¬¬ (Common R β x ∨ (¬¬ ∃ y, Rel (M := struct r) R y x) ∧ ¬ N x) :=
  have ⟨_, d⟩ := kappa_dom hc hd
  have a (x : Pt) (h : Mem (M := struct r) β x ∧ ¬ ∃ y, Rel (M := struct r) R y x) : Common R β x := fun _ k => k.first x h.1 h.2
  have n {x : Pt} (h : ¬¬ ∃ y, Common R β y ∧ Rel (M := struct r) R y x) : Common R β x := Common.stable fun c => h fun ⟨_, i, k⟩ => c (i.next k)
  have o {x : Pt} (h : ¬ ((Mem (M := struct r) β x ∧ ¬ ∃ y, Rel (M := struct r) R y x) ∨ ¬¬ ∃ y, Common R β y ∧ Rel (M := struct r) R y x)) : ¬ Common R β x :=
    written_82 hc hd (fun k => h (.inl k)) fun k => h (.inr fun c => c k)
  have sub {x : Pt} (h : Common R β x) : ¬¬ ((Mem (M := struct r) β x ∧ ¬ ∃ y, Rel (M := struct r) R y x) ∨ ¬¬ ∃ y, Common R β y ∧ Rel (M := struct r) R y x) := fun c => o c h
  ⟨a, ⟨fun _ h => d.dom _ (h _ d), a, fun _ _ h k => h.next k⟩, fun _ h => ⟨fun _ => ⟨And.left, fun k => ⟨k, fun e => o h (e ▸ k)⟩⟩, o h⟩,
    ⟨fun _ => ⟨fun h c => sub h.1 fun | .inl i => h.2 i | .inr i => i c, fun h => ⟨n h, fun e => h fun ⟨y, _, k⟩ => e.2 ⟨y, k⟩⟩⟩,
      fun x => ⟨sub, fun h => Common.stable fun c => h fun | .inl i => c (a x i) | .inr i => c (n i)⟩⟩,
    fun x => ⟨fun h c => c (.inr ⟨fun k => c (.inl (a x ⟨h, k⟩)), fun i => c (.inl (n i))⟩),
      fun h c => h fun
        | .inl h => sub h fun | .inl i => i.1 c | .inr i => i fun ⟨y, _, k⟩ => hc x ⟨y, k⟩ c
        | .inr h => h.1 fun k => hc x k c⟩⟩
end
end Rows

/-! ## What is not a theorem -/
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualsOnly r (Sf V))
include hS
theorem fails_73_801 : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))), QThm (Sf V) (prop_73_801 R β κ) := fun h =>
  Rows.false_73_801 (r := r) (Rows.sound (hS _) (h _ _ _ _))
theorem fails_73_81 : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))), QThm (Sf V) (prop_73_81 R β κ) := fun h =>
  Rows.false_73_81 (r := r) (Rows.sound (hS _) (h _ _ _ _))
theorem fails_73_82 : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))) (x : V .ind), QThm (Sf V) (prop_73_82 R β κ x) := fun h =>
  Rows.false_73_82 (r := r) (Rows.sound (hS _) (h _ _ _ _ _))
theorem fails_73_83 : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))), QThm (Sf V) (prop_73_83 R β κ) := fun h =>
  Rows.false_73_83 (r := r) (Rows.sound (hS _) (h _ _ _ _))
theorem fails_73_84 : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))), QThm (Sf V) (prop_73_84 R β κ) := fun h =>
  Rows.false_73_84 (r := r) (Rows.sound (hS _) (h _ _ _ _))
theorem fails_73_841 : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))), QThm (Sf V) (prop_73_841 R β κ) := fun h =>
  Rows.false_73_841 (r := r) (Rows.sound (hS _) (h _ _ _ _))
end
end WithoutRed
end PM

import PM.WithoutRed.NotGiven
/-!
  Propositions of ✱32 and ✱37 that are no theorems when comprehension is granted for matrices only, the second of three files: those about R⃗, R⃖
  and R_∈ for one relation R of individuals, and about classes of classes formed with them.

  In structure B the class of 0 alone and the classes of 0 and m + 1, m ≥ n, are far out. A function of α and y that is true of the first and of
  none of the others is not in the end the same; so R⃗ is not given if R⃗‘y is the class of 0 alone for some y, and it is given if it is so for no y
  (`B_to`, `B_noTo`). R is chosen for each proposition: identity, or `x = 0`, or `x = 0 . ∨ . x = y + 1`, for which R⃗ is given and the class of
  all R⃗‘y is not.
-/
namespace PM
namespace WithoutRed
open QF Far PStruct
open Arg (Sym)
namespace Far
variable {F : Out}

/-! ## B. Classes that go far out: R⃗ and R_∈ are given for some R and not for others -/
/-- the class of 0 alone, and those of 0 and m + 1, m ≥ n -/
def B : Out := out (Tail (· = one 0) fun m => two 0 (m + 1)) nil nil
theorem fitB : Fit B := out_fit (tail_down _ _) nil_down nil_down
  (fun x => Tail.same (P := fun χ : Nat → Prop => χ x) (x = 0) (fun _ e => e ▸ Eqv.refl _) fun c => c ⟨x, fun m hm =>
    Eqv.of ⟨fun h => h.elim id fun e => (Nat.not_succ_le_self m (Nat.le_trans (Nat.le_of_eq e.symm) hm)).elim, .inl⟩⟩) (fun _ _ => nil_same) (fun _ => nil_same) fun _ _ _ h => h.elim
/-- `α = χ` is in the end the same if χ is not the class of 0 alone; -/
theorem B_end {χ : Nat → Prop} (h : ¬ Is χ (one 0)) : ¬¬ ∃ n, ∀ α α' : den B (Ty.pred1 .ind), Beyond n α → Beyond n α' → Eqv (Is χ α.1) (Is χ α'.1) :=
  Beyond.of (F := B) (a := Ty.pred1 .ind) (P := fun α => Is χ α) (Tail.none (fun _ e => e ▸ h) fun m _ h k => Decidable.of_not_not fun n =>
    h.back (x := m + 1) (.inr rfl) fun hx => k.at_ hx fun e => e.elim (fun e => nomatch e) fun e => n (Nat.succ.inj e))
/-- and if it is, not. -/
theorem B_not {χ : Nat → Prop} (h : Is χ (one 0)) (n : Nat) : ∃ α α' : den B (Ty.pred1 .ind), Beyond n α ∧ Beyond n α' ∧ Is χ α.1 ∧ ¬ Is χ α'.1 :=
  ⟨cl fitB (one 0), cl fitB (two 0 (n + 1)), .inl rfl, .inr ⟨n, Nat.le_refl n, rfl⟩, h, fun k => k.back (x := n + 1) (.inr rfl) fun hx => h.at_ hx fun e => nomatch e⟩
section
variable (ρ : Nat → Nat → Prop)
theorem B_to (h : ∀ y, ¬ Is (col ρ y) (one 0)) : holds (GivenTo (pf2 (re fitB ρ))) := (givenTo fitB _).mpr fun c =>
  c (of_ind fitB (g := fun y (α : den B (Ty.pred1 .ind)) => Is (col ρ y.1) α.1) (fun _ _ _ k => Eqv.of (Is.congr (fun _ => Eqv.refl _) (Is.of_same k))) fun y => B_end (h y.1)).swap
theorem B_from (h : ∀ x, ¬ Is (row ρ x) (one 0)) : holds (GivenFrom (pf2 (re fitB ρ))) := (givenFrom fitB _).mpr fun c =>
  c (of_ind fitB (g := fun x (α : den B (Ty.pred1 .ind)) => Is (row ρ x.1) α.1) (fun _ _ _ k => Eqv.of (Is.congr (fun _ => Eqv.refl _) (Is.of_same k))) fun x => B_end (h x.1)).swap
theorem B_noTo (y : Nat) (h : Is (col ρ y) (one 0)) : holds (.neg (GivenTo (pf2 (re fitB ρ)))) := fun k => (givenTo fitB _).mp k (not_left (num y) (B_not h))
theorem B_noFrom (x : Nat) (h : Is (row ρ x) (one 0)) : holds (.neg (GivenFrom (pf2 (re fitB ρ)))) := fun k => (givenFrom fitB _).mp k (not_left (num x) (B_not h))
theorem B_noEps (χ : Nat → Prop) (h : Is (im ρ χ) (one 0)) : holds (.neg (GivenEps (pf2 (re fitB ρ)))) := fun k => (givenEps fitB _).mp k (not_left (cl fitB χ) (B_not h))
end
/-- x = 0, whatever y is; x = y; x = 0 or x = y + 1; and the converse of the last -/
def r0 : Nat → Nat → Prop := fun x _ => x = 0
def rId : Nat → Nat → Prop := fun x y => x = y
def r1 : Nat → Nat → Prop := fun x y => x = 0 ∨ x = y + 1
def r1' : Nat → Nat → Prop := fun x y => y = 0 ∨ y = x + 1
abbrev W1 : den B (Ty.pred1 .ind) := cl fitB all1'
theorem W1_all : holds (all1 W1) := fun _ n => n trivial
theorem W1_some : holds (some1 W1) := hex (num 0) fun n => n trivial
theorem rId_to : holds (.neg (GivenTo (pf2 (re fitB rId)))) := B_noTo rId 0 fun _ => Eqv.refl _
theorem rId_from : holds (.neg (GivenFrom (pf2 (re fitB rId)))) := B_noFrom rId 0 fun _ => Eqv.of ⟨Eq.symm, Eq.symm⟩
theorem rId_eps : holds (.neg (GivenEps (pf2 (re fitB rId)))) := B_noEps rId (one 0) fun _ => Eqv.of ⟨fun ⟨_, e, h⟩ => h.trans e, fun e => ⟨0, rfl, e⟩⟩
theorem r1_not (y : Nat) : ¬ Is (fun x => x = 0 ∨ x = y + 1) (one 0) := fun h => h.at_ (x := y + 1) (.inr rfl) fun e => nomatch e
end Far
/-- ✱32·182 `x ∈ R⃗‘y . ≡ . y ∈ R⃖‘x` -/
theorem not_32_182_functions : notTheorem% q32_182 MatricesOnly := fails% q32_182 fitB [re fitB r0, num 0, num 0]
  (fun _ R x y => QF.and (QF.and (.neg (GivenTo (pf2 R))) (GivenFrom (pf2 R))) (.app2 R x y))
  (hand (hand (B_noTo r0 0 fun _ => Eqv.refl _) (B_from r0 fun x h => match x with
    | 0 => h.at_ (x := 1) rfl fun e => nomatch e
    | _ + 1 => h.back (x := 0) rfl fun e => nomatch e)) fun n => n rfl)
/-- ✱37·702 `R⃗‘‘β ⊂ κ . ≡ : y ∈ β . ⊃_y . R⃗‘y ∈ κ` -/
theorem not_37_702_functions : notTheorem% q37_702 MatricesOnly := fails% q37_702 fitB [re fitB rId, W1, full B _]
  (fun _ R β _ => QF.and (.neg (GivenTo (pf2 R))) (some1 β)) (hand rId_to W1_some)
/-- ✱37·703 `R⃖‘‘β ⊂ κ . ≡ : x ∈ β . ⊃_x . R⃖‘x ∈ κ` -/
theorem not_37_703_functions : notTheorem% q37_703 MatricesOnly := fails% q37_703 fitB [re fitB rId, W1, full B _]
  (fun _ R β _ => QF.and (.neg (GivenFrom (pf2 R))) (some1 β)) (hand rId_from W1_some)
/-- ✱37·706 `α ∈ R⃗‘‘β . ⊃_α . ψα : ≡ : y ∈ β . ⊃_y . ψ(R⃗‘y)` -/
theorem not_37_706_functions : notTheorem% q37_706 MatricesOnly := fails% q37_706 fitB [re fitB rId, W1, full B _]
  (fun _ R β _ => QF.and (.neg (GivenTo (pf2 R))) (some1 β)) (hand rId_to W1_some)
/-- ✱37·707 `β ∈ R⃖‘‘α . ⊃_β . ψβ : ≡ : x ∈ α . ⊃_x . ψ(R⃖‘x)` -/
theorem not_37_707_functions : notTheorem% q37_707 MatricesOnly := fails% q37_707 fitB [re fitB rId, W1, full B _]
  (fun _ R β _ => QF.and (.neg (GivenFrom (pf2 R))) (some1 β)) (hand rId_from W1_some)
/-- ✱37·103 `α ∈ R‘‘‘κ . ≡ . (∃β) . β ∈ κ . α = R‘‘β . ≡ . α ∈ R_∈‘‘κ` -/
theorem not_37_103_functions : notTheorem% q37_103 MatricesOnly := fails% q37_103 fitB [re fitB rId, W1, full B _]
  (fun _ R α κ => QF.and (.neg (GivenEps (pf2 R))) (QF.and (all1 κ) (.all fun x => iff (.app1 α x) (ex fun y => QF.and (.app1 α y) (.app2 R x y)))))
  (hand rId_eps (hand (full_all _) fun x => (struct B).holds_iff.mpr ⟨fun _ => hex x (hand (fun n => n trivial) fun n => n rfl), fun _ n => n trivial⟩))
/-- ✱37·47 `∃!α . ≡ . ∃!R‘‘‘α . ≡ . ∃!R̆‘‘‘α` -/
theorem not_37_47_functions : notTheorem% q37_47 MatricesOnly := fails% q37_47 fitB [re fitB rId, full B _]
  (fun V R α => QF.and (.neg (GivenEps (pf2 R))) (QF.and (all1 α) (hasAll1 V .ind))) (hand rId_eps (hand (full_all _) (hex W1 W1_all)))
namespace Far
/-! The image of β by R⃗ is a class of classes. It is given if, among the far classes, all or none is an R⃗‘y. -/
section
variable {V : Ty → Type} {S : Sys V}
/-- `α̂{(∃y) . y ∈ β . α = R⃗‘y}` is given, and the same for R⃖ -/
abbrev ImgTo (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) : QF V := ex fun κ : V (Ty.pred1 (Ty.pred1 .ind)) => .all fun α =>
  iff (cls (pf α) fun χ => .app1 κ χ) (ex fun y => QF.and (.app1 β y) (.all fun x => iff (.app1 α x) (.app2 R x y)))
abbrev ImgFrom (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) : QF V := ex fun κ : V (Ty.pred1 (Ty.pred1 .ind)) => .all fun α =>
  iff (cls (pf α) fun χ => .app1 κ χ) (ex fun x => QF.and (.app1 β x) (.all fun y => iff (.app1 α y) (.app2 R x y)))
theorem no_imgTo (hS : Low false S) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) :
    QThm S (imp (QF.and (GivenTo (pf2 R)) (.neg (ImgTo R β))) (.neg (clsEx fun α => α ∈ (pf2 R)⃗ ʻʻ pf β))) := byFacts% hS
theorem no_imgFrom (hS : Low false S) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) :
    QThm S (imp (QF.and (GivenFrom (pf2 R)) (.neg (ImgFrom R β))) (.neg (clsEx fun α => α ∈ (pf2 R)⃖ ʻʻ pf β))) := byFacts% hS
/-- If R⃗ is not given, R⃗‘‘β is Λ. -/
theorem empty_imgTo (hS : Low false S) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) :
    QThm S (imp (QF.and (.neg (GivenTo (pf2 R))) (QF.and (hasNone1 V (Ty.pred1 .ind)) (hasAll1 V (Ty.pred1 .ind)))) (clsClsEq ((pf2 R)⃗ ʻʻ pf β) clsClsEmpty)) := byFacts% hS
/-- there is a class R⃗‘y for each y, and an R⃖‘x for each x -/
abbrev cols (R : V (Ty.pred2 .ind .ind)) : QF V := .all fun y => ex fun α : V (Ty.pred1 .ind) => .all fun x => iff (.app1 α x) (.app2 R x y)
abbrev rows (R : V (Ty.pred2 .ind .ind)) : QF V := .all fun x => ex fun α : V (Ty.pred1 .ind) => .all fun y => iff (.app1 α y) (.app2 R x y)
end
/-- A class of classes with a value for the class of 0 alone that no class of 0 and m + 1 has is not given. -/
theorem B_noCls {κ : den B (Ty.pred1 (Ty.pred1 .ind))} {P : (Nat → Prop) → Prop} (h : ∀ α : den B (Ty.pred1 .ind), ¬¬ κ.1 α.1 ↔ ¬¬ P α.1)
    (h0 : ¬ P (one 0)) (h1 : ∀ m, ¬¬ P (two 0 (m + 2))) : False := (ok1 κ).far fun ⟨n, k⟩ =>
  have e := k (cl fitB (one 0)) (cl fitB (two 0 (n + 2))) (.inl rfl) (.inr ⟨n + 1, Nat.le_succ n, rfl⟩)
  (h (cl fitB (two 0 (n + 2)))).mpr (h1 n) (e.mp fun p => (h (cl fitB (one 0))).mp (fun n => n p) h0)
theorem r1_img : holds (.neg (ImgTo (re fitB r1) W1)) := fun h => (struct B).holds_ex.mp h fun ⟨κ, h⟩ => B_noCls (κ := κ) (P := fun α => ∃ y, True ∧ Is (col r1 y) α)
  (fun α => (val1 (k := K) κ α).symm.trans (((struct B).holds_iff.mp (h α)).trans ((holds_ex' (P := fun y : den B .ind => True ∧ Is (col r1 y.1) α.1) fun _ => holds_and' Iff.rfl
    (all_is α fun _ => Iff.rfl)).trans (ex_num (P := fun y => True ∧ Is (col r1 y) α.1))))) (fun ⟨y, _, h⟩ => r1_not y h) fun m c => c ⟨m + 1, trivial, fun _ => Eqv.refl _⟩
theorem r1_img' : holds (.neg (ImgFrom (re fitB r1') W1)) := fun h => (struct B).holds_ex.mp h fun ⟨κ, h⟩ => B_noCls (κ := κ) (P := fun α => ∃ y, True ∧ Is (row r1' y) α)
  (fun α => (val1 (k := K) κ α).symm.trans (((struct B).holds_iff.mp (h α)).trans ((holds_ex' (P := fun y : den B .ind => True ∧ Is (row r1' y.1) α.1) fun _ => holds_and' Iff.rfl
    (all_is α fun _ => Iff.rfl)).trans (ex_num (P := fun y => True ∧ Is (row r1' y) α.1))))) (fun ⟨y, _, h⟩ => r1_not y h) fun m c => c ⟨m + 1, trivial, fun _ => Eqv.refl _⟩
theorem r1_to : holds (GivenTo (pf2 (re fitB r1))) := B_to r1 r1_not
theorem r1_from : holds (GivenFrom (pf2 (re fitB r1'))) := B_from r1' r1_not
theorem fact {e p : QF (den B)} (h : QThm (sysBuilt false) (imp e p)) (he : holds e) : holds p := (struct B).holds_imp.mp (sound fitB matricesOnly_built h) he
end Far
/-- ✱37·731 `β = Λ . ≡ . R⃗‘‘β = Λ . ≡ . R⃖‘‘β = Λ` -/
theorem not_37_731_functions : notTheorem% q37_731 MatricesOnly := fails% q37_731 fitB [re fitB rId, W1]
  (fun _ R β => QF.and (clsClsEq ((pf2 R)⃗ ʻʻ pf β) clsClsEmpty) (some1 β))
  (hand (fact (empty_imgTo (low_built _) _ W1) (hand rId_to (hand (hex (empty B _) (empty_none _)) (hex (full B _) (full_all _))))) W1_some)
/-- ✱37·7 `R⃗‘‘β = α̂{(∃y) . y ∈ β . α = R⃗‘y}` -/
theorem not_37_7_functions : notTheorem% q37_7 MatricesOnly := fails% q37_7 fitB [re fitB r1, W1]
  (fun _ R β => QF.and (GivenTo (pf2 R)) (.neg (ImgTo R β))) (hand r1_to r1_img)
/-- ✱37·701 `R⃖‘‘α = β̂{(∃x) . x ∈ α . β = R⃖‘x}` -/
theorem not_37_701_functions : notTheorem% q37_701 MatricesOnly := fails% q37_701 fitB [re fitB r1', W1]
  (fun _ R β => QF.and (GivenFrom (pf2 R)) (.neg (ImgFrom R β))) (hand r1_from r1_img')
/-- ✱37·708 `(∃α) . α ∈ R⃗‘‘β . ψα . ≡ . (∃y) . y ∈ β . ψ(R⃗‘y)` -/
theorem not_37_708_functions : notTheorem% q37_708 MatricesOnly := fails% q37_708 fitB [re fitB r1, W1, full B _]
  (fun _ R β ψ => QF.and (QF.and (GivenTo (pf2 R)) (.neg (clsEx fun α => α ∈ (pf2 R)⃗ ʻʻ pf β))) (QF.and (QF.and (some1 β) (all1 ψ)) (cols R)))
  (hand (hand r1_to (fact (no_imgTo (low_built _) _ W1) (hand r1_to r1_img))) (hand (hand W1_some (full_all _)) fun y => hex (cl fitB (col r1 y.1)) (all_iff fun _ => Iff.rfl)))
/-- ✱37·709 `(∃α) . α ∈ R⃖‘‘β . ψα . ≡ . (∃x) . x ∈ β . ψ(R⃖‘x)` -/
theorem not_37_709_functions : notTheorem% q37_709 MatricesOnly := fails% q37_709 fitB [re fitB r1', W1, full B _]
  (fun _ R β ψ => QF.and (QF.and (GivenFrom (pf2 R)) (.neg (clsEx fun α => α ∈ (pf2 R)⃖ ʻʻ pf β))) (QF.and (QF.and (some1 β) (all1 ψ)) (rows R)))
  (hand (hand r1_from (fact (no_imgFrom (low_built _) _ W1) (hand r1_from r1_img'))) (hand (hand W1_some (full_all _)) fun x => hex (cl fitB (row r1' x.1)) (all_iff fun _ => Iff.rfl)))
/-- ✱37·72 `R = P | Q . ⊃ . R⃗‘‘γ = P‘‘‘Q⃗‘‘γ` -/
theorem not_37_72_functions : notTheorem% q37_72 MatricesOnly := fails% q37_72 fitB [re fitB r1, re fitB r1, re fitB rId, W1]
  (fun _ R P Q γ => QF.and (QF.and (GivenTo (pf2 R)) (.neg (ImgTo R γ))) (.all fun x => .all fun z => iff (.app2 R x z) (ex fun y => QF.and (.app2 P x y) (.app2 Q y z))))
  (hand (hand r1_to r1_img) fun x z => (struct B).holds_iff.mpr ⟨fun h => hex z (hand h fun n => n rfl), fun h => (struct B).stable _ fun c => (struct B).holds_ex.mp h fun ⟨_, h⟩ =>
    have ⟨h, k⟩ := (struct B).holds_and.mp h; k fun e => c fun n => h fun h => n (Eq.subst (motive := fun t => r1 x.1 t) e h)⟩)
/-- ✱37·721 `R = P | Q . ⊃ . R⃖‘‘γ = Q̆‘‘‘P⃖‘‘γ` -/
theorem not_37_721_functions : notTheorem% q37_721 MatricesOnly := fails% q37_721 fitB [re fitB r1', re fitB rId, re fitB r1', W1]
  (fun _ R P Q γ => QF.and (QF.and (GivenFrom (pf2 R)) (.neg (ImgFrom R γ))) (.all fun x => .all fun z => iff (.app2 R x z) (ex fun y => QF.and (.app2 P x y) (.app2 Q y z))))
  (hand (hand r1_from r1_img') fun x z => (struct B).holds_iff.mpr ⟨fun h => hex x (hand (fun n => n rfl) h), fun h => (struct B).stable _ fun c => (struct B).holds_ex.mp h fun ⟨_, h⟩ =>
    have ⟨k, h⟩ := (struct B).holds_and.mp h; k fun e => c fun n => h fun h => n (Eq.subst (motive := fun t => r1' t z.1) (Eq.symm e) h)⟩)
/-- ✱37·73 `∃!β . ≡ . ∃!R⃗‘‘β . ≡ . ∃!R⃖‘‘β` -/
theorem not_37_73_functions : notTheorem% q37_73 MatricesOnly := fails% q37_73 fitB [re fitB r1, W1]
  (fun _ R β => QF.and (.neg (clsEx fun α => α ∈ (pf2 R)⃗ ʻʻ pf β)) (some1 β)) (hand (fact (no_imgTo (low_built _) _ W1) (hand r1_to r1_img)) W1_some)
namespace Far
abbrev ImgTo' {V : Ty → Type} (R : V (Ty.pred2 .ind .ind)) : QF V := ex fun κ : V (Ty.pred1 (Ty.pred1 .ind)) => .all fun α =>
  iff (cls (pf α) fun χ => .app1 κ χ) (ex fun y => .all fun x => iff (.app1 α x) (.app2 R x y))
abbrev ImgFrom' {V : Ty → Type} (R : V (Ty.pred2 .ind .ind)) : QF V := ex fun κ : V (Ty.pred1 (Ty.pred1 .ind)) => .all fun α =>
  iff (cls (pf α) fun χ => .app1 κ χ) (ex fun x => .all fun y => iff (.app1 α y) (.app2 R x y))
end Far
/-- ✱37·79 `R⃗‘‘V = α̂{(∃y) . α = R⃗‘y}` -/
theorem not_37_79_functions : notTheorem% q37_79 MatricesOnly := fails% q37_79 fitB [re fitB r1]
  (fun _ R => QF.and (GivenTo (pf2 R)) (.neg (ImgTo' R))) (hand r1_to fun h => (struct B).holds_ex.mp h fun ⟨κ, h⟩ => B_noCls (κ := κ) (P := fun α => ∃ y, Is (col r1 y) α)
    (fun α => (val1 (k := K) κ α).symm.trans (((struct B).holds_iff.mp (h α)).trans ((holds_ex' (P := fun y : den B .ind => Is (col r1 y.1) α.1) fun _ => all_is α fun _ => Iff.rfl).trans
      (ex_num (P := fun y => Is (col r1 y) α.1))))) (fun ⟨y, h⟩ => r1_not y h) fun m c => c ⟨m + 1, fun _ => Eqv.refl _⟩)
/-- ✱37·791 `R⃖‘‘V = β̂{(∃x) . β = R⃖‘x}` -/
theorem not_37_791_functions : notTheorem% q37_791 MatricesOnly := fails% q37_791 fitB [re fitB r1']
  (fun _ R => QF.and (GivenFrom (pf2 R)) (.neg (ImgFrom' R))) (hand r1_from fun h => (struct B).holds_ex.mp h fun ⟨κ, h⟩ => B_noCls (κ := κ) (P := fun α => ∃ y, Is (row r1' y) α)
    (fun α => (val1 (k := K) κ α).symm.trans (((struct B).holds_iff.mp (h α)).trans ((holds_ex' (P := fun y : den B .ind => Is (row r1' y.1) α.1) fun _ => all_is α fun _ => Iff.rfl).trans
      (ex_num (P := fun y => Is (row r1' y) α.1))))) (fun ⟨y, h⟩ => r1_not y h) fun m c => c ⟨m + 1, fun _ => Eqv.refl _⟩)

namespace Far
/-! ✱37·351, ✱37·352, ✱37·354, ✱37·355 and ✱37·5 are evaluated by hand: in each a law for every individual or class holds, and the law for the classes of them does not. -/
/-- a relation of classes that holds of α, whatever stands on the other side, if α has the members of χ -/
def onlyL (χ : Nat → Prop) (h : ¬ Is χ (one 0)) (b : Ty) : den B (Ty.pred2 (Ty.pred1 .ind) b) := ⟨fun θ _ => Is χ θ, fun _ =>
  (Local1.fst ⟨fun k => Eqv.of (Is.congr (fun _ => Eqv.refl _) (Is.of_same k)), B_end h⟩)⟩
theorem not_no1 : ¬ Is no1 (one 0) := fun h => h.back (x := 0) rfl id
/-- P_∈, given by e -/
theorem eps_is {ρ : Nat → Nat → Prop} {e : den B (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind))} (h : ∀ θ η : den B (Ty.pred1 .ind), Is (im ρ η.1) θ.1 ↔ ¬¬ e.1 θ.1 η.1) :
    Given (M := struct B) (.rel K K) (pf2 (re fitB ρ))₍∈₎ e := given2.mpr fun θ η => (cls_is fitB θ (holds_im (re fitB ρ) η)).trans (h θ η)
/-- α ∈ P‘‘‘κ -/
theorem holds_img3 {R : Sym (den B) (.rel K K)} {e : den B (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind))} (h : Given (M := struct B) (.rel K K) R e)
    (κ : den B (Ty.pred1 (Ty.pred1 .ind))) (θ : den B (Ty.pred1 .ind)) :
    holds ((R ʻʻ clsApp κ) (pf θ)) ↔ ¬¬ ∃ η : den B (Ty.pred1 .ind), κ.1 η.1 ∧ e.1 θ.1 η.1 :=
  holds_ex' fun η => holds_and' (mem1 (k := K) κ η) ((rel_of_given h (given_app K θ) (given_app K η)).trans (given2.mp h θ η))
theorem im_one (ρ : Nat → Nat → Prop) (n : Nat) : Is (im ρ (one n)) (col ρ n) := fun _ =>
  Eqv.of ⟨fun ⟨_, e, h⟩ => Eq.subst (motive := fun t => ρ _ t) e h, fun h => ⟨n, rfl, h⟩⟩
/-- every individual to 0 and to 1, and 0 and n to n from 2 on -/
def r5 : Nat → Nat → Prop := fun x y => y < 2 ∨ x = 0 ∨ x = y
/-- R‘‘β is never the class of 0 alone; and it is the universal class if 0 is a β. -/
theorem r5_not (β : Nat → Prop) : ¬ Is (im r5 β) (one 0) := fun h => h.back (x := 0) rfl fun ⟨y, hy, _⟩ =>
  match Nat.lt_or_ge y 2 with
  | .inl l => h.at_ (x := 1) ⟨y, hy, .inl l⟩ fun e => nomatch e
  | .inr l => h.at_ (x := y) ⟨y, hy, .inr (.inr rfl)⟩ fun e => absurd l (e ▸ (by decide : ¬ 2 ≤ 0))
theorem r5_all {n : Nat} {β : den B (Ty.pred1 .ind)} (h : Beyond n β) : Is (im r5 β.1) all1' := fun _ => Eqv.of ⟨fun _ => trivial, fun _ =>
  ⟨0, h.elim (fun e => e ▸ rfl) fun ⟨_, _, e⟩ => e ▸ .inl rfl, .inl Nat.zero_lt_two⟩⟩
theorem not_all1 : ¬ Is all1' (one 0) := fun h => h.at_ (x := 1) trivial fun e => nomatch e
def eps5 : den B (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)) := ⟨fun θ η => Is (im r5 η) θ, fun _ =>
  ⟨fun h k => Eqv.of (Is.congr (im_same r5 k) (Is.of_same h)), fun η => B_end (r5_not η.1),
   fun _ c => c ⟨0, fun _ _ h h' => Eqv.of (Is.congr ((r5_all h).trans (r5_all h').symm) fun _ => Eqv.refl _)⟩,
   fun c => B_end not_all1 fun ⟨n, e⟩ => c ⟨n, fun θ θ' _ _ h h' k k' => (Eqv.of (Is.congr (r5_all k) fun _ => Eqv.refl _)).trans
     ((e θ θ' h h').trans (Eqv.of (Is.congr (r5_all k') fun _ => Eqv.refl _).symm))⟩⟩⟩
end Far
/-- ✱37·5 `(β) . P‘‘β = Q‘β . ⊃ . (κ) . P‘‘‘κ = Q‘‘κ` -/
theorem not_37_5_functions : notTheorem% q37_5 MatricesOnly := fun _ hS h =>
  have k := (struct B).holds_imp.mp (Far.sound fitB (hS _) (h (den B) (re fitB r5) eps5)) fun β => descCls_is fitB (im r5 β.1)
    (fun θ => (rel2 (k := K) (l := K) eps5 θ β).trans ⟨Is.stable, fun h c => c h⟩)
    (eq_of_vals fitB (k := I) (cl_gives fitB (holds_im (re fitB r5) β)) (given_app K _))
  eq_vals fitB (k := K) (k (full B _)) fun ⟨φ, e, _⟩ => B_noCls (κ := φ) (P := fun α => ∃ β, Is (im r5 β) α)
    (fun α => (e α).symm.trans ((holds_img3 (e := eps5) (eps_is fun _ _ => ⟨fun h c => c h, Is.stable⟩) (full B _) α).trans
      (not_congr (not_congr ⟨fun ⟨η, _, h⟩ => ⟨η.1, h⟩, fun ⟨β, h⟩ => ⟨cl fitB β, trivial, h⟩⟩))))
    (fun ⟨β, h⟩ => r5_not β h) fun m c => c ⟨one (m + 2), (im_one r5 _).trans fun _ => Eqv.of
      ⟨fun h => h.elim (fun h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 m))) id, .inr⟩⟩
namespace Far
/-- What holds between classes only if R_∈ is given does not hold. -/
theorem no_holds {ρ : Nat → Nat → Prop} (h : holds (.neg (GivenEps (pf2 (re fitB ρ))))) {X Y : Sym (den B) K} (k : holds (relCCHolds X (pf2 (re fitB ρ))₍∈₎ Y)) : False :=
  (holds_rel (k := K) (l := K)).mp k fun ⟨e, _, _, g, _⟩ => h ((el_T fitB (k := .rel K K) _).mpr fun c => c ⟨e, g⟩)
end Far
/-- ✱37·352 `(α) . R‘‘α = P‘Q‘‘α . ⊃ . (κ) . R‘‘‘κ = P‘‘Q‘‘‘κ` -/
theorem not_37_352_functions : notTheorem% q37_352 MatricesOnly := fun _ hS h =>
  have none (β : Nat → Prop) : Is (im no2 β) no1 := fun _ => Eqv.of ⟨fun ⟨_, _, h⟩ => h, False.elim⟩
  have k := (struct B).holds_imp.mp (Far.sound fitB (hS _) (h (den B) (re fitB no2) (onlyL no1 not_no1 _) (re fitB rId))) fun α => descCls_is fitB no1
    (fun θ => (rel_of_given (k := K) (l := K) (given_app (.rel K K) (onlyL no1 not_no1 _)) (given_app K θ) (cl_gives fitB (holds_im (re fitB rId) α))).trans
      ((val2 (k := K) (l := K) (onlyL no1 not_no1 _) θ (cl fitB (im rId α.1))).trans ⟨Is.stable, fun h c => c h⟩))
    (eq_of_vals fitB (k := I) (φ := cl fitB no1) (cl_gives fitB fun x => (holds_im (re fitB no2) α x).trans (none α.1 x.1).nn) (given_app K _))
  eq_vals fitB (k := K) (k (full B _)) fun ⟨_, e, e'⟩ =>
    have l := (e' (cl fitB no1)).mpr ((e (cl fitB no1)).mp ((holds_img3 (e := onlyL no1 not_no1 _) (eps_is fun _ η =>
      (Is.congr (none η.1) fun _ => Eqv.refl _).trans ⟨fun h c => c h, Is.stable⟩) (full B _) (cl fitB no1)).mpr fun c => c ⟨cl fitB no1, trivial, fun _ => Eqv.refl _⟩))
    (struct B).holds_ex.mp l fun ⟨_, l⟩ => (holds_mem (k := K)).mp ((struct B).holds_and.mp l).1 fun ⟨_, _, _, _, l⟩ => (struct B).holds_ex.mp l fun ⟨_, l⟩ =>
      no_holds rId_eps ((struct B).holds_and.mp l).2
namespace Far
/-- x = y, for individuals -/
theorem ident_num (x y : den B .ind) : holds (ident x y) ↔ ¬¬ x.1 = y.1 :=
  ⟨fun h => (struct B).holds_imp.mp (h (cl fitB fun t => x.1 = t)) fun n => n rfl, fun h => (struct B).stable _ fun c => h fun e =>
    c ((Subtype.ext e : x = y) ▸ ident_self fitB x)⟩
end Far
/-- ✱37·355 `(z) . R‘S‘z = P‘‘Q‘z . ⊃ . (γ) . R‘‘S‘‘γ = P‘‘‘Q‘‘γ` -/
theorem not_37_355_functions : notTheorem% q37_355 MatricesOnly := fun _ hS h =>
  let N := onlyL no1 not_no1 .ind
  have at_ (θ : den B (Ty.pred1 .ind)) (z : den B .ind) : holds (relCIHolds (pf θ) (relCIApp N) z) ↔ Is no1 θ.1 :=
    (rel2 (k := K) (l := I) N θ z).trans ⟨Is.stable, fun h c => c h⟩
  have k := (struct B).holds_imp.mp (Far.sound fitB (hS _) (h (den B) N (re fitB rId) (re fitB rId) N)) fun z => descCls_is fitB no1
    (fun θ => ⟨fun h => Is.stable fun c => (struct B).holds_ex.mp h fun ⟨b, h⟩ => c ((at_ θ b).mp ((struct B).holds_and.mp h).2),
      fun h => hex z (hand (all_iff fun x => (holds_letter _ x z).trans (ident_num x z).symm) ((at_ θ z).mpr h))⟩)
    (descCls_is fitB no1 (fun θ => at_ θ z) ((cls_is fitB (cl fitB no1) (holds_im (re fitB rId) (cl fitB no1))).mpr fun _ => Eqv.of ⟨fun ⟨_, h, _⟩ => h, False.elim⟩))
  eq_vals fitB (k := K) (k W1) fun ⟨_, e, e'⟩ =>
    have l := (e' (cl fitB no1)).mpr ((e (cl fitB no1)).mp (hex (num 0) (hand ((mem_of_given (k := I) (cl_gives fitB (holds_im (re fitB rId) W1)) rfl).mpr
      ((holds_im (re fitB rId) W1 (num 0)).mpr fun c => c ⟨0, trivial, rfl⟩)) ((at_ (cl fitB no1) (num 0)).mpr fun _ => Eqv.refl _))))
    (struct B).holds_ex.mp l fun ⟨_, l⟩ => no_holds rId_eps ((struct B).holds_and.mp l).2
namespace Far
/-- 0 has this relation to every class, and nothing else has it to any. -/
def zeroTo : den B (Ty.pred2 .ind (Ty.pred1 .ind)) := ⟨fun x _ => x = (0 : Nat), fun _ => (local_ind fitB fun x => x.1 = (0 : Nat)).fst⟩
theorem zeroTo_at {X : Sym (den B) K} {χ : den B (Ty.pred1 .ind)} (hX : Given (M := struct B) K X χ) (x : den B .ind) :
    holds (symHolds (k := I) (l := K) x (relICApp zeroTo) X) ↔ ¬¬ x.1 = (0 : Nat) :=
  (rel_of_given (k := I) (l := K) (given_app (.rel I K) zeroTo) (given_app I x) hX).trans (val2 (k := I) (l := K) zeroTo x χ)
/-- `(ιx)(Φx) = (ιx)(Ψx)`, if 0 alone satisfies either -/
theorem desc2_zero {Φ Ψ : den B .ind → QF (den B)} (h : ∀ x, holds (Φ x) ↔ ¬¬ x.1 = (0 : Nat)) (k : ∀ x, holds (Ψ x) ↔ ¬¬ x.1 = (0 : Nat)) :
    holds (desc2 Φ Ψ fun u v => ident u v) :=
  hex (num 0) (hand (all_iff fun x => (h x).trans (ident_num x (num 0)).symm)
    (hex (num 0) (hand (all_iff fun x => (k x).trans (ident_num x (num 0)).symm) (ident_self fitB _))))
/-- Identity has no R_∈ that is given, so that R‘‘‘κ has no members. -/
theorem no_img3 {X : Sym (den B) K} {κ : Sym (den B) (.cls K)} (h : holds (symMem (k := K) X (symImg (k := K) (l := K) (pf2 (re fitB rId))₍∈₎ κ))) : False :=
  (holds_mem (k := K)).mp h fun ⟨_, _, _, _, l⟩ => (struct B).holds_ex.mp l fun ⟨_, l⟩ => no_holds rId_eps ((struct B).holds_and.mp l).2
/-- 0 is a member of R‘‘κ, for κ the class of all classes and this R. -/
theorem zero_img : holds ((relICApp zeroTo ʻʻ clsApp (full B (Ty.pred1 .ind))) (num 0)) :=
  hex (cl fitB no1) (hand ((mem1 (k := K) (full B _) _).mpr fun c => c trivial) ((zeroTo_at (given_app K _) _).mpr fun c => c rfl))
end Far
/-- ✱37·351 `(α) . R‘α = P‘Q‘‘α . ⊃ . (κ) . R‘‘κ = P‘‘Q‘‘‘κ`: R‘α and P‘α are 0 for every α, and Q is identity. Then R‘‘κ has 0 for a member, and Q‘‘‘κ has none. -/
theorem not_37_351_functions : notTheorem% q37_351 MatricesOnly := fun _ hS h =>
  have k := (struct B).holds_imp.mp (Far.sound fitB (hS _) (h (den B) zeroTo zeroTo (re fitB rId))) fun α =>
    desc2_zero (zeroTo_at (given_app K α)) (zeroTo_at (cl_gives fitB (holds_im (re fitB rId) α)))
  eq_vals fitB (k := I) (k (full B _)) fun ⟨_, e, e'⟩ => (struct B).holds_ex.mp ((e' (num 0)).mpr ((e (num 0)).mp zero_img)) fun ⟨_, l⟩ =>
    no_img3 ((struct B).holds_and.mp l).1
/-- ✱37·354 `(α) . R‘S‘α = P‘Q‘‘α . ⊃ . (κ) . R‘‘S‘‘κ = P‘‘Q‘‘‘κ`: the same with S‘α = 0 for every α, and R‘y = 0 for every y -/
theorem not_37_354_functions : notTheorem% q37_354 MatricesOnly := fun _ hS h =>
  have at0 (x y : den B .ind) : holds (relHolds x (pf2 (re fitB r0)) y) ↔ ¬¬ x.1 = (0 : Nat) := holds_letter (re fitB r0) x y
  have k := (struct B).holds_imp.mp (Far.sound fitB (hS _) (h (den B) (re fitB r0) zeroTo zeroTo (re fitB rId))) fun α =>
    desc2_zero (fun x => ⟨fun h => fun c => (struct B).holds_ex.mp h fun ⟨y, h⟩ => (at0 x y).mp ((struct B).holds_and.mp h).2 c,
        fun h => hex (num 0) (hand (all_iff fun u => (zeroTo_at (given_app K α) u).trans (ident_num u (num 0)).symm) ((at0 x _).mpr h))⟩)
      (zeroTo_at (cl_gives fitB (holds_im (re fitB rId) α)))
  have g : Given (M := struct B) K (relICApp zeroTo ʻʻ clsApp (full B (Ty.pred1 .ind))) (cl fitB (· = 0)) := cl_gives fitB fun x =>
    ⟨fun h c => (struct B).holds_ex.mp h fun ⟨α, h⟩ => (zeroTo_at (given_app K α) x).mp ((struct B).holds_and.mp h).2 c,
     fun h => hex (cl fitB no1) (hand ((mem1 (k := K) (full B _) _).mpr fun c => c trivial) ((zeroTo_at (given_app K _) _).mpr h))⟩
  eq_vals fitB (k := I) (k (full B _)) fun ⟨_, e, e'⟩ => (struct B).holds_ex.mp ((e' (num 0)).mpr ((e (num 0)).mp
    (hex (num 0) (hand ((mem_of_given (k := I) g rfl).mpr zero_img) ((at0 _ _).mpr fun c => c rfl))))) fun ⟨_, l⟩ => no_img3 ((struct B).holds_and.mp l).1
namespace Far
/-- the class of R⃗‘0 alone, for this R, and that of R⃖‘0 for its converse -/
def at0 : den B (Ty.pred1 (Ty.pred1 .ind)) := ⟨fun α => Is (col r1 0) α, fun _ => ⟨fun k => Eqv.of (Is.congr (fun _ => Eqv.refl _) (Is.of_same k)), B_end (r1_not 0)⟩⟩
abbrev only0 : den B (Ty.pred1 .ind) := cl fitB (one 0)
abbrev col0 : den B (Ty.pred1 .ind) := cl fitB (col r1 0)
theorem at0_mem : holds (clsEx fun α => α ∈ clsApp at0) := hex col0 ((mem1 (k := K) at0 col0).mpr fun n => n fun _ => Eqv.refl _)
/-- `(∃γ) . γ ⊂ β . κ = α̂{(∃z) . z ∈ γ . α = R⃗‘z}`, with what makes R⃗‘z a class -/
abbrev someImg {V : Ty → Type} (G : QF V) (N : V .ind → V .ind → QF V) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))) : QF V :=
  ex fun γ : V (Ty.pred1 .ind) => QF.and (.all fun x => imp (.app1 γ x) (.app1 β x)) (.all fun φ => iff (cls (pf φ) fun χ => .app1 κ χ)
    (ex fun z => QF.and (.app1 γ z) (QF.and G (.all fun x => iff (.app1 φ x) (N x z)))))
theorem at0_img {G : QF (den B)} (hG : holds G) {N : den B .ind → den B .ind → QF (den B)} (h : ∀ x z, holds (N x z) ↔ ¬¬ r1 x.1 z.1) :
    holds (someImg G N W1 at0) := hex only0 (hand (fun _ => (struct B).holds_imp.mpr fun _ n => n trivial) fun φ => (struct B).holds_iff.mpr
  ((val1 (k := K) at0 φ).trans ((holds_ex' (P := fun z : den B .ind => one 0 z.1 ∧ Is (col r1 z.1) φ.1) fun z =>
    holds_and' Iff.rfl (((struct B).holds_and.trans ⟨fun k => k.2, fun k => ⟨hG, k⟩⟩).trans (all_is φ fun x => h x z))).trans
      ((ex_num (P := fun z => one 0 z ∧ Is (col r1 z) φ.1)).trans (not_congr (not_congr ⟨fun ⟨z, e, k⟩ => (show z = 0 from e) ▸ k, fun k => ⟨0, rfl, k⟩⟩)))).symm))
end Far
/-- ✱37·712 `κ ⊂ R⃗‘‘β . ≡ . (∃γ) . γ ⊂ β . κ = R⃗‘‘γ` -/
theorem not_37_712_functions : notTheorem% q37_712 MatricesOnly := fails% q37_712 fitB [re fitB r1, W1, at0]
  (fun _ R β κ => QF.and (QF.and (.neg (clsEx fun α => α ∈ (pf2 R)⃗ ʻʻ pf β)) (clsEx fun α => α ∈ clsApp κ)) (someImg (GivenTo (pf2 R)) (fun x z => .app2 R x z) β κ))
  (hand (hand (fact (no_imgTo (low_built _) _ W1) (hand r1_to r1_img)) at0_mem) (at0_img r1_to fun _ _ => Iff.rfl))
/-- ✱37·713 `κ ⊂ R⃖‘‘β . ≡ . (∃γ) . γ ⊂ β . κ = R⃖‘‘γ` -/
theorem not_37_713_functions : notTheorem% q37_713 MatricesOnly := fails% q37_713 fitB [re fitB r1', W1, at0]
  (fun _ R β κ => QF.and (QF.and (.neg (clsEx fun α => α ∈ (pf2 R)⃖ ʻʻ pf β)) (clsEx fun α => α ∈ clsApp κ)) (someImg (GivenFrom (pf2 R)) (fun x z => .app2 R z x) β κ))
  (hand (hand (fact (no_imgFrom (low_built _) _ W1) (hand r1_from r1_img')) at0_mem) (at0_img r1_from fun _ _ => Iff.rfl))
end WithoutRed
end PM

import PM.WithoutRed.Closed
import PM.WithoutRed.NotGiven
/-!
  Propositions of ✱37 that are no theorems when predicative functions of individuals are matrices, because the image `R‘‘β` of a class that is given, by a
  relation that is given, need not be given: the second of two files (docs/REDUCIBILITY_MAP_RELATIONS.md).

  The classes and relations are those of the structure of PM/WithoutRed/Limit.lean. The individuals are c, a₀, a₁, … and b₀, b₁, …, and a function of one of them
  is predicative if from some k on it has one value for c and all aₖ (`C`).

  M‘bₙ is aₙ, and for any other y M‘y is a₀. So M‘y exists for every y, and the relation M is predicative. But M‘‘V consists of all aₙ, without c, and is not
  given (`not_dom_M`). So `x ∈ M‘‘V` is false for every x, where `(∃y) . x = M‘y` is not. The propositions of ✱37·6 to ✱37·69, on relations R for which R‘y
  exists for every y in question, fail for this relation; for ✱37·65 another is taken.

  Fourteen are refuted also for systems that grant statements about classes and relations as functions of individuals (`MatrixContexts`). The other six have D or
  ᗡ in a premiss, or R_∈ on one side (✱37·12). That has to be given for the premiss, or the side, to be true, and they are theorems where F!{x̂(xRy)} is
  granted as a function of y (PM/WithoutRed/WithContexts.lean).
-/
namespace PM
namespace WithoutRed
open QF PStruct
open Far (Eqv all1 none1 some1 hasAll1 hasNone1)
open Limit (Pt Tail tail_mono)
namespace NoImage
open Closed
variable {s : Bool}

/-! ## The structure -/
/-- The individuals are c, a₀, a₁, …, b₀, b₁, …. A function of one is predicative if it has one value for c and all aₖ from some k on; a function of
    two is, if this holds of each argument, the other being fixed, and of both together. -/
def C : Choice where
  I := Pt
  one := Far.Local1 Eq Tail
  two := Far.Local2 Eq Tail Eq Tail
theorem down : Far.Down Tail := fun _ _ x h => tail_mono h x
theorem fit : Fit C where
  congr1 := fun h k => Far.Local1.congr k h
  congr2 := fun h k => Far.Local2.congr k h
  const := Far.Local1.const
  neg1 := Far.Local1.neg
  neg2 := Far.Local2.neg
  and1 := Far.Local1.and down
  and2 := Far.Local2.and down down
  fst := Far.Local1.fst
  swap := Far.Local2.swap
  left := fun k y => ⟨fun e => Far.Local2.ext k e rfl, Far.Local2.left k y⟩
  both := fun k => ⟨fun e => Far.Local2.ext k e e, fun c => Far.Local2.both k fun ⟨n, h⟩ => c ⟨n, fun x x' hx hx' => h x x' x x' hx hx' hx hx'⟩⟩
theorem one_of {χ : Pt → Prop} (h : ∃ n, ∀ k, n ≤ k → (χ (.a k) ↔ χ .c)) : C.one χ :=
  have ⟨n, h⟩ := h
  have e : ∀ x, Tail n x → Eqv (χ x) (χ .c) := fun
    | .c, _ => Eqv.refl _
    | .a k, hk => Eqv.of (h k hk)
    | .b _, hk => hk.elim
  ⟨fun e => e ▸ Eqv.refl _, fun c => c ⟨n, fun x x' hx hx' => (e x hx).trans (e x' hx').symm⟩⟩
theorem two_of {ρ : Pt → Pt → Prop} (hl : ∀ y, C.one fun x => ρ x y) (hr : ∀ x, C.one fun y => ρ x y) (hb : ∃ n, ∀ k m, n ≤ k → n ≤ m → (ρ (.a k) (.a m) ↔ ρ .c .c))
    (hc : ∃ n, ∀ k, n ≤ k → (ρ (.a k) .c ↔ ρ .c .c)) (hc' : ∃ n, ∀ k, n ≤ k → (ρ .c (.a k) ↔ ρ .c .c)) : C.two ρ :=
  have ⟨n, h⟩ := hb; have ⟨m, k⟩ := hc; have ⟨l, k'⟩ := hc'
  have e : ∀ x y, Tail (n + (m + l)) x → Tail (n + (m + l)) y → Eqv (ρ x y) (ρ .c .c) := fun
    | .c, .c, _, _ => Eqv.refl _
    | .a i, .a j, hi, hj => Eqv.of (h i j (Nat.le_trans (Nat.le_add_right _ _) hi) (Nat.le_trans (Nat.le_add_right _ _) hj))
    | .a i, .c, hi, _ => Eqv.of (k i (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) hi))
    | .c, .a j, _, hj => Eqv.of (k' j (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) hj))
    | .b _, _, hi, _ => hi.elim
    | .c, .b _, _, hj => hj.elim
    | .a _, .b _, _, hj => hj.elim
  ⟨fun e e' => e ▸ e' ▸ Eqv.refl _, fun y => Far.Local1.far (hl y), fun x => Far.Local1.far (hr x),
   fun c => c ⟨_, fun x x' y y' hx hx' hy hy' => (e x y hx hy).trans (e x' y' hx' hy').symm⟩⟩
/-- A class that has every aₖ for a member, and not c, is not predicative. -/
theorem not_one {χ : Pt → Prop} (h : ∀ n, χ (.a n)) (hc : ¬ χ .c) : ¬ C.one χ := fun k => Far.Local1.far k fun ⟨n, k⟩ =>
  (k (.a n) .c (Nat.le_refl n) trivial).mpr hc (h n)
theorem not_a {j k : Nat} (h : j + 1 ≤ k) : k ≠ j := fun e => Nat.not_succ_le_self j (e ▸ h)

/-! ## The relations used -/
/-- aₙ to bₙ, and a₀ to c and to every aₙ: one individual to each -/
def M : Pt → Pt → Prop
  | .a k, .b n => k = n
  | .a k, .a _ => k = 0
  | .a k, .c => k = 0
  | .b _, _ => False
  | .c, _ => False
def m : Pt → Pt
  | .b n => .a n
  | .a _ => .a 0
  | .c => .a 0
def num : Pt → Nat
  | .a n => n
  | .b n => n
  | .c => 0
theorem a_eq {k n : Nat} : k = n ↔ Pt.a k = Pt.a n := ⟨congrArg Pt.a, congrArg num⟩
theorem M_m : (x y : Pt) → (M x y ↔ x = m y)
  | .a _, .b _ => a_eq
  | .a _, .a _ => a_eq
  | .a _, .c => a_eq
  | .b _, .b _ => ⟨False.elim, fun h => nomatch h⟩
  | .b _, .a _ => ⟨False.elim, fun h => nomatch h⟩
  | .b _, .c => ⟨False.elim, fun h => nomatch h⟩
  | .c, .b _ => ⟨False.elim, fun h => nomatch h⟩
  | .c, .a _ => ⟨False.elim, fun h => nomatch h⟩
  | .c, .c => ⟨False.elim, fun h => nomatch h⟩
theorem one_a (n : Nat) : C.one fun x => x = .a n := one_of ⟨n + 1, fun _ hk => ⟨fun h => (not_a hk (a_eq.mpr h)).elim, fun h => nomatch h⟩⟩
theorem one_m : (y : Pt) → C.one fun x => x = m y
  | .b n => one_a n
  | .a _ => one_a 0
  | .c => one_a 0
theorem two_M : C.two M := two_of (fun y => fit.congr1 (fun x => Eqv.of (M_m x y).symm) (one_m y))
  (fun | .a _ => one_of ⟨0, fun _ _ => Iff.rfl⟩ | .b _ => one_of ⟨0, fun _ _ => Iff.rfl⟩ | .c => one_of ⟨0, fun _ _ => Iff.rfl⟩)
  ⟨1, fun _ _ hk _ => ⟨fun h => (not_a hk h).elim, False.elim⟩⟩ ⟨1, fun _ hk => ⟨fun h => (not_a hk h).elim, False.elim⟩⟩ ⟨0, fun _ _ => Iff.rfl⟩
abbrev M2 : den s C (Ty.pred2 .ind .ind) := re fit M two_M
abbrev M2' : den s C (Ty.pred2 .ind .ind) := re fit (fun x y => M y x) (fit.swap two_M)
/-- a₀ to everything -/
abbrev O2 : den s C (Ty.pred2 .ind .ind) := re fit (fun x _ => x = .a 0) (fit.fst (one_a 0))
/-- What has M to something is every aₙ and nothing else. So M‘‘V is not given. -/
theorem not_dom_M : ¬ C.one fun x => ∃ y, M x y := not_one (fun n => ⟨.b n, rfl⟩) fun ⟨_, h⟩ => h
theorem not_img_M : ¬ C.one fun x => ∃ y, True ∧ M x y := not_one (fun n => ⟨.b n, trivial, rfl⟩) fun ⟨_, _, h⟩ => h
theorem fn_M : Fn (m := s) M2 m := ⟨M_m, one_m⟩
theorem fn_O : Fn (m := s) O2 fun _ => .a 0 := ⟨fun _ _ => Iff.rfl, fun _ => one_a 0⟩
abbrev V1 : den s C (Ty.pred1 .ind) := univ fit
theorem V1_all : holds (m := s) (all1 V1) := univ_all fit
theorem V1_some : holds (m := s) (some1 V1) := ex_is (pt .c) fun n => n trivial
theorem V1_has : holds (m := s) (hasAll1 (den s C) .ind) := ex_is V1 V1_all
theorem O1_none : holds (m := s) (none1 (null fit)) := null_none fit
theorem M_noDom : holds (m := s) (noDom M2) := noDom_true fit not_dom_M
theorem M_noCdom : holds (m := s) (noCdom M2') := noCdom_true fit not_dom_M
theorem M_cdom : holds (m := s) (allCdom M2) := allCdom_true fun y => ⟨m y, (M_m _ y).mpr rfl⟩
theorem M_dom : holds (m := s) (allDom M2') := allDom_true fun y => ⟨m y, (M_m _ y).mpr rfl⟩
section
variable {V : Ty → Type}
/-- R‘‘β is not given -/
abbrev noImg (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) : QF V := .neg (ex fun α : V (Ty.pred1 .ind) => .all fun x => iff (.app1 α x) (ex fun y => QF.and (.app1 β y) (.app2 R x y)))
/-- `E!!R‘‘β` -/
abbrev one2 (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) : QF V := .all fun y => imp (.app1 β y) (ex fun z => only R y z)
/-- x is what has P to what has Q to z -/
abbrev only2 (P Q : V (Ty.pred2 .ind .ind)) (z x : V .ind) : QF V := .all fun x' => iff (ex fun w => QF.and (only Q z w) (.app2 P x' w)) (ident x' x)
end
theorem img_at (R : den s C (Ty.pred2 .ind .ind)) (β : den s C (Ty.pred1 .ind)) (x : den s C .ind) :
    holds (ex fun y => QF.and (.app1 β y) (.app2 R x y)) ↔ ¬¬ ∃ y, β.1 y ∧ R.1 x.1 y := by refine ex_at (P := fun y => β.1 y ∧ R.1 x.1 y) fun _ => ?_; exact and_of Iff.rfl Iff.rfl
theorem M_noImg : holds (m := s) (noImg M2 V1) := no_one fit (img_at M2 V1) not_img_M
theorem M_one2 : holds (m := s) (one2 M2 V1) := fun y => (struct s C).holds_imp.mpr fun _ => ex_is _ (fn_M.only fit y)
theorem two_at {P Q : den s C (Ty.pred2 .ind .ind)} {f g : Pt → Pt} (hP : Fn P f) (hQ : Fn Q g) (z : den s C .ind) : holds (m := s) (only2 P Q z (pt (f (g z.1)))) := fun x =>
  iff_of (hQ.then fit P x z) (ident_pt fit (hP.one _) x) (hP.is _ _)
theorem same_pt (x : Pt) : holds (m := s) (ident (V := den s C) (a := .ind) (pt x) (pt x)) := built fit (q13_15 _)
end NoImage
open NoImage Closed
/-- ✱37·262 `α ∩ ᗡ‘R = β ∩ ᗡ‘R . ⊃ . R‘‘α = R‘‘β` -/
theorem not_37_262_individuals : notTheorem% q37_262 MatrixIndividuals := lacks% q37_262 fit [M2, V1, V1]
  (fun V R α β => QF.and (QF.and (noDom R) (allCdom R)) (QF.and (QF.and (all1 α) (all1 β)) (GivenConvD V .ind .ind)))
  (and_is (and_is M_noDom M_cdom) (and_is (and_is V1_all V1_all) (convD_true fit)))
/-- ✱37·263 `α ∩ D‘R = β ∩ D‘R . ⊃ . R̆‘‘α = R̆‘‘β` -/
theorem not_37_263_individuals : notTheorem% q37_263 MatrixIndividuals := lacks% q37_263 fit [M2', V1, V1]
  (fun V R α β => QF.and (QF.and (noCdom R) (allDom R)) (QF.and (QF.and (all1 α) (all1 β)) (GivenD V .ind .ind)))
  (and_is (and_is M_noCdom M_dom) (and_is (and_is V1_all V1_all) (D_true fit)))
/-- ✱37·431 `α ⊂ D‘R . ⊃ : ∃!R̆‘‘α . ≡ . ∃!α` -/
theorem not_37_431_individuals : notTheorem% q37_431 MatrixIndividuals := lacks% q37_431 fit [M2', V1]
  (fun V R α => QF.and (QF.and (noCdom R) (allDom R)) (QF.and (QF.and (all1 α) (some1 α)) (QF.and (GivenD V .ind .ind) (hasAll1 V .ind))))
  (and_is (and_is M_noCdom M_dom) (and_is (and_is V1_all V1_some) (and_is (D_true fit) V1_has)))
/-- ✱37·44 `ᗡ‘R = V . ⊃ : ∃!R‘‘β . ≡ . ∃!β` -/
theorem not_37_44_individuals : notTheorem% q37_44 MatrixIndividuals := lacks% q37_44 fit [M2, V1]
  (fun V R β => QF.and (QF.and (noDom R) (allCdom R)) (QF.and (QF.and (all1 β) (some1 β)) (QF.and (GivenConvD V .ind .ind) (hasAll1 V .ind))))
  (and_is (and_is M_noDom M_cdom) (and_is (and_is V1_all V1_some) (and_is (convD_true fit) V1_has)))
/-- ✱37·441 `D‘R = V . ⊃ : ∃!R̆‘‘α . ≡ . ∃!α` -/
theorem not_37_441_individuals : notTheorem% q37_441 MatrixIndividuals := lacks% q37_441 fit [M2', V1]
  (fun V R α => QF.and (QF.and (noCdom R) (allDom R)) (QF.and (QF.and (all1 α) (some1 α)) (QF.and (GivenD V .ind .ind) (hasAll1 V .ind))))
  (and_is (and_is M_noCdom M_dom) (and_is (and_is V1_all V1_some) (and_is (D_true fit) V1_has)))
/-- ✱37·45 `(y) . E!R‘y . ⊃ : ∃!R‘‘β . ≡ . ∃!β` -/
theorem not_37_45_either : (notTheorem% q37_45 MatrixIndividuals) ∧ notTheorem% q37_45 MatrixContexts := lacksBoth% q37_45 fit [M2, V1]
  (fun _ R β => QF.and (QF.and (noDom R) (.all fun y => ex fun z => only R y z)) (QF.and (all1 β) (some1 β)))
  (and_is (and_is M_noDom fun y => ex_is _ (fn_M.only fit y)) (and_is V1_all V1_some))
/-- ✱37·451 `(x) . E!R̆‘x . ⊃ : ∃!R̆‘‘α . ≡ . ∃!α` -/
theorem not_37_451_either : (notTheorem% q37_451 MatrixIndividuals) ∧ notTheorem% q37_451 MatrixContexts := lacksBoth% q37_451 fit [M2', V1]
  (fun _ R α => QF.and (QF.and (noCdom R) (.all fun x => ex fun z => .all fun y => iff (.app2 R x y) (ident y z))) (QF.and (all1 α) (some1 α)))
  (and_is (and_is M_noCdom fun y => ex_is _ (fn_M.only fit y)) (and_is V1_all V1_some))
/-- ✱37·6 `E!!R‘‘β . ⊃ . R‘‘β = x̂{(∃y) . y ∈ β . x = R‘y}` -/
theorem not_37_6_either : (notTheorem% q37_6 MatrixIndividuals) ∧ notTheorem% q37_6 MatrixContexts := lacksBoth% q37_6 fit [M2, V1] (fun _ R β => QF.and (noImg R β) (one2 R β)) (and_is M_noImg M_one2)
/-- ✱37·601 `(x) . E!R‘x . ⊃ . R‘‘V = x̂{(∃y) . x = R‘y}` -/
theorem not_37_601_either : (notTheorem% q37_601 MatrixIndividuals) ∧ notTheorem% q37_601 MatrixContexts := lacksBoth% q37_601 fit [M2]
  (fun _ R => QF.and (noDom R) (.all fun y => ex fun z => only R y z)) (and_is M_noDom fun y => ex_is _ (fn_M.only fit y))
/-- ✱37·61 `E!!R‘‘β . ⊃ : R‘‘β ⊂ α . ≡ : y ∈ β . ⊃_y . R‘y ∈ α` -/
theorem not_37_61_either : (notTheorem% q37_61 MatrixIndividuals) ∧ notTheorem% q37_61 MatrixContexts := lacksBoth% q37_61 fit [M2, null fit, V1]
  (fun _ R α β => QF.and (QF.and (noImg R β) (one2 R β)) (QF.and (some1 β) (none1 α))) (and_is (and_is M_noImg M_one2) (and_is V1_some O1_none))
/-- ✱37·63 `E!!R‘‘α . ⊃ : x ∈ R‘‘α . ⊃ₓ . ψx : ≡ : y ∈ α . ⊃_y . ψ(R‘y)` -/
theorem not_37_63_either : (notTheorem% q37_63 MatrixIndividuals) ∧ notTheorem% q37_63 MatrixContexts := lacksBoth% q37_63 fit [M2, V1, null fit]
  (fun _ R α ψ => QF.and (QF.and (noImg R α) (one2 R α)) (QF.and (some1 α) (none1 ψ))) (and_is (and_is M_noImg M_one2) (and_is V1_some O1_none))
/-- ✱37·64 `E!!R‘‘α . ⊃ : (∃y) . y ∈ α . ψ(R‘y) . ≡ . (∃x) . x ∈ R‘‘α . ψx` -/
theorem not_37_64_either : (notTheorem% q37_64 MatrixIndividuals) ∧ notTheorem% q37_64 MatrixContexts := lacksBoth% q37_64 fit [M2, V1, V1]
  (fun _ R α ψ => QF.and (QF.and (noImg R α) (one2 R α)) (QF.and (some1 α) (all1 ψ))) (and_is (and_is M_noImg M_one2) (and_is V1_some V1_all))
namespace NoImage
variable {s : Bool}
/-- the class of a₀ alone, that of b₀ alone, and that of all bₙ -/
abbrev A1 : den s C (Ty.pred1 .ind) := cl (fun x => x = Pt.a 0) (one_a 0)
def isB : Pt → Prop
  | .b _ => True
  | .a _ => False
  | .c => False
abbrev B1 : den s C (Ty.pred1 .ind) := cl isB (one_of ⟨0, fun _ _ => Iff.rfl⟩)
def isB0 : Pt → Prop
  | .b n => n = 0
  | .a _ => False
  | .c => False
abbrev B0 : den s C (Ty.pred1 .ind) := cl isB0 (one_of ⟨0, fun _ _ => Iff.rfl⟩)
/-- a₀ and nothing else has M to a member of the class of b₀ alone. -/
theorem A1_img (x : Pt) : x = Pt.a 0 ↔ ∃ y, isB0 y ∧ M x y := by
  constructor
  · intro h; subst h; exact ⟨.b 0, rfl, rfl⟩
  · intro ⟨y, h, k⟩
    cases y with
    | b n => exact ((show n = 0 from h) ▸ (M_m x (.b n)).mp k : x = Pt.a 0)
    | a => exact h.elim
    | c => exact h.elim
/-- bₙ to aₙ and to itself -/
def K : Pt → Pt → Prop
  | .b n, .b k => n = k
  | .b n, .a k => n = k
  | .b _, .c => False
  | .a _, _ => False
  | .c, _ => False
theorem two_K : C.two K := two_of
  (fun | .a _ => one_of ⟨0, fun _ _ => Iff.rfl⟩ | .b _ => one_of ⟨0, fun _ _ => Iff.rfl⟩ | .c => one_of ⟨0, fun _ _ => Iff.rfl⟩)
  (fun | .a _ => one_of ⟨0, fun _ _ => Iff.rfl⟩ | .b n => one_of ⟨n + 1, fun _ hk => ⟨fun h => (not_a hk (Eq.symm h)).elim, False.elim⟩⟩ | .c => one_of ⟨0, fun _ _ => Iff.rfl⟩)
  ⟨0, fun _ _ _ _ => Iff.rfl⟩ ⟨0, fun _ _ => Iff.rfl⟩ ⟨0, fun _ _ => Iff.rfl⟩
abbrev K2 : den s C (Ty.pred2 .ind .ind) := re fit K two_K
theorem K_b (n : Nat) : (x : Pt) → (K x (.b n) ↔ x = .b n)
  | .b _ => ⟨congrArg Pt.b, congrArg num⟩
  | .a _ => ⟨False.elim, fun h => nomatch h⟩
  | .c => ⟨False.elim, fun h => nomatch h⟩
theorem one_b (n : Nat) : C.one fun x => x = .b n := one_of ⟨0, fun _ _ => ⟨(fun h => nomatch h), fun h => nomatch h⟩⟩
theorem img_true (R : den s C (Ty.pred2 .ind .ind)) (β : den s C (Ty.pred1 .ind)) (x : den s C .ind) : holds (m := s) ((pf2 R ʻʻ pf β) x) ↔ ¬¬ ∃ y, β.1 y ∧ R.1 x.1 y :=
  ((struct s C).holds_iff.mp (built fit (img_is R β x))).trans (img_at R β x)
where
  img_is {V : Ty → Type} {S : Sys V} (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (x : V .ind) :
      QThm S (iff ((pf2 R ʻʻ pf β) x) (ex fun y => QF.and (.app1 β y) (.app2 R x y))) :=
    q10_11_281 fun y => qandIffCongr (spared_20_3 β y) ((spared% q21_3 pred bare) R x y)
/-- R_∈ for the relation M -/
abbrev MEps : den false C (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)) := ⟨fun α β => ∀ x, Eqv (α x) (∃ y, β y ∧ M x y), fun _ => ⟨Two.any (a := Ty.pred1 .ind) (fun e _ => nomatch e) _,
  fun _ => One.any (a := Ty.pred1 .ind) (fun e => nomatch e) _, fun _ => One.any (a := Ty.pred1 .ind) (fun e => nomatch e) _⟩⟩
theorem M_eps (α β : den false C (Ty.pred1 .ind)) : holds (m := false) (iff ((pf2 M2)₍∈₎ (pf α) (pf β)) (relCCApp MEps (pf α) (pf β))) := by
  refine (struct false C).holds_iff.mpr ((clsEq_at fit α (χ := fun x => ∃ y, β.1 y ∧ M x y) (img_true M2 β)).trans ⟨fun h => ?_, fun h x => ?_⟩)
  · exact ex_is α (and_is (fun _ => (struct false C).holds_iff.mpr Iff.rfl) (ex_is β (and_is (fun _ => (struct false C).holds_iff.mpr Iff.rfl) fun n => n h)))
  · refine clsEq_at.stable fun c => (struct false C).holds_ex.mp h fun ⟨θ, h⟩ => ?_
    have ⟨h1, h2⟩ := (struct false C).holds_and.mp h
    refine (struct false C).holds_ex.mp h2 fun ⟨η, h2⟩ => ?_
    have ⟨h3, h4⟩ := (struct false C).holds_and.mp h2
    have e1 (y : Pt) : Eqv (η.1 y) (β.1 y) := Eqv.of_nn ((struct false C).holds_iff.mp (h3 (pt y)))
    exact h4 fun h4 => c ((Eqv.of_nn ((struct false C).holds_iff.mp (h1 (pt x)))).symm.trans ((h4 x).trans (Far.Eqv.ex fun y => (e1 y).and (Eqv.refl _))))
/-- so `R_∈ = Q` is true of M and this relation. -/
theorem M_eps_true : holds (m := false) (relCCEq (pf2 M2)₍∈₎ (relCCApp MEps)) := ex_is MEps (and_is (fun α β => M_eps α β)
  (ex_is MEps (and_is (fun _ _ => (struct false C).holds_iff.mpr Iff.rfl) (built fit (q13_15 MEps)))))
end NoImage
/-- ✱37·12 `(β) . R‘‘β = Q‘β . ≡ . R_∈ = Q`: the second side is true for the relation M, and the first is not, since M‘‘V is not given. -/
theorem not_37_12_individuals : notTheorem% q37_12 MatrixIndividuals := fun _ hS h => by
  have k := ((struct false C).holds_iff.mp (Closed.sound fit (hS _) (h (den false C) M2 MEps))).mpr M_eps_true V1
  refine (struct false C).holds_ex.mp k fun ⟨θ, k⟩ => (struct false C).holds_ex.mp ((struct false C).holds_and.mp k).2 fun ⟨φ, k⟩ => not_img_M ?_
  exact fit.congr1 (fun x => Eqv.of_nn (((struct false C).holds_iff.mp (((struct false C).holds_and.mp k).1 (pt x))).trans (img_true M2 V1 (pt x)))) (one_to (φ.2 rfl))
namespace NoImage
variable {s : Bool}
/-- a₀ is what has M to what has M to any z. -/
theorem mm : (z : Pt) → holds (ident (V := den s C) (a := .ind) (pt (Pt.a 0)) (pt (m (m z))))
  | .a _ => same_pt _
  | .b _ => same_pt _
  | .c => same_pt _
theorem O_some : holds (m := s) (ex fun x => ex fun y => QF.and (.app1 V1 y) (.app2 O2 x y)) := ex_is (pt (Pt.a 0)) (ex_is (pt Pt.c) (and_is (fun n => n trivial) fun n => n rfl))
end NoImage
/-- ✱37·35 `(z) . R‘z = P‘Q‘z . ⊃ . (γ) . R‘‘γ = P‘‘Q‘‘γ` -/
theorem not_37_35_either : (notTheorem% q37_35 MatrixIndividuals) ∧ notTheorem% q37_35 MatrixContexts := lacksBoth% q37_35 fit [O2, M2, M2]
  (fun V R P Q => QF.and (QF.and (.all fun z => ex fun u => QF.and (only R z u) (ex fun v => QF.and (only2 P Q z v) (ident u v))) (SameMembers V))
    (ex fun γ => QF.and (noImg Q γ) (ex fun x => ex fun y => QF.and (.app1 γ y) (.app2 R x y))))
  (and_is (and_is (fun z => ex_is (pt (Pt.a 0)) (and_is (fn_O.only fit z) (ex_is (pt (m (m z.1))) (and_is (two_at fn_M fn_M z) (mm z.1))))) (same_members_true fit))
    (ex_is V1 (and_is M_noImg O_some)))
namespace NoImage
variable {s : Bool}
/-- x is a member of P‘‘Q‘‘γ, where Q‘‘γ has to be given -/
abbrev inImg2 {V : Ty → Type} (P Q : V (Ty.pred2 .ind .ind)) (γ : V (Ty.pred1 .ind)) (x : V .ind) : QF V := ex fun y => QF.and
  (ex fun φ : V (Ty.pred1 .ind) => QF.and (.all fun x => iff (.app1 φ x) (ex fun y => QF.and (.app1 γ y) (.app2 Q x y))) (.app1 φ y)) (.app2 P x y)
theorem not_inImg2 (P : den s C (Ty.pred2 .ind .ind)) (x : den s C .ind) : holds (m := s) (.neg (inImg2 P M2 V1 x)) := fun h => (struct s C).holds_ex.mp h fun ⟨_, h⟩ =>
  (struct s C).holds_ex.mp ((struct s C).holds_and.mp h).1 fun ⟨φ, h⟩ => M_noImg (ex_is φ ((struct s C).holds_and.mp h).1)
end NoImage
/-- ✱37·353 `(z) . R‘S‘z = P‘Q‘z . ⊃ . (γ) . R‘‘S‘‘γ = P‘‘Q‘‘γ` -/
theorem not_37_353_either : (notTheorem% q37_353 MatrixIndividuals) ∧ notTheorem% q37_353 MatrixContexts := lacksBoth% q37_353 fit [O2, O2, M2, M2]
  (fun V R S P Q => QF.and (.all fun z => ex fun u => QF.and (only2 R S z u) (ex fun v => QF.and (only2 P Q z v) (ident u v)))
    (QF.and (SameMembers V) (ex fun γ => QF.and (ex fun x => inImg2 R S γ x) (.all fun x => .neg (inImg2 P Q γ x)))))
  (and_is (fun z => ex_is (pt (Pt.a 0)) (and_is (two_at fn_O fn_O z) (ex_is (pt (m (m z.1))) (and_is (two_at fn_M fn_M z) (mm z.1))))) (and_is (same_members_true fit)
    (ex_is V1 (and_is (ex_is (pt (Pt.a 0)) (ex_is (pt (Pt.a 0)) (and_is (ex_is A1 (and_is
      (fun x => iff_of Iff.rfl (img_at O2 V1 x) ⟨fun h => ⟨Pt.c, trivial, h⟩, fun ⟨_, _, h⟩ => h⟩) fun n => n rfl)) fun n => n rfl))) (not_inImg2 M2)))))
/-- ✱37·65 `E!!R‘‘β . α ⊂ R‘‘β . ⊃ . α = R‘‘(R̆‘‘α ∩ β)`: here R has bₙ to aₙ too, which are not in β, and so R̆‘‘α is not given. -/
theorem not_37_65_either : (notTheorem% q37_65 MatrixIndividuals) ∧ notTheorem% q37_65 MatrixContexts := lacksBoth% q37_65 fit [K2, B1, B1]
  (fun V R α β => QF.and (QF.and (one2 R β)
      (.all fun x => imp (.app1 α x) (ex fun φ : V (Ty.pred1 .ind) => QF.and (.all fun x => iff (.app1 φ x) (ex fun y => QF.and (.app1 β y) (.app2 R x y))) (.app1 φ x))))
    (QF.and (.neg (ex fun φ : V (Ty.pred1 .ind) => .all fun y => iff (.app1 φ y) (ex fun x => QF.and (.app1 α x) (.app2 R x y)))) (some1 α)))
  (and_is (and_is
    (fun y => (struct _ C).holds_imp.mpr fun h => (struct _ C).stable _ fun n => h fun h => n (match y, h with
      | ⟨.b k, _⟩, _ => ex_is (pt (Pt.b k)) fun x => iff_of Iff.rfl (ident_pt fit (one_b k) x) (K_b k x.1)))
    (fun x => (struct _ C).holds_imp.mpr fun h => ex_is B1 (and_is (fun x => iff_of Iff.rfl (img_at K2 B1 x) ⟨fun h => ⟨x.1, h, (match x, h with | ⟨.b _, _⟩, _ => rfl)⟩, fun ⟨y, _, h⟩ =>
      match x, y, h with | ⟨.b _, _⟩, _, _ => trivial⟩) h)))
    (and_is (no_one fit (χ := fun y => ∃ x, isB x ∧ K x y) (fun y => by refine ex_at (C := C) (P := fun x => isB x ∧ K x y.1) fun _ => ?_; exact and_of Iff.rfl Iff.rfl)
      (not_one (fun n => ⟨.b n, trivial, rfl⟩) fun ⟨x, _, h⟩ => match x, h with | .b _, h => h)) (ex_is (pt (Pt.b 0)) fun n => n trivial)))
/-- ✱37·66 `E!!R‘‘β . ⊃ : α ⊂ R‘‘β . ≡ . (∃γ) . γ ⊂ β . α = R‘‘γ` -/
theorem not_37_66_either : (notTheorem% q37_66 MatrixIndividuals) ∧ notTheorem% q37_66 MatrixContexts := lacksBoth% q37_66 fit [M2, A1, V1]
  (fun V R α β => QF.and (QF.and (noImg R β) (one2 R β)) (QF.and (some1 α) (ex fun γ : V (Ty.pred1 .ind) => QF.and (.all fun x => imp (.app1 γ x) (.app1 β x))
    (.all fun x => iff (.app1 α x) (ex fun y => QF.and (.app1 γ y) (.app2 R x y))))))
  (and_is (and_is M_noImg M_one2) (and_is (ex_is (pt (Pt.a 0)) fun n => n rfl) (ex_is B0 (and_is (fun _ => (struct _ C).holds_imp.mpr fun _ n => n trivial)
    fun x => iff_of Iff.rfl (img_at M2 B0 x) (A1_img x.1)))))
/-- ✱37·67 `z ∈ γ . ⊃_z . E!R‘S‘z : ⊃ . R‘‘S‘‘γ = x̂{(∃z) . z ∈ γ . x = R‘S‘z}` -/
theorem not_37_67_either : (notTheorem% q37_67 MatrixIndividuals) ∧ notTheorem% q37_67 MatrixContexts := lacksBoth% q37_67 fit [M2, M2, V1]
  (fun V R S γ => QF.and (QF.and (.all fun z => imp (.app1 γ z) (ex fun u => only2 R S z u)) (noImg S γ)) (QF.and (some1 γ) (SameMembers V)))
  (and_is (and_is (fun z => (struct _ C).holds_imp.mpr fun _ => ex_is _ (two_at fn_M fn_M z)) M_noImg) (and_is V1_some (same_members_true fit)))
/-- ✱37·68 `z ∈ γ . ⊃_z . P‘Q‘z = R‘z : ⊃ . P‘‘Q‘‘γ = R‘‘γ` -/
theorem not_37_68_either : (notTheorem% q37_68 MatrixIndividuals) ∧ notTheorem% q37_68 MatrixContexts := lacksBoth% q37_68 fit [M2, M2, O2, V1]
  (fun V P Q R γ => QF.and (QF.and (.all fun z => imp (.app1 γ z) (ex fun u => QF.and (only2 P Q z u) (ex fun v => QF.and (only R z v) (ident u v)))) (noImg Q γ))
    (QF.and (ex fun x => ex fun y => QF.and (.app1 γ y) (.app2 R x y)) (SameMembers V)))
  (and_is (and_is (fun z => (struct _ C).holds_imp.mpr fun _ => ex_is (pt (m (m z.1))) (and_is (two_at fn_M fn_M z) (ex_is (pt (Pt.a 0)) (and_is (fn_O.only fit z) (mm' z.1))))) M_noImg)
    (and_is O_some (same_members_true fit)))
where mm' {s : Bool} : (z : Pt) → holds (ident (V := den s C) (a := .ind) (pt (m (m z))) (pt (Pt.a 0)))
  | .a _ => same_pt _
  | .b _ => same_pt _
  | .c => same_pt _
/-- ✱37·69 `y ∈ β . ⊃_y . R‘y = S‘y : ⊃ . R‘‘β = S‘‘β` -/
theorem not_37_69_either : (notTheorem% q37_69 MatrixIndividuals) ∧ notTheorem% q37_69 MatrixContexts := lacksBoth% q37_69 fit [M2, M2, V1]
  (fun _ R S β => QF.and (.all fun y => imp (.app1 β y) (ex fun u => QF.and (only R y u) (ex fun v => QF.and (only S y v) (ident u v)))) (noImg R β))
  (and_is (fun y => (struct _ C).holds_imp.mpr fun _ => ex_is _ (and_is (fn_M.only fit y) (ex_is _ (and_is (fn_M.only fit y) (same_pt _))))) M_noImg)
end WithoutRed
end PM

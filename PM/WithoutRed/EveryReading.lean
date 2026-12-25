import PM.WithoutRed.Exchange
import PM.WithoutRed.Domain
/-!
  Propositions of ✱33, ✱37 and ✱38 that are no theorems in the systems for the readings of "predicative" that docs/REDUCIBILITY_MAP_RELATIONS.md compares. What is
  refuted here under `IndividualsOnly r` or `FirstOrderOnly r` (PM/WithoutRed/Periodic.lean) for both r fails on all three readings; what is refuted for `.second`
  alone fails on the second and the third, and for `.first` alone on the first and the second. The structure is that of PM/WithoutRed/Exchange.lean, in which
  (∃y) . xRy, with y an individual, is always given. The last two sections refute ✱38·2·31 and ✱37·71·711 under `MatrixIndividuals` and `MatricesOnly`.

  "There is a class". For a relation R of an individual to a class, and a class κ of classes, R‘‘κ is x̂{(∃α) . α ∈ κ . xRα} (✱37·01).
  Its defining function has an apparent variable for classes, that is, for predicative functions, and x is an individual. PM names such
  a function among those of an individual that "we shall not call predicative" (p. 171, under (3): `(∃φ) . φ!x`), and says that the
  axiom "is equivalent to the assumption that 'any combination or disjunction of predicates is equivalent to a single predicate'" (p. 61).
  The simplest case is `(∃φ) . f!(φ!ẑ) . φ!x`, which no predicative function need have the values of (`not_12_1_some`). In the
  structure R‘‘κ need not be given. Neither need the class x̂{(∃φ) . xRφ} be, if R is a relation of individuals to functions φ!ẑ, so that
  ✱33·13 fails for such relations (`not_33_13_to_functions`); for a relation between individuals x̂{(∃y) . xRy} is given. And these fail:
    ✱37·351, ✱37·354       R‘‘κ and S‘‘κ are such classes.
    ✱37·71, ✱37·711        (Cnv‘R⃗)‘‘κ comes to ŷ{(∃α) . α ∈ κ . α = x̂(xRy)}, and likewise for R⃖.
    ✱37·712, ✱37·713       They ask for a γ such that κ = R⃗‘‘γ, or κ = R⃖‘‘γ. In the structure no given γ is such, for one κ and R.
    ✱38·2, ✱38·22, ✱38·23  With a class for x, α ♀,, y is û{(∃x) . x ∈ α . u(♀y)x} (✱38·03). These three are refuted under
                           `FirstOrderOnly .second` only. For the ♀ of the refutation ✱38·2 is a theorem under another condition
                           (`const_38_2_class`, PM/WithoutRed/RenamingMatrices.lean).
  PM has the first six from ✱37·35, ✱37·353, ✱37·65 and ✱37·66 by putting a relation of classes for one of the relations there. For
  relations between individuals those four are theorems on the second and the third reading.

  Identity of individuals. ✱38·1, ✱38·101, ✱38·11, ✱38·12, ✱38·13, ✱38·131, ✱38·21 and ✱38·24 fail for operations whose values are
  individuals. x♀ is the relation of u to y when u = x ♀ y (✱38·01), and by ✱13·01 `u = z` is `(φ) : φ!u . ⊃ . φ!z`, with an apparent
  variable for predicative functions. This too is among PM's examples (p. 171, `φ!x . ⊃_φ . φ!a`), and "is not a function of the form
  φ!x" (p. 54). In the structure no predicative function is true of the individual c alone, and for x ♀ y = c nothing has the relation
  x♀ to anything. The signs that PM names for ♀, ∩, ∪, | and the others, have classes and relations for values, not individuals.

  Under `FirstOrderOnly .first` ✱38·22, ✱38·23 and ✱38·3 fail for individuals too, with x ♀ y = y (`fails_38_22_first` and the like). The system of the second reading
  meets both `IndividualsOnly .first` and `IndividualsOnly .second` (`individualsOnly_onIndividuals`, `individualsOnly_onIndividuals_second`), so that what is refuted
  under either, or under `FirstOrderOnly` of either, fails on it.

  The letters of the propositions of ✱37 stand here for predicative functions, and so does α in ✱38. So the propositions fail as the
  library states them, for any function.

  Statements about classes. ✱37·71·711·712·713 are refuted under `IndividualsOnly`, and the others under the weaker `FirstOrderOnly`, in the second structure of
  PM/WithoutRed/Exchange.lean. The systems for the readings meet the second also if statements about classes are granted besides as functions of individuals
  (PM/WithoutRed/Contexts.lean). Then the four are theorems on the third reading (PM/WithoutRed/Given.lean).
-/
namespace PM
namespace WithoutRed
open QF

/-! ## The bound, and the systems of the three readings -/
section
variable {V : Ty → Type} {S : Sys V}
/-- Where predicative functions of an individual are matrices, they have no apparent variables but individuals. -/
theorem MatrixIndividuals.individualsOnly (h : MatrixIndividuals S) : IndividualsOnly .first S :=
  ⟨h.red, fun hc ψ hψ => fi_written (h.one hc ψ hψ) rfl .z, fun hc ψ hψ => fi_written2 (h.two hc ψ hψ) rfl rfl,
   fun hc _ _ hb ψ hψ y => fi_written (h.left hc hb ψ hψ y) rfl .z, fun hc _ _ ha ψ hψ x => fi_written (h.right hc ha ψ hψ x) rfl .z⟩
/-- The second reading: for functions of individuals, apparent variables for individuals; for functions of functions, matrices. -/
theorem individualsOnly_onIndividuals : IndividualsOnly .first (sysOnIndividuals (V := V)) :=
  have h := individualsOnly_within (V := V) .individuals
  ⟨rfl, fun hc ψ hψ => (h.one hc ψ hψ).first, fun hc ψ hψ => (h.two hc ψ hψ).first,
   fun _ _ _ hb _ h y => fi_written ((adm2I_fn _ _ (fun _ e => hb e) h.2).sections.1 y) rfl .z,
   fun _ _ _ ha _ h x => fi_written ((adm2I_fn _ _ (fun e _ => ha e) h.2).sections.2 x) rfl .z⟩
/-- It does not grant F!(φ!ẑ, x) as a function of x, and so it is within the bound of the third reading too: what fails there for that
    reason fails on the second reading. -/
theorem individualsOnly_onIndividuals_second : IndividualsOnly .second (sysOnIndividuals (V := V)) :=
  have h := individualsOnly_within (V := V) .individuals
  ⟨rfl, h.one, h.two, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
end

section Star37
namespace Exchange
open Limit (Pt)
open Arg (Sym)
open PStruct (Given given_app holds_el holds_eq holds_mem holds_rel given_rel mem_of_given rel_of_given)
variable {s : Bool} {r : Reading}
abbrev I : Arg := .ind .ind
abbrev K : Arg := .cls I

/-! ## Equality among the b's -/
/-- `x = y`, both being among the bₙ -/
def SameB (x y : Pt) : Prop := ∃ n, x = .b n ∧ y = .b n
theorem sameB_rel (e : Corr) : ∀ {x x' y y' : Pt}, e.rel x x' → e.rel y y' → (SameB x y ↔ SameB x' y') := by
  intro x x' y y' hx hy
  constructor
  · intro ⟨n, h, h'⟩
    subst h; subst h'
    cases x' with
    | c => exact hx.elim
    | a _ => exact hx.elim
    | b m => cases y' with
      | c => exact hy.elim
      | a _ => exact hy.elim
      | b m' => exact ⟨m, rfl, congrArg Pt.b ((show e.to n = m' from hy).symm.trans hx)⟩
  · intro ⟨n, h, h'⟩
    subst h; subst h'
    cases x with
    | c => exact hx.elim
    | a _ => exact hx.elim
    | b m => cases y with
      | c => exact hy.elim
      | a _ => exact hy.elim
      | b m' =>
        have h1 : e.to m = n := hx
        have h2 : e.to m' = n := hy
        exact ⟨m, rfl, congrArg Pt.b ((e.of_to m').symm.trans ((congrArg e.of (h2.trans h1.symm)).trans (e.of_to m)))⟩
def eqB : den s r (Ty.pred2 .ind .ind) := ⟨SameB, fun _ => fun c => c ⟨0, fun e _ _ _ _ _ hx hy => not_congr (not_congr (sameB_rel (e.at s) hx hy))⟩⟩
theorem sameB_self (n : Nat) : SameB (.b n) (.b n) := ⟨n, rfl, rfl⟩
theorem sameB_b {n : Nat} {y : Pt} (h : SameB (.b n) y) : y = .b n := have ⟨_, h1, h2⟩ := h; h2.trans h1.symm
theorem sameB_symm {x y : Pt} : SameB x y ↔ SameB y x := ⟨fun ⟨n, h, k⟩ => ⟨n, k, h⟩, fun ⟨n, h, k⟩ => ⟨n, k, h⟩⟩
theorem not_sameB {x y : Pt} (hy : ¬ Limit.IsB y) : ¬ SameB x y := fun ⟨_, _, h⟩ => hy (h ▸ trivial)
theorem rel_isB (e : Corr) : ∀ {x y : Pt}, e.rel x y → (Limit.IsB x ↔ Limit.IsB y)
  | .c, .c, _ => Iff.rfl
  | .c, .a _, _ => Iff.rfl
  | .a _, .c, _ => Iff.rfl
  | .a _, .a _, _ => Iff.rfl
  | .b _, .b _, _ => Iff.rfl
/-- xRy, R being this relation -/
theorem holds_sameB {x y : Pt} : holds (symHolds (V := den s r) (k := I) (l := I) x (pf2 eqB) y) ↔ ¬¬ SameB x y :=
  rel_of_given (M := struct s r) (k := I) (l := I) (χ := x) (η := y) (given_app (.rel I I) eqB) rfl rfl

/-! ## The classes R⃗‘y and R⃖‘y, for R this relation: the class of bₙ alone for bₙ, and Λ for the others -/
/-- θ has the values of `SameB x y`, as a function of x. -/
def IsAt (θ : den s r (Ty.pred1 .ind)) (y : Pt) : Prop := ∀ x : Pt, ¬¬ (struct s r).ap1 θ x ↔ ¬¬ SameB x y
def atB (y : Pt) : den s r (Ty.pred1 .ind) :=
  ⟨fun x => SameB x y, fun _ c => c ⟨num y + 1, fun e he _ _ h => not_congr (not_congr (sameB_rel (e.at s) h ((e.at s).self y (e.at_le he))))⟩⟩
theorem isAt_atB (y : Pt) : IsAt (atB (s := s) (r := r) y) y := fun _ => Iff.rfl
theorem isAt_stable {θ : den s r (Ty.pred1 .ind)} {y : Pt} (h : ¬¬ IsAt θ y) : IsAt θ y :=
  fun x => ⟨fun k c => h fun h => (h x).mp k c, fun k c => h fun h => (h x).mpr k c⟩
theorem isAt_congr {θ χ : den s r (Ty.pred1 .ind)} (h : Given K (Arg.app K θ) χ) {y : Pt} : IsAt θ y ↔ IsAt χ y :=
  ⟨fun k x => (h x).symm.trans (k x), fun k x => (h x).trans (k x)⟩
/-- For one θ, `IsAt θ y` has the values of a predicative function of y: if some bₙ is a member of the class, y is that bₙ
    or none, and if not, y is any that is no bₙ, or none. -/
theorem inv_isAt (θ : den s r (Ty.pred1 .ind)) : Inv1 (dom s r .ind) fun y : Pt => IsAt θ y := fun c =>
  have some_ (n : Nat) (hn : ¬¬ (struct s r).ap1 θ (.b n : Pt)) : False :=
    have at_ (z : Pt) : ¬¬ IsAt θ z ↔ ¬¬ (z = .b n ∧ IsAt θ (.b n)) :=
      ⟨fun h c => h fun h => (h (.b n)).mp hn fun k => c ⟨sameB_b k, sameB_b k ▸ h⟩, fun h c => h fun ⟨k, h⟩ => c (k ▸ h)⟩
    c ⟨n + 1, fun e he x y h => (at_ x).trans ((not_congr (not_congr (and_congr (rel_eq (d := .b n) nofun (e.at_le he) h) Iff.rfl))).trans (at_ y).symm)⟩
  have none_ (hn : ¬ ∃ n, ¬¬ (struct s r).ap1 θ (.b n : Pt)) : False :=
    have at_ : ∀ z : Pt, IsAt θ z ↔ (¬ Limit.IsB z ∧ ∀ x : Pt, ¬ (struct s r).ap1 θ x)
      | .b m => ⟨fun h => (hn ⟨m, (h (.b m)).mpr fun c => c (sameB_self m)⟩).elim, fun h => (h.1 trivial).elim⟩
      | .a m => ⟨fun h => ⟨id, fun x k => (h x).mp (fun c => c k) (not_sameB (y := .a m) id)⟩, fun h x => ⟨fun k => (k (h.2 x)).elim, fun k => (k (not_sameB (y := .a m) id)).elim⟩⟩
      | .c => ⟨fun h => ⟨id, fun x k => (h x).mp (fun c => c k) (not_sameB (y := .c) id)⟩, fun h x => ⟨fun k => (k (h.2 x)).elim, fun k => (k (not_sameB (y := .c) id)).elim⟩⟩
    c ⟨0, fun e _ x y h => not_congr (not_congr ((at_ x).trans ((and_congr (not_congr (rel_isB (e.at s) h)) Iff.rfl).trans (at_ y).symm)))⟩
  none_ fun ⟨n, h⟩ => some_ n h
def refB : den s r (Ty.pred2 (Ty.pred1 .ind) .ind) := ⟨fun θ y => IsAt θ y, fun _ => match r with
  | .first => fun _ θ => inv_isAt θ
  | .second => fun h => nomatch h⟩
/-- A relation R of a class to an individual with αRy when α is the class of y alone, y being a b, or Λ, y being none -/
def AtRel (R : Sym (den s r) (.rel K I)) : Prop := ∀ (θ : den s r (Ty.pred1 .ind)) (y : Pt), holds (R (Arg.app K θ) y) ↔ IsAt θ y
theorem AtRel.given {R : Sym (den s r) (.rel K I)} (hR : AtRel R) : Given (.rel K I) R refB :=
  given_rel fun θ _ y ζ h k => (hR θ y).trans ((isAt_congr h).trans ⟨fun h c => c ((show (y : Pt) = ζ from k) ▸ h), fun h => (show (y : Pt) = ζ from k) ▸ isAt_stable h⟩)
theorem AtRel.ref : AtRel (s := s) (r := r) (pf2 eqB)⃗ := fun θ _ =>
  (holds_eq (k := K)).trans ⟨fun h x => ⟨fun k c => h fun ⟨_, h1, h2⟩ => holds_sameB.mp ((h2 x).mpr ((h1 x).mp k)) c,
      fun k c => h fun ⟨_, h1, h2⟩ => (h1 x).mpr ((h2 x).mp (holds_sameB.mpr k)) c⟩,
    fun h c => c ⟨θ, given_app K θ, fun x => holds_sameB.trans (h x).symm⟩⟩
theorem AtRel.rela : AtRel (s := s) (r := r) (pf2 eqB)⃖ := fun θ _ =>
  (holds_eq (k := K)).trans ⟨fun h x => ⟨fun k c => h fun ⟨_, h1, h2⟩ => holds_sameB.mp ((h2 x).mpr ((h1 x).mp k)) fun k => c (sameB_symm.mp k),
      fun k c => h fun ⟨_, h1, h2⟩ => (h1 x).mpr ((h2 x).mp (holds_sameB.mpr fun c => k fun k => c (sameB_symm.mp k))) c⟩,
    fun h c => c ⟨θ, given_app K θ, fun x => holds_sameB.trans ((not_congr (not_congr sameB_symm)).trans (h x).symm)⟩⟩

/-! ## ✱37·71 to ✱37·713: no class consists of every other bₙ -/
/-- A predicative function of individuals that is true of every bₙ with an even n is true of one with an odd n. -/
theorem odd_of_even (φ : den true r (Ty.pred1 .ind)) (h : ∀ n, ¬¬ (struct true r).ap1 φ (.b (2 * n) : Pt)) :
    ¬¬ ∃ n, ¬¬ (struct true r).ap1 φ (.b (2 * n + 1) : Pt) := fun c => prop1 φ fun ⟨n, i⟩ =>
  have h1 : n ≤ 2 * n := Nat.le_trans (Nat.le_add_right n n) (Nat.le_of_eq (Nat.two_mul n).symm)
  c ⟨n, (i (.swap n (2 * n) (2 * n + 1) h1 (Nat.le_succ_of_le h1)) (Nat.le_refl n) (.b (2 * n)) (.b (2 * n + 1))
    (ite_eq_left (c := 2 * n = 2 * n) rfl)).mp (h n)⟩
theorem even_ne_odd : ∀ m n : Nat, 2 * m ≠ 2 * n + 1
  | 0, _, h => nomatch h
  | _ + 1, 0, h => nomatch Nat.succ.inj h
  | m + 1, n + 1, h => even_ne_odd m n (Nat.succ.inj (Nat.succ.inj h))
/-- the class κ of the classes of one bₙ, n even -/
def evens : den true r (Ty.pred1 (Ty.pred1 .ind)) := ⟨fun φ => ∃ n, IsAt φ (.b (2 * n)), fun _ => inv_fn _⟩
theorem holds_evens {θ : den true r (Ty.pred1 .ind)} : holds (clsApp evens (Arg.app K θ)) ↔ ¬¬ ∃ n, IsAt θ (.b (2 * n)) :=
  (holds_el K _ _).trans ⟨fun h c => h fun ⟨_, e, h⟩ => h fun ⟨n, h⟩ => c ⟨n, (isAt_congr e).mpr h⟩, fun h c => h fun h => c ⟨θ, given_app K θ, fun c => c h⟩⟩
/-- Nor has any predicative function the values of `(∃φ) . κ!φ . φ!x`: it would be true of just these bₙ. -/
theorem no_some_even (ψ : den true r (Ty.pred1 .ind)) :
    ¬ ∀ x : Pt, holds (s := true) (r := r) (ex fun φ => QF.and (.app1 evens φ) (.app1 φ x)) ↔ ¬¬ (struct true r).ap1 ψ x := fun h =>
  odd_of_even ψ (fun n => (h (.b (2 * n))).mp (holds_ex.mpr fun c => c ⟨atB (.b (2 * n)), holds_and.mpr
    ⟨fun c => c ⟨n, isAt_atB _⟩, fun c => c (sameB_self _)⟩⟩)) fun ⟨n, k⟩ =>
      holds_ex.mp ((h (.b (2 * n + 1))).mpr k) fun ⟨_, t⟩ => (holds_and.mp t).1 fun ⟨m, i⟩ =>
        (i (.b (2 * n + 1))).mp (holds_and.mp t).2 fun e => even_ne_odd m n (b_inj (sameB_b e))
/-- Nor has any predicative function the values of κ!{x̂(xRy)}, that is, by ✱20·01, of `(∃θ) : θ!x . ≡ₓ . xRy : κ!(θ!ẑ)`, for R the equality of
    b's: it too would be true of just these bₙ. -/
theorem no_context (ψ : den true r (Ty.pred1 .ind)) :
    ¬ ∀ y : Pt, holds (s := true) (r := r) (cls (fun x => .app2 eqB x (y : den true r .ind)) fun θ => .app1 evens θ) ↔ ¬¬ (struct true r).ap1 ψ y := fun h =>
  odd_of_even ψ (fun n => (h (.b (2 * n))).mp (holds_ex.mpr fun c => c ⟨atB (.b (2 * n)), holds_and.mpr
    ⟨fun _ => holds_iff.mpr Iff.rfl, fun c => c ⟨n, isAt_atB _⟩⟩⟩)) fun ⟨n, k⟩ =>
      holds_ex.mp ((h (.b (2 * n + 1))).mpr k) fun ⟨_, t⟩ => (holds_and.mp t).2 fun ⟨m, i⟩ =>
        (i (.b (2 * n + 1))).mp ((holds_iff.mp ((holds_and.mp t).1 (.b (2 * n + 1) : Pt))).mpr fun c => c (sameB_self _)) fun e =>
          even_ne_odd m n (b_inj (sameB_b e))
/-- κ is not R⃗‘‘γ, for any class γ: its members would be the bₙ with an even n. -/
theorem no_evens {R : Sym (den true r) (.rel K I)} (hR : AtRel R) (γ : Sym (den true r) K) : ¬ holds (symEq (k := .cls K) (fun α => clsApp evens α) (symImg R γ)) := fun h =>
  holds_eq.mp h fun ⟨_, h1, h2⟩ =>
    have e (θ : den true r (Ty.pred1 .ind)) : holds (clsApp evens (Arg.app K θ)) ↔ holds (symImg R γ (Arg.app K θ)) := (h1 θ).trans (h2 θ).symm
    have m (n : Nat) : ¬¬ holds (symMem (k := I) (.b (2 * n) : Pt) γ) := fun c =>
      holds_ex.mp ((e (atB (.b (2 * n)))).mp (holds_evens.mpr fun c => c ⟨n, isAt_atB _⟩)) fun ⟨y, h⟩ =>
        have h := holds_and.mp h
        have k : IsAt (atB (.b (2 * n))) y := (hR _ _).mp ((rel_of_given hR.given (given_app K _) (given_app I y)).mp h.2)
        (k (.b (2 * n))).mp (fun c => c (sameB_self _)) fun k => c ((sameB_b k) ▸ h.1)
    m 0 fun h0 => holds_mem.mp h0 fun ⟨φ, _, hγ, _, _⟩ =>
      odd_of_even φ (fun n c => m n fun h => (hγ (.b (2 * n) : Pt)).mp ((mem_of_given hγ (given_app I _)).mp h) c) fun ⟨n, h⟩ =>
        holds_evens.mp ((e (atB (.b (2 * n + 1)))).mpr (holds_ex.mpr fun c => c ⟨(.b (2 * n + 1) : Pt), holds_and.mpr
          ⟨(mem_of_given hγ (given_app I _)).mpr ((hγ (.b (2 * n + 1) : Pt)).mpr h), (rel_of_given hR.given (given_app K _) (given_app I _)).mpr ((hR _ _).mpr (isAt_atB _))⟩⟩))
        fun ⟨m, k⟩ => (k (.b (2 * n + 1))).mp (fun c => c (sameB_self _)) fun k => even_ne_odd m n (b_inj (sameB_b k))
/-- But each member of κ is R⃗‘y for some y. -/
theorem evens_sub {R : Sym (den true r) (.rel K I)} (hR : AtRel R) : holds (clsApp evens ⊂ symImg R (pf (univ true r .ind))) := fun θ => holds_imp.mpr fun h =>
  have ⟨_, g⟩ := given_img R (pf (univ true r .ind))
  (mem_of_given (k := K) g (given_app K θ)).mpr (holds_ex.mpr fun c => holds_evens.mp ((mem_of_given (k := K) (given_app (.cls K) evens) (given_app K θ)).mp h) fun ⟨n, h⟩ =>
    c ⟨(.b (2 * n) : Pt), holds_and.mpr ⟨mem_univ (k := I) _, (rel_of_given hR.given (given_app K _) (given_app I _)).mpr ((hR _ _).mpr h)⟩⟩)

/-! ## ✱37·351, ✱37·354: a relation of individuals to classes, in which each class has one aₙ, and no class consists of the aₙ -/
/-- bₙ is the one b in the class. -/
def Only (φ : den s r (Ty.pred1 .ind)) (n : Nat) : Prop := ∀ m, ¬¬ (struct s r).ap1 φ (.b m : Pt) ↔ m = n
theorem only_congr {φ χ : den s r (Ty.pred1 .ind)} (h : ∀ m, ¬¬ (struct s r).ap1 φ (.b m : Pt) ↔ ¬¬ (struct s r).ap1 χ (.b m : Pt)) {n : Nat} : Only φ n ↔ Only χ n :=
  ⟨fun k m => (h m).symm.trans (k m), fun k m => (h m).trans (k m)⟩
/-- xRα: x is aₙ, if bₙ is the one b in α, and a₀, if there is no such b. -/
def Pick (x : Pt) (φ : den s r (Ty.pred1 .ind)) : Prop := (∃ n, x = .a n ∧ Only φ n) ∨ (x = .a 0 ∧ ¬ ∃ n, Only φ n)
theorem picks (φ : den s r (Ty.pred1 .ind)) : ¬¬ ∃ n, ∀ x : Pt, ¬¬ Pick x φ ↔ x = .a n := fun c =>
  have h0 (h : ∃ n, Only φ n) : False := have ⟨n, h⟩ := h
    c ⟨n, fun _ => ⟨fun k => pt_stable fun c => k fun
      | .inl ⟨m, k, k'⟩ => c (k.trans (congrArg _ ((h m).mp ((k' m).mpr rfl))))
      | .inr k => k.2 ⟨n, h⟩, fun k c => c (.inl ⟨n, k, h⟩)⟩⟩
  c ⟨0, fun _ => ⟨fun k => pt_stable fun c => k fun
      | .inl ⟨n, _, k⟩ => h0 ⟨n, k⟩
      | .inr k => c k.1, fun k c => c (.inr ⟨k, h0⟩)⟩⟩
def pick : den s r (Ty.pred2 .ind (Ty.pred1 .ind)) := ⟨fun x φ => Pick x φ, fun _ _ φ c => picks φ fun ⟨n, h⟩ => inv_eq (s := s) (r := r) (d := .a n) nofun fun ⟨m, k⟩ =>
  c ⟨m, fun e he x y hx => (h x).trans (Iff.trans ⟨fun h => pt_stable ((k e he x y hx).mp fun c => c h), fun h => pt_stable ((k e he x y hx).mpr fun c => c h)⟩ (h y).symm)⟩⟩
theorem pick_congr {φ χ : den s r (Ty.pred1 .ind)} (h : ∀ m, ¬¬ (struct s r).ap1 φ (.b m : Pt) ↔ ¬¬ (struct s r).ap1 χ (.b m : Pt)) {x : Pt} : Pick x φ ↔ Pick x χ :=
  or_congr (exists_congr fun _ => and_congr Iff.rfl (only_congr h)) (and_congr Iff.rfl (not_congr (exists_congr fun _ => only_congr h)))
theorem holds_pick {α : Sym (den s r) K} {χ : den s r (Ty.pred1 .ind)} (hα : Given K α χ) (x : Pt) :
    holds (symHolds (k := I) (l := K) x (relICApp pick) α) ↔ ¬¬ Pick x χ :=
  (rel_of_given (k := I) (l := K) (given_app (.rel I K) pick) (given_app I x) hα).trans ((holds_el K (Arg.app K χ) _).trans
    ⟨fun h c => h fun ⟨_, e, h⟩ => h fun h => c ((pick_congr fun m => e (.b m : Pt)).mpr h), fun h c => c ⟨χ, given_app K χ, h⟩⟩)
/-- `(ιx)(Φx) = (ιx)(Ψx)`, if d alone satisfies either -/
theorem desc2_true {Φ Ψ : den s r .ind → QF (den s r)} {d : Pt} (h : ∀ x : Pt, holds (Φ x) ↔ x = d) (k : ∀ x : Pt, holds (Ψ x) ↔ x = d) :
    holds (desc2 Φ Ψ fun u v => ident u v) :=
  have at_ {Φ : den s r .ind → QF (den s r)} (h : ∀ x : Pt, holds (Φ x) ↔ x = d) : holds (fiff Φ fun x => ident x (d : den s r .ind)) := fun x =>
    holds_iff.mpr ((h x).trans ⟨fun h => holds_ident.mpr fun c => c h, fun h => pt_stable (holds_ident.mp h)⟩)
  holds_ex.mpr fun c => c ⟨d, holds_and.mpr ⟨at_ h, holds_ex.mpr fun c => c ⟨d, holds_and.mpr ⟨at_ k, holds_ident.mpr fun c => c rfl⟩⟩⟩⟩
/-- The b's in α, which are R‘‘α for R the equality of b's -/
def onB (φ : den s r (Ty.pred1 .ind)) : den s r (Ty.pred1 .ind) := ⟨fun x => Limit.IsB x ∧ ¬¬ (struct s r).ap1 φ x, fun _ c => prop1 φ fun ⟨n, h⟩ =>
  c ⟨n, fun e he x y k => not_congr (not_congr (and_congr (rel_isB (e.at s) k) (h e he x y k)))⟩⟩
theorem given_onB (φ : den s r (Ty.pred1 .ind)) : Given K (relImg (pf2 eqB) (pf φ)) (onB φ) := fun x =>
  holds_ex.trans ⟨fun h c => h fun ⟨y, h⟩ => have h := holds_and.mp h
      holds_sameB.mp h.2 fun ⟨n, k, k'⟩ => c ⟨(show (x : Pt) = .b n from k) ▸ trivial, (show (y : Pt) = x from k'.trans k.symm) ▸ (mem_of_given (k := I) (given_app K φ) (given_app I y)).mp h.1⟩,
    fun h c => h fun ⟨k, h⟩ => match x, k, h with
      | .b n, _, h => c ⟨(.b n : Pt), holds_and.mpr ⟨(mem_of_given (M := struct s r) (k := I) (χ := (.b n : Pt)) (given_app K φ) rfl).mpr h, holds_sameB.mpr fun c => c (sameB_self n)⟩⟩⟩
theorem pick_onB (φ : den s r (Ty.pred1 .ind)) (x : Pt) : ¬¬ Pick x (onB φ) ↔ ¬¬ Pick x φ :=
  not_congr (not_congr (pick_congr (φ := onB φ) (χ := φ) fun m => show ¬¬ (Limit.IsB (.b m) ∧ ¬¬ (struct s r).ap1 φ (.b m : Pt)) ↔ ¬¬ (struct s r).ap1 φ (.b m : Pt) from
    ⟨fun h c => h fun h => h.2 c, fun h c => c ⟨trivial, h⟩⟩))
theorem only_atB (n : Nat) : Only (atB (s := s) (r := r) (.b n)) n := fun _ => ⟨fun h => b_inj (pt_stable fun c => h fun h => c (sameB_b h).symm), fun h c => c (h ▸ sameB_self n)⟩
/-- R‘‘κ, κ being the class of all classes, has every aₙ for a member, if it has any, and not c. So no predicative function gives it. -/
theorem no_picked (ψ : den s r (Ty.pred1 .ind)) : ¬ Given K (relICApp pick ʻʻ clsApp (univ s r (Ty.pred1 .ind))) ψ := fun h => prop1 ψ fun ⟨n, k⟩ =>
  have a_in : holds ((relICApp pick ʻʻ clsApp (univ s r (Ty.pred1 .ind))) (.a n : Pt)) := holds_ex.mpr fun c => c ⟨atB (.b n),
    holds_and.mpr ⟨mem_univ (k := K) _, (holds_pick (given_app K _) _).mpr fun c => c (.inl ⟨n, rfl, only_atB n⟩)⟩⟩
  holds_ex.mp ((h (.c : Pt)).mpr ((k (.id n) (Nat.le_refl n) .c (.a n) (Corr.id_c n)).mpr ((h (.a n : Pt)).mp a_in))) fun ⟨φ, h⟩ =>
    (holds_pick (given_app K φ) _).mp (holds_and.mp h).2 fun
      | .inl ⟨_, h, _⟩ => nomatch h
      | .inr h => nomatch h.1
/-! `x = a₀`, as a relation of x to individuals, and to classes -/
theorem inv2_eq {d : Pt} (hd : d ≠ .c) : Inv2 (dom s r .ind) (dom s r .ind) fun u _ : Pt => u = d :=
  fun c => c ⟨idx d + 1, fun e he _ _ _ _ h _ => not_congr (not_congr (rel_eq hd (e.at_le he) h))⟩
def isA0 : den s r (Ty.pred2 .ind .ind) := ⟨fun x _ => (x : Pt) = .a 0, fun _ => inv2_eq nofun⟩
def isA0' : den s r (Ty.pred2 .ind (Ty.pred1 .ind)) := ⟨fun x _ => (x : Pt) = .a 0, fun _ _ _ => inv_eq nofun⟩
theorem holds_isA0 (x y : Pt) : holds (symHolds (V := den s r) (k := I) (l := I) x (pf2 isA0) y) ↔ x = .a 0 :=
  (rel_of_given (k := I) (l := I) (given_app (.rel I I) isA0) (given_app I x) (given_app I y)).trans ⟨fun h => pt_stable h, fun h c => c h⟩
theorem holds_isA0' {α : Sym (den s r) K} {χ : den s r (Ty.pred1 .ind)} (hα : Given K α χ) (x : Pt) :
    holds (symHolds (k := I) (l := K) x (relICApp isA0') α) ↔ x = .a 0 :=
  (rel_of_given (k := I) (l := K) (given_app (.rel I K) isA0') (given_app I x) hα).trans ((holds_el K (Arg.app K χ) _).trans
    ⟨fun h => pt_stable fun c => h fun ⟨_, _, h⟩ => h c, fun h c => c ⟨χ, given_app K χ, fun c => c h⟩⟩)
/-- R_∈ is given, for R the equality of b's. -/
def epsB : den s r (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)) := ⟨fun θ η => Given K (Arg.app K θ) (onB η), fun _ => trivial⟩
theorem given_epsB : Given (M := struct s r) (.rel K K) (pf2 eqB)₍∈₎ epsB := given_rel fun _ _ η ζ h k => (holds_eq (k := K)).trans
  ⟨fun e c => e fun ⟨_, h1, h2⟩ => c fun x => (h x).symm.trans ((h1 x).trans ((h2 x).symm.trans ((given_onB η x).trans
      (not_congr (not_congr (and_congr Iff.rfl (k x))))))),
   fun e c => e fun e => c ⟨onB ζ, fun x => (h x).trans (e x), fun x => (given_onB η x).trans (not_congr (not_congr (and_congr Iff.rfl (k x))))⟩⟩
end Exchange

open PStruct (Given given_app holds_el holds_eq holds_mem holds_rel given_rel mem_of_given rel_of_given)
open Exchange (den holds I K holds_ex holds_and holds_imp holds_iff holds_ident pt_stable
  eqB univ evens evens_sub no_evens AtRel.ref AtRel.rela pick picks holds_pick pick_onB given_onB desc2_true no_picked isA0 isA0' holds_isA0 holds_isA0'
  onB given_epsB given_img mem_univ)
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualsOnly r (Sf V))
include hS
/-- ✱12·1 fails at `(∃φ) . f!(φ!ẑ) . φ!x`: "x has some one of the predicates that satisfy a function f(φ!ẑ)" (Introduction, p. 61), for a
    predicative f (p. 61 does not say of which order f is). With classes for the functions φ!ẑ this is the defining function of s‘κ (✱40·02). In
    the structure f is true of just the functions that are true of one bₙ alone, n even. -/
theorem not_12_1_some : ¬ ∀ (V : Ty → Type) (f : V (Ty.pred1 (Ty.pred1 .ind))),
    QThm (Sf V) (ex (τ := Ty.pred1 .ind) fun ψ => fiff (fun x => ex fun φ => QF.and (.app1 f φ) (.app1 φ x)) (pf ψ)) := fun h =>
  holds_ex.mp (Exchange.sound (hS _) (h (den true r) Exchange.evens)) fun ⟨ψ, h⟩ => Exchange.no_some_even ψ fun x => holds_iff.mp (h x)
/-- ✱12·1 fails at F!{x̂(xRy)}, as a function of y, for a predicative F and a predicative relation R between individuals. By ✱20·01 it is
    `(∃θ) : θ!x . ≡ₓ . xRy : F!(θ!ẑ)`, with the apparent function θ. In the structure F is the f of `not_12_1_some`, and R the equality of b's. -/
theorem not_12_1_context : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (F : V (Ty.pred1 (Ty.pred1 .ind))),
    Rep1 (Sf V) fun y => cls (fun x => .app2 R x y) fun θ => .app1 F θ := fun h =>
  holds_ex.mp (Exchange.sound (hS _) (h (den true r) eqB evens)) fun ⟨ψ, h⟩ => Exchange.no_context ψ fun y => holds_iff.mp (h y)
/-- ✱37·71 `κ ⊂ R⃗‘‘β . ⊃ . κ = R⃗‘‘{(Cnv‘R⃗)‘‘κ ∩ β}` fails: R is the equality of b's, β is universal, and κ is the class of the classes
    of one bₙ with an even n. -/
theorem fails_37_71 : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))), ClsExt (Sf V) (clsApp κ) →
    QThm (Sf V) (imp (clsApp κ ⊂ (pf2 R)⃗ ʻʻ pf β) (descIC (relDescFunCI (pf2 R)⃗) fun T => clsClsEq (clsApp κ) ((pf2 R)⃗ ʻʻ (T ʻʻ clsApp κ ∩ pf β)))) := fun h =>
  holds_ex.mp (holds_imp.mp (Exchange.sound (hS _) (h (den true r) eqB (univ true r .ind) evens (clsExt_cls _))) (evens_sub AtRel.ref))
    fun ⟨_, h⟩ => no_evens AtRel.ref _ (holds_and.mp h).2
/-- ✱37·711, the same for R⃖, fails likewise. -/
theorem fails_37_711 : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))), ClsExt (Sf V) (clsApp κ) →
    QThm (Sf V) (imp (clsApp κ ⊂ (pf2 R)⃖ ʻʻ pf β) (descIC (relDescFunCI (pf2 R)⃖) fun T => clsClsEq (clsApp κ) ((pf2 R)⃖ ʻʻ (T ʻʻ clsApp κ ∩ pf β)))) := fun h =>
  holds_ex.mp (holds_imp.mp (Exchange.sound (hS _) (h (den true r) eqB (univ true r .ind) evens (clsExt_cls _))) (evens_sub AtRel.rela))
    fun ⟨_, h⟩ => no_evens AtRel.rela _ (holds_and.mp h).2
/-- ✱37·712 `κ ⊂ R⃗‘‘β . ≡ . (∃γ) . γ ⊂ β . κ = R⃗‘‘γ` fails, with the same R, β and κ. -/
theorem fails_37_712 : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))), ClsExt (Sf V) (clsApp κ) →
    QThm (Sf V) (iff (clsApp κ ⊂ (pf2 R)⃗ ʻʻ pf β) (clsEx fun γ => QF.and (γ ⊂ pf β) (clsClsEq (clsApp κ) ((pf2 R)⃗ ʻʻ γ)))) := fun h =>
  holds_ex.mp ((holds_iff.mp (Exchange.sound (hS _) (h (den true r) eqB (univ true r .ind) evens (clsExt_cls _)))).mp (evens_sub AtRel.ref))
    fun ⟨_, h⟩ => no_evens AtRel.ref _ (holds_and.mp h).2
/-- ✱37·713, the same for R⃖, fails likewise. -/
theorem fails_37_713 : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))), ClsExt (Sf V) (clsApp κ) →
    QThm (Sf V) (iff (clsApp κ ⊂ (pf2 R)⃖ ʻʻ pf β) (clsEx fun γ => QF.and (γ ⊂ pf β) (clsClsEq (clsApp κ) ((pf2 R)⃖ ʻʻ γ)))) := fun h =>
  holds_ex.mp ((holds_iff.mp (Exchange.sound (hS _) (h (den true r) eqB (univ true r .ind) evens (clsExt_cls _)))).mp (evens_sub AtRel.rela))
    fun ⟨_, h⟩ => no_evens AtRel.rela _ (holds_and.mp h).2
end

/-! ## What fails also if statements about the class x̂(xRy) are granted as functions of y

  `FirstOrderOnly r` allows as a predicative function of individuals also F!{x̂(xRy)}, whatever F is, by ✱20·01 a function with the apparent function
  θ (PM/WithoutRed/Periodic.lean). The structure is here the one in which the b's are not exchanged (`Exchange.sound_contexts`). -/
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V))
include hS
/-- ✱12·1 fails at `(∃α) . α ∈ κ . xRα`, the defining function of R‘‘κ (✱37·01), for a predicative relation R of individuals to classes and a
    predicative class κ of classes. -/
theorem not_12_1_img : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind (Ty.pred1 .ind))) (κ : V (Ty.pred1 (Ty.pred1 .ind))),
    QThm (Sf V) (ex (τ := Ty.pred1 .ind) fun f => fiff (relICApp R ʻʻ clsApp κ) (pf f)) := fun h =>
  holds_ex.mp (Exchange.sound_contexts (hS _) (h (den false r) pick (univ false r (Ty.pred1 .ind)))) fun ⟨ψ, h⟩ => no_picked ψ fun x => holds_iff.mp (h x)
/-- ✱33·13 `x ∈ D‘R . ≡ . (∃φ) . xRφ` fails for a predicative relation R of individuals to functions φ!ẑ. The library states ✱33·13 for
    terms of any types. The function `(∃φ) . R!(x, φ!ẑ)` is one of the second-order functions of an individual of p. 56. -/
theorem not_33_13_to_functions : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind (Ty.pred1 .ind))) (x : V .ind),
    QThm (Sf V) (iff (descCls (𝐃 ʻ pf2 R) fun γ => x ∈ γ) (ex fun φ => relHolds x (pf2 R) φ)) := fun h =>
  have at_ (x : Limit.Pt) (φ : den false r (Ty.pred1 .ind)) : holds (relHolds (V := den false r) (a := .ind) x (pf2 pick) φ) ↔ ¬¬ Exchange.Pick x φ :=
    holds_iff.mp (Exchange.sound individualsOnly_built ((spared% q21_3 pred bare) pick x φ))
  have e (x : Limit.Pt) : holds (ex fun φ => relHolds (V := den false r) (a := .ind) x (pf2 pick) φ) ↔ ¬¬ ∃ φ, Exchange.Pick (s := false) (r := r) x φ :=
    holds_ex.trans ⟨fun h c => h fun ⟨φ, h⟩ => (at_ x φ).mp h fun h => c ⟨φ, h⟩, fun h c => h fun ⟨φ, h⟩ => c ⟨φ, (at_ x φ).mpr fun c => c h⟩⟩
  have a_in (n : Nat) := (e (.a n)).mpr fun c => c ⟨Exchange.atB (.b n), .inl ⟨n, rfl, Exchange.only_atB n⟩⟩
  have mem := (holds_iff.mp (Exchange.sound_contexts (hS _) (h (den false r) pick (.a 0 : Limit.Pt)))).mpr (a_in 0)
  -- D‘R has a member, so some ψ! gives it; ψ! is true of every aₙ, and so of c, which has the relation to nothing
  holds_ex.mp (holds_imp.mp (Exchange.sound individualsOnly_built (dom_given_of_mem pick (.a 0 : Limit.Pt))) mem) fun ⟨ψ, k⟩ =>
    Exchange.prop1 ψ fun ⟨n, hn⟩ =>
      (e .c).mp ((holds_iff.mp (k (.c : Limit.Pt))).mp ((hn (.id n) (Nat.le_refl n) .c (.a n) (Exchange.Corr.id_c n)).mpr
        ((holds_iff.mp (k (.a n : Limit.Pt))).mpr (a_in n)))) fun ⟨_, h⟩ => h.elim (fun ⟨_, h, _⟩ => nomatch h) fun h => nomatch h.1
/-- ✱37·351 `(α) . R‘α = P‘Q‘‘α . ⊃ . (κ) . R‘‘κ = P‘‘Q‘‘‘κ` fails: Q is the equality of b's, R and P are both the relation `pick`, for
    which R‘α = P‘Q‘‘α whatever α is, and κ is the class of all classes. No predicative function gives R‘‘κ, and so it is identical with
    nothing. -/
theorem fails_37_351 : ¬ ∀ (V : Ty → Type) (R P : V (Ty.pred2 .ind (Ty.pred1 .ind))) (Q : V (Ty.pred2 .ind .ind)),
    QThm (Sf V) (imp (clsAll fun α => desc2 (relICApp R ʻ α) (relICApp P ʻ (pf2 Q ʻʻ α)) fun u v => ident u v)
      (clsClsAll fun κ => clsEq (relICApp R ʻʻ κ) (relICApp P ʻʻ (pf2 Q ʻʻʻ κ)))) := fun h =>
  (holds_eq (k := K)).mp (holds_imp.mp (Exchange.sound_contexts (hS _) (h (den false r) pick pick eqB)) (fun φ => (Exchange.struct false r).stable _ fun c => picks φ fun ⟨n, k⟩ =>
      c (desc2_true (d := .a n) (fun x => (holds_pick (given_app K φ) x).trans (k x)) fun x => (holds_pick (given_onB φ) x).trans ((pick_onB φ x).trans (k x)))) (univ false r _))
    fun ⟨ψ, h, _⟩ => no_picked (s := false) (r := r) ψ h
/-- ✱37·354 `(α) . R‘S‘α = P‘Q‘‘α . ⊃ . (κ) . R‘‘S‘‘κ = P‘‘Q‘‘‘κ` fails: S is `pick`, κ is the class of all classes, and a₀ alone has the
    relations R and P to anything. No predicative function gives S‘‘κ, and so it has no members, and neither has R‘‘S‘‘κ. But P‘‘Q‘‘‘κ has a₀. -/
theorem fails_37_354 : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (S' P : V (Ty.pred2 .ind (Ty.pred1 .ind))) (Q : V (Ty.pred2 .ind .ind)),
    QThm (Sf V) (imp (clsAll fun α => desc2 (pf2 R ʻ (relICApp S' ʻ α)) (relICApp P ʻ (pf2 Q ʻʻ α)) fun u v => ident u v)
      (clsClsAll fun κ => clsEq (pf2 R ʻʻ (relICApp S' ʻʻ κ)) (relICApp P ʻʻ (pf2 Q ʻʻʻ κ)))) := fun h =>
  have k := holds_imp.mp (Exchange.sound_contexts (hS _) (h (den false r) isA0 pick isA0' eqB)) (fun φ => (Exchange.struct false r).stable _ fun c => picks φ fun ⟨n, k⟩ =>
    c (desc2_true (d := .a 0) (fun x => ⟨fun h => pt_stable fun c => holds_ex.mp h fun ⟨y, h⟩ => c ((holds_isA0 x y).mp (holds_and.mp h).2),
        fun h => holds_ex.mpr fun c => c ⟨(.a n : Limit.Pt), holds_and.mpr ⟨fun u => holds_iff.mpr ((holds_pick (given_app K φ) u).trans ((k u).trans
          ⟨fun h => holds_ident.mpr fun c => c h, fun h => pt_stable (holds_ident.mp h)⟩)), (holds_isA0 x _).mpr h⟩⟩⟩) (holds_isA0' (given_onB φ)))) (univ false r _)
  have ⟨_, g⟩ := given_img (k := I) (l := K) (pf2 eqB)₍∈₎ (clsApp (univ false r (Ty.pred1 .ind)))
  have b_in : holds (symMem (Arg.app K (onB (univ false r .ind))) (pf2 eqB ʻʻʻ clsApp (univ false r (Ty.pred1 .ind)))) :=
    (mem_of_given (k := K) g (given_app K _)).mpr (holds_ex.mpr fun c => c ⟨univ false r .ind, holds_and.mpr ⟨mem_univ (k := K) _,
      (rel_of_given (k := K) (l := K) given_epsB (given_app K _) (given_app K _)).mpr ((holds_eq (k := K)).mpr fun c => c ⟨onB (univ false r .ind), given_app K _, given_onB _⟩)⟩⟩)
  have a0_in : holds ((relICApp isA0' ʻʻ (pf2 eqB ʻʻʻ clsApp (univ false r (Ty.pred1 .ind)))) (.a 0 : Limit.Pt)) := holds_ex.mpr fun c =>
    c ⟨onB (univ false r .ind), holds_and.mpr ⟨b_in, (holds_isA0' (given_app K _) _).mpr rfl⟩⟩
  (holds_eq (k := K)).mp k fun ⟨_, h1, h2⟩ => holds_ex.mp ((h1 (.a 0 : Limit.Pt)).mpr ((h2 (.a 0 : Limit.Pt)).mp a0_in)) fun ⟨_, h⟩ =>
    (holds_mem (k := I)).mp (holds_and.mp h).1 fun ⟨ψ, _, h, _⟩ => no_picked (s := false) (r := r) ψ h
end
end Star37

/-! ## ✱38: operations whose condition is satisfied in every system -/
section Star38
open Arg (Sym)
section
open Exchange (I)
variable {V : Ty → Type} {S : Sys V}
/-- f{X} follows from fφ, if X is what φ gives. No comprehension is used. -/
theorem el_app : (k : Arg) → (φ : V k.ty) → (f : V k.ty → QF V) → QThm S (imp (f φ) (Arg.el k (Arg.app k φ) f))
  | .ind _, _, _ => QL.t2_08 _
  | .cls (.ind _), φ, f => at_ φ f (q10_11 fun _ => QL.t4_2 _)
  | .cls (.cls _), φ, f => at_ φ f (q10_11 fun _ => QL.t4_2 _)
  | .cls (.rel _ _), φ, f => at_ φ f (q10_11 fun _ => QL.t4_2 _)
  | .rel (.ind _) (.ind _), φ, f => at_ φ f (q11_11 fun _ _ => QL.t4_2 _)
  | .rel (.ind _) (.cls _), φ, f => at_ φ f (q11_11 fun _ _ => QL.t4_2 _)
  | .rel (.ind _) (.rel _ _), φ, f => at_ φ f (q11_11 fun _ _ => QL.t4_2 _)
  | .rel (.cls _) _, φ, f => at_ φ f (q11_11 fun _ _ => QL.t4_2 _)
  | .rel (.rel _ _) _, φ, f => at_ φ f (q11_11 fun _ _ => QL.t4_2 _)
where
  at_ {τ : Ty} {A : V τ → QF V} (φ : V τ) (f : V τ → QF V) (h : QThm S (A φ)) : QThm S (imp (f φ) (ex fun ψ => QF.and (A ψ) (f ψ))) :=
    qsyl (qcomp (QThm.mp h (QL.t2_02 _ _)) (QL.t2_08 _)) (q10_24 (fun ψ => QF.and (A ψ) (f ψ)) φ)
/-- `(∃φ) . X = φ!`, the premiss of ✱38·1 and the others, for an X that a predicative function gives -/
theorem symGiven_app (k : Arg) (φ : V k.ty) : QThm S (symGiven (Arg.app k φ)) :=
  QThm.mp (QThm.mp (QThm.mp (q13_15 φ) (el_app k φ fun θ => ident φ θ)) (el_app k φ fun χ => Arg.el k (Arg.app k φ) fun θ => ident χ θ))
    (q10_24 (fun θ => symEq (Arg.app k φ) (Arg.app k θ)) φ)
/-- The operation x ♀ y = c, for an individual c. That x ♀ y exists is that c does; and for identical x, or identical y, its values are
    identical, since c = c. -/
theorem double_const {k l : Arg} (c : V .ind) : Double (k := k) (l := l) (m := I) S fun _ _ => c :=
  have r1 : QThm S (ident c c) := q13_15 c
  ⟨fun _ _ => QThm.mp (q10_11 fun χ : V .ind => QL.t4_2 (ident χ c)) (q10_24 (fun θ : V .ind => .all fun χ : V .ind => iff (ident χ c) (ident χ θ)) c),
   fun _ _ _ => QThm.mp r1 (QL.t2_02 _ _), fun _ _ _ => QThm.mp r1 (QL.t2_02 _ _)⟩
/-- The operation x ♀ y = y. -/
theorem double_snd {k : Arg} : Double (k := k) (l := I) (m := I) S fun _ y => y :=
  ⟨fun _ y => (double_const (k := I) (l := I) y).1 y y, fun _ _ y => QThm.mp (q13_15 y) (QL.t2_02 _ _), fun _ _ _ => QL.t2_08 _⟩
end

namespace Exchange
open Limit (Pt)
open PStruct (Given given_app holds_el holds_eq holds_mem holds_rel given_rel mem_of_given rel_of_given)
variable {s : Bool} {r : Reading}
abbrev pc : Sym (den s r) I := (Pt.c : Pt)
/-! ## Nothing gives what has the values of `u = c` -/
theorem no_c (φ : den s r (Ty.pred1 .ind)) {X : Sym (den s r) K} (hX : ∀ u : Pt, holds (X u) ↔ u = .c) : ¬ Given K X φ := fun h =>
  have k (u : Pt) : ¬¬ (struct s r).ap1 φ u ↔ u = .c := (h u).symm.trans (hX u)
  prop1 φ fun ⟨n, i⟩ => nomatch (k (.a n)).mp ((i (.id n) (Nat.le_refl n) .c (.a n) (Corr.id_c n)).mp ((k .c).mpr rfl))
theorem no_c2 {R : Sym (den s r) (.rel I I)} (hR : ∀ u y : Pt, holds (R u y) ↔ u = .c) (ρ : den s r (Ty.pred2 .ind .ind)) : ¬ Given (.rel I I) R ρ := fun h =>
  have k (u y : Pt) : ¬¬ (struct s r).ap2 ρ u y ↔ u = .c := (h u y).symm.trans (hR u y)
  prop2 ρ fun ⟨n, i⟩ => nomatch (k (.a n) .c).mp ((i (.id n) (Nat.le_refl n) .c (.a n) .c .c (Corr.id_c n) trivial).mp ((k .c .c).mpr rfl))
theorem holds_is (u d : Pt) : holds (symEq (V := den s r) (k := I) u d) ↔ u = d := holds_ident.trans ⟨pt_stable, fun h c => c h⟩
/-- So nothing has the relation `u = c` to anything, and no class has a member by it. -/
theorem no_rel_c {R : Sym (den s r) (.rel I I)} (hR : ∀ u y : Pt, holds (R u y) ↔ u = .c) {u y : Pt} : ¬ holds (symHolds (k := I) (l := I) u R y) :=
  fun h => holds_rel.mp h fun ⟨ρ, _, _, h, _⟩ => no_c2 hR ρ h
theorem no_img_c {R : Sym (den s r) (.rel I I)} (hR : ∀ u y : Pt, holds (R u y) ↔ u = .c) {α : Sym (den s r) K} {u : Pt} :
    ¬ holds (symImg R α u) := fun h => holds_ex.mp h fun ⟨_, h⟩ => no_rel_c hR (holds_and.mp h).2
theorem no_mem_c {R : Sym (den s r) (.rel I I)} (hR : ∀ u y : Pt, holds (R u y) ↔ u = .c) {α : Sym (den s r) K} {u : Pt} :
    ¬ holds (symMem (k := I) u (symImg R α)) := fun h => holds_mem.mp h fun ⟨_, _, _, _, h⟩ => no_img_c hR h
/-- E!(ιX)(XRY) fails where nothing has the relation R to Y. -/
theorem no_symE {k l : Arg} {R : Sym (den s r) (.rel k l)} {Y : Sym (den s r) l} (h : ∀ θ, ¬ holds (symHolds (Arg.app k θ) R Y)) :
    ¬ holds (symE (symFn R Y)) := fun e => holds_ex.mp e fun ⟨θ, e⟩ => h θ ((holds_iff.mp (e θ)).mpr (holds_eq.mpr fun c => c ⟨θ, given_app _ _, given_app _ _⟩))
theorem symE_of_desc {k : Arg} {Φ G : Sym (den s r) k → QF (den s r)} (h : holds (symDesc Φ G)) : holds (symE Φ) :=
  holds_ex.mpr fun c => holds_ex.mp h fun ⟨θ, h⟩ => c ⟨θ, (holds_and.mp h).1⟩
/-- `û{(∃x) . x ∈ V . u = c}` has the values of `u = c`. -/
theorem some_is_c (u : Pt) : holds (s := s) (r := r) (symEx (k := I) fun x => QF.and (symMem x (Arg.app K (univ s r .ind))) (symEq (u : Sym (den s r) I) pc)) ↔ u = .c :=
  ⟨fun h => (holds_is u .c).mp ((struct s r).stable _ fun k => holds_ex.mp h fun ⟨_, h⟩ => k (holds_and.mp h).2),
   fun h => holds_ex.mpr fun k => k ⟨pc, holds_and.mpr ⟨mem_univ (k := I) _, (holds_is u .c).mpr h⟩⟩⟩

/-! On the reading of the Introduction `u = c` is given as a function of the individual u and a class x, but not as one of u alone. -/
def isC : den s .second (Ty.pred2 .ind (Ty.pred1 .ind)) := ⟨fun u _ => (u : Pt) = .c, fun _ h => nomatch h⟩
theorem given_isC (y : Sym (den s .second) I) : Given (.rel I K) (opRight (k := K) (l := I) (m := I) (fun _ _ => pc) y) isC :=
  given_rel fun u u' _ _ hu _ => (holds_is u .c).trans ((show (u : Pt) = u' from hu) ▸ ⟨fun h c => c h, fun h => pt_stable h⟩)
/-- α ♀,, y, α being the class of all classes, has the values of `u = c`. -/
theorem img_c (y : Sym (den s .second) I) (u : Pt) :
    holds (opImg (k := K) (l := I) (m := I) (fun _ _ => pc) (Arg.app (.cls K) (univ s .second _)) y u) ↔ u = .c :=
  ⟨fun h => (holds_is u .c).mp ((struct s .second).stable _ fun c => holds_ex.mp h fun ⟨η, h⟩ =>
      c ((rel_of_given (given_isC y) (given_app I u) (given_app K η)).mp (holds_and.mp h).2)),
   fun h => holds_ex.mpr fun c => c ⟨univ s .second .ind, holds_and.mpr ⟨mem_univ (k := K) _,
      (rel_of_given (given_isC y) (given_app I u) (given_app K _)).mpr ((holds_is u .c).mpr h)⟩⟩⟩
/-- So β(α♀,,)y, that is β = α ♀,, y, holds of no β and y. -/
theorem no_left (β : Sym (den s .second) K) (y : Sym (den s .second) I) :
    ¬ holds (symHolds β (opLeft (opImg (k := K) (l := I) (m := I) fun _ _ => pc) (Arg.app (.cls K) (univ s .second _))) y) := fun h =>
  holds_rel.mp h fun ⟨_, _, η, _, _, _, h⟩ => holds_eq.mp h fun ⟨φ, _, k⟩ => no_c φ (img_c (Arg.app I η)) k

/-! Where the predicative functions of an individual and a class are limited for each value of the class, `β = V ♀,, y` is given by none of
  them as a function of β and y, if x ♀ y = y: with β = Λ it would be true of c alone. -/
abbrev img (y : Pt) : Sym (den s r) K := opImg (k := I) (l := I) (m := I) (fun _ y => y) (Arg.app K (univ s r .ind)) y
def isD (d : Pt) (hd : d ≠ .c) : den s r (Ty.pred2 .ind .ind) := ⟨fun u _ => (u : Pt) = d, fun _ => inv2_eq hd⟩
theorem given_isD {y : Pt} (hy : y ≠ .c) : Given (M := struct s r) (.rel I I) (opRight (k := I) (l := I) (m := I) (fun _ y => y) y) (isD y hy) :=
  given_rel fun u u' _ _ hu _ => (holds_is u y).trans ((show (u : Pt) = u' from hu) ▸ ⟨fun h c => c h, fun h => pt_stable h⟩)
theorem img_self (n : Nat) : holds (img (s := s) (r := r) (.a n) (.a n : Pt)) :=
  holds_ex.mpr fun c => c ⟨pc, holds_and.mpr ⟨mem_univ (k := I) _, (rel_of_given (given_isD (y := .a n) nofun)
    (given_app I (.a n : Pt)) (given_app I pc)).mpr ((holds_is (.a n) (.a n)).mpr rfl)⟩⟩
def empty (s : Bool) (r : Reading) (τ : Ty) : den s r (Ty.pred1 τ) := ⟨fun _ => False, fun _ c => c ⟨0, fun _ _ _ _ _ => Iff.rfl⟩⟩
theorem no_empty (u : Pt) : ¬ holds (Arg.app K (empty s r .ind) (u : Sym (den s r) I)) := fun h => h id
theorem empty_c : holds (symEq (k := K) (Arg.app K (empty s r .ind)) (img .c)) := holds_eq.mpr fun c => c ⟨empty s r .ind, given_app K _, fun u =>
  ⟨fun h => (no_img_c (fun u _ => holds_is u .c) h).elim, fun h => (no_empty u h).elim⟩⟩
theorem not_empty_a (n : Nat) : ¬ holds (symEq (k := K) (Arg.app K (empty s r .ind)) (img (.a n))) := fun h => holds_eq.mp h fun ⟨_, h1, h2⟩ =>
  no_empty (.a n) ((h1 _).mpr ((h2 _).mp (img_self n)))
theorem no_left_first (β : Sym (den s .first) K) (y : Sym (den s .first) I) :
    ¬ holds (symHolds β (opLeft (opImg (k := I) (l := I) (m := I) fun _ y => y) (Arg.app K (univ s .first .ind))) y) := fun h =>
  holds_rel.mp h fun ⟨ρ, _, _, h, _⟩ => (holds_el K _ _).mp ((h (empty s .first .ind) pc).mp empty_c) fun ⟨χ, e, k⟩ => prop2 ρ rfl χ fun ⟨n, i⟩ =>
    not_empty_a n ((h (empty s .first .ind) (.a n : Pt)).mpr ((holds_el K _ _).mpr fun c => c ⟨χ, e, (i (.id n) (Nat.le_refl n) .c (.a n) (Corr.id_c n)).mp k⟩))
end Exchange

open PStruct (Given given_app holds_el holds_eq holds_mem holds_rel given_rel mem_of_given rel_of_given)
open Exchange (den I K pc univ holds_ex holds_and holds_iff holds_is no_rel_c no_mem_c no_symE symE_of_desc some_is_c mem_univ no_c img_c
  no_left no_left_first empty_c)
/-! ## With individuals for u, x and y, on either reading of F!: x ♀ y = c, and α universal -/
section
variable (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V))
include hS
/-- ✱38·1 `u(x♀)y . ≡ . u = x ♀ y` -/
theorem fails_38_1 : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ u x y : Sym V I, QThm (Sf V) (symGiven y) →
    QThm (Sf V) (iff (symHolds u (opLeft op x) y) (symEq u (op x y))) := fun h =>
  no_rel_c (s := false) (r := r) (fun u _ => holds_is u .c)
    ((holds_iff.mp (Exchange.sound_contexts (hS _) (h (den false r) (fun _ _ => pc) (double_const pc) pc pc pc (symGiven_app I _)))).mpr ((holds_is _ _).mpr rfl))
/-- ✱38·101 `u(♀y)x . ≡ . u = x ♀ y` -/
theorem fails_38_101 : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ u x : Sym V I, QThm (Sf V) (symGiven x) → ∀ y : Sym V I,
    QThm (Sf V) (iff (symHolds u (opRight op y) x) (symEq u (op x y))) := fun h =>
  no_rel_c (s := false) (r := r) (fun u _ => holds_is u .c)
    ((holds_iff.mp (Exchange.sound_contexts (hS _) (h (den false r) (fun _ _ => pc) (double_const pc) pc pc (symGiven_app I _) pc))).mpr ((holds_is _ _).mpr rfl))
/-- ✱38·11 `x♀‘y = ♀y‘x = x ♀ y` -/
theorem fails_38_11 : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ x : Sym V I, QThm (Sf V) (symGiven x) → ∀ y : Sym V I,
    QThm (Sf V) (symGiven y) → QThm (Sf V) (QF.and (symDesc (symFn (opLeft op x) y) fun u => symDesc (symFn (opRight op y) x) fun v => symEq u v)
      (symDesc (symFn (opRight op y) x) fun u => symEq u (op x y))) := fun h =>
  no_symE (s := false) (r := r) (fun _ => no_rel_c fun u _ => holds_is u .c)
    (symE_of_desc (holds_and.mp (Exchange.sound_contexts (hS _) (h (den false r) (fun _ _ => pc) (double_const pc) pc (symGiven_app I _) pc (symGiven_app I _)))).1)
/-- ✱38·12 `E!x♀‘y . E!♀y‘x` -/
theorem fails_38_12 : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ x : Sym V I, QThm (Sf V) (symGiven x) → ∀ y : Sym V I,
    QThm (Sf V) (symGiven y) → QThm (Sf V) (QF.and (symE (symFn (opLeft op x) y)) (symE (symFn (opRight op y) x))) := fun h =>
  no_symE (s := false) (r := r) (fun _ => no_rel_c fun u _ => holds_is u .c)
    (holds_and.mp (Exchange.sound_contexts (hS _) (h (den false r) (fun _ _ => pc) (double_const pc) pc (symGiven_app I _) pc (symGiven_app I _)))).1
/-- ✱38·13 `u ∈ x♀‘‘α . ≡ . (∃y) . y ∈ α . u = x ♀ y` -/
theorem fails_38_13 : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ (u x : Sym V I) (α : V (Ty.pred1 .ind)),
    QThm (Sf V) (iff (symMem u (symImg (opLeft op x) (Arg.app K α))) (symEx fun y => QF.and (symMem y (Arg.app K α)) (symEq u (op x y)))) := fun h =>
  no_mem_c (s := false) (r := r) (fun u _ => holds_is u .c) ((holds_iff.mp (Exchange.sound_contexts (hS _)
    (h (den false r) (fun _ _ => pc) (double_const pc) pc pc (univ false r .ind)))).mpr ((some_is_c .c).mpr rfl))
/-- ✱38·131 `u ∈ ♀y‘‘α . ≡ . (∃x) . x ∈ α . u = x ♀ y` -/
theorem fails_38_131 : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ (u y : Sym V I) (α : V (Ty.pred1 .ind)),
    QThm (Sf V) (iff (symMem u (symImg (opRight op y) (Arg.app K α))) (symEx fun x => QF.and (symMem x (Arg.app K α)) (symEq u (op x y)))) := fun h =>
  no_mem_c (s := false) (r := r) (fun u _ => holds_is u .c) ((holds_iff.mp (Exchange.sound_contexts (hS _)
    (h (den false r) (fun _ _ => pc) (double_const pc) pc pc (univ false r .ind)))).mpr ((some_is_c .c).mpr rfl))
/-- ✱38·21 `α ♀,, y = û{(∃x) . x ∈ α . u = x ♀ y}` -/
theorem fails_38_21 : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ (α : V (Ty.pred1 .ind)) (y : Sym V I),
    QThm (Sf V) (symEq (opImg op (Arg.app K α) y) fun u => symEx fun x => QF.and (symMem x (Arg.app K α)) (symEq u (op x y))) := fun h =>
  holds_eq.mp (Exchange.sound_contexts (hS _) (h (den false r) (fun _ _ => pc) (double_const pc) (univ false r .ind) pc)) fun ⟨φ, _, k⟩ => no_c φ some_is_c k
/-- ✱38·24 `∃!α ♀,, y . ≡ . ∃!α` -/
theorem fails_38_24 : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ (α : V (Ty.pred1 .ind)) (y : Sym V I),
    QThm (Sf V) (iff (symNonempty (opImg op (Arg.app K α) y)) (symNonempty (Arg.app K α))) := fun h =>
  holds_ex.mp ((holds_iff.mp (Exchange.sound_contexts (hS _) (h (den false r) (fun _ _ => pc) (double_const pc) (univ false r .ind) pc))).mpr
    (holds_ex.mpr fun k => k ⟨pc, mem_univ (k := I) _⟩)) fun ⟨_, h⟩ => no_mem_c (s := false) (r := r) (fun u _ => holds_is u .c) h
end

/-! ## On the second and the third reading, with a class for x: x ♀ y = c, and α the class of all classes -/
section
variable (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly .second (Sf V))
include hS
/-- ✱38·2 `α ♀,, y = ♀y‘‘α` -/
theorem fails_38_2_class : ¬ ∀ (V : Ty → Type) (op : Sym V K → Sym V I → Sym V I) (α : V (Ty.pred1 (Ty.pred1 .ind))) (y : Sym V I),
    QThm (Sf V) (symEq (opImg op (Arg.app (.cls K) α) y) (symImg (opRight op y) (Arg.app (.cls K) α))) := fun h =>
  holds_eq.mp (Exchange.sound_contexts (hS _) (h (den false .second) (fun _ _ => pc) (univ false .second _) pc)) fun ⟨φ, k, _⟩ => no_c φ (img_c pc) k
/-- It fails also if ♀ is to meet the condition that the other propositions have: this ♀ does. The systems of the second and of the third reading are within this bound. That of the
    first is not, nor is that of the first or of the second with the statements about classes of PM/WithoutRed/Classes.lean: these grant F!(x, φ!ẑ) as a function of x, F and φ being
    assigned, and there ✱38·2 is a theorem for this ♀ (`matrices_38_2_class`, PM/WithoutRed/RenamingMatrices.lean; `classes_38_2_class`, PM/WithoutRed/RenamingClasses.lean). -/
theorem fails_38_2_class_double : ¬ ∀ (V : Ty → Type) (op : Sym V K → Sym V I → Sym V I), Double (Sf V) op → ∀ (α : V (Ty.pred1 (Ty.pred1 .ind))) (y : Sym V I),
    QThm (Sf V) (symEq (opImg op (Arg.app (.cls K) α) y) (symImg (opRight op y) (Arg.app (.cls K) α))) := fun h =>
  holds_eq.mp (Exchange.sound_contexts (hS _) (h (den false .second) (fun _ _ => pc) (double_const pc) (univ false .second _) pc)) fun ⟨φ, k, _⟩ => no_c φ (img_c pc) k
/-- ✱38·22 `α♀,,‘y = ♀,,y‘α = α ♀,, y` -/
theorem fails_38_22_class : ¬ ∀ (V : Ty → Type) (op : Sym V K → Sym V I → Sym V I), Double (Sf V) op → ∀ α : V (Ty.pred1 (Ty.pred1 .ind)),
    QThm (Sf V) (symGiven (Arg.app (.cls K) α)) → ∀ y : Sym V I, QThm (Sf V) (symGiven y) → QThm (Sf V) (QF.and
      (symDesc (symFn (opLeft (opImg op) (Arg.app (.cls K) α)) y) fun β => symDesc (symFn (opRight (opImg op) y) (Arg.app (.cls K) α)) fun γ => symEq β γ)
      (symDesc (symFn (opRight (opImg op) y) (Arg.app (.cls K) α)) fun β => symEq β (opImg op (Arg.app (.cls K) α) y))) := fun h =>
  no_symE (fun θ => no_left (Arg.app K θ) pc) (symE_of_desc (holds_and.mp (Exchange.sound_contexts (hS _)
    (h (den false .second) (fun _ _ => pc) (double_const pc) (univ false .second _) (symGiven_app (.cls K) _) pc (symGiven_app I _)))).1)
/-- ✱38·23 `E!α♀,,‘y . E!♀,,y‘α` -/
theorem fails_38_23_class : ¬ ∀ (V : Ty → Type) (op : Sym V K → Sym V I → Sym V I), Double (Sf V) op → ∀ α : V (Ty.pred1 (Ty.pred1 .ind)),
    QThm (Sf V) (symGiven (Arg.app (.cls K) α)) → ∀ y : Sym V I, QThm (Sf V) (symGiven y) →
      QThm (Sf V) (QF.and (symE (symFn (opLeft (opImg op) (Arg.app (.cls K) α)) y)) (symE (symFn (opRight (opImg op) y) (Arg.app (.cls K) α)))) := fun h =>
  no_symE (fun θ => no_left (Arg.app K θ) pc) (holds_and.mp (Exchange.sound_contexts (hS _)
    (h (den false .second) (fun _ _ => pc) (double_const pc) (univ false .second _) (symGiven_app (.cls K) _) pc (symGiven_app I _)))).1
end

/-! ## Where matrices are predicative for functions of an individual and a function: x ♀ y = y, with individuals -/
section
variable (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly .first (Sf V))
include hS
/-- ✱38·22 -/
theorem fails_38_22_first : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ α : V (Ty.pred1 .ind),
    QThm (Sf V) (symGiven (Arg.app K α)) → ∀ y : Sym V I, QThm (Sf V) (symGiven y) → QThm (Sf V) (QF.and
      (symDesc (symFn (opLeft (opImg op) (Arg.app K α)) y) fun β => symDesc (symFn (opRight (opImg op) y) (Arg.app K α)) fun γ => symEq β γ)
      (symDesc (symFn (opRight (opImg op) y) (Arg.app K α)) fun β => symEq β (opImg op (Arg.app K α) y))) := fun h =>
  no_symE (fun θ => no_left_first (Arg.app K θ) pc) (symE_of_desc (holds_and.mp (Exchange.sound_contexts (hS _)
    (h (den false .first) (fun _ y => y) double_snd (univ false .first _) (symGiven_app K _) pc (symGiven_app I _)))).1)
/-- ✱38·23 -/
theorem fails_38_23_first : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ α : V (Ty.pred1 .ind),
    QThm (Sf V) (symGiven (Arg.app K α)) → ∀ y : Sym V I, QThm (Sf V) (symGiven y) →
      QThm (Sf V) (QF.and (symE (symFn (opLeft (opImg op) (Arg.app K α)) y)) (symE (symFn (opRight (opImg op) y) (Arg.app K α)))) := fun h =>
  no_symE (fun θ => no_left_first (Arg.app K θ) pc) (holds_and.mp (Exchange.sound_contexts (hS _)
    (h (den false .first) (fun _ y => y) double_snd (univ false .first _) (symGiven_app K _) pc (symGiven_app I _)))).1
/-- ✱38·3 `α♀,,‘‘β = γ̂{(∃y) . y ∈ β . γ = α ♀,, y} = γ̂{(∃y) . y ∈ β . γ = ♀y‘‘α}` -/
theorem fails_38_3_first : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ α β : V (Ty.pred1 .ind), QThm (Sf V) (QF.and
    (symEq (symImg (opLeft (opImg op) (Arg.app K α)) (Arg.app K β)) fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (opImg op (Arg.app K α) y)))
    (symEq (k := .cls K) (fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (opImg op (Arg.app K α) y)))
      fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (symImg (opRight op y) (Arg.app K α))))) := fun h =>
  holds_eq.mp (holds_and.mp (Exchange.sound_contexts (hS _) (h (den false .first) (fun _ y => y) double_snd (univ false .first _) (univ false .first _)))).1
    fun ⟨_, h1, h2⟩ => holds_ex.mp ((h1 (Exchange.empty false .first .ind)).mpr ((h2 (Exchange.empty false .first .ind)).mp
      (holds_ex.mpr fun c => c ⟨pc, holds_and.mpr ⟨mem_univ (k := I) _, empty_c⟩⟩))) fun ⟨_, h⟩ => no_left_first _ _ (holds_and.mp h).2
end

/-! ## ✱38·2 and ✱38·31, where matrices are granted -/
section
open Exchange (I K)
section
variable {V : Ty → Type} {S : Sys V}
/-- No predicative function gives R‘‘α, if α is universal, and R is given but no predicative function has the values of `(∃y) . xRy`. -/
theorem no_img_of (J : V .ind → V .ind → QF V) (ρ : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) :
    QThm S (imp (QF.and (.all fun u => .all fun x => iff (J u x) (.app2 ρ u x)) (QF.and (.neg (ex (τ := Ty.pred1 .ind) fun f => fiff (fun u => .app1 f u) (domOf ρ)))
      (.all fun x => .app1 α x))) (.neg (clsEq (J ʻʻ pf α) (J ʻʻ pf α)))) :=
  have h1 (u x : V .ind) : QThm S (imp (.all fun u => .all fun x => iff (J u x) (.app2 ρ u x)) (iff (relHolds u J x) (.app2 ρ u x))) := byLogic% 1000
  have h2 (N : V .ind → V .ind → QF V) (u : V .ind) : QThm S (imp (QF.and (.all fun u => .all fun x => iff (N u x) (.app2 ρ u x)) (.all fun x => .app1 α x))
      (iff (ex fun x => QF.and (x ∈ pf α) (N u x)) (domOf ρ u))) := byLogic% 10000
  have h3 (A D : V .ind → QF V) : QThm S (imp (QF.and (.all fun u => iff (A u) (D u)) (.neg (ex (τ := Ty.pred1 .ind) fun f => fiff (fun u => .app1 f u) D)))
      (.neg (clsEq A A))) := byLogic% 1000
  qsyl (qcomp (q10_11_21 fun u => qsyl (qcomp (qsyl (QL.t3_26 _ _) (q10_11_21 fun u => q10_11_21 fun x => h1 u x)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
    (h2 (fun u x => relHolds u J x) u)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (h3 _ _)
/-- Two classes of classes that are identical have the same members, where matrices are granted. -/
theorem clsClsEq_at (hS : Low false S) (X Y : (V .ind → QF V) → QF V) (θ : V (Ty.pred1 .ind)) :
    QThm S (imp (clsClsEq X Y) (iff (X (pf θ)) (Y (pf θ)))) :=
  have h (E : V (Ty.pred1 (Ty.pred1 .ind)) → V (Ty.pred1 (Ty.pred1 .ind)) → QF V) (x y : V (Ty.pred1 .ind) → QF V) :
      QThm S (imp (.all fun K => .all fun K' => imp (E K K') (.all fun χ => iff (.app1 K χ) (.app1 K' χ)))
        (imp (ex fun K => QF.and (.all fun θ => iff (x θ) (clsApp K (pf θ))) (ex fun K' => QF.and (.all fun θ => iff (y θ) (clsApp K' (pf θ))) (E K K')))
          (iff (x θ) (y θ)))) := byLogic% 10000
  QThm.mp (q10_11 fun K => q10_11 fun K' => q10_11_21 fun χ => iff_of_imp (mono_rep (fun f => .app1 f χ) (rep1_built hS _ (.arg1 χ)) K K')
    (mono_rep_neg (fun f => .app1 f χ) (rep1_built hS _ (.neg (.arg1 χ))) K K')) (h _ _ _)
/-- ♀,,y‘‘κ has no members, if no predicative function gives ♀,,y. -/
theorem no_left_img (J : V .ind → V .ind → QF V) (κ θ) : QThm S (imp
    (.neg (ex (τ := Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)) fun φ => .all fun χ => .all fun η => iff (clsEq (pf χ) (J ʻʻ pf η)) (relCCApp φ (pf χ) (pf η))))
    (.neg (symImg (k := K) (l := K) (fun γ α => clsEq γ (J ʻʻ α)) κ (pf θ)))) :=
  have h {τ σ : Ty} (A : V τ → QF V) (M : V σ → QF V) (G : V τ → V σ → QF V) :
      QThm S (imp (.neg (ex A)) (.neg (ex fun η => QF.and (M η) (ex fun φ => QF.and (A φ) (G φ η))))) := byLogic% 1000
  h _ _ _
/-- Λ is Λ ♀,, y, and so a member of γ̂{(∃α) . α ∈ κ . γ = α ♀,, y}, if κ is the class of all classes. -/
theorem empty_img (J : V .ind → V .ind → QF V) (κ : V (Ty.pred1 (Ty.pred1 .ind))) (e : V (Ty.pred1 .ind)) :
    QThm S (imp (QF.and (.all fun x => .neg (.app1 e x)) (.all fun χ => .app1 κ χ))
      (clsEx fun α => QF.and (clsClsMem α (clsApp κ)) (clsEq (pf e) (J ʻʻ α)))) :=
  have h1 : QThm S (imp (.all fun χ => .app1 κ χ) (clsClsMem (pf e) (clsApp κ))) := byLogic% 1000
  have h2 (N : V .ind → V .ind → QF V) : QThm S (imp (.all fun x => .neg (.app1 e x))
      (clsEq (pf e) fun u => ex fun x => QF.and (x ∈ pf e) (N u x))) := byLogic% 1000
  qsyl (qcomp (qsyl (QL.t3_27 _ _) h1) (qsyl (QL.t3_26 _ _) (h2 _))) (q10_24 (fun η => QF.and (clsClsMem (pf η) (clsApp κ)) (clsEq (pf e) (J ʻʻ pf η))) e)
end
namespace Limit
open Cohen
/-- n for bₙ, and 0 for the others -/
def mate : Pt → Nat
  | .b n => n
  | .a _ => 0
  | .c => 0
theorem mate_near {n : Nat} {x₀ x x' : Pt} (h : pts.near x₀ n x x') : mate x = mate x₀ ∧ mate x' = mate x₀ :=
  have tail : ∀ x, Tail n x → mate x = 0 := fun | .c, _ => rfl | .a _, _ => rfl | .b _, h => h.elim
  match x₀, h with
    | .c, h => ⟨tail x h.1, tail x' h.2⟩
    | .a _, h => ⟨congrArg mate h.1, congrArg mate h.2⟩
    | .b _, h => ⟨congrArg mate h.1, congrArg mate h.2⟩
/-- the relation of aₙ to bₙ, and of a₀ to c and to every aₙ -/
def mates : den (Ty.pred2 .ind .ind) := Subtype.mk (p := Local2 pts pts) (fun u x => ofProp (isA (mate x) u)) fun u₀ x₀ =>
  have ⟨n, h⟩ := isA_near (mate x₀) u₀
  ⟨n, fun u u' x x' e e' => by have ⟨k, k'⟩ := mate_near e'; show Same (ofProp (isA (mate x) u)) (ofProp (isA (mate x') u')); rw [k, k']; exact h u u' e⟩
theorem mates_all : (eval (.all fun u => .all fun x : den .ind => iff (ident u (a (mate x))) (.app2 mates u x))).Valid := fun s (u x : Pt) =>
  TV.valid_iff (y := eval (.app2 mates u x)) (fun s => ident_of (isA (mate x)) (isA_near _) isA_eq s) s
/-- Its domain consists of the aₙ. -/
theorem no_mates : (eval (.neg (ex (τ := Ty.pred1 .ind) fun f => fiff (fun u => .app1 f u) (domOf mates)))).Valid :=
  fun s t _ hv => hv t (Ext.refl t) fun f u _ ht => by
    have ⟨n, h⟩ := prop1 f Pt.c
    have h1 := (struct.iff_val.mp (ht (.a n : Pt)) u (Ext.refl u)).mpr
      (struct.ex_intro (φ := fun x : den .ind => .app2 mates (.a n : Pt) x) (.b n : Pt) fun h => h (rfl : n = n))
    exact struct.ex_absurd ((struct.iff_val.mp (ht (.c : Pt)) u (Ext.refl u)).mp ((h (.a n) .c ⟨Nat.le_refl n, trivial⟩ u).mp h1))
      fun _ _ _ k => k fun h => h
theorem true1_all : (eval (.all fun x => .app1 true1 x)).Valid := fun _ _ h => h trivial
end Limit
/-- ✱38·2 `α ♀,, y = ♀y‘‘α` fails where predicative functions of individuals are matrices, for individuals: x ♀ y is aₙ if x is bₙ, and a₀ if not, and α is
    universal. `u = x ♀ y` is given as a function of u and x, but α ♀,, y consists of all the aₙ. The library asks nothing of ♀ for ✱38·2, and
    this refutation makes use of that. For individuals and each ♀ that meets the condition of the rest of ✱38 see `matrices_38_2`
    (PM/WithoutRed/RenamingMatrices.lean). -/
theorem not_38_2_individuals (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatrixIndividuals (Sf V)) :
    ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I) (α : V (Ty.pred1 .ind)) (y : Sym V I),
      QThm (Sf V) (symEq (opImg op (Arg.app K α) y) (symImg (opRight op y) (Arg.app K α))) := fun h =>
  Limit.refute (hS _) (Limit.struct.valid_and Limit.mates_all (Limit.struct.valid_and Limit.no_mates Limit.true1_all))
    (no_img_of (fun u x => ident u (Limit.a (Limit.mate x))) Limit.mates Limit.true1) (h Limit.den (fun x _ => Limit.a (Limit.mate x)) Limit.true1 Limit.c)
namespace Entries
open Cohen
/-- the function that is true of every class -/
def trueC : den (Ty.pred1 (Ty.pred1 .ind)) := Subtype.mk (p := Local1 (dom (Ty.pred1 .ind))) (fun _ => ofProp True) fun _ => ⟨0, fun _ _ _ => Same.refl _⟩
theorem trueC_all : (eval (.all fun χ => .app1 trueC χ)).Valid := fun _ _ h => h trivial
end Entries
/-- ✱38·31 `♀,,y‘‘κ = γ̂{(∃α) . α ∈ κ . γ = α ♀,, y} = γ̂{(∃α) . α ∈ κ . γ = ♀y‘‘α} = ♀y‘‘‘κ` fails where predicative functions of functions are
    matrices, whatever functions of individuals are predicative. `γ = α ♀,, y`, as a function of γ and α, is given by none, and so ♀,,y‘‘κ has no
    members. But Λ = Λ ♀,, y. Here x ♀ y = c, and κ is the class of all classes. -/
theorem not_38_31_functions (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatricesOnly (Sf V)) :
    ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ (κ : V (Ty.pred1 (Ty.pred1 .ind))) (y : Sym V I),
      QThm (Sf V) (QF.and (QF.and
        (symEq (symImg (opRight (opImg op) y) (Arg.app (.cls K) κ)) fun γ => symEx fun α => QF.and (symMem α (Arg.app (.cls K) κ)) (symEq γ (opImg op α y)))
        (symEq (k := .cls K) (fun γ => symEx fun α => QF.and (symMem α (Arg.app (.cls K) κ)) (symEq γ (opImg op α y)))
          fun γ => symEx fun α => QF.and (symMem α (Arg.app (.cls K) κ)) (symEq γ (symImg (opRight op y) α))))
        (symEq (k := .cls K) (fun γ => symEx fun α => QF.and (symMem α (Arg.app (.cls K) κ)) (symEq γ (symImg (opRight op y) α)))
          (symImgEps (opRight op y) (Arg.app (.cls K) κ)))) := fun h =>
  let o : Entries.den .ind := (0 : Nat)
  let J : Entries.den .ind → Entries.den .ind → QF Entries.den := fun u _ => ident u o
  let low := low_built (V := Entries.den) false
  have none_ := Entries.absent_cls (τ := Ty.pred1 .ind) (fun χ θ => clsEq (pf χ) (J ʻʻ pf θ)) (fun φ χ θ => relCCApp φ (pf χ) (pf θ)) Entries.false1
    (fun φ => Entries.dep_CC φ Entries.false1) (J ʻʻ pf Entries.false1) fun χ => clsEq_rep low (pf χ) _ (rep1_var χ)
  let X : (Entries.den .ind → QF Entries.den) → QF Entries.den := symImg (k := K) (l := K) (fun γ α => clsEq γ (J ʻʻ α)) (clsApp Entries.trueC)
  let Y : (Entries.den .ind → QF Entries.den) → QF Entries.den := fun γ => clsEx fun α => QF.and (clsClsMem α (clsApp Entries.trueC)) (clsEq γ (J ʻʻ α))
  have at_ (q r : QF Entries.den) : QThm (sysBuilt false) (imp (QF.and (QF.and (clsClsEq X Y) q) r) (iff (X (pf Entries.false1)) (Y (pf Entries.false1)))) :=
    qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (clsClsEq_at low X Y _)
  Entries.refute (hS _) (Entries.struct.valid_and none_ (Entries.struct.valid_and Entries.false1_all Entries.trueC_all))
    (qsyl (no_iff_of (qsyl (QL.t3_26 _ _) (no_left_img J (clsApp Entries.trueC) Entries.false1)) (qsyl (QL.t3_27 _ _) (empty_img J Entries.trueC Entries.false1)))
      (QThm.mp (at_ _ _) (QL.t2_16 _ _)))
    (h Entries.den (fun _ _ => o) (double_const o) Entries.trueC o)
end
end Star38

/-! ## ✱37·71 and ✱37·711, where functions of functions are matrices

  Above they fail since `(∃α) . α ∈ κ . α = x̂(xRy)` need not be given as a function of y. This is a function of an individual, and `MatricesOnly`
  does not limit those: it is given in a system that grants κ!{x̂(xRy)} for every κ and R (`member_of_section`, PM/WithoutRed/Given.lean). Here they
  fail all the same, whatever functions of individuals are predicative: R⃗ need not be given, and then Cnv‘R⃗ does not exist. κ is the empty
  class. -/
section
variable {V : Ty → Type} {S : Sys V}
/-- An empty class of classes is contained in any. -/
theorem empty_sub (κ : V (Ty.pred1 (Ty.pred1 .ind))) (X : (V .ind → QF V) → QF V) :
    QThm S (imp (.all fun χ => .neg (.app1 κ χ)) (clsApp κ ⊂ X)) :=
  have h (α : V (Ty.pred1 .ind)) : QThm S (imp (.all fun χ => .neg (.app1 κ χ)) (.neg (pf α ∈ clsApp κ))) := byLogic% 1000
  q10_11_21 fun α => qsyl (h α) (QL.t2_21 _ _)
/-- Cnv‘Q does not exist if no predicative function gives Q, a relation of classes to individuals. -/
theorem no_desc_cnv (Q : (V .ind → QF V) → V .ind → QF V) (G : (V .ind → (V .ind → QF V) → QF V) → QF V) :
    QThm S (imp (.neg (ex (τ := Ty.pred2 (Ty.pred1 .ind) .ind) fun φ => clsAll fun α => .all fun y => iff (Q α y) (relCIApp φ α y)))
      (.neg (descIC (relDescFunCI Q) G))) :=
  have h {τ σ ρ : Ty} (E : V τ → V τ → QF V) (A : V σ → QF V) (B : V ρ → QF V) (C : V τ → V τ → QF V) (D : V ρ → V τ → V σ → QF V) (g : V τ → QF V) :
      QThm S (imp (.all fun θ => E θ θ) (imp (.neg (ex A)) (.neg (ex fun θ => QF.and (.all fun χ =>
        iff (ex fun φ => QF.and (B φ) (ex fun t => QF.and (C χ t) (ex fun q => QF.and (A q) (D φ t q)))) (E χ θ)) (g θ))))) := byLogic% 10000
  have r (θ : V (Ty.pred2 .ind (Ty.pred1 .ind))) : QThm S (relIC (relICApp θ) fun φ => relIC (relICApp θ) fun η => ident φ η) :=
    have k (I : V (Ty.pred2 .ind (Ty.pred1 .ind)) → V (Ty.pred2 .ind (Ty.pred1 .ind)) → QF V) :
        QThm S (imp (I θ θ) (relIC (relICApp θ) fun φ => relIC (relICApp θ) fun η => I φ η)) := byLogic% 10000
    QThm.mp (q13_15 θ) (k ident)
  QThm.mp (q10_11 r) (h (σ := Ty.pred2 (Ty.pred1 .ind) .ind) (fun χ θ => relIC (relICApp χ) fun φ => relIC (relICApp θ) fun η => ident φ η)
    (fun q => clsAll fun α => .all fun y => iff (Q α y) (relCIApp q α y))
    (fun φ => .all fun χ => .all fun θ => iff (CnvCI (relICApp χ) (relCIApp θ)) (Kind.rapp relIC relCI φ (relICApp χ) (relCIApp θ)))
    (fun χ t => .all fun x => clsAll fun β => iff (relICApp χ x β) (relICApp t x β)) (fun φ t q => .app2 φ t q) fun θ => G (relICApp θ))
theorem no_imp_of {e p q : QF V} (h : QThm S (imp e p)) (k : QThm S (imp e (.neg q))) : QThm S (imp e (.neg (imp p q))) :=
  have l (p q : QF V) : QThm S (imp (QF.and p (.neg q)) (.neg (imp p q))) := byLogic% 1000
  qsyl (qcomp h k) (l p q)
end
namespace Entries
open Cohen
/-- the function that is true of no class -/
def falseC : den (Ty.pred1 (Ty.pred1 .ind)) := Subtype.mk (p := Local1 (dom (Ty.pred1 .ind))) (fun _ => TV.bot) fun _ => ⟨0, fun _ _ _ => Same.refl _⟩
theorem falseC_all : (eval (.all fun χ => .neg (.app1 falseC χ))).Valid := fun _ _ _ _ h => h
end Entries
theorem not_37_71_functions (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatricesOnly (Sf V)) :
    ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))), ClsExt (Sf V) (clsApp κ) →
      QThm (Sf V) (imp (clsApp κ ⊂ (pf2 R)⃗ ʻʻ pf β) (descIC (relDescFunCI (pf2 R)⃗) fun T => clsClsEq (clsApp κ) ((pf2 R)⃗ ʻʻ (T ʻʻ clsApp κ ∩ pf β)))) := fun h =>
  let o : Entries.den .ind := (0 : Nat)
  have none_ := Entries.absent_cls (τ := .ind) (fun χ y => (pf2 Entries.true2)⃗ (pf χ) y) (fun φ χ y => relCIApp φ (pf χ) y) o
    (fun φ => Entries.dep_CI φ o) (fun x => relHolds x (pf2 Entries.true2) o) fun χ => clsEq_rep (low_built false) (pf χ) _ (rep1_var χ)
  Entries.refute (hS _) (Entries.struct.valid_and none_ Entries.falseC_all)
    (no_imp_of (qsyl (QL.t3_27 _ _) (empty_sub _ _)) (qsyl (QL.t3_26 _ _) (no_desc_cnv _ _)))
    (h Entries.den Entries.true2 Entries.true1 Entries.falseC (clsExt_cls _))
theorem not_37_711_functions (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatricesOnly (Sf V)) :
    ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))), ClsExt (Sf V) (clsApp κ) →
      QThm (Sf V) (imp (clsApp κ ⊂ (pf2 R)⃖ ʻʻ pf β) (descIC (relDescFunCI (pf2 R)⃖) fun T => clsClsEq (clsApp κ) ((pf2 R)⃖ ʻʻ (T ʻʻ clsApp κ ∩ pf β)))) := fun h =>
  let o : Entries.den .ind := (0 : Nat)
  have none_ := Entries.absent_cls (τ := .ind) (fun χ x => (pf2 Entries.true2)⃖ (pf χ) x) (fun φ χ y => relCIApp φ (pf χ) y) o
    (fun φ => Entries.dep_CI φ o) (fun y => relHolds o (pf2 Entries.true2) y) fun χ => clsEq_rep (low_built false) (pf χ) _ (rep1_var χ)
  Entries.refute (hS _) (Entries.struct.valid_and none_ Entries.falseC_all)
    (no_imp_of (qsyl (QL.t3_27 _ _) (empty_sub _ _)) (qsyl (QL.t3_26 _ _) (no_desc_cnv _ _)))
    (h Entries.den Entries.true2 Entries.true1 Entries.falseC (clsExt_cls _))
end WithoutRed
end PM

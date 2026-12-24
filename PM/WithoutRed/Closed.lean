import PM.WithoutRed.Far
import PM.WithoutRed.FromFacts
import PM.WithoutRed.Domain
/-!
  Structures in which a class or a relation of individuals is left out, where predicative functions of individuals are matrices
  (docs/REDUCIBILITY_MAP_RELATIONS.md).

  A product `R | S` and an image `R‘‘β` are formed with an apparent variable, `(∃y) . xRy . ySz` and `(∃y) . y ∈ β . xRy`. If predicative functions of
  individuals are matrices, neither need be given when R, S and β are; and most of what ✱34 and ✱37 say is false of a product or an image that is not.

  A structure of this kind is given by a choice (`Choice`): which functions of one individual are predicative, and which of two. The choice has to be closed
  under what a matrix can do (`Fit`): negation and conjunction, a function of one individual taken as one of two, the two arguments exchanged, one argument
  assigned, and both arguments made the same. Every function of classes and of relations is there. Then all theorems of a system are true in
  the structure, if its predicative functions of individuals are matrices, whatever functions of functions it grants (`sound`). In particular D, ᗡ, C and
  R_∈ are given (`D_true`, …), so that what fails there fails for want of a class or a relation of individuals alone.

  PM/WithoutRed/NoProduct.lean and PM/WithoutRed/NoImage.lean make two choices.
-/
namespace PM
/-! ## What formulas come to in a structure, from what their parts come to -/
namespace WithoutRed
open QF
namespace PStruct
variable {M : PStruct}
theorem ex_of {τ : Ty} {φ : M.den τ → QF M.den} {P : M.den τ → Prop} (h : ∀ x, M.holds (φ x) ↔ ¬¬ P x) : M.holds (ex φ) ↔ ¬¬ ∃ x, P x :=
  M.holds_ex.trans ⟨fun k c => k fun ⟨x, k⟩ => (h x).mp k fun k => c ⟨x, k⟩, fun k c => k fun ⟨x, k⟩ => c ⟨x, (h x).mpr fun n => n k⟩⟩
theorem or_of {p q : QF M.den} {P Q : Prop} (h : M.holds p ↔ ¬¬ P) (k : M.holds q ↔ ¬¬ Q) : M.holds (.or p q) ↔ ¬¬ (P ∨ Q) :=
  ⟨fun c n => c ⟨fun hp => h.mp hp fun p => n (.inl p), fun hq => k.mp hq fun q => n (.inr q)⟩,
   fun c n => c fun | .inl p => n.1 (h.mpr fun n => n p) | .inr q => n.2 (k.mpr fun n => n q)⟩
theorem and_of {p q : QF M.den} {P Q : Prop} (h : M.holds p ↔ ¬¬ P) (k : M.holds q ↔ ¬¬ Q) : M.holds (QF.and p q) ↔ ¬¬ (P ∧ Q) :=
  M.holds_and.trans ⟨fun ⟨hp, hq⟩ n => h.mp hp fun p => k.mp hq fun q => n ⟨p, q⟩, fun c => ⟨h.mpr fun n => c fun a => n a.1, k.mpr fun n => c fun a => n a.2⟩⟩
theorem neg_of {p : QF M.den} {P : Prop} (h : M.holds p ↔ ¬¬ P) : M.holds (.neg p) ↔ ¬¬ ¬ P := not_congr h
theorem all_of {τ : Ty} {φ : M.den τ → QF M.den} {P : M.den τ → Prop} (h : ∀ x, M.holds (φ x) ↔ ¬¬ P x) (k : ∀ x, P x) : M.holds (.all φ) :=
  fun x => (h x).mpr fun n => n (k x)
theorem iff_of {p q : QF M.den} {P Q : Prop} (h : M.holds p ↔ ¬¬ P) (k : M.holds q ↔ ¬¬ Q) (e : P ↔ Q) : M.holds (iff p q) :=
  M.holds_iff.mpr (h.trans ((not_congr (not_congr e)).trans k.symm))
theorem imp_of {p q : QF M.den} {P Q : Prop} (h : M.holds p ↔ ¬¬ P) (k : M.holds q ↔ ¬¬ Q) (e : P → Q) : M.holds (imp p q) :=
  M.holds_imp.mpr fun hp => k.mpr fun n => h.mp hp fun p => n (e p)
theorem ex_is {τ : Ty} {φ : M.den τ → QF M.den} (d : M.den τ) (h : M.holds (φ d)) : M.holds (ex φ) := M.holds_ex.mpr fun c => c ⟨d, h⟩
theorem and_is {p q : QF M.den} (h : M.holds p) (k : M.holds q) : M.holds (QF.and p q) := M.holds_and.mpr ⟨h, k⟩
end PStruct

namespace Closed
open Far (Eqv)

/-! ## The structure of a choice -/
-- No injectivity lemmas are generated: none is used, and Lean's would use an axiom.
set_option genInjectivity false in
/-- the individuals, and which functions of one of them and of two are predicative -/
structure Choice where
  I : Type
  one : (I → Prop) → Prop
  two : (I → I → Prop) → Prop
/-- The choice is closed under what a matrix can do. -/
structure Fit (C : Choice) : Prop where
  congr1 : ∀ {χ χ'}, (∀ x, Eqv (χ x) (χ' x)) → C.one χ → C.one χ'
  congr2 : ∀ {ρ ρ'}, (∀ x y, Eqv (ρ x y) (ρ' x y)) → C.two ρ → C.two ρ'
  const : ∀ P : Prop, C.one fun _ => P
  neg1 : ∀ {χ}, C.one χ → C.one fun x => ¬ χ x
  neg2 : ∀ {ρ}, C.two ρ → C.two fun x y => ¬ ρ x y
  and1 : ∀ {χ χ'}, C.one χ → C.one χ' → C.one fun x => χ x ∧ χ' x
  and2 : ∀ {ρ ρ'}, C.two ρ → C.two ρ' → C.two fun x y => ρ x y ∧ ρ' x y
  fst : ∀ {χ}, C.one χ → C.two fun x _ => χ x
  swap : ∀ {ρ}, C.two ρ → C.two fun x y => ρ y x
  left : ∀ {ρ}, C.two ρ → ∀ y, C.one fun x => ρ x y
  both : ∀ {ρ}, C.two ρ → C.one fun x => ρ x x
/-- the values of a type, all functions being there -/
def Full (I : Type) : Ty → Type
  | .ind => I
  | .fn1 a _ => Full I a → Prop
  | .fn2 a b _ => Full I a → Full I b → Prop
namespace Choice
variable (C : Choice)
/-- a function of one argument: if that is an individual, it is one of those chosen -/
def at1 : (a : Ty) → (Full C.I a → Prop) → Prop
  | .ind, χ => C.one χ
  | .fn1 _ _, _ => True
  | .fn2 _ _ _, _ => True
def at2 : (a b : Ty) → (Full C.I a → Full C.I b → Prop) → Prop
  | .ind, .ind, ρ => C.two ρ
  | .ind, .fn1 _ _, _ => True
  | .ind, .fn2 _ _ _, _ => True
  | .fn1 _ _, _, _ => True
  | .fn2 _ _ _, _, _ => True
/-- which functions are there: of a predicative function of an individual and something else, each function of the individual that it gives is chosen -/
def ok : (a : Ty) → Full C.I a → Prop
  | .ind, _ => True
  | .fn1 a k, χ => k = 0 → C.at1 a χ
  | .fn2 a b k, ρ => k = 0 → C.at2 a b ρ ∧ (∀ y, ok b y → C.at1 a fun x => ρ x y) ∧ ∀ x, ok a x → C.at1 b (ρ x)
end Choice
def struct (C : Choice) : PStruct := ⟨fun a => { x : Full C.I a // C.ok a x }, fun f x => f.1 x.1, fun f x y => f.1 x.1 y.1⟩
abbrev den (C : Choice) : Ty → Type := (struct C).den
variable {C : Choice} {a b : Ty}
abbrev holds : QF (den C) → Prop := (struct C).holds
/-- an individual -/
def pt (x : C.I) : den C .ind := ⟨x, trivial⟩

/-! ## Matrices stay within the choice -/
/-- a function of the values of the structure is one of those chosen, if it is one of individuals -/
def One (a : Ty) (g : den C a → Prop) : Prop := C.at1 a fun x => ∃ h, g ⟨x, h⟩
def Two (a b : Ty) (g : den C a → den C b → Prop) : Prop := C.at2 a b fun x y => ∃ h k, g ⟨x, h⟩ ⟨y, k⟩
section
variable (hF : Fit C)
include hF
theorem one_ind {g : den C .ind → Prop} : One .ind g ↔ C.one fun x => g (pt x) :=
  ⟨hF.congr1 fun _ => Eqv.of ⟨fun ⟨_, p⟩ => p, fun p => ⟨trivial, p⟩⟩, hF.congr1 fun _ => Eqv.of ⟨fun p => ⟨trivial, p⟩, fun ⟨_, p⟩ => p⟩⟩
theorem two_ind {g : den C .ind → den C .ind → Prop} : Two .ind .ind g ↔ C.two fun x y => g (pt x) (pt y) :=
  ⟨hF.congr2 fun _ _ => Eqv.of ⟨fun ⟨_, _, p⟩ => p, fun p => ⟨trivial, trivial, p⟩⟩,
   hF.congr2 fun _ _ => Eqv.of ⟨fun p => ⟨trivial, trivial, p⟩, fun ⟨_, _, p⟩ => p⟩⟩
theorem One.congr {g g' : den C a → Prop} (h : ∀ x, Eqv (g x) (g' x)) (k : One a g) : One a g' := by
  cases a with
  | ind => exact (one_ind hF).mpr (hF.congr1 (fun x => h (pt x)) ((one_ind hF).mp k))
  | fn1 => exact trivial
  | fn2 => exact trivial
theorem One.const (P : Prop) : One (C := C) a fun _ => P := by
  cases a with
  | ind => exact (one_ind hF).mpr (hF.const P)
  | fn1 => exact trivial
  | fn2 => exact trivial
theorem One.neg {g : den C a → Prop} (k : One a g) : One a fun x => ¬ g x := by
  cases a with
  | ind => exact (one_ind hF).mpr (hF.neg1 ((one_ind hF).mp k))
  | fn1 => exact trivial
  | fn2 => exact trivial
theorem One.and {g g' : den C a → Prop} (k : One a g) (k' : One a g') : One a fun x => g x ∧ g' x := by
  cases a with
  | ind => exact (one_ind hF).mpr (hF.and1 ((one_ind hF).mp k) ((one_ind hF).mp k'))
  | fn1 => exact trivial
  | fn2 => exact trivial
theorem one_fn (f : den C (Ty.pred1 a)) : One a fun x => f.1 x.1 := by
  cases a with
  | ind => exact (one_ind hF).mpr (f.2 rfl)
  | fn1 => exact trivial
  | fn2 => exact trivial
theorem one_left (f : den C (Ty.pred2 a b)) (z : den C b) : One a fun x => f.1 x.1 z.1 := by
  cases a with
  | ind => exact (one_ind hF).mpr ((f.2 rfl).2.1 z.1 z.2)
  | fn1 => exact trivial
  | fn2 => exact trivial
theorem one_right (f : den C (Ty.pred2 b a)) (z : den C b) : One a fun x => f.1 z.1 x.1 := by
  cases a with
  | ind => exact (one_ind hF).mpr ((f.2 rfl).2.2 z.1 z.2)
  | fn1 => exact trivial
  | fn2 => exact trivial
theorem one_both (f : den C (Ty.pred2 a a)) : One a fun x => f.1 x.1 x.1 := by
  cases a with
  | ind => exact (one_ind hF).mpr (hF.both (f.2 rfl).1)
  | fn1 => exact trivial
  | fn2 => exact trivial
theorem written_one {ψ : den C a → QF (den C)} (h : Written false ψ) : One a fun x => holds (ψ x) := by
  induction h with
  | const p => exact .const hF _
  | atom _ _ => exact .const hF False
  | app1 f => exact ((one_fn hF f).neg hF).neg hF
  | left f z => exact ((one_left hF f z).neg hF).neg hF
  | right f z => exact ((one_right hF f z).neg hF).neg hF
  | both f => exact ((one_both hF f).neg hF).neg hF
  | arg1 _ => exact trivial
  | arg2 _ _ => exact trivial
  | neg _ ih => exact ih.neg hF
  | or _ _ ih1 ih2 => exact ((ih1.neg hF).and hF (ih2.neg hF)).neg hF
  | all hq => cases hq
/-- What is a matter of two individuals is one of those chosen; of other arguments nothing is asked. -/
theorem two_of {g : den C a → den C b → Prop} (h : (ha : a = .ind) → (hb : b = .ind) → C.two fun x y => g (ha ▸ pt x) (hb ▸ pt y)) : Two a b g := by
  cases a with
  | ind => cases b with
    | ind => exact (two_ind hF).mpr (h rfl rfl)
    | fn1 => exact trivial
    | fn2 => exact trivial
  | fn1 => exact trivial
  | fn2 => exact trivial
theorem two_to {g : den C .ind → den C .ind → Prop} (h : Two .ind .ind g) : C.two fun x y => g (pt x) (pt y) := (two_ind hF).mp h
theorem written_two {ψ : den C a → den C b → QF (den C)} (h : Written2 false ψ) : Two a b fun x y => holds (ψ x y) := by
  induction h with
  | fst h => exact two_of hF fun ha hb => by subst ha; subst hb; exact hF.fst ((one_ind hF).mp (written_one hF h))
  | snd h => exact two_of hF fun ha hb => by subst ha; subst hb; exact hF.swap (hF.fst ((one_ind hF).mp (written_one hF h)))
  | atom _ _ _ _ => exact two_of hF fun _ _ => hF.fst (hF.const False)
  | app2 f => exact two_of hF fun ha hb => by subst ha; subst hb; exact hF.neg2 (hF.neg2 (f.2 rfl).1)
  | swap f => exact two_of hF fun ha hb => by subst ha; subst hb; exact hF.neg2 (hF.neg2 (hF.swap (f.2 rfl).1))
  | on1 => exact two_of hF fun ha => by cases ha
  | on1' => exact two_of hF fun _ hb => by cases hb
  | onL _ => exact two_of hF fun ha => by cases ha
  | onR _ => exact two_of hF fun ha => by cases ha
  | onB => exact two_of hF fun ha => by cases ha
  | onL' _ => exact two_of hF fun _ hb => by cases hb
  | onR' _ => exact two_of hF fun _ hb => by cases hb
  | onB' => exact two_of hF fun _ hb => by cases hb
  | neg _ ih => exact two_of hF fun ha hb => by subst ha; subst hb; exact hF.neg2 (two_to hF ih)
  | or _ _ ih1 ih2 => exact two_of hF fun ha hb => by subst ha; subst hb; exact hF.neg2 (hF.and2 (hF.neg2 (two_to hF ih1)) (hF.neg2 (two_to hF ih2)))
  | all hq => cases hq
/-- Every theorem of a system in which predicative functions of individuals are matrices is true in the structure. -/
theorem sound {S : Sys (den C)} (hS : MatrixIndividuals S) {p : QF (den C)} (h : QThm S p) : holds p := by
  have st {p : QF (den C)} {P : Prop} (h : holds p ↔ P) : holds p ↔ ¬¬ P :=
    ⟨fun k c => c (h.mp k), fun k => (struct C).stable p fun c => k fun k => c (h.mpr k)⟩
  refine (struct C).sound hS.red (fun hc {a k} ψ hψ => ?_) (fun hc {a b k} ψ hψ => ?_) h
  · exact ⟨⟨fun x => ∃ h, holds (ψ ⟨x, h⟩), fun hk => by
      subst hk
      exact (ind_or a).elim (fun e => by subst e; exact written_one hF (hS.one hc ψ hψ)) fun ha => one_any ha _⟩,
      fun x => st ⟨fun k => ⟨x.2, k⟩, fun ⟨_, k⟩ => k⟩⟩
  · refine ⟨⟨fun x y => ∃ h k, holds (ψ ⟨x, h⟩ ⟨y, k⟩), fun hk => ?_⟩, fun x y => st ⟨fun k => ⟨x.2, y.2, k⟩, fun ⟨_, _, k⟩ => k⟩⟩
    subst hk
    have at_ (y : den C b) (l : One a fun x => holds (ψ x y)) : C.at1 a fun x => ∃ h k, holds (ψ ⟨x, h⟩ ⟨y.1, k⟩) :=
      One.congr hF (g := fun x => holds (ψ x y)) (g' := fun x => ∃ k, holds (ψ x ⟨y.1, k⟩)) (fun x => Eqv.of ⟨fun p => ⟨y.2, p⟩, fun ⟨_, p⟩ => p⟩) l
    have at' (x : den C a) (l : One b fun y => holds (ψ x y)) : C.at1 b fun y => ∃ h k, holds (ψ ⟨x.1, h⟩ ⟨y, k⟩) :=
      at1_congr hF (fun y => Eqv.of ⟨fun ⟨k, p⟩ => ⟨x.2, k, p⟩, fun ⟨_, k, p⟩ => ⟨k, p⟩⟩) l
    refine ⟨two_of hF (g := fun x y => holds (ψ x y)) fun ha hb => ?_, fun y hy => at_ ⟨y, hy⟩ ?_, fun x hx => at' ⟨x, hx⟩ ?_⟩
    · subst ha; subst hb; exact two_to hF (written_two hF (hS.two hc ψ hψ))
    · exact (ind_or a).elim (fun e => (ind_or b).elim (fun e' => by
          subst e; subst e'; exact (one_ind hF).mpr (hF.left (two_to hF (written_two hF (hS.two hc ψ hψ))) y))
        fun hb => by subst e; exact written_one hF (hS.left hc hb ψ hψ _)) fun ha => one_any ha _
    · exact (ind_or b).elim (fun e => (ind_or a).elim (fun e' => by
          subst e; subst e'; exact (one_ind hF).mpr (hF.left (hF.swap (two_to hF (written_two hF (hS.two hc ψ hψ)))) x))
        fun ha => by subst e; exact written_one hF (hS.right hc ha ψ hψ _)) fun hb => one_any hb _
where
  one_any {a : Ty} (h : a ≠ .ind) (g : Full C.I a → Prop) : C.at1 a g := by
    cases a with
    | ind => exact (h rfl).elim
    | fn1 => exact trivial
    | fn2 => exact trivial
  at1_congr (hF : Fit C) {a : Ty} {g g' : Full C.I a → Prop} (h : ∀ x, Eqv (g x) (g' x)) (k : C.at1 a g) : C.at1 a g' := by
    cases a with
    | ind => exact hF.congr1 h k
    | fn1 => exact trivial
    | fn2 => exact trivial
/-- p is no theorem of S, if facts of the structure contradict it by the rules and with comprehension for matrices. -/
theorem refute {S : Sys (den C)} (hS : MatrixIndividuals S) {e p : QF (den C)} (h : QThm (sysBuilt false) (imp e (.neg p))) (he : holds e)
    (hp : QThm S p) : False := (struct C).holds_imp.mp (sound hF matrixIndividuals_built h) he (sound hF hS hp)
end
end Closed

/-! ## What is given there -/
section
variable {V : Ty → Type} {S : Sys V}
theorem with_T {τ : Ty} {A : V τ → QF V} (h : QThm S (ex A)) : QThm S (ex fun φ => QF.and (A φ) T) := QThm.mp h (q10_11_28 fun _ => qcomp (QL.t2_08 _) (QThm.mp T_thm (QL.t2_02 _ _)))
/-- In `sysOnFunctions` predicative functions of individuals are matrices, and D is given, for relations between individuals; -/
theorem D_onFunctions : QThm (sysOnFunctions (V := V)) (GivenD V .ind .ind) := with_T (given_of low_onFunctions domCls domOf
  (fun R x => q10_11_281 fun y => (spared% q21_3 pred bare) R x y) holds_onFunctions fun _ _ _ => byLogic% 100000)
/-- and ᗡ, -/
theorem convD_onFunctions : QThm (sysOnFunctions (V := V)) (GivenConvD V .ind .ind) := with_T (given_of low_onFunctions cdomCls cdomOf
  (fun R y => q10_11_281 fun x => (spared% q21_3 pred bare) R x y) cdom_onFunctions fun _ _ _ => byLogic% 100000)
/-- and C, -/
theorem C_onFunctions : QThm (sysOnFunctions (V := V)) (GivenC V .ind) := with_T (given_of low_onFunctions fldCls (fun R x => ex fun y => .or (.app2 R x y) (.app2 R y x))
  (fun R x => q10_11_281 fun y => qorIffCongr ((spared% q21_3 pred bare) R x y) ((spared% q21_3 pred bare) R y x))
  (.compr2 rfl _ ⟨rfl, .all .ind (.neg (.or
      (.neg (.or (.neg (.app1 (.place (.s .z)) (.place .z)))
        (.neg (.all .ind (.neg (.or (.app2 (.place (.s (.s (.s .z)))) (.place (.s .z)) (.place .z)) (.app2 (.place (.s (.s (.s .z)))) (.place .z) (.place (.s .z)))))))))
      (.neg (.or (.neg (.neg (.all .ind (.neg (.or (.app2 (.place (.s (.s (.s .z)))) (.place (.s .z)) (.place .z)) (.app2 (.place (.s (.s (.s .z)))) (.place .z) (.place (.s .z)))))))) (.app1 (.place (.s .z)) (.place .z)))))),
      Frm.ok_iff rfl, rfl⟩) fun _ _ _ => byLogic% 100000)
/-- and R_∈, for a predicative R. -/
theorem eps_onFunctions (R : V (Ty.pred2 .ind .ind)) : QThm (sysOnFunctions (V := V)) (GivenEps (pf2 R)) :=
  with_T (QThm.mp (.compr2 rfl (isImg R) ⟨rfl, .all .ind (.neg (.or
      (.neg (.or (.neg (.app1 (.place (.s .z)) (.place .z)))
        (.neg (.all .ind (.neg (.neg (.or (.neg (.app1 (.place (.s (.s (.s .z)))) (.place .z))) (.neg (.app2 (.var R) (.place (.s .z)) (.place .z))))))))))
      (.neg (.or
        (.neg (.neg (.all .ind (.neg (.neg (.or (.neg (.app1 (.place (.s (.s (.s .z)))) (.place .z))) (.neg (.app2 (.var R) (.place (.s .z)) (.place .z)))))))))
        (.app1 (.place (.s .z)) (.place .z)))))), Frm.ok_iff rfl, rfl⟩)
    (q10_11_28 fun φ => q10_11_21 fun α => q10_11_21 fun β => qimpIffTransL (eps_isImg low_onFunctions R α β)
      (qimpIffTrans (q11_1 (fun α β => iff (isImg R α β) (.app2 φ α β)) α β) (qimpIffSymm (img_app R φ α β)))))
/-- Identical classes have the same members, where matrices are granted. -/
abbrev SameMembers (V : Ty → Type) : QF V := .all fun φ : V (Ty.pred1 .ind) => .all fun θ => imp (ident φ θ) (.all fun x => iff (.app1 φ x) (.app1 θ x))
theorem same_members (hS : Low false S) : QThm S (SameMembers V) := q10_11 fun φ => q10_11 fun θ => q10_11_21 fun x =>
  iff_of_imp (mono_rep (fun f => .app1 f x) (rep1_built hS _ (.arg1 x)) φ θ) (mono_rep_neg (fun f => .app1 f x) (rep1_built hS _ (.neg (.arg1 x))) φ θ)
end
namespace Closed
open Far (Eqv)
open PStruct
variable {C : Choice}
theorem ex_pt {P : C.I → Prop} : (¬¬ ∃ y : den C .ind, P y.1) ↔ ¬¬ ∃ y, P y :=
  not_congr (not_congr ⟨fun ⟨y, h⟩ => ⟨y.1, h⟩, fun ⟨y, h⟩ => ⟨pt y, h⟩⟩)
/-- some individual, in a formula and in the structure -/
theorem ex_at {φ : den C .ind → QF (den C)} {P : C.I → Prop} (h : ∀ x, holds (φ x) ↔ ¬¬ P x.1) : holds (ex φ) ↔ ¬¬ ∃ x, P x := (ex_of h).trans ex_pt
/-- the class with given values, if it is one of those chosen -/
def cl (χ : C.I → Prop) (h : C.one χ) : den C (Ty.pred1 .ind) := ⟨χ, fun _ => h⟩
/-- A class of individuals is given if it is one of those chosen, and only then; and the same for a relation. -/
theorem has_one {φ : den C .ind → QF (den C)} {χ : C.I → Prop} (h : ∀ x, holds (φ x) ↔ ¬¬ χ x.1) (hχ : C.one χ) :
    holds (ex fun α : den C (Ty.pred1 .ind) => .all fun x => iff (.app1 α x) (φ x)) := ex_is (cl χ hχ) fun x => (struct C).holds_iff.mpr (h x).symm
section
variable (hF : Fit C)
include hF
theorem D_true : holds (GivenD (den C) .ind .ind) := sound hF matrixIndividuals_onFunctions D_onFunctions
theorem convD_true : holds (GivenConvD (den C) .ind .ind) := sound hF matrixIndividuals_onFunctions convD_onFunctions
theorem C_true : holds (GivenC (den C) .ind) := sound hF matrixIndividuals_onFunctions C_onFunctions
theorem eps_true (R : den C (Ty.pred2 .ind .ind)) : holds (GivenEps (pf2 R)) := sound hF matrixIndividuals_onFunctions (eps_onFunctions R)
theorem same_members_true : holds (SameMembers (den C)) := sound hF matrixIndividuals_built (same_members (low_built _))
/-- the relation with given values, if it is one of those chosen -/
def re (ρ : C.I → C.I → Prop) (h : C.two ρ) : den C (Ty.pred2 .ind .ind) := ⟨ρ, fun _ => ⟨h, fun y _ => hF.left h y, fun x _ => hF.left (hF.swap h) x⟩⟩
theorem has_two {φ : den C .ind → den C .ind → QF (den C)} {ρ : C.I → C.I → Prop} (h : ∀ x y, holds (φ x y) ↔ ¬¬ ρ x.1 y.1) (hρ : C.two ρ) :
    holds (ex fun T : den C (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (.app2 T x y) (φ x y)) := ex_is (re hF ρ hρ) fun x y => (struct C).holds_iff.mpr (h x y).symm
theorem no_one {φ : den C .ind → QF (den C)} {χ : C.I → Prop} (h : ∀ x, holds (φ x) ↔ ¬¬ χ x.1) (hn : ¬ C.one χ) :
    holds (.neg (ex fun α : den C (Ty.pred1 .ind) => .all fun x => iff (.app1 α x) (φ x))) := fun k => (struct C).holds_ex.mp k fun ⟨α, k⟩ =>
  hn (hF.congr1 (fun x => Eqv.of_nn (((struct C).holds_iff.mp (k (pt x))).trans (h _))) (α.2 rfl))
theorem no_two {φ : den C .ind → den C .ind → QF (den C)} {ρ : C.I → C.I → Prop} (h : ∀ x y, holds (φ x y) ↔ ¬¬ ρ x.1 y.1) (hn : ¬ C.two ρ) :
    holds (.neg (ex fun T : den C (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (.app2 T x y) (φ x y))) := fun k => (struct C).holds_ex.mp k fun ⟨T, k⟩ =>
  hn (hF.congr2 (fun x y => Eqv.of_nn (((struct C).holds_iff.mp (k (pt x) (pt y))).trans (h _ _))) (T.2 rfl).1)
/-- x = u, if the class of u alone is given -/
theorem ident_pt {u : C.I} (h : C.one fun x => x = u) (x : den C .ind) : holds (ident x (pt u)) ↔ ¬¬ x.1 = u :=
  ⟨fun k n => (struct C).holds_imp.mp (k (cl _ (hF.neg1 h))) (fun c => c n) fun c => c rfl,
   fun k => (struct C).stable _ fun n => k fun e => n ((Subtype.ext e : x = pt u) ▸ sound hF matrixIndividuals_built (q13_15 x))⟩
theorem pt_ident {u : C.I} (h : C.one fun x => x = u) (x : den C .ind) : holds (ident (pt u) x) ↔ ¬¬ x.1 = u :=
  ⟨fun k n => (struct C).holds_imp.mp (k (cl _ h)) (fun c => c rfl) n,
   fun k => (struct C).stable _ fun n => k fun e => n ((Subtype.ext e : x = pt u) ▸ sound hF matrixIndividuals_built (q13_15 x))⟩
end
/-! The facts as formulas -/
section
variable {V : Ty → Type}
/-- T has the values of `P | Q` -/
abbrev isProd (P Q T : V (Ty.pred2 .ind .ind)) : QF V := .all fun x => .all fun z => iff (.app2 T x z) (ex fun y => QF.and (.app2 P x y) (.app2 Q y z))
abbrev noProd (P Q : V (Ty.pred2 .ind .ind)) : QF V := .neg (ex fun T => isProd P Q T)
/-- D‘R is not given, and ᗡ‘R is not -/
abbrev noDom (R : V (Ty.pred2 .ind .ind)) : QF V := .neg (ex fun α : V (Ty.pred1 .ind) => .all fun x => iff (.app1 α x) (ex fun y => .app2 R x y))
abbrev noCdom (R : V (Ty.pred2 .ind .ind)) : QF V := .neg (ex fun α : V (Ty.pred1 .ind) => .all fun y => iff (.app1 α y) (ex fun x => .app2 R x y))
/-- everything has R to something, and to everything something has it -/
abbrev allDom (R : V (Ty.pred2 .ind .ind)) : QF V := .all fun x => ex fun y => .app2 R x y
abbrev allCdom (R : V (Ty.pred2 .ind .ind)) : QF V := .all fun y => ex fun x => .app2 R x y
abbrev some2 (R : V (Ty.pred2 .ind .ind)) : QF V := ex fun x => ex fun y => .app2 R x y
abbrev symm2 (R : V (Ty.pred2 .ind .ind)) : QF V := .all fun x => .all fun y => imp (.app2 R x y) (.app2 R y x)
/-- u and nothing else has R to z -/
abbrev only (R : V (Ty.pred2 .ind .ind)) (z u : V .ind) : QF V := .all fun x => iff (.app2 R x z) (ident x u)
end
/-- What these come to in the structure -/
theorem prod_at (P Q : den C (Ty.pred2 .ind .ind)) (x z : den C .ind) :
    holds (ex fun y => QF.and (.app2 P x y) (.app2 Q y z)) ↔ ¬¬ ∃ y, P.1 x.1 y ∧ Q.1 y z.1 := ex_at (P := fun y => P.1 x.1 y ∧ Q.1 y z.1) fun _ => and_of Iff.rfl Iff.rfl
theorem dom_at (R : den C (Ty.pred2 .ind .ind)) (x : den C .ind) : holds (ex fun y => .app2 R x y) ↔ ¬¬ ∃ y, R.1 x.1 y := ex_at (P := fun y => R.1 x.1 y) fun _ => Iff.rfl
theorem cdom_at (R : den C (Ty.pred2 .ind .ind)) (y : den C .ind) : holds (ex fun x => .app2 R x y) ↔ ¬¬ ∃ x, R.1 x y.1 := ex_at (P := fun x => R.1 x y.1) fun _ => Iff.rfl
theorem noProd_true (hF : Fit C) {P Q : den C (Ty.pred2 .ind .ind)} (h : ¬ C.two fun x z => ∃ y, P.1 x y ∧ Q.1 y z) : holds (noProd P Q) := no_two hF (prod_at P Q) h
theorem noDom_true (hF : Fit C) {R : den C (Ty.pred2 .ind .ind)} (h : ¬ C.one fun x => ∃ y, R.1 x y) : holds (noDom R) := no_one hF (dom_at R) h
theorem noCdom_true (hF : Fit C) {R : den C (Ty.pred2 .ind .ind)} (h : ¬ C.one fun y => ∃ x, R.1 x y) : holds (noCdom R) := no_one hF (cdom_at R) h
theorem allDom_true {R : den C (Ty.pred2 .ind .ind)} (h : ∀ x, ∃ y, R.1 x y) : holds (allDom R) := fun x => (dom_at R x).mpr fun n => n (h x.1)
theorem allCdom_true {R : den C (Ty.pred2 .ind .ind)} (h : ∀ y, ∃ x, R.1 x y) : holds (allCdom R) := fun y => (cdom_at R y).mpr fun n => n (h y.1)
theorem at_true {R : den C (Ty.pred2 .ind .ind)} {x y : den C .ind} (h : R.1 x.1 y.1) : holds (.app2 R x y) := fun n => n h
theorem some2_true {R : den C (Ty.pred2 .ind .ind)} (x y : C.I) (h : R.1 x y) : holds (some2 R) := ex_is (pt x) (ex_is (pt y) fun n => n h)
theorem symm2_true {R : den C (Ty.pred2 .ind .ind)} (h : ∀ x y, R.1 x y → R.1 y x) : holds (symm2 R) := fun x y => imp_of Iff.rfl Iff.rfl (h x.1 y.1)
/-- the universal class -/
def univ (hF : Fit C) : den C (Ty.pred1 .ind) := cl (fun _ => True) (hF.const True)
def null (hF : Fit C) : den C (Ty.pred1 .ind) := cl (fun _ => False) (hF.const False)
theorem univ_all (hF : Fit C) : holds (.all fun x => .app1 (univ hF) x) := fun _ n => n trivial
theorem null_none (hF : Fit C) : holds (.all fun x => .neg (.app1 (null hF) x)) := fun _ n => n id
/-- f‘y and nothing else has R to y, and f‘y is an individual whose unit class is given. -/
structure Fn (R : den C (Ty.pred2 .ind .ind)) (f : C.I → C.I) : Prop where
  is : ∀ x y, R.1 x y ↔ x = f y
  one : ∀ y, C.one fun x => x = f y
section
variable (hF : Fit C) {R : den C (Ty.pred2 .ind .ind)} {f : C.I → C.I} (hR : Fn R f)
include hF hR
theorem Fn.only (y : den C .ind) : holds (only R y (pt (f y.1))) := fun x => iff_of Iff.rfl (ident_pt hF (hR.one y.1) x) (hR.is x.1 y.1)
theorem Fn.only_iff (y w : den C .ind) : holds (Closed.only R y w) ↔ ¬¬ w.1 = f y.1 :=
  ⟨fun h => (pt_ident hF (hR.one y.1) w).mp (((struct C).holds_iff.mp (h (pt (f y.1)))).mp fun n => n ((hR.is _ _).mpr rfl)),
   fun h => (struct C).stable _ fun n => h fun e => n ((Subtype.ext e : w = pt (f y.1)) ▸ hR.only hF y)⟩
/-- what stands in the relation P to the one individual that has R to y -/
theorem Fn.then (P : den C (Ty.pred2 .ind .ind)) (x y : den C .ind) :
    holds (ex fun w => QF.and (Closed.only R y w) (.app2 P x w)) ↔ ¬¬ P.1 x.1 (f y.1) := by
  refine ⟨fun h c => (struct C).holds_ex.mp h fun ⟨w, h⟩ => ?_, fun h => ex_is (pt (f y.1)) (and_is (hR.only hF y) h)⟩
  have ⟨h1, h2⟩ := (struct C).holds_and.mp h
  exact (hR.only_iff hF y w).mp h1 fun e => h2 fun h2 => c (e ▸ h2)
end
theorem same_at (hF : Fit C) {φ θ : den C (Ty.pred1 .ind)} (h : holds (ident φ θ)) (x : C.I) : Eqv (φ.1 x) (θ.1 x) :=
  Eqv.of_nn ((struct C).holds_iff.mp ((struct C).holds_imp.mp (same_members_true hF φ θ) h (pt x)))
/-- `β = x̂(Xx)` says that β has the members that X gives. -/
theorem clsEq_at (hF : Fit C) (β : den C (Ty.pred1 .ind)) {X : den C .ind → QF (den C)} {χ : C.I → Prop} (hX : ∀ x, holds (X x) ↔ ¬¬ χ x.1) :
    holds (clsEq (pf β) X) ↔ ∀ x, Eqv (β.1 x) (χ x) := by
  constructor
  · intro h x
    exact stable fun c => (struct C).holds_ex.mp h fun ⟨φ, h⟩ => have ⟨h1, h2⟩ := (struct C).holds_and.mp h
      (struct C).holds_ex.mp h2 fun ⟨θ, h⟩ => have ⟨h3, h4⟩ := (struct C).holds_and.mp h
        c (Eqv.of_nn (((struct C).holds_iff.mp (h1 (pt x))).symm.trans ((same_at hF h4 x).nn.trans (((struct C).holds_iff.mp (h3 (pt x))).trans (hX _)))))
  · intro h
    exact ex_is β (and_is (fun x => (struct C).holds_iff.mpr Iff.rfl) (ex_is β (and_is (fun x => (struct C).holds_iff.mpr ((h x.1).nn.trans (hX x).symm))
      (sound hF matrixIndividuals_built (q13_15 β)))))
where stable {P Q : Prop} (h : ¬¬ Eqv P Q) : Eqv P Q := ⟨fun n k => h fun e => e.mp n k, fun n k => h fun e => e.mpr n k⟩
/-- R⃖ is given, if it is so of an individual x, for each class β, whether β is the class of what x has the relation R to. -/
theorem from_true (hF : Fit C) (R : den C (Ty.pred2 .ind .ind)) (h : ∀ χ, C.one χ → C.one fun x => ∀ y, Eqv (χ y) (R.1 x y)) : holds (GivenFrom (pf2 R)) :=
  let Φ : den C (Ty.pred2 (Ty.pred1 .ind) .ind) := ⟨fun β x => ∀ y, Eqv (β y) (R.1 x y), fun _ => ⟨trivial, fun _ _ => trivial, fun β hβ => h β (hβ rfl)⟩⟩
  have rel (x y : den C .ind) : holds (relHolds x (pf2 R) y) ↔ ¬¬ R.1 x.1 y.1 :=
    ⟨fun h => ((struct C).holds_iff.mp (sound hF matrixIndividuals_built ((spared% q21_3 pred bare) R x y))).mp h,
     fun h => ((struct C).holds_iff.mp (sound hF matrixIndividuals_built ((spared% q21_3 pred bare) R x y))).mpr h⟩
  have app (β : den C (Ty.pred1 .ind)) (x : den C .ind) : (∀ y, Eqv (β.1 y) (R.1 x.1 y)) ↔ holds (relCIApp Φ (pf β) x) := by
    constructor
    · exact fun h => ex_is β (and_is (fun _ => (struct C).holds_iff.mpr Iff.rfl) fun n => n h)
    · intro h y
      refine clsEq_at.stable fun c => (struct C).holds_ex.mp h fun ⟨θ, h⟩ => ?_
      have ⟨h1, h2⟩ := (struct C).holds_and.mp h
      exact h2 fun h2 => c ((Eqv.of_nn ((struct C).holds_iff.mp (h1 (pt y)))).symm.trans (h2 y))
  ex_is Φ (and_is (fun β x => (struct C).holds_iff.mpr ((clsEq_at hF β fun y => rel x y).trans (app β x))) (sound hF matrixIndividuals_built T_thm))
open Lean Meta Elab Term in
/-- the proof that a proposition fails where predicative functions of individuals are matrices: the structure, the values of the letters, the facts, and that they
    are true -/
elab "lacks% " c:ident fit:term:max "[" vs:term,* "]" e:term:max he:term:max : term => do
  let fit ← elabTerm fit none
  let ty ← whnfR (← inferType fit)
  unless ty.isAppOf ``Fit do throwError "not a proof of Fit"
  SpareRed.failsFrom (← realizeGlobalConstNoOverloadWithInfo c) ``MatrixIndividuals ``PM.WithoutRed.Closed.refute (mkApp (mkConst ``PM.WithoutRed.Closed.den) ty.appArg!) fit
    vs.getElems e he
end Closed
end WithoutRed
end PM

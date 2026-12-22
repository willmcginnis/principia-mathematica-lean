import PM.WithoutRed.Written
/-!
  Finite structures in which ✱12·1 and ✱12·11 fail, with two individuals (docs/REDUCIBILITY_MAP.md).

  `SmData.struct` is a `QStruct` (PM/Models/Finite.lean) for each choice of the predicative functions of individuals.
  A function of a type that is not predicative is any truth table. The rules of ✱1–✱11 hold in every one
  (`qsound_base`).

  `constS`: a predicative function that takes an individual, whatever else it takes, is constant in the individual; a
  predicative function of functions only is any truth table. So every formula that can be written with predicative
  function variables, whatever its quantifiers, has the same value at both individuals (`constS_written`), and
  comprehension for all of them is sound (`constS_sound`, for the systems of `WrittenOnly`). In it x = y is true of
  every two individuals, and a second-order function tells them apart.

  `ownS`: the same, except that a predicative function of an individual and a function is any truth table. It is
  sound for comprehension where F!(φ!ẑ, x) is not counted a predicative function of x (`ownS_sound`, for the systems
  of `OwnOrder`): there a formula that can be written tells the two individuals apart (`sameAs`).
-/
namespace PM
namespace WithoutRed
open QF

-- No injectivity lemmas are generated for `SmData`: none is used, and Lean's would use `propext`.
set_option genInjectivity false in
/-- What such a structure is given by: the predicative functions of one individual and of two (a set of values, and
    the truth table of each); whether the predicative functions of other arguments are all truth tables (`full`) or only
    the two constants; and, if they are, whether those of an individual and a function are all truth tables (`mixed`) or
    only those constant in the individual. -/
structure SmData where
  P1 : Sh
  t1 : P1.T → Bool → Bool
  P2 : Sh
  t2 : P2.T → Bool → Bool → Bool
  full : Bool
  mixed : Bool

namespace SmData
variable (D : SmData)
/-- The values of a predicative type other than those of individuals. -/
def other (R : Sh) : Sh := cond D.full R .bool
def sh1 : Ty → Sh → Sh
  | .ind, _ => D.P1
  | .fn1 _ _, A => D.other (A.pow .bool)
  | .fn2 _ _ _, A => D.other (A.pow .bool)
def sh2 : Ty → Ty → Sh → Sh → Sh
  | .ind, .ind, _, _ => D.P2
  | .ind, .fn1 _ _, A, B => D.other (cond D.mixed (A.pow (B.pow .bool)) (B.pow .bool))
  | .ind, .fn2 _ _ _, A, B => D.other (cond D.mixed (A.pow (B.pow .bool)) (B.pow .bool))
  | .fn1 _ _, .ind, A, B => D.other (cond D.mixed (A.pow (B.pow .bool)) (A.pow .bool))
  | .fn2 _ _ _, .ind, A, B => D.other (cond D.mixed (A.pow (B.pow .bool)) (A.pow .bool))
  | .fn1 _ _, .fn1 _ _, A, B => D.other (A.pow (B.pow .bool))
  | .fn1 _ _, .fn2 _ _ _, A, B => D.other (A.pow (B.pow .bool))
  | .fn2 _ _ _, .fn1 _ _, A, B => D.other (A.pow (B.pow .bool))
  | .fn2 _ _ _, .fn2 _ _ _, A, B => D.other (A.pow (B.pow .bool))
/-- The values of each type. -/
def sh : Ty → Sh
  | .ind => .bool
  | .fn1 a 0 => D.sh1 a (sh a)
  | .fn1 a (_ + 1) => (sh a).pow .bool
  | .fn2 a b 0 => D.sh2 a b (sh a) (sh b)
  | .fn2 a b (_ + 1) => (sh a).pow ((sh b).pow .bool)

def apO1 {A : Sh} : (f : Bool) → (cond f (A.pow .bool) .bool).T → A.T → Bool
  | true, g, x => Sh.ap A .bool g x
  | false, g, _ => g
def apO2 {A B : Sh} : (f : Bool) → (cond f (A.pow (B.pow .bool)) .bool).T → A.T → B.T → Bool
  | true, g, x, y => Sh.ap B .bool (Sh.ap A (B.pow .bool) g x) y
  | false, g, _, _ => g

/-- an individual x and a function y -/
def apIF {A B : Sh} : (f m : Bool) → (cond f (cond m (A.pow (B.pow .bool)) (B.pow .bool)) .bool).T → A.T → B.T → Bool
  | true, true, g, x, y => Sh.ap B .bool (Sh.ap A (B.pow .bool) g x) y
  | true, false, g, _, y => Sh.ap B .bool g y
  | false, _, g, _, _ => g
/-- a function x and an individual y -/
def apFI {A B : Sh} : (f m : Bool) → (cond f (cond m (A.pow (B.pow .bool)) (A.pow .bool)) .bool).T → A.T → B.T → Bool
  | true, true, g, x, y => Sh.ap B .bool (Sh.ap A (B.pow .bool) g x) y
  | true, false, g, x, _ => Sh.ap A .bool g x
  | false, _, g, _, _ => g

def ap1 : {a : Ty} → {k : Nat} → (D.sh (.fn1 a k)).T → (D.sh a).T → Bool
  | .ind, 0, f, x => D.t1 f x
  | .fn1 a k, 0, f, x => apO1 (A := D.sh (.fn1 a k)) D.full f x
  | .fn2 a b k, 0, f, x => apO1 (A := D.sh (.fn2 a b k)) D.full f x
  | a, _ + 1, f, x => Sh.ap (D.sh a) .bool f x

def ap2 : {a b : Ty} → {k : Nat} → (D.sh (.fn2 a b k)).T → (D.sh a).T → (D.sh b).T → Bool
  | .ind, .ind, 0, f, x, y => D.t2 f x y
  | .ind, .fn1 b k, 0, f, x, y => apIF (A := .bool) (B := D.sh (.fn1 b k)) D.full D.mixed f x y
  | .ind, .fn2 b c k, 0, f, x, y => apIF (A := .bool) (B := D.sh (.fn2 b c k)) D.full D.mixed f x y
  | .fn1 a k, .ind, 0, f, x, y => apFI (A := D.sh (.fn1 a k)) (B := .bool) D.full D.mixed f x y
  | .fn2 a c k, .ind, 0, f, x, y => apFI (A := D.sh (.fn2 a c k)) (B := .bool) D.full D.mixed f x y
  | .fn1 a k, .fn1 b l, 0, f, x, y => apO2 (A := D.sh (.fn1 a k)) (B := D.sh (.fn1 b l)) D.full f x y
  | .fn1 a k, .fn2 b c l, 0, f, x, y => apO2 (A := D.sh (.fn1 a k)) (B := D.sh (.fn2 b c l)) D.full f x y
  | .fn2 a c k, .fn1 b l, 0, f, x, y => apO2 (A := D.sh (.fn2 a c k)) (B := D.sh (.fn1 b l)) D.full f x y
  | .fn2 a c k, .fn2 b d l, 0, f, x, y => apO2 (A := D.sh (.fn2 a c k)) (B := D.sh (.fn2 b d l)) D.full f x y
  | a, b, _ + 1, f, x, y => Sh.ap (D.sh b) .bool (Sh.ap (D.sh a) ((D.sh b).pow .bool) f x) y

/-- The structure. -/
def struct : QStruct where
  den τ := (D.sh τ).T
  R := fun _ _ => false
  ap1 := D.ap1
  ap2 := D.ap2
  A τ := Sh.all (D.sh τ)
  hA τ := Sh.all_spec (D.sh τ)
end SmData

private theorem tab2 {A B : Sh} (g : A.T → B.T → Bool) (x : A.T) (y : B.T) :
    Sh.ap B .bool (Sh.ap A (B.pow .bool) (Sh.lam A (B.pow .bool) fun x => Sh.lam B .bool (g x)) x) y = g x y := by
  rw [Sh.ap_lam A]; exact Sh.ap_lam B .bool (g x) y
private theorem ex_true {M : QStruct} {τ : Ty} (G : M.den τ → QF M.den) (d : M.den τ) (h : (G d).evalS M = true) :
    (ex G).evalS M = true := by
  show (!(M.A τ fun x => !((G x).evalS M))) = true
  cases hA : M.A τ (fun x => !((G x).evalS M)) with
  | false => rfl
  | true => have := (M.hA _ _).mp hA d; rw [h] at this; cases this
private theorem iff_true' {M : QStruct} {p q : QF M.den} (h : p.evalS M = q.evalS M) : (iff p q).evalS M = true := by
  show (!(!(!(p.evalS M) || q.evalS M) || !(!(q.evalS M) || p.evalS M))) = true
  rw [h]; cases q.evalS M <;> rfl

/-- Soundness for a structure in which each formula admitted by comprehension has the values of a function there. -/
theorem sound_of_comprehension (M : QStruct) {S : Sys M.den} (red : S.red = false)
    (w1 : S.compr = true → ∀ {a : Ty} {k : Nat} (ψ : M.den a → QF M.den), S.style.adm1 k ψ →
      ∃ f : M.den (.fn1 a k), ∀ x, (ψ x).evalS M = M.ap1 f x)
    (w2 : S.compr = true → ∀ {a b : Ty} {k : Nat} (ψ : M.den a → M.den b → QF M.den), S.style.adm2 k ψ →
      ∃ f : M.den (.fn2 a b k), ∀ x y, (ψ x y).evalS M = M.ap2 f x y)
    {p : QF M.den} (h : QThm S p) : p.evalS M = true := by
  have B {q : QF M.den} (h : QThm (Sys.base Style.primary) q) : q.evalS M = true := qsound_base M rfl rfl h
  induction h with
  | @mp p q _ _ ih1 ih2 =>
    have h2 : (!(p.evalS M) || q.evalS M) = true := ih2
    rw [ih1] at h2; exact h2
  | taut p => exact B (.taut p)
  | add p q => exact B (.add p q)
  | perm p q => exact B (.perm p q)
  | assoc p q r => exact B (.assoc p q r)
  | sum p q r => exact B (.sum p q r)
  | inst φ y => exact B (.inst φ y)
  | gen _ ih => exact (M.hA _ _).mpr ih
  | distrib p φ => exact B (.distrib p φ)
  | @compr1 a k hc ψ hψ =>
    have ⟨f, hf⟩ := w1 hc ψ hψ
    exact ex_true (fun f => fiff ψ fun x => .app1 f x) f ((M.hA _ _).mpr fun x => iff_true' (hf x))
  | @compr2 a b k hc ψ hψ =>
    have ⟨f, hf⟩ := w2 hc ψ hψ
    exact ex_true (fun f => .all fun x => .all fun y => iff (ψ x y) (.app2 f x y)) f
      ((M.hA _ _).mpr fun x => (M.hA _ _).mpr fun y => iff_true' (hf x y))
  | red1 h => rw [red] at h; cases h
  | red2 h => rw [red] at h; cases h

/-- A predicative function is constant in each individual that it takes; every other function type is full. -/
def constD : SmData := ⟨.bool, fun b _ => b, .bool, fun b _ _ => b, true, false⟩
abbrev constS : QStruct := constD.struct
/-- The predicative functions of individuals alone are the constants; every other function type is full. -/
def ownD : SmData := ⟨.bool, fun b _ => b, .bool, fun b _ _ => b, true, true⟩
abbrev ownS : QStruct := ownD.struct

/-! `constS` -/
/-- Equal values at every instance give equal values to the quantified formulas. -/
private theorem all_congr {M : QStruct} {τ : Ty} (f g : M.den τ → Bool) (h : ∀ d, f d = g d) : M.A τ f = M.A τ g := by
  cases h1 : M.A τ f with
  | true => exact ((M.hA _ _).mpr fun d => (h d).symm.trans ((M.hA _ _).mp h1 d)).symm
  | false => cases h2 : M.A τ g with
    | false => rfl
    | true => exact h1.symm.trans ((M.hA _ _).mpr fun d => (h d).trans ((M.hA _ _).mp h2 d))

private theorem same_left : {b : Ty} → (f : constS.den (Ty.pred2 .ind b)) → (z : constS.den b) → (x y : constS.den .ind) →
    constS.ap2 f x z = constS.ap2 f y z
  | .ind, _, _, _, _ => rfl
  | .fn1 _ _, _, _, _, _ => rfl
  | .fn2 _ _ _, _, _, _, _ => rfl
private theorem same_right : {b : Ty} → (f : constS.den (Ty.pred2 b .ind)) → (z : constS.den b) → (x y : constS.den .ind) →
    constS.ap2 f z x = constS.ap2 f z y
  | .ind, _, _, _, _ => rfl
  | .fn1 _ _, _, _, _, _ => rfl
  | .fn2 _ _ _, _, _, _, _ => rfl

private theorem written_same {q : Bool} {a : Ty} {ψ : constS.den a → QF constS.den} (h : Written q ψ) : (ha : a = .ind) →
    (x y : constS.den .ind) → (ψ (ha ▸ x)).evalS constS = (ψ (ha ▸ y)).evalS constS := by
  induction h with
  | const _ => intro _ _ _; rfl
  | atom _ _ => intro _ _ _; rfl
  | app1 f => intro ha x y; subst ha; rfl
  | left f z => intro ha x y; subst ha; exact same_left f z x y
  | right f z => intro ha x y; subst ha; exact same_right f z x y
  | both f => intro ha x y; subst ha; rfl
  | arg1 _ => intro ha; cases ha
  | arg2 _ _ => intro ha; cases ha
  | neg _ ih => intro ha x y; exact congrArg (!·) (ih ha x y)
  | or _ _ ih1 ih2 => intro ha x y; show (_ || _) = (_ || _); rw [ih1 ha x y, ih2 ha x y]
  | all _ _ ih => intro ha x y; exact all_congr _ _ fun d => ih d ha x y
/-- A formula written with predicative function variables has the same value at every individual. -/
theorem constS_written {q : Bool} {ψ : constS.den .ind → QF constS.den} (h : Written q ψ) (x y : constS.den .ind) :
    (ψ x).evalS constS = (ψ y).evalS constS := written_same h rfl x y

/-- The system `S` has neither ✱12·1 nor ✱12·11, and its comprehension, if it has any, admits as a predicative function
    of an individual, or of an individual and anything else, only formulas written with predicative function variables.
    The formulas may have apparent variables of any type. Comprehension at other types is not restricted. -/
structure WrittenOnly {V : Ty → Type} (S : Sys V) : Prop where
  red : S.red = false
  c1 : S.compr = true → ∀ ψ : V .ind → QF V, S.style.adm1 0 ψ → Written true ψ
  left : S.compr = true → ∀ {b : Ty} (ψ : V .ind → V b → QF V), S.style.adm2 0 ψ → ∀ y, Written true fun x => ψ x y
  right : S.compr = true → ∀ {a : Ty} (ψ : V a → V .ind → QF V), S.style.adm2 0 ψ → ∀ x, Written true (ψ x)

private theorem constS_lam1 : (a : Ty) → (k : Nat) → (g : constS.den a → Bool) →
    (∀ (_ : k = 0) (h : a = .ind) (x y : constS.den .ind), g (h ▸ x) = g (h ▸ y)) →
    ∃ f : constS.den (.fn1 a k), ∀ x, g x = constS.ap1 f x
  | .ind, 0, g, h => ⟨g true, fun x => h rfl rfl x true⟩
  | .ind, _ + 1, g, _ => ⟨Sh.lam .bool .bool g, fun x => (Sh.ap_lam .bool .bool g x).symm⟩
  | .fn1 a k, 0, g, _ => ⟨Sh.lam (constD.sh (.fn1 a k)) .bool g, fun x => (Sh.ap_lam (constD.sh (.fn1 a k)) .bool g x).symm⟩
  | .fn1 a k, _ + 1, g, _ => ⟨Sh.lam (constD.sh (.fn1 a k)) .bool g, fun x => (Sh.ap_lam (constD.sh (.fn1 a k)) .bool g x).symm⟩
  | .fn2 a b k, 0, g, _ => ⟨Sh.lam (constD.sh (.fn2 a b k)) .bool g, fun x => (Sh.ap_lam (constD.sh (.fn2 a b k)) .bool g x).symm⟩
  | .fn2 a b k, _ + 1, g, _ => ⟨Sh.lam (constD.sh (.fn2 a b k)) .bool g, fun x => (Sh.ap_lam (constD.sh (.fn2 a b k)) .bool g x).symm⟩
private theorem constS_lam2 : (a b : Ty) → (k : Nat) → (g : constS.den a → constS.den b → Bool) →
    (∀ (_ : k = 0) (h : a = .ind) (x x' : constS.den .ind) y, g (h ▸ x) y = g (h ▸ x') y) →
    (∀ (_ : k = 0) (h : b = .ind) (y y' : constS.den .ind) x, g x (h ▸ y) = g x (h ▸ y')) →
    ∃ f : constS.den (.fn2 a b k), ∀ x y, g x y = constS.ap2 f x y
  | .ind, .ind, 0, g, h1, h2 => ⟨g true true, fun x y => (h1 rfl rfl x true y).trans (h2 rfl rfl y true true)⟩
  | .ind, .fn1 b k, 0, g, h1, _ => ⟨Sh.lam (constD.sh (.fn1 b k)) .bool (g true), fun x y =>
      (h1 rfl rfl x true y).trans (Sh.ap_lam (constD.sh (.fn1 b k)) .bool (g true) y).symm⟩
  | .ind, .fn2 b c k, 0, g, h1, _ => ⟨Sh.lam (constD.sh (.fn2 b c k)) .bool (g true), fun x y =>
      (h1 rfl rfl x true y).trans (Sh.ap_lam (constD.sh (.fn2 b c k)) .bool (g true) y).symm⟩
  | .fn1 a k, .ind, 0, g, _, h2 => ⟨Sh.lam (constD.sh (.fn1 a k)) .bool fun x => g x true, fun x y =>
      (h2 rfl rfl y true x).trans (Sh.ap_lam (constD.sh (.fn1 a k)) .bool (fun x => g x true) x).symm⟩
  | .fn2 a c k, .ind, 0, g, _, h2 => ⟨Sh.lam (constD.sh (.fn2 a c k)) .bool fun x => g x true, fun x y =>
      (h2 rfl rfl y true x).trans (Sh.ap_lam (constD.sh (.fn2 a c k)) .bool (fun x => g x true) x).symm⟩
  | .fn1 a k, .fn1 b l, 0, g, _, _ => ⟨_, fun x y => (tab2 (A := constD.sh (.fn1 a k)) (B := constD.sh (.fn1 b l)) g x y).symm⟩
  | .fn1 a k, .fn2 b c l, 0, g, _, _ => ⟨_, fun x y => (tab2 (A := constD.sh (.fn1 a k)) (B := constD.sh (.fn2 b c l)) g x y).symm⟩
  | .fn2 a c k, .fn1 b l, 0, g, _, _ => ⟨_, fun x y => (tab2 (A := constD.sh (.fn2 a c k)) (B := constD.sh (.fn1 b l)) g x y).symm⟩
  | .fn2 a c k, .fn2 b d l, 0, g, _, _ => ⟨_, fun x y => (tab2 (A := constD.sh (.fn2 a c k)) (B := constD.sh (.fn2 b d l)) g x y).symm⟩
  | a, b, _ + 1, g, _, _ => ⟨Sh.lam (constD.sh a) ((constD.sh b).pow .bool) fun x => Sh.lam (constD.sh b) .bool (g x), fun x y => by
      cases a <;> cases b <;> exact (tab2 g x y).symm⟩

/-- Soundness: every theorem of such a system, at the structure's own variables, is true in it. -/
theorem constS_sound {S : Sys constS.den} (hS : WrittenOnly S) {p : QF constS.den} (h : QThm S p) : p.evalS constS = true :=
  sound_of_comprehension constS hS.red
    (fun hc {a k} ψ hψ => constS_lam1 a k (fun x => (ψ x).evalS constS) fun hk ha x y => by
      subst hk; subst ha; exact constS_written (hS.c1 hc ψ hψ) x y)
    (fun hc {a b k} ψ hψ => constS_lam2 a b k (fun x y => (ψ x y).evalS constS)
      (fun hk ha x x' y => by subst hk; subst ha; exact constS_written (hS.left hc ψ hψ y) x x')
      (fun hk hb y y' x => by subst hk; subst hb; exact constS_written (hS.right hc ψ hψ x) y y')) h
/-- A formula false in `constS` is not a theorem, at its variables, of such a system. -/
theorem refute_written {S : Sys constS.den} (hS : WrittenOnly S) {p : QF constS.den} (hv : p.evalS constS = false) : ¬ QThm S p :=
  fun h => nomatch hv.symm.trans (constS_sound hS h)

/-- A system with neither the axiom nor comprehension satisfies the condition. -/
theorem writtenOnly_bare {V : Ty → Type} {S : Sys V} (h : S.compr = false ∧ S.red = false) : WrittenOnly S :=
  ⟨h.2, fun hc => (nomatch h.1.symm.trans hc), fun hc => (nomatch h.1.symm.trans hc), fun hc => (nomatch h.1.symm.trans hc)⟩

/-- A matrix is written with predicative function variables. -/
theorem Written.weaken {V' : Ty → Type} {a : Ty} {ψ : V' a → QF V'} (h : Written false ψ) : Written true ψ := by
  induction h with
  | const _ => exact .const fun h => nomatch h
  | atom P xs => exact .atom P xs
  | app1 f => exact .app1 f
  | left f z => exact .left f z
  | right f z => exact .right f z
  | both f => exact .both f
  | arg1 z => exact .arg1 z
  | arg2 z w => exact .arg2 z w
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all hq => cases hq
/-- Comprehension for all matrices, and for nothing else, is within the condition. -/
theorem writtenOnly_matrices {V : Ty → Type} : WrittenOnly (sysMatrices (V := V)) :=
  ⟨rfl, fun _ _ h => h.2.weaken, fun _ _ _ h y => (h.2.sections.1 y).weaken, fun _ _ _ h x => (h.2.sections.2 x).weaken⟩
theorem Built.written_true {q : Bool} {V : Ty → Type} {a : Ty} {ψ : V a → QF V} (h : Built q ψ) : Written true ψ := by
  induction h with
  | const _ _ => exact .const fun h => nomatch h
  | atom P xs => exact .atom P xs
  | app1 f => exact .app1 f
  | left f z _ => exact .left f z
  | right f z _ => exact .right f z
  | both f => exact .both f
  | arg1 z => exact .arg1 z
  | arg2 z w => exact .arg2 z w
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all _ _ _ ih => exact .all rfl ih
theorem Built2.written_true {q : Bool} {V : Ty → Type} {a b : Ty} {ψ : V a → V b → QF V} (h : Built2 q ψ) : Written2 true ψ := by
  induction h with
  | const _ _ => exact .fst (.const fun h => nomatch h)
  | app2 f => exact .app2 f
  | swap f => exact .swap f
  | fst f => exact .fst (.app1 f)
  | snd f => exact .snd (.app1 f)
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all _ _ _ ih => exact .all rfl ih
/-- So is comprehension for `Built q`, in which F!(φ!ẑ, x) is not counted a predicative function of x. -/
theorem writtenOnly_built (q : Bool) {V : Ty → Type} : WrittenOnly (sysBuilt (V := V) q) :=
  ⟨rfl, fun _ _ h => h.2.written_true, fun _ _ _ h => h.2.written_true.sections.1, fun _ _ _ h => h.2.written_true.sections.2⟩
/-- The system that admits as predicative every formula written with predicative function variables, whatever its
    apparent variables. -/
abbrev sysWritten {V : Ty → Type} : Sys V :=
  Sys.predicative ⟨fun k ψ => k = 0 ∧ Written true ψ, fun k ψ => k = 0 ∧ Written2 true ψ⟩
theorem writtenOnly_written {V : Ty → Type} : WrittenOnly (sysWritten (V := V)) :=
  ⟨rfl, fun _ _ h => h.2, fun _ _ _ h => h.2.sections.1, fun _ _ _ h => h.2.sections.2⟩

/-! `ownS` -/
theorem ownS_ofPred {ψ : ownS.den .ind → QF ownS.den} (h : OfPred ψ) (x y : ownS.den .ind) :
    (ψ x).evalS ownS = (ψ y).evalS ownS := by
  induction h with
  | const _ => rfl
  | atom _ _ => rfl
  | app1 _ => rfl
  | left _ _ => rfl
  | right _ _ => rfl
  | both _ => rfl
  | neg _ ih => exact congrArg (!·) ih
  | or _ _ ih1 ih2 => show (_ || _) = (_ || _); rw [ih1, ih2]
  | all _ ih => exact all_congr _ _ ih

/-- The system `S` has neither ✱12·1 nor ✱12·11, and its comprehension, if it has any, admits as a predicative function
    of one or of two individuals only formulas in which these stand as arguments of predicative functions of
    individuals (`OfPred`, PM/IdentLowest.lean). So F!(φ!ẑ, x), with F and φ assigned, need not be a predicative
    function of x: F counts at its own order, the second. -/
structure OwnOrder {V : Ty → Type} (S : Sys V) : Prop where
  red : S.red = false
  c1 : S.compr = true → ∀ ψ : V .ind → QF V, S.style.adm1 0 ψ → OfPred ψ
  c2 : S.compr = true → ∀ ψ : V .ind → V .ind → QF V, S.style.adm2 0 ψ →
    (∀ x, OfPred (ψ x)) ∧ ∀ y, OfPred fun x => ψ x y

private theorem ownS_lam1 : (a : Ty) → (k : Nat) → (a = .ind → k = 0 → False) → (g : ownS.den a → Bool) →
    ∃ f : ownS.den (.fn1 a k), ∀ x, g x = ownS.ap1 f x
  | .ind, 0, h, _ => (h rfl rfl).elim
  | .ind, _ + 1, _, g => ⟨Sh.lam .bool .bool g, fun x => (Sh.ap_lam .bool .bool g x).symm⟩
  | .fn1 a k, 0, _, g => ⟨Sh.lam (ownD.sh (.fn1 a k)) .bool g, fun x => (Sh.ap_lam (ownD.sh (.fn1 a k)) .bool g x).symm⟩
  | .fn1 a k, _ + 1, _, g => ⟨Sh.lam (ownD.sh (.fn1 a k)) .bool g, fun x => (Sh.ap_lam (ownD.sh (.fn1 a k)) .bool g x).symm⟩
  | .fn2 a b k, 0, _, g => ⟨Sh.lam (ownD.sh (.fn2 a b k)) .bool g, fun x => (Sh.ap_lam (ownD.sh (.fn2 a b k)) .bool g x).symm⟩
  | .fn2 a b k, _ + 1, _, g => ⟨Sh.lam (ownD.sh (.fn2 a b k)) .bool g, fun x => (Sh.ap_lam (ownD.sh (.fn2 a b k)) .bool g x).symm⟩
private theorem ownS_lam2 : (a b : Ty) → (k : Nat) → (a = .ind → b = .ind → k = 0 → False) →
    (g : ownS.den a → ownS.den b → Bool) → ∃ f : ownS.den (.fn2 a b k), ∀ x y, g x y = ownS.ap2 f x y
  | .ind, .ind, 0, h, _ => (h rfl rfl rfl).elim
  | .ind, .fn1 b k, 0, _, g => ⟨_, fun x y => (tab2 (A := .bool) (B := ownD.sh (.fn1 b k)) g x y).symm⟩
  | .ind, .fn2 b c k, 0, _, g => ⟨_, fun x y => (tab2 (A := .bool) (B := ownD.sh (.fn2 b c k)) g x y).symm⟩
  | .fn1 a k, .ind, 0, _, g => ⟨_, fun x y => (tab2 (A := ownD.sh (.fn1 a k)) (B := .bool) g x y).symm⟩
  | .fn2 a c k, .ind, 0, _, g => ⟨_, fun x y => (tab2 (A := ownD.sh (.fn2 a c k)) (B := .bool) g x y).symm⟩
  | .fn1 a k, .fn1 b l, 0, _, g => ⟨_, fun x y => (tab2 (A := ownD.sh (.fn1 a k)) (B := ownD.sh (.fn1 b l)) g x y).symm⟩
  | .fn1 a k, .fn2 b c l, 0, _, g => ⟨_, fun x y => (tab2 (A := ownD.sh (.fn1 a k)) (B := ownD.sh (.fn2 b c l)) g x y).symm⟩
  | .fn2 a c k, .fn1 b l, 0, _, g => ⟨_, fun x y => (tab2 (A := ownD.sh (.fn2 a c k)) (B := ownD.sh (.fn1 b l)) g x y).symm⟩
  | .fn2 a c k, .fn2 b d l, 0, _, g => ⟨_, fun x y => (tab2 (A := ownD.sh (.fn2 a c k)) (B := ownD.sh (.fn2 b d l)) g x y).symm⟩
  | a, b, _ + 1, _, g => ⟨Sh.lam (ownD.sh a) ((ownD.sh b).pow .bool) fun x => Sh.lam (ownD.sh b) .bool (g x), fun x y => by
      cases a <;> cases b <;> exact (tab2 g x y).symm⟩

theorem ownS_sound {S : Sys ownS.den} (hS : OwnOrder S) {p : QF ownS.den} (h : QThm S p) : p.evalS ownS = true :=
  sound_of_comprehension ownS hS.red
    (fun hc {a k} ψ hψ => by
      by_cases h : a = .ind ∧ k = 0
      · obtain ⟨rfl, rfl⟩ := h
        exact ⟨(ψ true).evalS ownS, fun x => ownS_ofPred (hS.c1 hc ψ hψ) x true⟩
      · exact ownS_lam1 a k (fun h1 h2 => h ⟨h1, h2⟩) fun x => (ψ x).evalS ownS)
    (fun hc {a b k} ψ hψ => by
      by_cases h : a = .ind ∧ b = .ind ∧ k = 0
      · obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨(ψ true true).evalS ownS, fun x y =>
          (ownS_ofPred ((hS.c2 hc ψ hψ).1 x) y true).trans (ownS_ofPred ((hS.c2 hc ψ hψ).2 true) x true)⟩
      · exact ownS_lam2 a b k (fun h1 h2 h3 => h ⟨h1, h2, h3⟩) fun x y => (ψ x y).evalS ownS) h
theorem refute_own {S : Sys ownS.den} (hS : OwnOrder S) {p : QF ownS.den} (hv : p.evalS ownS = false) : ¬ QThm S p :=
  fun h => nomatch hv.symm.trans (ownS_sound hS h)

/-- `(φ, F) : F!(φ!ẑ, x) . ⊃ . F!(φ!ẑ, a)`: what a predicative function of x and a first-order function says of x, it
    says of a. It has one letter, a. -/
@[reducible] def sameAs {V : Ty → Type} (a x : V .ind) : QF V :=
  .all (τ := Ty.pred1 .ind) fun φ => .all (τ := Ty.pred2 (Ty.pred1 .ind) .ind) fun F => imp (.app2 F φ x) (.app2 F φ a)

/-- `(φ) . F!(φ!ẑ, x)`, a function of x with one letter F, for a predicative function of a first-order function and an
    individual: one of PM's forms for a second-order function of x (p. 56). -/
@[reducible] def allF {V : Ty → Type} (F : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (x : V .ind) : QF V :=
  .all (τ := Ty.pred1 .ind) fun φ => .app2 F φ x

/-- For individuals, `Built q` is within `OfPred`. -/
theorem Built.ofPred {q : Bool} {V : Ty → Type} : ∀ {a : Ty} {ψ : V a → QF V}, Built q ψ → (ha : a = .ind) → OfPred (ha ▸ ψ)
  | _, _, .const _ _, rfl => .const _
  | _, _, .atom P xs, rfl => .atom P xs
  | _, _, .app1 f, rfl => .app1 f
  | .ind, _, @Built.left _ _ _ .ind f z _, rfl => .left f z
  | .ind, _, @Built.left _ _ _ (.fn1 _ _) _ _ h, rfl => (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right _ _) h)).elim
  | .ind, _, @Built.left _ _ _ (.fn2 _ _ _) _ _ h, rfl => (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right _ _) h)).elim
  | .ind, _, @Built.right _ _ _ .ind f z _, rfl => .right f z
  | .ind, _, @Built.right _ _ _ (.fn1 _ _) _ _ h, rfl => (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right _ _) h)).elim
  | .ind, _, @Built.right _ _ _ (.fn2 _ _ _) _ _ h, rfl => (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right _ _) h)).elim
  | _, _, .both f, rfl => .both f
  | _, _, .neg h, rfl => .neg (h.ofPred rfl)
  | _, _, .or h1 h2, rfl => .or (h1.ofPred rfl) (h2.ofPred rfl)
  | _, _, .all _ _ h, rfl => .all fun z => (h z).ofPred rfl
theorem Built2.ofPredAux {q : Bool} {V : Ty → Type} {a b : Ty} {ψ : V a → V b → QF V} (h : Built2 q ψ) :
    (ha : a = .ind) → (hb : b = .ind) → (∀ x : V .ind, OfPred fun y : V .ind => ψ (ha ▸ x) (hb ▸ y)) ∧
      ∀ y : V .ind, OfPred fun x : V .ind => ψ (ha ▸ x) (hb ▸ y) := by
  intro ha hb
  subst ha; subst hb
  induction h with
  | const _ _ => exact ⟨fun _ => .const _, fun _ => .const _⟩
  | app2 f => exact ⟨fun x => .right f x, fun y => .left f y⟩
  | swap f => exact ⟨fun x => .left f x, fun y => .right f y⟩
  | fst f => exact ⟨fun _ => .const _, fun _ => .app1 f⟩
  | snd f => exact ⟨fun _ => .app1 f, fun _ => .const _⟩
  | neg _ ih => exact ⟨fun x => .neg (ih.1 x), fun y => .neg (ih.2 y)⟩
  | or _ _ ih1 ih2 => exact ⟨fun x => .or (ih1.1 x) (ih2.1 x), fun y => .or (ih1.2 y) (ih2.2 y)⟩
  | all _ _ _ ih => exact ⟨fun x => .all fun z => (ih z).1 x, fun y => .all fun z => (ih z).2 y⟩
theorem Built2.ofPred {q : Bool} {V : Ty → Type} {ψ : V .ind → V .ind → QF V} (h : Built2 q ψ) :
    (∀ x, OfPred (ψ x)) ∧ ∀ y, OfPred fun x => ψ x y := h.ofPredAux rfl rfl

theorem ownOrder_built (q : Bool) {V : Ty → Type} : OwnOrder (sysBuilt (V := V) q) :=
  ⟨rfl, fun _ _ h => h.2.ofPred rfl, fun _ _ h => h.2.ofPred⟩

/-- p is no theorem of such a system where, by the rules and comprehension for `Built false`, something true in `ownS`
    contradicts it. -/
theorem refute_own_of {S : Sys ownS.den} (hS : OwnOrder S) {e p : QF ownS.den} (he : e.evalS ownS = true)
    (h : QThm (sysBuilt false) (imp e (.neg p))) (hp : QThm S p) : False := by
  have h1 : (!(e.evalS ownS) || !(p.evalS ownS)) = true := ownS_sound (ownOrder_built false) h
  rw [he, ownS_sound hS hp] at h1; cases h1

/-! Structures for the systems with neither ✱12·1, ✱12·11 nor comprehension: a single predicative function of an
    individual, true of one of the two, of both, or of neither; and the constants at every predicative type. -/
/-- One predicative function of an individual, true of `true` only. -/
def isOne : SmData := ⟨.unit, fun _ x => x, .bool, fun b _ _ => b, true, true⟩
/-- One predicative function of an individual, true of `false` only. -/
def isZero : SmData := ⟨.unit, fun _ x => !x, .bool, fun b _ _ => b, true, true⟩
/-- One predicative function of one individual, true of both, and one of two, true of every pair. -/
def onlyTrue : SmData := ⟨.unit, fun _ _ => true, .unit, fun _ _ _ => true, true, true⟩
/-- One predicative function of one individual, true of neither, and one of two, true of no pair. -/
def onlyFalse : SmData := ⟨.unit, fun _ _ => false, .unit, fun _ _ _ => false, true, true⟩
/-- The constants at every predicative type. -/
def constAll : SmData := ⟨.bool, fun b _ => b, .bool, fun b _ _ => b, false, true⟩
/-- One predicative function of an individual and one of two, neither constant, and the constants at the other types. -/
def oneEach : SmData := ⟨.unit, fun _ x => x, .unit, fun _ x y => x && !y, false, true⟩
/-- Every predicative function of one individual, and at the other types the constants. -/
def fullOne : SmData := ⟨.prod .bool .bool, fun f x => cond x f.2 f.1, .bool, fun b _ _ => b, false, true⟩

theorem refute_base (D : SmData) {S : Sys D.struct.den} (hS : S.compr = false ∧ S.red = false) {p : QF D.struct.den}
    (hv : p.evalS D.struct = false) : ¬ QThm S p := not_qthm_of_struct D.struct hS.1 hS.2 hv

end WithoutRed
end PM

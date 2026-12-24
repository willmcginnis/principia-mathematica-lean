import PM.WithoutRed.Written
import PM.WithoutRed.Struct
/-!
  ✱12·1 and ✱12·11 fail at `x = a`, that is at `(φ) : φ!x . ⊃ . φ!a`, with comprehension for the matrices that the reading
  admits (all, on the first) and with apparent variables for individuals admitted besides (docs/REDUCIBILITY_MAP.md). PM gives this function of x as one that
  "is not a function of the form φ!x" (p. 54), and as a second-order function that "we shall not call predicative"
  (p. 171).

  Comprehension. `Fi r` admits a formula with places for k individuals: built by ∼, ∨ and quantifiers over individuals from
  elementary propositions and from predicative function variables applied to the places and to anything else. `Fo r` admits
  besides a class context `f{ẑφ(z, …)}`, with places in the function that defines the class.
  `FirstOrderOnly r S`: the system S has neither ✱12·1 nor ✱12·11, and counts as predicative, among the functions of
  individuals, only formulas of `Fo r`; `IndividualsOnly r S`: only those of `Fi r`. So both of PM's accounts of a predicative
  function of an individual are covered: a matrix (p. 172), and a function with no apparent variables but individuals (pp. 54, 57).

  The reading r says what F! stands for in F!(φ!ẑ, x). On the first it stands for matrices (pp. 171 to 173), and then
  F!(φ!ẑ, x) is a predicative function of x when F and φ are assigned (p. 55). On the second F! may have apparent
  variables of its own (p. 56), and then it need not be. So `Fi .second` and `Fo .second` leave F!(φ!ẑ, x) out, and the bounds
  for the second put none on what is admitted as a function of φ!ẑ and x. What S admits as a function of
  functions only, or at a type that is not predicative, is not restricted on either.

  The structure. The individuals are the natural numbers, and a predicative function of numbers is periodic (`local1_num`),
  one of two numbers with a common period for both. On the first reading one of a number and a function has a period in the
  number for each value of the function. Every other function type has every function. Periodic functions are closed under
  ∼, ∨ and quantifiers over the numbers (`fo_periodic`). `x = y` is true of a number and itself only (`ident_value`), and
  so `x = a` has no period.
-/
namespace PM
namespace WithoutRed
open QF

/-! ## Formulas with quantifiers over individuals only -/
/-- What F! stands for in F!(φ!ẑ, x): matrices, or functions that may have apparent variables. -/
inductive Reading where
  | first
  | second
/-- k individuals -/
def Vec (V : Ty → Type) : Nat → Type
  | 0 => Unit
  | k + 1 => V .ind × Vec V k
/-- a place among k -/
def Pos : Nat → Type
  | 0 => Empty
  | k + 1 => Option (Pos k)
/-- the first place, and the one after -/
def Pos.z {k : Nat} : Pos (k + 1) := (none : Option (Pos k))
def Pos.s {k : Nat} (i : Pos k) : Pos (k + 1) := (some i : Option (Pos k))
def Pos.get {V : Ty → Type} : {k : Nat} → Pos k → Vec V k → V .ind
  | _ + 1, none, v => v.1
  | _ + 1, some i, v => Pos.get i v.2

section
variable {V : Ty → Type} {r : Reading}
/-- A formula with places for k individuals. A function variable applied to a place is predicative, on the second reading
    with individuals only beside the place; and an apparent variable in whose scope a place stands is an individual. A formula
    without places is any formula. -/
inductive Fi (r : Reading) : (k : Nat) → (Vec V k → QF V) → Prop where
  | const {k : Nat} (p : QF V) : Fi r k fun _ => p
  | atom {k : Nat} (P : String) (xs : Vec V k → List (V .ind)) : Fi r k fun v => .atom P (xs v)
  | app1 {k : Nat} (f : V (Ty.pred1 .ind)) (i : Pos k) : Fi r k fun v => .app1 f (i.get v)
  | app2 {k : Nat} (f : V (Ty.pred2 .ind .ind)) (i j : Pos k) : Fi r k fun v => .app2 f (i.get v) (j.get v)
  | left {k : Nat} {b : Ty} (f : V (Ty.pred2 .ind b)) (i : Pos k) (z : V b) : (r = .second → b = .ind) →
      Fi r k fun v => .app2 f (i.get v) z
  | right {k : Nat} {b : Ty} (f : V (Ty.pred2 b .ind)) (z : V b) (i : Pos k) : (r = .second → b = .ind) →
      Fi r k fun v => .app2 f z (i.get v)
  | neg {k : Nat} {φ : Vec V k → QF V} : Fi r k φ → Fi r k fun v => .neg (φ v)
  | or {k : Nat} {φ χ : Vec V k → QF V} : Fi r k φ → Fi r k χ → Fi r k fun v => .or (φ v) (χ v)
  | all {k : Nat} {φ : Vec V (k + 1) → QF V} : Fi r (k + 1) φ → Fi r k fun v => .all fun z : V .ind => φ (z, v)
/-- The same, and also `f{ẑφ(z, …)}`, a class context by ✱20·01, in which the places stand only in the function that defines the
    class. -/
inductive Fo (r : Reading) : (k : Nat) → (Vec V k → QF V) → Prop where
  | const {k : Nat} (p : QF V) : Fo r k fun _ => p
  | atom {k : Nat} (P : String) (xs : Vec V k → List (V .ind)) : Fo r k fun v => .atom P (xs v)
  | app1 {k : Nat} (f : V (Ty.pred1 .ind)) (i : Pos k) : Fo r k fun v => .app1 f (i.get v)
  | app2 {k : Nat} (f : V (Ty.pred2 .ind .ind)) (i j : Pos k) : Fo r k fun v => .app2 f (i.get v) (j.get v)
  | left {k : Nat} {b : Ty} (f : V (Ty.pred2 .ind b)) (i : Pos k) (z : V b) : (r = .second → b = .ind) →
      Fo r k fun v => .app2 f (i.get v) z
  | right {k : Nat} {b : Ty} (f : V (Ty.pred2 b .ind)) (z : V b) (i : Pos k) : (r = .second → b = .ind) →
      Fo r k fun v => .app2 f z (i.get v)
  | neg {k : Nat} {φ : Vec V k → QF V} : Fo r k φ → Fo r k fun v => .neg (φ v)
  | or {k : Nat} {φ χ : Vec V k → QF V} : Fo r k φ → Fo r k χ → Fo r k fun v => .or (φ v) (χ v)
  | all {k : Nat} {φ : Vec V (k + 1) → QF V} : Fo r (k + 1) φ → Fo r k fun v => .all fun z : V .ind => φ (z, v)
  | ctx {k : Nat} {φ : Vec V (k + 1) → QF V} (g : V (Ty.pred1 .ind) → QF V) : Fo r (k + 1) φ →
      Fo r k fun v => cls (fun z : V .ind => φ (z, v)) g
theorem Fi.fo {k : Nat} {φ : Vec V k → QF V} (h : Fi r k φ) : Fo r k φ := by
  induction h with
  | const p => exact .const p
  | atom P xs => exact .atom P xs
  | app1 f i => exact .app1 f i
  | app2 f i j => exact .app2 f i j
  | left f i z h => exact .left f i z h
  | right f z i h => exact .right f z i h
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all _ ih => exact .all ih
/-- What the second reading admits, the first does. -/
theorem Fi.first {k : Nat} {φ : Vec V k → QF V} (h : Fi .second k φ) : Fi .first k φ := by
  induction h with
  | const p => exact .const p
  | atom P xs => exact .atom P xs
  | app1 f i => exact .app1 f i
  | app2 f i j => exact .app2 f i j
  | left f i z _ => exact .left f i z nofun
  | right f z i _ => exact .right f z i nofun
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all _ ih => exact .all ih

/-- The system `S` has neither ✱12·1 nor ✱12·11, and its comprehension, if it has any, admits as a predicative function of
    one or of two individuals only formulas of `Fi r`; on the first reading also as one of an individual and a function,
    the function being given. What is a predicative function of functions only is not limited, nor, on the second reading, what is
    one of an individual and a function. -/
structure IndividualsOnly (r : Reading) (S : Sys V) : Prop where
  red : S.red = false
  one : S.compr = true → ∀ ψ : V .ind → QF V, S.style.adm1 0 ψ → Fi r 1 fun v => ψ v.1
  two : S.compr = true → ∀ ψ : V .ind → V .ind → QF V, S.style.adm2 0 ψ → Fi r 2 fun v => ψ v.1 v.2.1
  left : S.compr = true → r = .first → ∀ {b : Ty}, b ≠ .ind → ∀ ψ : V .ind → V b → QF V, S.style.adm2 0 ψ →
    ∀ y, Fi r 1 fun v => ψ v.1 y
  right : S.compr = true → r = .first → ∀ {a : Ty}, a ≠ .ind → ∀ ψ : V a → V .ind → QF V, S.style.adm2 0 ψ →
    ∀ x, Fi r 1 fun v => ψ x v.1
/-- The same with the formulas of `Fo r`. -/
structure FirstOrderOnly (r : Reading) (S : Sys V) : Prop where
  red : S.red = false
  one : S.compr = true → ∀ ψ : V .ind → QF V, S.style.adm1 0 ψ → Fo r 1 fun v => ψ v.1
  two : S.compr = true → ∀ ψ : V .ind → V .ind → QF V, S.style.adm2 0 ψ → Fo r 2 fun v => ψ v.1 v.2.1
  left : S.compr = true → r = .first → ∀ {b : Ty}, b ≠ .ind → ∀ ψ : V .ind → V b → QF V, S.style.adm2 0 ψ →
    ∀ y, Fo r 1 fun v => ψ v.1 y
  right : S.compr = true → r = .first → ∀ {a : Ty}, a ≠ .ind → ∀ ψ : V a → V .ind → QF V, S.style.adm2 0 ψ →
    ∀ x, Fo r 1 fun v => ψ x v.1
theorem IndividualsOnly.firstOrder {S : Sys V} (h : IndividualsOnly r S) : FirstOrderOnly r S :=
  ⟨h.red, fun hc ψ hψ => (h.one hc ψ hψ).fo, fun hc ψ hψ => (h.two hc ψ hψ).fo, fun hc hr _ hb ψ hψ y => (h.left hc hr hb ψ hψ y).fo,
    fun hc hr _ ha ψ hψ x => (h.right hc hr ha ψ hψ x).fo⟩

/-! Matrices are among the formulas of the first reading. -/
theorem fi_written {a : Ty} {ψ : V a → QF V} (h : Written false ψ) : (ha : a = .ind) → ∀ {k : Nat} (i : Pos k),
    Fi .first k fun v => ψ (ha ▸ i.get v) := by
  induction h with
  | @const _ p _ => intro _ _ _; exact .const p
  | atom P xs => intro ha _ i; exact .atom P fun v => xs.map fun o => o.getD (i.get v)
  | app1 f => intro ha _ i; subst ha; exact .app1 f i
  | left f z => intro ha _ i; subst ha; exact .left f i z nofun
  | right f z => intro ha _ i; subst ha; exact .right f z i nofun
  | both f => intro ha _ i; subst ha; exact .app2 f i i
  | arg1 _ => intro ha; cases ha
  | arg2 _ _ => intro ha; cases ha
  | neg _ ih => intro ha _ i; exact .neg (ih ha i)
  | or _ _ ih1 ih2 => intro ha _ i; exact .or (ih1 ha i) (ih2 ha i)
  | all hq => cases hq
theorem fi_written2 {a b : Ty} {ψ : V a → V b → QF V} (h : Written2 false ψ) : (ha : a = .ind) → (hb : b = .ind) →
    Fi .first 2 fun v => ψ (ha ▸ Pos.get .z v) (hb ▸ Pos.get (.s .z) v) := by
  induction h with
  | fst h => intro ha _; exact fi_written h ha .z
  | snd h => intro _ hb; exact fi_written h hb (.s .z)
  | atom P xs _ _ => intro _ _; exact .atom P fun v => xs (Pos.get .z v) (Pos.get (.s .z) v)
  | app2 f => intro ha hb; subst ha; subst hb; exact .app2 f .z (.s .z)
  | swap f => intro ha hb; subst ha; subst hb; exact .app2 f (.s .z) .z
  | on1 => intro ha; cases ha
  | on1' => intro _ hb; cases hb
  | onL _ => intro ha; cases ha
  | onR _ => intro ha; cases ha
  | onB => intro ha; cases ha
  | onL' _ => intro _ hb; cases hb
  | onR' _ => intro _ hb; cases hb
  | onB' => intro _ hb; cases hb
  | neg _ ih => intro ha hb; exact .neg (ih ha hb)
  | or _ _ ih1 ih2 => intro ha hb; exact .or (ih1 ha hb) (ih2 ha hb)
  | all hq => cases hq
theorem fo_written {a : Ty} {ψ : V a → QF V} (h : Written false ψ) (ha : a = .ind) {k : Nat} (i : Pos k) :
    Fo .first k fun v => ψ (ha ▸ i.get v) := (fi_written h ha i).fo
theorem fo_written2 {a b : Ty} {ψ : V a → V b → QF V} (h : Written2 false ψ) (ha : a = .ind) (hb : b = .ind) :
    Fo .first 2 fun v => ψ (ha ▸ Pos.get .z v) (hb ▸ Pos.get (.s .z) v) := (fi_written2 h ha hb).fo
theorem individualsOnly_matrices : IndividualsOnly .first (sysMatrices (V := V)) :=
  ⟨rfl, fun _ _ h => fi_written h.2 rfl .z, fun _ _ h => fi_written2 h.2 rfl rfl,
   fun _ _ _ _ _ h y => fi_written (h.2.sections.1 y) rfl .z, fun _ _ _ _ _ h x => fi_written (h.2.sections.2 x) rfl .z⟩
theorem firstOrderOnly_matrices : FirstOrderOnly .first (sysMatrices (V := V)) := individualsOnly_matrices.firstOrder

/-! The formulas of `Built false`, which leave F!(φ!ẑ, x) out, are among those of either reading. -/
theorem ind_of_ord : {b : Ty} → b.ord ≤ Ty.ord .ind → b = .ind
  | .ind, _ => rfl
  | .fn1 _ _, h => (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right _ _) h)).elim
  | .fn2 _ _ _, h => (Nat.not_succ_le_zero _ (Nat.le_trans (Nat.le_add_right _ _) h)).elim
theorem fi_built {a : Ty} {ψ : V a → QF V} (h : Built false ψ) : (ha : a = .ind) → ∀ {k : Nat} (i : Pos k),
    Fi r k fun v => ψ (ha ▸ i.get v) := by
  induction h with
  | @const _ p _ _ => intro _ _ _; exact .const p
  | atom P xs => intro ha _ i; exact .atom P fun v => xs.map fun o => o.getD (i.get v)
  | app1 f => intro ha _ i; subst ha; exact .app1 f i
  | left f z h => intro ha _ i; subst ha; exact .left f i z fun _ => ind_of_ord h
  | right f z h => intro ha _ i; subst ha; exact .right f z i fun _ => ind_of_ord h
  | both f => intro ha _ i; subst ha; exact .app2 f i i
  | arg1 _ => intro ha; cases ha
  | arg2 _ _ => intro ha; cases ha
  | neg _ ih => intro ha _ i; exact .neg (ih ha i)
  | or _ _ ih1 ih2 => intro ha _ i; exact .or (ih1 ha i) (ih2 ha i)
  | all hq => cases hq
theorem fi_built2 {a b : Ty} {ψ : V a → V b → QF V} (h : Built2 false ψ) : (ha : a = .ind) → (hb : b = .ind) →
    Fi r 2 fun v => ψ (ha ▸ Pos.get .z v) (hb ▸ Pos.get (.s .z) v) := by
  induction h with
  | @const p _ _ => intro _ _; exact .const p
  | app2 f => intro ha hb; subst ha; subst hb; exact .app2 f .z (.s .z)
  | swap f => intro ha hb; subst ha; subst hb; exact .app2 f (.s .z) .z
  | fst f => intro ha _; subst ha; exact .app1 f .z
  | snd f => intro _ hb; subst hb; exact .app1 f (.s .z)
  | neg _ ih => intro ha hb; exact .neg (ih ha hb)
  | or _ _ ih1 ih2 => intro ha hb; exact .or (ih1 ha hb) (ih2 ha hb)
  | all hq => cases hq
theorem fo_built {a : Ty} {ψ : V a → QF V} (h : Built false ψ) (ha : a = .ind) {k : Nat} (i : Pos k) :
    Fo r k fun v => ψ (ha ▸ i.get v) := (fi_built h ha i).fo
theorem fo_built2 {a b : Ty} {ψ : V a → V b → QF V} (h : Built2 false ψ) (ha : a = .ind) (hb : b = .ind) :
    Fo r 2 fun v => ψ (ha ▸ Pos.get .z v) (hb ▸ Pos.get (.s .z) v) := (fi_built2 h ha hb).fo
theorem individualsOnly_built : IndividualsOnly r (sysBuilt (V := V) false) :=
  ⟨rfl, fun _ _ h => fi_built h.2 rfl .z, fun _ _ h => fi_built2 h.2 rfl rfl,
   fun _ hr _ _ _ h y => hr ▸ fi_written (h.2.written.sections.1 y) rfl .z,
   fun _ hr _ _ _ h x => hr ▸ fi_written (h.2.written.sections.2 x) rfl .z⟩
theorem firstOrderOnly_built : FirstOrderOnly r (sysBuilt (V := V) false) := individualsOnly_built.firstOrder

/-! ## A system for each reading that admits all of `Fo r` -/
/-- For functions of individuals the formulas of `Fo r`. For the rest matrices, except that on the second reading a function
    of an individual and a function may have apparent variables of any type. -/
def Reading.quantified : Reading → Bool
  | .first => false
  | .second => true
def Fo1 (r : Reading) : (a : Ty) → (V a → QF V) → Prop
  | .ind, ψ => Fo r 1 fun v => ψ v.1
  | .fn1 _ _, ψ => Written false ψ
  | .fn2 _ _ _, ψ => Written false ψ
def Fo2 (r : Reading) : (a b : Ty) → (V a → V b → QF V) → Prop
  | .ind, .ind, ψ => Fo r 2 fun v => ψ v.1 v.2.1
  | .ind, .fn1 _ _, ψ => Written2 r.quantified ψ
  | .ind, .fn2 _ _ _, ψ => Written2 r.quantified ψ
  | .fn1 _ _, .ind, ψ => Written2 r.quantified ψ
  | .fn2 _ _ _, .ind, ψ => Written2 r.quantified ψ
  | .fn1 _ _, .fn1 _ _, ψ => Written2 false ψ
  | .fn1 _ _, .fn2 _ _ _, ψ => Written2 false ψ
  | .fn2 _ _ _, .fn1 _ _, ψ => Written2 false ψ
  | .fn2 _ _ _, .fn2 _ _ _, ψ => Written2 false ψ
abbrev sysFirstOrder (r : Reading) : Sys V :=
  Sys.predicative ⟨fun {a} k ψ => k = 0 ∧ Fo1 r a ψ, fun {a b} k ψ => k = 0 ∧ Fo2 r a b ψ⟩
theorem Fo2.left : {b : Ty} → b ≠ .ind → {ψ : V .ind → V b → QF V} → Fo2 .first .ind b ψ → ∀ y, Fo .first 1 fun v => ψ v.1 y
  | .ind, hb, _, _, _ => (hb rfl).elim
  | .fn1 _ _, _, _, h, y => fo_written ((Written2.sections h).1 y) rfl .z
  | .fn2 _ _ _, _, _, h, y => fo_written ((Written2.sections h).1 y) rfl .z
theorem Fo2.right : {a : Ty} → a ≠ .ind → {ψ : V a → V .ind → QF V} → Fo2 .first a .ind ψ → ∀ x, Fo .first 1 fun v => ψ x v.1
  | .ind, ha, _, _, _ => (ha rfl).elim
  | .fn1 _ _, _, _, h, x => fo_written ((Written2.sections h).2 x) rfl .z
  | .fn2 _ _ _, _, _, h, x => fo_written ((Written2.sections h).2 x) rfl .z
theorem firstOrderOnly_sys (r : Reading) : FirstOrderOnly r (sysFirstOrder (V := V) r) :=
  ⟨rfl, fun _ _ h => h.2, fun _ _ h => h.2, fun _ hr _ hb _ h => by subst hr; exact h.2.left hb,
    fun _ hr _ ha _ h => by subst hr; exact h.2.right ha⟩
/-- On the first reading the system has comprehension for every matrix. So in it ✱13·101 is a theorem at every written
    formula (`iff_written`), and ✱12·1 fails at `x = a`. -/
theorem fo1_matrix : (a : Ty) → {ψ : V a → QF V} → Written false ψ → Fo1 .first a ψ
  | .ind, _, h => fo_written h rfl .z
  | .fn1 _ _, _, h => h
  | .fn2 _ _ _, _, h => h
theorem fo2_matrix : (a b : Ty) → {ψ : V a → V b → QF V} → Written2 false ψ → Fo2 .first a b ψ
  | .ind, .ind, _, h => fo_written2 h rfl rfl
  | .ind, .fn1 _ _, _, h => h
  | .ind, .fn2 _ _ _, _, h => h
  | .fn1 _ _, .ind, _, h => h
  | .fn2 _ _ _, .ind, _, h => h
  | .fn1 _ _, .fn1 _ _, _, h => h
  | .fn1 _ _, .fn2 _ _ _, _, h => h
  | .fn2 _ _ _, .fn1 _ _, _, h => h
  | .fn2 _ _ _, .fn2 _ _ _, _, h => h
theorem matrices_firstOrder : Matrices (sysFirstOrder (V := V) .first) :=
  ⟨rfl, fun {a} _ h => ⟨rfl, fo1_matrix a h⟩, fun {a b} _ h => ⟨rfl, fo2_matrix a b h⟩⟩
end

namespace Periodic
open Cohen
/-! ## The structure -/
/-- x and y differ by a multiple of n + 1. -/
def Cong (n x y : Nat) : Prop := ∃ k l, x + (n + 1) * k = y + (n + 1) * l
/-- The numbers, two of them being near when they are congruent, whatever the first number. -/
def num : Dom := ⟨Nat, fun _ => Cong⟩
/-- The values of each type. On the second reading a predicative function of a number and a function is any function. -/
def dom (r : Reading) : Ty → Dom
  | .ind => num
  | .fn1 a 0 => rigid { f : (dom r a).T → TV // Local1 (dom r a) f }
  | .fn1 a (_ + 1) => rigid ((dom r a).T → TV)
  | .fn2 a b 0 => rigid { f : (dom r a).T → (dom r b).T → TV // (r = .second → a = .ind ∧ b = .ind) → Local2 (dom r a) (dom r b) f }
  | .fn2 a b (_ + 1) => rigid ((dom r a).T → (dom r b).T → TV)
variable {r : Reading}
def struct (r : Reading) : TStruct where
  den τ := (dom r τ).T
  ap1 {a k} f x := match k, f with
    | 0, f => Subtype.val (p := Local1 (dom r a)) f x
    | _ + 1, f => (f : (dom r a).T → TV) x
  ap2 {a b k} f x y := match k, f with
    | 0, f => Subtype.val (p := fun f => (r = .second → a = .ind ∧ b = .ind) → Local2 (dom r a) (dom r b) f) f x y
    | _ + 1, f => (f : (dom r a).T → (dom r b).T → TV) x y
abbrev den (r : Reading) : Ty → Type := (struct r).den
abbrev eval : QF (den r) → TV := (struct r).eval
theorem prop1 {a : Ty} (f : den r (Ty.pred1 a)) : Local1 (dom r a) ((struct r).ap1 f) := Subtype.property (p := Local1 (dom r a)) f
theorem prop2 {a b : Ty} (f : den r (Ty.pred2 a b)) (h : r = .second → a = .ind ∧ b = .ind) :
    Local2 (dom r a) (dom r b) ((struct r).ap2 f) :=
  Subtype.property (p := fun f => (r = .second → a = .ind ∧ b = .ind) → Local2 (dom r a) (dom r b) f) f h

/-! ## Congruence -/
theorem mul_assoc' (a b : Nat) : ∀ c, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    show a * b * c + a * b = a * (b * c + b)
    rw [mul_assoc' a b c, Nat.left_distrib]
theorem Cong.refl (n x : Nat) : Cong n x x := ⟨0, 0, rfl⟩
theorem Cong.symm {n x y : Nat} : Cong n x y → Cong n y x | ⟨k, l, h⟩ => ⟨l, k, h.symm⟩
theorem Cong.trans {n x y z : Nat} : Cong n x y → Cong n y z → Cong n x z
  | ⟨k, l, h⟩, ⟨k', l', h'⟩ => ⟨k + k', l' + l, by
    rw [Nat.left_distrib, Nat.left_distrib, ← Nat.add_assoc, ← Nat.add_assoc, h, ← h', Nat.add_right_comm]⟩
/-- the next number but n -/
theorem Cong.step (n x : Nat) : Cong n (x + (n + 1)) x := ⟨0, 1, congrArg (x + ·) (Nat.zero_add (n + 1)).symm⟩
theorem Cong.coarse {m n c x y : Nat} (e : m + 1 = (n + 1) * c) : Cong m x y → Cong n x y
  | ⟨k, l, h⟩ => ⟨c * k, c * l, by rw [← mul_assoc', ← mul_assoc', ← e]; exact h⟩
/-- the common multiple (n + 1)(m + 1), less 1 -/
def both (n m : Nat) : Nat := (n + 1) * m + n
theorem both_left (n m : Nat) : both n m + 1 = (n + 1) * (m + 1) := rfl
theorem both_right (n m : Nat) : both n m + 1 = (m + 1) * (n + 1) := Nat.mul_comm (n + 1) (m + 1)
theorem add_cancel : ∀ (m : Nat) {a b : Nat}, a + m = b + m → a = b
  | 0, _, _, h => h
  | m + 1, _, _, h => add_cancel m (Nat.succ.inj h)
/-- Numbers below m that are congruent to it are the same. -/
theorem eq_of_lt {m : Nat} : ∀ {k l x y : Nat}, x < m → y < m → x + m * k = y + m * l → x = y
  | 0, 0, _, _, _, _, h => h
  | 0, l + 1, x, y, hx, _, h => by
    have h : x = y + (m * l + m) := h
    exact (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hx (h ▸ Nat.le_trans (Nat.le_add_left m _) (Nat.le_add_left _ _)))).elim
  | k + 1, 0, x, y, _, hy, h => by
    have h : x + (m * k + m) = y := h
    exact (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hy (h ▸ Nat.le_trans (Nat.le_add_left m _) (Nat.le_add_left _ _)))).elim
  | k + 1, l + 1, x, y, hx, hy, h => eq_of_lt hx hy (add_cancel m (by rw [Nat.add_assoc, Nat.add_assoc]; exact h))

/-! ## Which functions there are -/
/-- The predicative functions of an individual are the periodic ones. -/
theorem local1_num (f : Nat → TV) : Local1 num f ↔ ∃ p, 0 < p ∧ ∀ x, Same (f (x + p)) (f x) := by
  constructor
  · intro h
    have ⟨n, h⟩ := h (0 : Nat)
    exact ⟨n + 1, Nat.succ_pos n, fun x => h _ _ (Cong.step n x)⟩
  · intro ⟨p, hp, h⟩ _
    cases p with
    | zero => exact (Nat.lt_irrefl _ hp).elim
    | succ n =>
      have h' (x : Nat) : ∀ k, Same (f (x + (n + 1) * k)) (f x) := fun k => by
        induction k with
        | zero => exact Same.refl _
        | succ k ih =>
          have e : x + (n + 1) * (k + 1) = x + (n + 1) * k + (n + 1) := (Nat.add_assoc _ _ _).symm
          rw [e]; exact (h (x + (n + 1) * k)).trans ih
      exact ⟨n, fun x x' ⟨k, l, e⟩ => (h' x k).symm.trans (e ▸ h' x' l)⟩
theorem near_refl : (a : Ty) → (x : (dom r a).T) → (n : Nat) → (dom r a).near x n x x
  | .ind, _, _ => Cong.refl _ _
  | .fn1 _ 0, _, _ => ⟨rfl, rfl⟩
  | .fn1 _ (_ + 1), _, _ => ⟨rfl, rfl⟩
  | .fn2 _ _ 0, _, _ => ⟨rfl, rfl⟩
  | .fn2 _ _ (_ + 1), _, _ => ⟨rfl, rfl⟩
theorem dom_rigid : (a : Ty) → a ≠ .ind → ∃ T, dom r a = rigid T
  | .ind, h => (h rfl).elim
  | .fn1 _ 0, _ => ⟨_, rfl⟩
  | .fn1 _ (_ + 1), _ => ⟨_, rfl⟩
  | .fn2 _ _ 0, _ => ⟨_, rfl⟩
  | .fn2 _ _ (_ + 1), _ => ⟨_, rfl⟩

/-! ## Quantifiers over the numbers -/
/-- two lists of numbers, congruent place by place -/
def Sim (n : Nat) {k : Nat} (u v : Vec (den r) k) : Prop := ∀ i : Pos k, Cong n (i.get u) (i.get v)
theorem Sim.cons {n k : Nat} {u v : Vec (den r) k} (s : Sim n u v) (z : Nat) : Sim (r := r) n (k := k + 1) (z, u) (z, v)
  | none => Cong.refl n z
  | some i => s i
theorem Sim.coarse {m n c k : Nat} {u v : Vec (den r) k} (e : m + 1 = (n + 1) * c) (s : Sim m u v) : Sim n u v :=
  fun i => (s i).coarse e
/-- A formula of `Fo r` has the same truth value at congruent numbers, for one modulus. -/
theorem fo_periodic {k : Nat} {φ : Vec (den r) k → QF (den r)} (h : Fo r k φ) :
    ∃ n, ∀ u v, Sim n u v → Same (eval (φ u)) (eval (φ v)) := by
  induction h with
  | const _ => exact ⟨0, fun _ _ _ => Same.refl _⟩
  | atom _ _ => exact ⟨0, fun _ _ _ => Same.refl _⟩
  | app1 f i => have ⟨n, h⟩ := prop1 f (0 : Nat); exact ⟨n, fun _ _ s => h _ _ (s i)⟩
  | app2 f i j =>
    have ⟨n, h⟩ := prop2 f (fun _ => ⟨rfl, rfl⟩) (0 : Nat) (0 : Nat)
    exact ⟨n, fun _ _ s => h _ _ _ _ (s i) (s j)⟩
  | @left _ b f i z hb =>
    have ⟨n, h⟩ := prop2 f (fun e => ⟨rfl, hb e⟩) (0 : Nat) z
    exact ⟨n, fun _ _ s => h _ _ _ _ (s i) (near_refl b z n)⟩
  | @right _ b f z i hb =>
    have ⟨n, h⟩ := prop2 f (fun e => ⟨hb e, rfl⟩) z (0 : Nat)
    exact ⟨n, fun _ _ s => h _ _ _ _ (near_refl b z n) (s i)⟩
  | neg _ ih => have ⟨n, h⟩ := ih; exact ⟨n, fun _ _ s => (h _ _ s).neg⟩
  | or _ _ ih1 ih2 =>
    have ⟨n, h⟩ := ih1
    have ⟨m, k⟩ := ih2
    exact ⟨both n m, fun _ _ s => (h _ _ (s.coarse (both_left n m))).or (k _ _ (s.coarse (both_right n m)))⟩
  | all _ ih => have ⟨n, h⟩ := ih; exact ⟨n, fun _ _ s => Same.all fun z => h _ _ (s.cons z)⟩
  | ctx g _ ih =>
    have ⟨n, h⟩ := ih
    exact ⟨n, fun _ _ s => (struct r).same_cls g fun z => h _ _ (s.cons z)⟩

/-! ## Soundness -/
theorem of_fo1 {ψ : den r .ind → QF (den r)} (h : Fo r 1 fun v => ψ v.1) : Local1 num fun x => eval (ψ x) :=
  have ⟨n, h⟩ := fo_periodic h
  fun _ => ⟨n, fun x x' e => h (x, ()) (x', ()) fun | none => e⟩
theorem of_fo2 {ψ : den r .ind → den r .ind → QF (den r)} (h : Fo r 2 fun v => ψ v.1 v.2.1) :
    Local2 num num fun x y => eval (ψ x y) :=
  have ⟨n, h⟩ := fo_periodic h
  fun _ _ => ⟨n, fun x x' y y' e e' => h (x, y, ()) (x', y', ()) fun | none => e | some none => e'⟩
theorem local1_fn {a : Ty} (h : a ≠ .ind) : ∀ f : (dom r a).T → TV, Local1 (dom r a) f := by
  have ⟨T, e⟩ := dom_rigid (r := r) a h
  rw [e]; exact local1_rigid
theorem local2_fn {a : Ty} {B : Dom} (h : a ≠ .ind) : ∀ f : (dom r a).T → B.T → TV, (∀ x, Local1 B (f x)) → Local2 (dom r a) B f := by
  have ⟨T, e⟩ := dom_rigid (r := r) a h
  rw [e]; exact fun _ => local2_right
theorem local2_fn' {A : Dom} {b : Ty} (h : b ≠ .ind) :
    ∀ f : A.T → (dom r b).T → TV, (∀ y, Local1 A fun x => f x y) → Local2 A (dom r b) f := by
  have ⟨T, e⟩ := dom_rigid (r := r) b h
  rw [e]; exact fun _ => local2_left
theorem first_of {P : Prop} : (r : Reading) → (r = .second → P) → ¬ P → r = .first
  | .first, _, _ => rfl
  | .second, h, k => (k (h rfl)).elim
/-- Every theorem of such a system, at the structure's own variables, is true in it. -/
theorem sound {S : Sys (den r)} (hS : FirstOrderOnly r S) {p : QF (den r)} (h : QThm S p) : (eval p).Valid :=
  (struct r).sound hS.red
    (fun hc {a k} ψ hψ => match k, hψ with
      | _ + 1, _ => ⟨fun x => eval (ψ x), fun _ => Same.refl _⟩
      | 0, hψ => ⟨⟨fun x => eval (ψ x), by
          cases ind_or a with
          | inl h => subst h; exact of_fo1 (hS.one hc ψ hψ)
          | inr h => exact local1_fn h _⟩, fun _ => Same.refl _⟩)
    (fun hc {a b k} ψ hψ => match k, hψ with
      | _ + 1, _ => ⟨fun x y => eval (ψ x y), fun _ _ => Same.refl _⟩
      | 0, hψ => ⟨⟨fun x y => eval (ψ x y), fun hr => by
          cases ind_or a with
          | inl h => cases ind_or b with
            | inl k => subst h; subst k; exact of_fo2 (hS.two hc ψ hψ)
            | inr k => subst h; exact local2_fn' k _ fun y => of_fo1 (hS.left hc (first_of r hr fun h => k h.2) k ψ hψ y)
          | inr h => cases ind_or b with
            | inl k => subst k; exact local2_fn h _ fun x => of_fo1 (hS.right hc (first_of r hr fun k => h k.1) h ψ hψ x)
            | inr k => exact local2_fn h _ fun _ => local1_fn k _⟩, fun _ _ => Same.refl _⟩) h

/-! ## Identity -/
/-- the function true of the numbers congruent to y -/
def congTo (n y : Nat) : den r (Ty.pred1 .ind) :=
  Subtype.mk (p := Local1 num) (fun z => ofProp (Cong n z y)) fun _ =>
    ⟨n, fun _ _ h => Same.ofProp ⟨h.symm.trans, h.trans⟩⟩
theorem ident_refl (x : Nat) : (eval (ident (V := den r) (a := .ind) x x)).Valid := TV.valid_all fun _ => TV.valid_imp fun _ h => h
/-- `x = y` is true at some condition only if x and y are the same number. -/
theorem ident_eq {x y : Nat} {s : List Bool} (h : (eval (ident (V := den r) (a := .ind) x y)).val s) : x = y := by
  have h1 : ¬¬ Cong (x + y) y x := TV.imp_elim (h (congTo (x + y) x)) (Ext.refl s) fun hn => hn (Cong.refl _ x)
  have h2 : ¬¬ x = y := fun hn => h1 fun ⟨_, _, e⟩ =>
    hn (eq_of_lt (Nat.lt_succ_of_le (Nat.le_add_left y x)) (Nat.lt_succ_of_le (Nat.le_add_right x y)) e).symm
  exact match Nat.decEq x y with
    | .isTrue e => e
    | .isFalse e => (h2 e).elim
theorem ident_value (x y : Nat) (s : List Bool) : (eval (ident (V := den r) (a := .ind) x y)).val s ↔ x = y :=
  ⟨ident_eq, fun h => h ▸ ident_refl x s⟩
theorem ne_step {n a : Nat} (h : a + (n + 1) = a) : False :=
  Nat.lt_irrefl a (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right a n)) (Nat.le_of_eq h))

/-! ## `x = a` has no period -/
/-- No predicative function has the values of `x = a`. -/
theorem no_rep1 (a : Nat) : (eval (r := r) (.neg (ex (τ := Ty.pred1 .ind) fun f =>
    fiff (fun x => .app1 f x) fun x : den r .ind => ident x a))).Valid :=
  fun s t _ hv => hv t (Ext.refl t) fun f u _ ht => by
    have ⟨n, h⟩ := prop1 f (0 : Nat)
    have h1 := TV.imp_elim (TV.iff_elim (ht a)).2 (Ext.refl u) (ident_refl a u)
    have h2 := (h _ _ (Cong.step n a) u).mpr h1
    exact ne_step (ident_eq (TV.imp_elim (TV.iff_elim (ht (a + (n + 1)))).1 (Ext.refl u) h2))
/-- Nor has any predicative function of two individuals, the second being idle. -/
theorem no_rep2 (a : Nat) : (eval (r := r) (.neg (ex (τ := Ty.pred2 .ind .ind) fun f =>
    fiff2 (fun x y => .app2 f x y) fun (x _ : den r .ind) => ident x a))).Valid :=
  fun s t _ hv => hv t (Ext.refl t) fun f u _ ht => by
    have ⟨n, h⟩ := prop2 f (fun _ => ⟨rfl, rfl⟩) (0 : Nat) (0 : Nat)
    have h1 := TV.imp_elim (TV.iff_elim (ht a (0 : Nat))).2 (Ext.refl u) (ident_refl a u)
    have h2 := (h _ _ (0 : Nat) (0 : Nat) (Cong.step n a) (Cong.refl n 0) u).mpr h1
    exact ne_step (ident_eq (TV.imp_elim (TV.iff_elim (ht (a + (n + 1)) (0 : Nat))).1 (Ext.refl u) h2))
end Periodic

theorem ex_flip1' {V : Ty → Type} {S : Sys V} {a : Ty} (ψ : V a → QF V) :
    QThm S (imp (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x) (ex (τ := Ty.pred1 a) fun f => fiff (fun x => .app1 f x) ψ)) :=
  q10_11_28 fun f => qiffMp (q10_32 ψ fun x => .app1 f x)
theorem ex_flip2' {V : Ty → Type} {S : Sys V} {a b : Ty} (ψ : V a → V b → QF V) :
    QThm S (imp (ex (τ := Ty.pred2 a b) fun f => fiff2 ψ fun x y => .app2 f x y)
      (ex (τ := Ty.pred2 a b) fun f => fiff2 (fun x y => .app2 f x y) ψ)) :=
  q10_11_28 fun f => q10_11_27 fun x => qiffMp (q10_32 (ψ x) fun y => .app2 f x y)

/-- No predicative function has the values of ψ, which holds of a and not of b. -/
abbrev Bad1 {V : Ty → Type} (ψ : V .ind → QF V) (a b : V .ind) : QF V :=
  QF.and (.neg (ex (τ := Ty.pred1 .ind) fun φ => fiff (fun x => .app1 φ x) ψ)) (QF.and (ψ a) (.neg (ψ b)))
abbrev Bad2 {V : Ty → Type} (ψ : V .ind → V .ind → QF V) (a b : V .ind) : QF V :=
  QF.and (.neg (ex (τ := Ty.pred2 .ind .ind) fun φ => fiff2 (fun x y => .app2 φ x y) ψ)) (QF.and (ψ a a) (.neg (ψ b b)))
namespace Periodic
open Cohen
variable {r : Reading}
theorem one_ne : (eval (.neg (ident (V := den r) (a := .ind) (1 : Nat) (0 : Nat)))).Valid :=
  fun _ _ _ h => nomatch ident_eq h
/-- `x = 0` is such a ψ: it holds of 0 and not of 1. -/
theorem bad1 : (eval (Bad1 (fun x : den r .ind => ident x (0 : Nat)) (0 : Nat) (1 : Nat))).Valid :=
  (struct r).valid_and (no_rep1 0) ((struct r).valid_and (ident_refl 0) one_ne)
theorem bad2 : (eval (Bad2 (fun x _ : den r .ind => ident x (0 : Nat)) (0 : Nat) (1 : Nat))).Valid :=
  (struct r).valid_and (no_rep2 0) ((struct r).valid_and (ident_refl 0) one_ne)
/-- p is no theorem where, by the rules and comprehension for matrices, something true in the structure contradicts it. -/
theorem refute {S : Sys (den r)} (hS : FirstOrderOnly r S) {e p : QF (den r)} (he : (eval e).Valid)
    (h : QThm (sysBuilt false) (imp e (.neg p))) (hp : QThm S p) : False :=
  (struct r).absurd (sound firstOrderOnly_built h) he (sound hS hp)
end Periodic

/-- ✱12·1 fails at `x = a`, on either reading r, with comprehension at individuals for the formulas of `Fo r`, matrices and
    what quantifiers over individuals make of them, or with less. -/
theorem not_12_1_ident (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V)) :
    ¬ ∀ (V : Ty → Type) (a : V .ind), QThm (Sf V)
      (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => ident x a) fun x => .app1 f x) :=
  fun h => Periodic.refute (hS _) (Periodic.no_rep1 0) (QThm.mp (ex_flip1' _) (QL.t2_16 _ _)) (h (Periodic.den r) (0 : Nat))
/-- ✱12·11 fails at the same, as a function of x and y. -/
theorem not_12_11_ident (r : Reading) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly r (Sf V)) :
    ¬ ∀ (V : Ty → Type) (a : V .ind), QThm (Sf V)
      (ex (τ := Ty.pred2 .ind .ind) fun f => fiff2 (fun x _ => ident x a) fun x y => .app2 f x y) :=
  fun h => Periodic.refute (hS _) (Periodic.no_rep2 0) (QThm.mp (ex_flip2' _) (QL.t2_16 _ _)) (h (Periodic.den r) (0 : Nat))

/-! ## ✱20·701, ✱20·702, ✱21·701, ✱21·702 at `x = a`

  Each says that a function of a class or relation and an individual, f{α, x}, has the values of a predicative g!{α, x}. On
  the first reading it fails where f{α, x} is `x = a`, α being idle: for each function χ that determines α, g!(χ, x) is
  periodic in x. On the second it need not, since `x = a` may itself be admitted as a function of φ!ẑ and x. -/
namespace Periodic
open Cohen
variable {r : Reading}
theorem no_ctx {τ : Ty} (E : den r τ → QF (den r)) (d : den r τ) (hE : (eval (E d)).Valid) (G : den r τ → den r .ind → QF (den r))
    (hG : ∀ χ, ∃ n, ∀ x x', Cong n x x' → Same (eval (G χ x)) (eval (G χ x'))) (a : Nat) {s : List Bool}
    (h : ∀ x : den r .ind, (eval (iff (ex fun χ => QF.and (E χ) (ident x a)) (ex fun χ => QF.and (E χ) (G χ x)))).val s) :
    False :=
  have h1 := ((struct r).iff_val.mp (h a) s (Ext.refl s)).mp ((struct r).ex_intro d ((struct r).and_intro (hE s) (ident_refl a s)))
  (struct r).ex_absurd h1 fun χ t ht k => by
    have ⟨k1, k2⟩ := (struct r).and_elim k
    have ⟨n, hn⟩ := hG χ
    have h2 := ((struct r).iff_val.mp (h (a + (n + 1))) t ht).mpr
      ((struct r).ex_intro χ ((struct r).and_intro k1 ((hn _ _ (Cong.step n a) t).mpr k2)))
    exact (struct r).ex_absurd h2 fun _ _ _ k => ne_step (ident_eq ((struct r).and_elim k).2)
/-- some function of an individual, and some function of two -/
def anyF : den r (Ty.pred1 .ind) := congTo 0 0
def anyR : den .first (Ty.pred2 .ind .ind) :=
  Subtype.mk (p := fun f => (Reading.first = .second → Ty.ind = .ind ∧ Ty.ind = .ind) → Local2 num num f) (fun _ _ => TV.bot)
    fun _ _ _ => ⟨0, fun _ _ _ _ _ _ => Same.refl _⟩
theorem per_right {b : Ty} (g : den .first (Ty.pred2 b .ind)) (χ : den .first b) :
    ∃ n, ∀ x x', Cong n x x' → Same ((struct .first).ap2 g χ x) ((struct .first).ap2 g χ x') :=
  have ⟨n, h⟩ := prop2 g nofun χ (0 : Nat)
  ⟨n, fun _ _ e => h _ _ _ _ (near_refl b χ n) e⟩
theorem per_left {b : Ty} (g : den .first (Ty.pred2 .ind b)) (χ : den .first b) :
    ∃ n, ∀ x x', Cong n x x' → Same ((struct .first).ap2 g x χ) ((struct .first).ap2 g x' χ) :=
  have ⟨n, h⟩ := prop2 g nofun (0 : Nat) χ
  ⟨n, fun _ _ e => h _ _ _ _ e (near_refl b χ n)⟩
end Periodic
section
variable (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, FirstOrderOnly .first (Sf V))
include hS
theorem not_20_701_ident : ¬ ∀ (V : Ty → Type) (a : V .ind), QThm (Sf V) (ex (τ := Ty.pred2 (Ty.pred1 .ind) .ind) fun g =>
    fiff2 (fun φ x => cls (pf φ) fun _ => ident x a) fun φ x => cls (pf φ) fun χ => .app2 g χ x) := fun h =>
  (Periodic.struct .first).ex_absurd (Periodic.sound (hS _) (h (Periodic.den .first) (0 : Nat)) []) fun g _ _ k =>
    Periodic.no_ctx (fun χ => fiff (pf χ) (pf Periodic.anyF)) Periodic.anyF ((Periodic.struct .first).fiff_refl _)
      (fun χ x => .app2 g χ x) (Periodic.per_right g) 0 (k Periodic.anyF)
theorem not_20_702_ident : ¬ ∀ (V : Ty → Type) (a : V .ind), QThm (Sf V) (ex (τ := Ty.pred2 .ind (Ty.pred1 .ind)) fun g =>
    fiff2 (fun φ x => cls (pf φ) fun _ => ident x a) fun φ x => cls (pf φ) fun χ => .app2 g x χ) := fun h =>
  (Periodic.struct .first).ex_absurd (Periodic.sound (hS _) (h (Periodic.den .first) (0 : Nat)) []) fun g _ _ k =>
    Periodic.no_ctx (fun χ => fiff (pf χ) (pf Periodic.anyF)) Periodic.anyF ((Periodic.struct .first).fiff_refl _)
      (fun χ x => .app2 g x χ) (Periodic.per_left g) 0 (k Periodic.anyF)
theorem not_21_701_ident : ¬ ∀ (V : Ty → Type) (a : V .ind), QThm (Sf V) (ex (τ := Ty.pred2 (Ty.pred2 .ind .ind) .ind) fun g =>
    fiff2 (fun φ x => rel (pf2 φ) fun _ => ident x a) fun φ x => rel (pf2 φ) fun χ => .app2 g χ x) := fun h =>
  (Periodic.struct .first).ex_absurd (Periodic.sound (hS _) (h (Periodic.den .first) (0 : Nat)) []) fun g _ _ k =>
    Periodic.no_ctx (fun χ => fiff2 (pf2 χ) (pf2 Periodic.anyR)) Periodic.anyR ((Periodic.struct .first).fiff2_refl _)
      (fun χ x => .app2 g χ x) (Periodic.per_right g) 0 (k Periodic.anyR)
/-- ✱21·702 is printed with g!(R, x), R first, and so has the same statement here as ✱21·701. -/
theorem not_21_702_ident : ¬ ∀ (V : Ty → Type) (a : V .ind), QThm (Sf V) (ex (τ := Ty.pred2 (Ty.pred2 .ind .ind) .ind) fun g =>
    fiff2 (fun φ x => rel (pf2 φ) fun _ => ident x a) fun φ x => rel (pf2 φ) fun χ => .app2 g χ x) := not_21_701_ident Sf hS
end
/-! On the second reading each holds there if `x = a` has a predicative equivalent as a function of the arguments of
    its g!, in their order. What p. 56 says of (ψ) . f!(φ!ẑ, ψ!ẑ, x) suggests that it has. -/
section
variable {V : Ty → Type} {S : Sys V} (a : V .ind)
theorem ident_20_701_second (hr : Rep2 S fun (_ : V (Ty.pred1 .ind)) (x : V .ind) => ident x a) :
    QThm S (ex (τ := Ty.pred2 (Ty.pred1 .ind) .ind) fun g =>
      fiff2 (fun φ x => cls (pf φ) fun _ => ident x a) fun φ x => cls (pf φ) fun χ => .app2 g χ x) :=
  QThm.mp hr (q10_11_28 fun g => qcls111_2 _ fun χ x => .app2 g χ x)
theorem ident_20_702_second (hr : Rep2 S fun (x : V .ind) (_ : V (Ty.pred1 .ind)) => ident x a) :
    QThm S (ex (τ := Ty.pred2 .ind (Ty.pred1 .ind)) fun g =>
      fiff2 (fun φ x => cls (pf φ) fun _ => ident x a) fun φ x => cls (pf φ) fun χ => .app2 g x χ) :=
  QThm.mp hr (q10_11_28 fun g => qcls111_2r _ fun x χ => .app2 g x χ)
theorem ident_21_701_second (hr : Rep2 S fun (_ : V (Ty.pred2 .ind .ind)) (x : V .ind) => ident x a) :
    QThm S (ex (τ := Ty.pred2 (Ty.pred2 .ind .ind) .ind) fun g =>
      fiff2 (fun φ x => rel (pf2 φ) fun _ => ident x a) fun φ x => rel (pf2 φ) fun χ => .app2 g χ x) :=
  QThm.mp hr (q10_11_28 fun g => qelim1_2 (fun χ φ => fiff2 (pf2 χ) (pf2 φ)) _ fun χ x => .app2 g χ x)
theorem ident_21_702_second (hr : Rep2 S fun (_ : V (Ty.pred2 .ind .ind)) (x : V .ind) => ident x a) :
    QThm S (ex (τ := Ty.pred2 (Ty.pred2 .ind .ind) .ind) fun g =>
      fiff2 (fun φ x => rel (pf2 φ) fun _ => ident x a) fun φ x => rel (pf2 φ) fun χ => .app2 g χ x) := ident_21_701_second a hr
/-! `sysFirstOrder .second` grants it, and is within the bound under which the others fail (`firstOrderOnly_sys`). -/
theorem ident_granted1 : Rep2 (sysFirstOrder .second) fun (_ : V (Ty.pred1 .ind)) (x : V .ind) => ident x a :=
  .compr2 rfl _ ⟨rfl, Written2.snd (Written.ident a)⟩
theorem ident_granted1' : Rep2 (sysFirstOrder .second) fun (x : V .ind) (_ : V (Ty.pred1 .ind)) => ident x a :=
  .compr2 rfl _ ⟨rfl, Written2.fst (Written.ident a)⟩
theorem ident_granted2 : Rep2 (sysFirstOrder .second) fun (_ : V (Ty.pred2 .ind .ind)) (x : V .ind) => ident x a :=
  .compr2 rfl _ ⟨rfl, Written2.snd (Written.ident a)⟩
end
end WithoutRed
end PM

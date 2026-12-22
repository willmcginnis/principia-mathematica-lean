import PM.WithoutRed.Basic
/-!
  Matrices and written formulas (docs/REDUCIBILITY_MAP.md).

  `Written q ψ` says by clauses how the variable x may stand in ψx: as an argument of a predicative function variable of
  one or two arguments, whatever the other argument is (φ!x, F!(x, z), F!(φ!ẑ, x), F!(x, x)), or, where x is itself a
  function, as what is applied. With q = `false` there is no apparent variable: these are matrices as functions of x
  (p. 169), and "a function is said to be predicative when it is a matrix" (p. 172). F!(φ!ẑ, x) is among them because F!
  stands here for a matrix. Then PM says of it (p. 55): "If our function contains no first-order function as apparent
  variable, we shall obtain a predicative function of x if we assign a value to φ!ẑ." With q = `true` there may be
  apparent variables of every type: these are the functions of x written out from such matrices by ∼, ∨ and quantifiers.
  No clause applies a variable for a non-predicative function to x.

  An argument is a variable. The language has no term for a function given by a formula, such as χ!(ẑ, x) with χ and x
  assigned, and so no matrix with one for argument. In the form that ✱20·01 gives it, `f{ẑψ(z, x)}`, such a formula is
  written as a function of x (`Written.cls`).

  `Matrices S`: the system S has comprehension at least for matrices, at every type. `iff_written`: in such a system, if
  x = y then ψx ≡ ψy, for every ψ that can be written. So ✱13·101 and ✱13·12 need no axiom of reducibility there, except
  for a real variable ψ whose order is not assigned.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V} {a b : Ty}

/-- ψ is a matrix as a function of x (q = `false`), or any formula in predicative function variables (q = `true`). -/
inductive Written (q : Bool) : {a : Ty} → (V a → QF V) → Prop where
  | const {a : Ty} {p : QF V} : (q = false → IsMatrix p) → Written q (a := a) fun _ => p
  | atom (P : String) (xs : List (Option (V .ind))) : Written q (a := .ind) fun x => .atom P (xs.map fun o => o.getD x)
  | app1 {a : Ty} (f : V (Ty.pred1 a)) : Written q fun x => .app1 f x
  | left {a b : Ty} (f : V (Ty.pred2 a b)) (z : V b) : Written q fun x => .app2 f x z
  | right {a b : Ty} (f : V (Ty.pred2 b a)) (z : V b) : Written q fun x => .app2 f z x
  | both {a : Ty} (f : V (Ty.pred2 a a)) : Written q fun x => .app2 f x x
  | arg1 {b : Ty} {k : Nat} (z : V b) : Written q (a := .fn1 b k) fun x => .app1 x z
  | arg2 {b c : Ty} {k : Nat} (z : V b) (w : V c) : Written q (a := .fn2 b c k) fun x => .app2 x z w
  | neg {a : Ty} {ψ : V a → QF V} : Written q ψ → Written q fun x => .neg (ψ x)
  | or {a : Ty} {ψ χ : V a → QF V} : Written q ψ → Written q χ → Written q fun x => .or (ψ x) (χ x)
  | all {a τ : Ty} {φ : V a → V τ → QF V} : q = true → (∀ z, Written q fun x => φ x z) → Written q fun x => .all (φ x)

/-- The same as a function of two variables. The one may be a predicative function applied to the other: φ!x is a
    function of φ!ẑ and x (p. 54). -/
inductive Written2 (q : Bool) : {a b : Ty} → (V a → V b → QF V) → Prop where
  | fst {a b : Ty} {ψ : V a → QF V} : Written q ψ → Written2 q (a := a) (b := b) fun x _ => ψ x
  | snd {a b : Ty} {ψ : V b → QF V} : Written q ψ → Written2 q (a := a) (b := b) fun _ y => ψ y
  | atom (P : String) (xs : V .ind → V .ind → List (V .ind)) : (∀ y, Written q fun x => .atom P (xs x y)) →
      (∀ x, Written q fun y => .atom P (xs x y)) → Written2 q (a := .ind) (b := .ind) fun x y => .atom P (xs x y)
  | app2 {a b : Ty} (f : V (Ty.pred2 a b)) : Written2 q fun x y => .app2 f x y
  | swap {a b : Ty} (f : V (Ty.pred2 b a)) : Written2 q fun x y => .app2 f y x
  | on1 {b : Ty} : Written2 q (a := Ty.pred1 b) (b := b) fun x y => .app1 x y
  | on1' {a : Ty} : Written2 q (a := a) (b := Ty.pred1 a) fun x y => .app1 y x
  | onL {b c : Ty} (w : V c) : Written2 q (a := Ty.pred2 b c) (b := b) fun x y => .app2 x y w
  | onR {b c : Ty} (w : V c) : Written2 q (a := Ty.pred2 c b) (b := b) fun x y => .app2 x w y
  | onB {b : Ty} : Written2 q (a := Ty.pred2 b b) (b := b) fun x y => .app2 x y y
  | onL' {a c : Ty} (w : V c) : Written2 q (a := a) (b := Ty.pred2 a c) fun x y => .app2 y x w
  | onR' {a c : Ty} (w : V c) : Written2 q (a := a) (b := Ty.pred2 c a) fun x y => .app2 y w x
  | onB' {a : Ty} : Written2 q (a := a) (b := Ty.pred2 a a) fun x y => .app2 y x x
  | neg {a b : Ty} {ψ : V a → V b → QF V} : Written2 q ψ → Written2 q fun x y => .neg (ψ x y)
  | or {a b : Ty} {ψ χ : V a → V b → QF V} : Written2 q ψ → Written2 q χ → Written2 q fun x y => .or (ψ x y) (χ x y)
  | all {a b τ : Ty} {φ : V a → V b → V τ → QF V} : q = true →
      (∀ z, Written2 q fun x y => φ x y z) → Written2 q fun x y => .all (φ x y)

/-- A matrix has no apparent variable (p. 169). -/
theorem Written.isMatrix {q : Bool} {ψ : V a → QF V} (h : Written q ψ) (x : V a) : q = false → IsMatrix (ψ x) := by
  induction h with
  | const h => exact h
  | atom _ _ => exact fun _ => .atom
  | app1 _ => exact fun _ => .app1
  | left _ _ => exact fun _ => .app2
  | right _ _ => exact fun _ => .app2
  | both _ => exact fun _ => .app2
  | arg1 _ => exact fun _ => .app1
  | arg2 _ _ => exact fun _ => .app2
  | neg _ ih => exact fun h => .neg (ih x h)
  | or _ _ ih1 ih2 => exact fun h => .or (ih1 x h) (ih2 x h)
  | all hq _ _ => exact fun h => nomatch hq.symm.trans h

/-- With a value assigned to one variable, a matrix is a matrix as a function of the other. -/
theorem Written2.sections {q : Bool} {a b : Ty} {ψ : V a → V b → QF V} (h : Written2 q ψ) :
    (∀ y, Written q fun x => ψ x y) ∧ ∀ x, Written q (ψ x) := by
  induction h with
  | fst h => exact ⟨fun _ => h, fun x => .const (h.isMatrix x)⟩
  | snd h => exact ⟨fun y => .const (h.isMatrix y), fun _ => h⟩
  | atom P xs h1 h2 => exact ⟨h1, h2⟩
  | app2 f => exact ⟨fun y => .left f y, fun x => .right f x⟩
  | swap f => exact ⟨fun y => .right f y, fun x => .left f x⟩
  | on1 => exact ⟨fun y => .arg1 y, fun x => .app1 x⟩
  | on1' => exact ⟨fun y => .app1 y, fun x => .arg1 x⟩
  | onL w => exact ⟨fun y => .arg2 y w, fun x => .left x w⟩
  | onR w => exact ⟨fun y => .arg2 w y, fun x => .right x w⟩
  | onB => exact ⟨fun y => .arg2 y y, fun x => .both x⟩
  | onL' w => exact ⟨fun y => .left y w, fun x => .arg2 x w⟩
  | onR' w => exact ⟨fun y => .right y w, fun x => .arg2 w x⟩
  | onB' => exact ⟨fun y => .both y, fun x => .arg2 x x⟩
  | neg _ ih => exact ⟨fun y => .neg (ih.1 y), fun x => .neg (ih.2 x)⟩
  | or _ _ ih1 ih2 => exact ⟨fun y => .or (ih1.1 y) (ih2.1 y), fun x => .or (ih1.2 x) (ih2.2 x)⟩
  | all hq _ ih => exact ⟨fun y => .all hq fun z => (ih z).1 y, fun x => .all hq fun z => (ih z).2 x⟩

/-- The system has comprehension at least for matrices, at every predicative type: "a function is said to be predicative
    when it is a matrix" (p. 172), with p. 55 on F!(φ!ẑ, x). -/
structure Matrices (S : Sys V) : Prop where
  compr : S.compr = true
  b1 : ∀ {a : Ty} (ψ : V a → QF V), Written false ψ → S.style.adm1 0 ψ
  b2 : ∀ {a b : Ty} (ψ : V a → V b → QF V), Written2 false ψ → S.style.adm2 0 ψ

/-- `x = a`, that is `(φ) : φ!x . ⊃ . φ!a`, is written so. -/
theorem Written.ident {a : Ty} (c : V a) : Written true fun x => ident x c := .all rfl fun φ => .or (.neg (.app1 φ)) (.const nofun)
/-! x in the function that defines a class or a relation -/
theorem Written.iff_right {q : Bool} {a : Ty} {ψ : V a → QF V} (p : QF V) (hp : q = false → IsMatrix p) (h : Written q ψ) :
    Written q fun x => iff p (ψ x) := .neg (.or (.neg (.or (.neg (.const hp)) h)) (.neg (.or (.neg h) (.const hp))))
/-- `f{ẑψ(z, x)}` by ✱20·01, for any context f without x -/
theorem Written.cls {a b : Ty} {ψ : V b → V a → QF V} (h : ∀ z, Written true (ψ z)) (f : V (Ty.pred1 b) → QF V) :
    Written true fun x => cls (fun z => ψ z x) f :=
  .neg (.all rfl fun _ => .neg (.neg (.or (.neg (.all rfl fun z => .iff_right _ nofun (h z))) (.neg (.const nofun)))))
/-- `f{ẑŵψ(z, w, x)}` by ✱21·01 -/
theorem Written.rel {a b c : Ty} {ψ : V b → V c → V a → QF V} (h : ∀ z w, Written true (ψ z w)) (f : V (Ty.pred2 b c) → QF V) :
    Written true fun x => rel (fun z w => ψ z w x) f :=
  .neg (.all rfl fun _ => .neg (.neg (.or (.neg (.all rfl fun z => .all rfl fun w => .iff_right _ nofun (h z w))) (.neg (.const nofun)))))

theorem Built.written {a : Ty} {ψ : V a → QF V} (h : Built false ψ) : Written false ψ := by
  induction h with
  | const _ hm => exact .const hm
  | atom P xs => exact .atom P xs
  | app1 f => exact .app1 f
  | left f z _ => exact .left f z
  | right f z _ => exact .right f z
  | both f => exact .both f
  | arg1 z => exact .arg1 z
  | arg2 z w => exact .arg2 z w
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all hq => cases hq
theorem Built2.written {a b : Ty} {ψ : V a → V b → QF V} (h : Built2 false ψ) : Written2 false ψ := by
  induction h with
  | const _ hm => exact .fst (.const hm)
  | app2 f => exact .app2 f
  | swap f => exact .swap f
  | fst f => exact .fst (.app1 f)
  | snd f => exact .snd (.app1 f)
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all hq => cases hq
/-- So what is proved under `Low false` holds in every system with comprehension for matrices. -/
theorem Matrices.low (hS : Matrices S) : Low false S := ⟨hS.compr, fun ψ h => hS.b1 ψ h.written, fun ψ h => hS.b2 ψ h.written⟩

/-- The style that admits exactly the matrices, at predicative types, and the system with that comprehension and without
    ✱12·1, ✱12·11. -/
def styleMatrices : Style V where
  adm1 k ψ := k = 0 ∧ Written false ψ
  adm2 k ψ := k = 0 ∧ Written2 false ψ
abbrev sysMatrices : Sys V := Sys.predicative styleMatrices
theorem matrices_sys : Matrices (sysMatrices (V := V)) := ⟨rfl, fun _ h => ⟨rfl, h⟩, fun _ h => ⟨rfl, h⟩⟩

theorem rep1_matrix (hS : Matrices S) (ψ : V a → QF V) (h : Written false ψ) : Rep1 S ψ := .compr1 hS.compr ψ (hS.b1 ψ h)
theorem rep2_matrix (hS : Matrices S) (ψ : V a → V b → QF V) (h : Written2 false ψ) : Rep2 S ψ :=
  .compr2 hS.compr ψ (hS.b2 ψ h)

/-- `⊢ : x = y . ⊃ . ψx ≡ ψy` for every ψ written with predicative function variables, with apparent variables of any
    type: ✱13·12 there, and so ✱13·101, with comprehension for matrices and no axiom of reducibility. By parts: x stands
    in ψx only in matrices, and an identity carries over each. For x an individual these ψ include (φ) . F!(φ!û, x) and
    (∃φ) . F!(φ!û, x), F! standing for matrices. PM reduces every non-predicative function of x to these two forms on
    p. 56, where F! may have apparent variables. -/
theorem iff_written (hS : Matrices S) {ψ : V a → QF V} (h : Written true ψ) (x y : V a) :
    QThm S (imp (ident x y) (iff (ψ x) (ψ y))) := by
  have at1 {a : Ty} {ψ : V a → QF V} (h : Written false ψ) (x y : V a) : QThm S (imp (ident x y) (iff (ψ x) (ψ y))) :=
    iff_of_imp (mono_rep ψ (rep1_matrix hS ψ h) x y) (mono_rep_neg ψ (rep1_matrix hS _ h.neg) x y)
  induction h with
  | @const _ p _ => exact QThm.mp (QL.t4_2 p) (QL.t2_02 _ _)
  | atom P xs => exact at1 (.atom P xs) x y
  | app1 f => exact at1 (.app1 f) x y
  | left f z => exact at1 (.left f z) x y
  | right f z => exact at1 (.right f z) x y
  | both f => exact at1 (.both f) x y
  | arg1 z => exact at1 (.arg1 z) x y
  | arg2 z w => exact at1 (.arg2 z w) x y
  | neg _ ih => exact impIff_neg (ih x y)
  | or _ _ ih1 ih2 => exact impIff_or (ih1 x y) (ih2 x y)
  | all _ _ ih => exact impIff_all fun z => ih z x y
theorem mono_written (hS : Matrices S) {ψ : V a → QF V} (h : Written true ψ) (x y : V a) :
    QThm S (imp (ident x y) (imp (ψ x) (ψ y))) := qsyl (iff_written hS h x y) (QL.t3_26 _ _)
theorem mono_written' (hS : Matrices S) {ψ : V a → QF V} (h : Written true ψ) (x y : V a) :
    QThm S (imp (ident x y) (imp (ψ y) (ψ x))) := qsyl (iff_written hS h x y) (QL.t3_27 _ _)
end WithoutRed
end PM

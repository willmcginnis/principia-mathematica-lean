import PM.WithoutRed.Entries
import PM.WithoutRed.Supplied
import PM.WithoutRed.Symbols
/-!
  Structures in which some relations between classes and relations are there and others are not, where comprehension is granted for matrices
  only (docs/REDUCIBILITY_MAP_RELATIONS.md).

  By ✱21·08 a proposition about D, ᗡ, C, F, R⃗, R⃖, R_∈, sg or gs says first that the relation is given: that some φ!(α̂, R̂) has the values of
  its defining function. In the structure of PM/WithoutRed/Entries.lean none of them is given, and many propositions hold there because neither
  side does. To see what fails with matrices alone, one needs structures in which one of them is given and another is not.

  Here every function of individuals is predicative, whatever its values. Of the functions of classes, of relations and of classes of
  relations, those are predicative that are in the end the same: for some n, they have one value for all that is far out to the degree n. What is
  far out is chosen for each structure (`Far`): the classes {m}, m ≥ n, and Λ, for example. Then `α = Λ` is no predicative function of α, since
  it is true of Λ and false of {m}, and `x ∈ α` is one, for every x, since x is no member of {m} for m > x. A function of two arguments has to
  be in the end the same in each of them, the other being fixed, and in both together. What is written without apparent variables from functions
  of this kind is of this kind (`written_local`, `written2_local`), if what is far out is so for each individual (`Fit`); so the theorems of a
  system with comprehension for matrices are true in the structure, whatever functions of individuals the system grants (`sound`).

  The proof is constructive, and "for some n" stands under a double negation throughout, as truth does in a `PStruct`.
-/
namespace PM
namespace WithoutRed
open QF
namespace Far

/-! ## Truth up to double negation -/
/-- P and Q are false together. -/
def Eqv (P Q : Prop) : Prop := ¬ P ↔ ¬ Q
theorem Eqv.refl (P : Prop) : Eqv P P := Iff.rfl
theorem Eqv.symm {P Q : Prop} (h : Eqv P Q) : Eqv Q P := Iff.symm h
theorem Eqv.trans {P Q R : Prop} (h : Eqv P Q) (k : Eqv Q R) : Eqv P R := Iff.trans h k
theorem Eqv.of {P Q : Prop} (h : P ↔ Q) : Eqv P Q := not_congr h
theorem Eqv.neg {P Q : Prop} (h : Eqv P Q) : Eqv (¬ P) (¬ Q) := not_congr h
theorem Eqv.and {P Q R T : Prop} (h : Eqv P Q) (k : Eqv R T) : Eqv (P ∧ R) (Q ∧ T) :=
  ⟨fun c a => (not_congr h).mpr (fun n => n a.1) fun p => (not_congr k).mpr (fun n => n a.2) fun r => c ⟨p, r⟩,
   fun c a => (not_congr h).mp (fun n => n a.1) fun p => (not_congr k).mp (fun n => n a.2) fun r => c ⟨p, r⟩⟩
theorem Eqv.nn {P Q : Prop} (h : Eqv P Q) : ¬¬ P ↔ ¬¬ Q := not_congr h
/-- `iff_congr`, which in Lean's library uses an axiom -/
theorem iff_both {P Q R T : Prop} (h : P ↔ Q) (k : R ↔ T) : (P ↔ R) ↔ (Q ↔ T) := ⟨fun e => h.symm.trans (e.trans k), fun e => h.trans (e.trans k.symm)⟩
theorem Eqv.of_nn {P Q : Prop} (h : ¬¬ P ↔ ¬¬ Q) : Eqv P Q :=
  ⟨fun c q => h.mpr (fun n => n q) c, fun c p => h.mp (fun n => n p) c⟩

/-! ## In the end the same -/
/-- g has one value for what is the same, and one for all that is far enough out. -/
structure Local1 {T : Type} (same : T → T → Prop) (far : Nat → T → Prop) (g : T → Prop) : Prop where
  ext : ∀ {x x'}, same x x' → Eqv (g x) (g x')
  far : ¬¬ ∃ n, ∀ x x', far n x → far n x' → Eqv (g x) (g x')
/-- The same for two arguments: in each, the other being fixed, and in both together. -/
structure Local2 {T U : Type} (same : T → T → Prop) (far : Nat → T → Prop) (same' : U → U → Prop) (far' : Nat → U → Prop)
    (g : T → U → Prop) : Prop where
  ext : ∀ {x x' y y'}, same x x' → same' y y' → Eqv (g x y) (g x' y')
  left : ∀ y, ¬¬ ∃ n, ∀ x x', far n x → far n x' → Eqv (g x y) (g x' y)
  right : ∀ x, ¬¬ ∃ n, ∀ y y', far' n y → far' n y' → Eqv (g x y) (g x y')
  both : ¬¬ ∃ n, ∀ x x' y y', far n x → far n x' → far' n y → far' n y' → Eqv (g x y) (g x' y')
section
variable {T U : Type} {same : T → T → Prop} {far : Nat → T → Prop} {same' : U → U → Prop} {far' : Nat → U → Prop}
theorem Local1.congr {g h : T → Prop} (k : Local1 same far g) (e : ∀ x, Eqv (g x) (h x)) : Local1 same far h :=
  ⟨fun s => (e _).symm.trans ((k.ext s).trans (e _)),
   fun c => k.far fun ⟨n, k⟩ => c ⟨n, fun x x' hx hx' => (e x).symm.trans ((k x x' hx hx').trans (e x'))⟩⟩
theorem Local1.const (P : Prop) : Local1 same far fun _ => P := ⟨fun _ => Eqv.refl P, fun c => c ⟨0, fun _ _ _ _ => Eqv.refl P⟩⟩
theorem Local1.neg {g : T → Prop} (k : Local1 same far g) : Local1 same far fun x => ¬ g x :=
  ⟨fun s => (k.ext s).neg, fun c => k.far fun ⟨n, k⟩ => c ⟨n, fun x x' hx hx' => (k x x' hx hx').neg⟩⟩
theorem Local2.congr {g h : T → U → Prop} (k : Local2 same far same' far' g) (e : ∀ x y, Eqv (g x y) (h x y)) : Local2 same far same' far' h :=
  ⟨fun s s' => (e _ _).symm.trans ((k.ext s s').trans (e _ _)),
   fun y c => k.left y fun ⟨n, k⟩ => c ⟨n, fun x x' hx hx' => (e x y).symm.trans ((k x x' hx hx').trans (e x' y))⟩,
   fun x c => k.right x fun ⟨n, k⟩ => c ⟨n, fun y y' hy hy' => (e x y).symm.trans ((k y y' hy hy').trans (e x y'))⟩,
   fun c => k.both fun ⟨n, k⟩ => c ⟨n, fun x x' y y' hx hx' hy hy' => (e x y).symm.trans ((k x x' y y' hx hx' hy hy').trans (e x' y'))⟩⟩
theorem Local2.neg {g : T → U → Prop} (k : Local2 same far same' far' g) : Local2 same far same' far' fun x y => ¬ g x y :=
  ⟨fun s s' => (k.ext s s').neg, fun y c => k.left y fun ⟨n, k⟩ => c ⟨n, fun x x' hx hx' => (k x x' hx hx').neg⟩,
   fun x c => k.right x fun ⟨n, k⟩ => c ⟨n, fun y y' hy hy' => (k y y' hy hy').neg⟩,
   fun c => k.both fun ⟨n, k⟩ => c ⟨n, fun x x' y y' hx hx' hy hy' => (k x x' y y' hx hx' hy hy').neg⟩⟩
theorem Local2.swap {g : T → U → Prop} (k : Local2 same far same' far' g) : Local2 same' far' same far fun y x => g x y :=
  ⟨fun s s' => k.ext s' s, k.right, k.left, fun c => k.both fun ⟨n, k⟩ => c ⟨n, fun y y' x x' hy hy' hx hx' => k x x' y y' hx hx' hy hy'⟩⟩
/-- What depends on the first argument alone -/
theorem Local1.fst {g : T → Prop} (k : Local1 same far g) : Local2 same far same' far' fun x _ => g x :=
  ⟨fun s _ => k.ext s, fun _ => k.far, fun _ c => c ⟨0, fun _ _ _ _ => Eqv.refl _⟩, fun c => k.far fun ⟨n, k⟩ => c ⟨n, fun x x' _ _ hx hx' _ _ => k x x' hx hx'⟩⟩
theorem Local1.snd {g : U → Prop} (k : Local1 same' far' g) : Local2 same far same' far' fun _ y => g y := k.fst.swap
end
/-- what holds from some degree on, and what holds from some other on, hold together from one on -/
theorem both_ends {P Q : Nat → Prop} (hP : ∀ {m n}, n ≤ m → P n → P m) (hQ : ∀ {m n}, n ≤ m → Q n → Q m) (h : ¬¬ ∃ n, P n) (k : ¬¬ ∃ n, Q n) :
    ¬¬ ∃ n, P n ∧ Q n := fun c => h fun ⟨n, h⟩ => k fun ⟨m, k⟩ => c ⟨n + m, hP (Nat.le_add_right n m) h, hQ (Nat.le_add_left m n) k⟩
/-- Degrees go down: what is far out to a degree is so to any lower one. -/
def Down {T : Type} (far : Nat → T → Prop) : Prop := ∀ m n x, n ≤ m → far m x → far n x
section
variable {T U : Type} {same : T → T → Prop} {far : Nat → T → Prop} {same' : U → U → Prop} {far' : Nat → U → Prop} (hd : Down far) (hd' : Down far')
include hd
theorem Local1.and {g h : T → Prop} (k : Local1 same far g) (l : Local1 same far h) : Local1 same far fun x => g x ∧ h x :=
  ⟨fun s => (k.ext s).and (l.ext s), fun c => both_ends (fun e k x x' hx hx' => k x x' (hd _ _ _ e hx) (hd _ _ _ e hx'))
    (fun e k x x' hx hx' => k x x' (hd _ _ _ e hx) (hd _ _ _ e hx')) k.far l.far fun ⟨n, k, l⟩ => c ⟨n, fun x x' hx hx' => (k x x' hx hx').and (l x x' hx hx')⟩⟩
include hd'
theorem Local2.and {g h : T → U → Prop} (k : Local2 same far same' far' g) (l : Local2 same far same' far' h) :
    Local2 same far same' far' fun x y => g x y ∧ h x y :=
  ⟨fun s s' => (k.ext s s').and (l.ext s s'),
   fun y c => both_ends (fun e k x x' hx hx' => k x x' (hd _ _ _ e hx) (hd _ _ _ e hx')) (fun e k x x' hx hx' => k x x' (hd _ _ _ e hx) (hd _ _ _ e hx')) (k.left y) (l.left y)
     fun ⟨n, k, l⟩ => c ⟨n, fun x x' hx hx' => (k x x' hx hx').and (l x x' hx hx')⟩,
   fun x c => both_ends (fun e k y y' hy hy' => k y y' (hd' _ _ _ e hy) (hd' _ _ _ e hy')) (fun e k y y' hy hy' => k y y' (hd' _ _ _ e hy) (hd' _ _ _ e hy')) (k.right x) (l.right x)
     fun ⟨n, k, l⟩ => c ⟨n, fun y y' hy hy' => (k y y' hy hy').and (l y y' hy hy')⟩,
   fun c => both_ends (fun e k x x' y y' hx hx' hy hy' => k x x' y y' (hd _ _ _ e hx) (hd _ _ _ e hx') (hd' _ _ _ e hy) (hd' _ _ _ e hy'))
     (fun e k x x' y y' hx hx' hy hy' => k x x' y y' (hd _ _ _ e hx) (hd _ _ _ e hx') (hd' _ _ _ e hy) (hd' _ _ _ e hy')) k.both l.both
     fun ⟨n, k, l⟩ => c ⟨n, fun x x' y y' hx hx' hy hy' => (k x x' y y' hx hx' hy hy').and (l x x' y y' hx hx' hy hy')⟩⟩
end

/-! ## The structure -/
/-- the values of a type, all functions being there; an individual is a number -/
def Full : Ty → Type
  | .ind => Nat
  | .fn1 a _ => Full a → Prop
  | .fn2 a b _ => Full a → Full b → Prop
-- No injectivity lemmas are generated: none is used, and Lean's would use an axiom.
set_option genInjectivity false in
/-- which of them are taken, and when two of these are the same for a function of them -/
structure Side (T : Type) where
  ok : T → Prop
  same : T → T → Prop
/-- For each type, what is far out in it, to the degree n. -/
abbrev Out := (a : Ty) → Nat → Full a → Prop
def side (F : Out) : (a : Ty) → Side (Full a)
  | .ind => ⟨fun _ => True, Eq⟩
  | .fn1 a k => ⟨fun f => k = 0 → Local1 (T := { x // (side F a).ok x }) (fun x x' => (side F a).same x.1 x'.1) (fun n x => F a n x.1) fun x => f x.1,
      fun f g => ∀ x : { x // (side F a).ok x }, Eqv (f x.1) (g x.1)⟩
  | .fn2 a b k => ⟨fun f => k = 0 → Local2 (T := { x // (side F a).ok x }) (U := { y // (side F b).ok y }) (fun x x' => (side F a).same x.1 x'.1)
        (fun n x => F a n x.1) (fun y y' => (side F b).same y.1 y'.1) (fun n y => F b n y.1) fun x y => f x.1 y.1,
      fun f g => ∀ (x : { x // (side F a).ok x }) (y : { y // (side F b).ok y }), Eqv (f x.1 y.1) (g x.1 y.1)⟩
def struct (F : Out) : PStruct := ⟨fun a => { x : Full a // (side F a).ok x }, fun f x => f.1 x.1, fun f x y => f.1 x.1 y.1⟩
abbrev den (F : Out) : Ty → Type := (struct F).den
variable {F : Out} {a b : Ty}
def Same (x y : den F a) : Prop := (side F a).same x.1 y.1
def Beyond (n : Nat) (x : den F a) : Prop := F a n x.1
theorem same_refl : {a : Ty} → (x : den F a) → Same x x
  | .ind, _ => rfl
  | .fn1 _ _, _ => fun _ => Eqv.refl _
  | .fn2 _ _ _, _ => fun _ _ => Eqv.refl _
theorem ok1 (f : den F (Ty.pred1 a)) : Local1 (Same (F := F)) (Beyond (a := a)) fun x => f.1 x.1 := f.2 rfl
theorem ok2 (f : den F (Ty.pred2 a b)) : Local2 (Same (F := F)) (Beyond (a := a)) (Same (F := F)) (Beyond (a := b)) fun x y => f.1 x.1 y.1 := f.2 rfl
/-- What is far out is so for individuals and does not mix: no individual is, a function of higher than predicative type is not; for each argument, all
    functions far enough out have one value; and no function is far out together with a possible argument of it. -/
structure Fit (F : Out) : Prop where
  ind : ∀ n x, ¬ F .ind n x
  down : ∀ a, Down (F a)
  pred1 : ∀ {a k n f}, ¬ F (.fn1 a (k + 1)) n f
  pred2 : ∀ {a b k n f}, ¬ F (.fn2 a b (k + 1)) n f
  at1 : ∀ {a} (z : den F a), ¬¬ ∃ n, ∀ f f', F (Ty.pred1 a) n f → F (Ty.pred1 a) n f' → Eqv (f z.1) (f' z.1)
  at2 : ∀ {a b} (z : den F a) (w : den F b), ¬¬ ∃ n, ∀ f f', F (Ty.pred2 a b) n f → F (Ty.pred2 a b) n f' → Eqv (f z.1 w.1) (f' z.1 w.1)
  apart1 : ∀ {a n f x}, F (Ty.pred1 a) n f → ¬ F a n x
  apart2 : ∀ {a b n f x}, F (Ty.pred2 a b) n f → ¬ F a n x
  apart2' : ∀ {a b n f y}, F (Ty.pred2 a b) n f → ¬ F b n y
/-- Every function of individuals is one that is in the end the same. -/
theorem local_ind (hF : Fit F) (g : den F .ind → Prop) : Local1 (Same (F := F)) (Beyond (a := .ind)) g :=
  ⟨fun {x x'} h => (Subtype.ext h : x = x') ▸ Eqv.refl _, fun c => c ⟨0, fun _ _ h => (hF.ind _ _ h).elim⟩⟩
theorem local_ind2 (hF : Fit F) (g : den F .ind → den F .ind → Prop) :
    Local2 (Same (F := F)) (Beyond (a := .ind)) (Same (F := F)) (Beyond (a := .ind)) g :=
  ⟨fun {x x' y y'} h k => (Subtype.ext h : x = x') ▸ (Subtype.ext k : y = y') ▸ Eqv.refl _, fun _ c => c ⟨0, fun _ _ h => (hF.ind _ _ h).elim⟩,
   fun _ c => c ⟨0, fun _ _ h => (hF.ind _ _ h).elim⟩, fun c => c ⟨0, fun _ _ _ _ h => (hF.ind _ _ h).elim⟩⟩
/-- the function of the structure with the values of g -/
theorem lam1 {k : Nat} (g : den F a → Prop) (h : k = 0 → Local1 (Same (F := F)) (Beyond (a := a)) g) : ∃ f : den F (.fn1 a k), ∀ x, g x ↔ f.1 x.1 :=
  have e (x : den F a) : g x ↔ ∃ h : (side F a).ok x.1, g ⟨x.1, h⟩ := ⟨fun k => ⟨x.2, k⟩, fun ⟨_, k⟩ => k⟩
  ⟨⟨fun x => ∃ h : (side F a).ok x, g ⟨x, h⟩, fun hk => (h hk).congr fun x => Eqv.of (e x)⟩, e⟩
theorem lam2 {k : Nat} (g : den F a → den F b → Prop) (h : k = 0 → Local2 (Same (F := F)) (Beyond (a := a)) (Same (F := F)) (Beyond (a := b)) g) :
    ∃ f : den F (.fn2 a b k), ∀ x y, g x y ↔ f.1 x.1 y.1 :=
  have e (x : den F a) (y : den F b) : g x y ↔ ∃ (h : (side F a).ok x.1) (k : (side F b).ok y.1), g ⟨x.1, h⟩ ⟨y.1, k⟩ := ⟨fun k => ⟨x.2, y.2, k⟩, fun ⟨_, _, k⟩ => k⟩
  ⟨⟨fun x y => ∃ (h : (side F a).ok x) (k : (side F b).ok y), g ⟨x, h⟩ ⟨y, k⟩, fun hk => (h hk).congr fun x y => Eqv.of (e x y)⟩, e⟩

/-! ## Matrices do not tell apart what is far out -/
section
variable (hF : Fit F)
include hF
theorem at1_local : (k : Nat) → (z : den F a) → Local1 (Same (F := F)) (Beyond (a := .fn1 a k)) fun f => f.1 z.1
  | 0, z => ⟨fun h => h z, fun c => hF.at1 z fun ⟨n, h⟩ => c ⟨n, fun f f' => h f.1 f'.1⟩⟩
  | _ + 1, z => ⟨fun h => h z, fun c => c ⟨0, fun _ _ h => (hF.pred1 h).elim⟩⟩
theorem at2_local : (k : Nat) → (z : den F a) → (w : den F b) → Local1 (Same (F := F)) (Beyond (a := .fn2 a b k)) fun f => f.1 z.1 w.1
  | 0, z, w => ⟨fun h => h z w, fun c => hF.at2 z w fun ⟨n, h⟩ => c ⟨n, fun f f' => h f.1 f'.1⟩⟩
  | _ + 1, z, w => ⟨fun h => h z w, fun c => c ⟨0, fun _ _ h => (hF.pred2 h).elim⟩⟩
/-- φ!x as a function of φ and x -/
theorem on1_local : Local2 (Same (F := F)) (Beyond (a := Ty.pred1 b)) (Same (F := F)) (Beyond (a := b)) fun f y => f.1 y.1 :=
  ⟨fun {_ f' y _} h k => (h y).trans ((ok1 f').ext k), fun y => (at1_local hF 0 y).far, fun f => (ok1 f).far, fun c => c ⟨0, fun _ _ _ _ h _ k => (hF.apart1 h k).elim⟩⟩
theorem onL_local (w : den F b) : Local2 (Same (F := F)) (Beyond (a := Ty.pred2 a b)) (Same (F := F)) (Beyond (a := a)) fun f y => f.1 y.1 w.1 :=
  ⟨fun {_ f' y _} h k => (h y w).trans ((ok2 f').ext k (same_refl w)), fun y => (at2_local hF 0 y w).far, fun f => (ok2 f).left w,
   fun c => c ⟨0, fun _ _ _ _ h _ k => (hF.apart2 h k).elim⟩⟩
theorem onR_local (w : den F a) : Local2 (Same (F := F)) (Beyond (a := Ty.pred2 a b)) (Same (F := F)) (Beyond (a := b)) fun f y => f.1 w.1 y.1 :=
  ⟨fun {_ f' y _} h k => (h w y).trans ((ok2 f').ext (same_refl w) k), fun y => (at2_local hF 0 w y).far, fun f => (ok2 f).right w,
   fun c => c ⟨0, fun _ _ _ _ h _ k => (hF.apart2' h k).elim⟩⟩
theorem onB_local : Local2 (Same (F := F)) (Beyond (a := Ty.pred2 b b)) (Same (F := F)) (Beyond (a := b)) fun f y => f.1 y.1 y.1 :=
  ⟨fun {_ f' y _} h k => (h y y).trans ((ok2 f').ext k k), fun y => (at2_local hF 0 y y).far,
   fun f c => (ok2 f).both fun ⟨n, h⟩ => c ⟨n, fun y y' hy hy' => h y y' y y' hy hy' hy hy'⟩, fun c => c ⟨0, fun _ _ _ _ h _ k => (hF.apart2 h k).elim⟩⟩
theorem down (a : Ty) : Down (Beyond (F := F) (a := a)) := fun m n x => hF.down a m n x.1
theorem written_local {ψ : den F a → QF (den F)} (h : Written false ψ) : Local1 (Same (F := F)) (Beyond (a := a)) fun x => (struct F).holds (ψ x) := by
  induction h with
  | const p => exact .const _
  | atom _ _ => exact .const False
  | app1 f => exact (ok1 f).neg.neg
  | left f z => exact ⟨fun h => ((ok2 f).ext h (same_refl z)).neg.neg, fun c => (ok2 f).left z fun ⟨n, k⟩ => c ⟨n, fun x x' h h' => (k x x' h h').neg.neg⟩⟩
  | right f z => exact ⟨fun h => ((ok2 f).ext (same_refl z) h).neg.neg, fun c => (ok2 f).right z fun ⟨n, k⟩ => c ⟨n, fun x x' h h' => (k x x' h h').neg.neg⟩⟩
  | both f => exact ⟨fun h => ((ok2 f).ext h h).neg.neg, fun c => (ok2 f).both fun ⟨n, k⟩ => c ⟨n, fun x x' h h' => (k x x' x x' h h' h h').neg.neg⟩⟩
  | @arg1 _ k z => exact (at1_local hF k z).neg.neg
  | @arg2 _ _ k z w => exact (at2_local hF k z w).neg.neg
  | neg _ ih => exact ih.neg
  | @or a _ _ _ _ ih1 ih2 => exact ((ih1.neg).and (down hF a) ih2.neg).neg
  | all hq => cases hq
theorem written2_local {ψ : den F a → den F b → QF (den F)} (h : Written2 false ψ) :
    Local2 (Same (F := F)) (Beyond (a := a)) (Same (F := F)) (Beyond (a := b)) fun x y => (struct F).holds (ψ x y) := by
  induction h with
  | fst h => exact (written_local hF h).fst
  | snd h => exact (written_local hF h).snd
  | atom _ _ _ _ => exact (Local1.const False).fst
  | app2 f => exact (ok2 f).neg.neg
  | swap f => exact (ok2 f).swap.neg.neg
  | on1 => exact (on1_local hF).neg.neg
  | on1' => exact (on1_local hF).swap.neg.neg
  | onL w => exact (onL_local hF w).neg.neg
  | onR w => exact (onR_local hF w).neg.neg
  | onB => exact (onB_local hF).neg.neg
  | onL' w => exact (onL_local hF w).swap.neg.neg
  | onR' w => exact (onR_local hF w).swap.neg.neg
  | onB' => exact (onB_local hF).swap.neg.neg
  | neg _ ih => exact ih.neg
  | @or a b _ _ _ _ ih1 ih2 => exact ((ih1.neg).and (down hF a) (down hF b) ih2.neg).neg
  | all hq => cases hq
/-- The theorems of a system with comprehension for matrices, whatever functions of individuals it grants besides, are true in the structure. -/
theorem sound {S : Sys (den F)} (hS : MatricesOnly S) {p : QF (den F)} (h : QThm S p) : (struct F).holds p := by
  have st {p : QF (den F)} {P : Prop} (h : (struct F).holds p ↔ P) : (struct F).holds p ↔ ¬¬ P :=
    ⟨fun k c => c (h.mp k), fun k => (struct F).stable p fun c => k fun k => c (h.mpr k)⟩
  refine (struct F).sound hS.red (fun hc {a k} ψ hψ => ?_) (fun hc {a b k} ψ hψ => ?_) h
  · have ⟨f, h⟩ := lam1 (F := F) (a := a) (k := k) (fun x => (struct F).holds (ψ x)) (fun hk => by
      subst hk
      exact (ind_or a).elim (fun e => by subst e; exact local_ind hF _) fun ha => written_local hF (hS.one hc ha ψ hψ))
    exact ⟨f, fun x => st (h x)⟩
  · have ⟨f, h⟩ := lam2 (F := F) (a := a) (b := b) (k := k) (fun x y => (struct F).holds (ψ x y)) (fun hk => by
      subst hk
      have w (hab : a = .ind → b = .ind → False) := written2_local hF (hS.two hc hab ψ hψ)
      exact (ind_or a).elim (fun e => (ind_or b).elim (fun e' => by subst e; subst e'; exact local_ind2 hF _) fun hb => w fun _ => hb) fun ha => w fun e => (ha e).elim)
    exact ⟨f, fun x y => st (h x y)⟩
end

/-! ## What the symbols for classes and relations come to there -/
section
open PStruct
open Arg (Sym)
abbrev I : Arg := .ind .ind
abbrev K : Arg := .cls I
abbrev L : Arg := .rel I I
abbrev holds : QF (den F) → Prop := (struct F).holds
variable {k l : Arg}
theorem val1_of (h : ∀ {θ χ : den F k.ty}, Given (M := struct F) k (Arg.app k θ) χ → Same θ χ) (φ : den F (Ty.pred1 k.ty)) (θ : den F k.ty) :
    holds (Arg.app (.cls k) φ (Arg.app k θ)) ↔ ¬¬ φ.1 θ.1 :=
  (holds_el k (Arg.app k θ) _).trans ⟨fun c n => c fun ⟨_, g, e⟩ => e ((not_congr' ((ok1 φ).ext (h g))).mp n), fun e c => c ⟨θ, given_app k θ, e⟩⟩
where not_congr' {P Q : Prop} (h : Eqv P Q) : ¬ P ↔ ¬ Q := h
theorem val2_of (h : ∀ {θ χ : den F k.ty}, Given (M := struct F) k (Arg.app k θ) χ → Same θ χ)
    (h' : ∀ {θ χ : den F l.ty}, Given (M := struct F) l (Arg.app l θ) χ → Same θ χ) (φ : den F (Ty.pred2 k.ty l.ty)) (θ : den F k.ty) (η : den F l.ty) :
    holds (Arg.app (.rel k l) φ (Arg.app k θ) (Arg.app l η)) ↔ ¬¬ φ.1 θ.1 η.1 :=
  (holds_el k (Arg.app k θ) _).trans ⟨fun c n => c fun ⟨_, g, e⟩ => (holds_el l (Arg.app l η) _).mp e fun ⟨_, g', e⟩ =>
      e ((show ¬ _ ↔ ¬ _ from (ok2 φ).ext (h g) (h' g')).mp n),
    fun e c => c ⟨θ, given_app k θ, (holds_el l (Arg.app l η) _).mpr fun c => c ⟨η, given_app l η, e⟩⟩⟩
/-- What a function gives, the same function gives, and one with the same values. -/
theorem same_of_given : (k : Arg) → {θ χ : den F k.ty} → Given (M := struct F) k (Arg.app k θ) χ → Same θ χ
  | .ind _, _, _, h => (show _ = _ from h) ▸ same_refl _
  | .cls k, θ, χ, h => fun ζ => Eqv.of_nn ((val1_of (same_of_given k) θ ζ).symm.trans ((h ζ).trans (val1_of (same_of_given k) χ ζ)))
  | .rel k l, θ, χ, h => fun ζ ξ => Eqv.of_nn ((val2_of (same_of_given k) (same_of_given l) θ ζ ξ).symm.trans
      ((h ζ ξ).trans (val2_of (same_of_given k) (same_of_given l) χ ζ ξ)))
theorem val1 (φ : den F (Ty.pred1 k.ty)) (θ : den F k.ty) : holds (Arg.app (.cls k) φ (Arg.app k θ)) ↔ ¬¬ φ.1 θ.1 := val1_of (same_of_given k) φ θ
theorem val2 (φ : den F (Ty.pred2 k.ty l.ty)) (θ : den F k.ty) (η : den F l.ty) :
    holds (Arg.app (.rel k l) φ (Arg.app k θ) (Arg.app l η)) ↔ ¬¬ φ.1 θ.1 η.1 := val2_of (same_of_given k) (same_of_given l) φ θ η
/-- φ gives α if it has the values of α. -/
theorem given1 {α : Sym (den F) (.cls k)} {φ : den F (Ty.pred1 k.ty)} : Given (M := struct F) (.cls k) α φ ↔ ∀ θ, holds (α (Arg.app k θ)) ↔ ¬¬ φ.1 θ.1 :=
  forall_congr' fun θ => ⟨fun h => h.trans (val1 φ θ), fun h => h.trans (val1 φ θ).symm⟩
theorem given2 {R : Sym (den F) (.rel k l)} {φ : den F (Ty.pred2 k.ty l.ty)} :
    Given (M := struct F) (.rel k l) R φ ↔ ∀ θ η, holds (R (Arg.app k θ) (Arg.app l η)) ↔ ¬¬ φ.1 θ.1 η.1 :=
  forall_congr' fun θ => forall_congr' fun η => ⟨fun h => h.trans (val2 φ θ η), fun h => h.trans (val2 φ θ η).symm⟩
/-! Given and not given -/
theorem there1 {α : Sym (den F) (.cls k)} : (¬¬ ∃ φ, Given (M := struct F) (.cls k) α φ) ↔
    ¬¬ Local1 (Same (F := F)) (Beyond (a := k.ty)) fun θ => holds (α (Arg.app k θ)) :=
  ⟨fun h c => h fun ⟨φ, h⟩ => c ((ok1 φ).neg.neg.congr fun θ => Eqv.of ((given1.mp h θ).symm)),
   fun h c => h fun h => have ⟨φ, e⟩ := lam1 (k := 0) (fun θ => holds (α (Arg.app k θ))) fun _ => h
     c ⟨φ, given1.mpr fun θ => ⟨fun h n => n ((e θ).mp h), fun h => (struct F).stable _ fun n => h fun h => n ((e θ).mpr h)⟩⟩⟩
theorem there2 {R : Sym (den F) (.rel k l)} : (¬¬ ∃ φ, Given (M := struct F) (.rel k l) R φ) ↔
    ¬¬ Local2 (Same (F := F)) (Beyond (a := k.ty)) (Same (F := F)) (Beyond (a := l.ty)) fun θ η => holds (R (Arg.app k θ) (Arg.app l η)) :=
  ⟨fun h c => h fun ⟨φ, h⟩ => c ((ok2 φ).neg.neg.congr fun θ η => Eqv.of ((given2.mp h θ η).symm)),
   fun h c => h fun h => have ⟨φ, e⟩ := lam2 (k := 0) (fun θ η => holds (R (Arg.app k θ) (Arg.app l η))) fun _ => h
     c ⟨φ, given2.mpr fun θ η => ⟨fun h n => n ((e θ η).mp h), fun h => (struct F).stable _ fun n => h fun h => n ((e θ η).mpr h)⟩⟩⟩
section
variable (hF : Fit F)
include hF
theorem T_true : holds (F := F) T := sound hF matricesOnly_built T_thm
/-- X is given by some predicative function, as `(∃φ) : … : T` says by ✱20·08 and ✱21·08. -/
theorem el_T (X : Sym (den F) k) : holds (Arg.el k X fun _ => T) ↔ ¬¬ ∃ φ, Given (M := struct F) k X φ :=
  (holds_el k X _).trans (not_congr (not_congr ⟨fun ⟨φ, h, _⟩ => ⟨φ, h⟩, fun ⟨φ, h⟩ => ⟨φ, h, T_true hF⟩⟩))
/-- x = y, for functions, says that they have the same values. -/
theorem ident1 {φ θ : den F (Ty.pred1 a)} (h : holds (ident φ θ)) : Same φ θ := fun ζ => by
  have ⟨f, e⟩ := lam1 (k := 0) (fun χ : den F (Ty.pred1 a) => ¬¬ χ.1 ζ.1) fun _ => (at1_local hF 0 ζ).neg.neg
  have ⟨g, e'⟩ := lam1 (k := 0) (fun χ : den F (Ty.pred1 a) => ¬ χ.1 ζ.1) fun _ => (at1_local hF 0 ζ).neg
  exact ⟨fun c p => (struct F).holds_imp.mp (h g) (fun n => n ((e' φ).mp c)) fun q => (e' θ).mpr q p,
    fun c p => (struct F).holds_imp.mp (h f) (fun n => n ((e φ).mp fun n => n p)) fun q => (e θ).mpr q c⟩
theorem ident2 {φ θ : den F (Ty.pred2 a b)} (h : holds (ident φ θ)) : Same φ θ := fun ζ ξ => by
  have ⟨f, e⟩ := lam1 (k := 0) (fun χ : den F (Ty.pred2 a b) => ¬¬ χ.1 ζ.1 ξ.1) fun _ => (at2_local hF 0 ζ ξ).neg.neg
  have ⟨g, e'⟩ := lam1 (k := 0) (fun χ : den F (Ty.pred2 a b) => ¬ χ.1 ζ.1 ξ.1) fun _ => (at2_local hF 0 ζ ξ).neg
  exact ⟨fun c p => (struct F).holds_imp.mp (h g) (fun n => n ((e' φ).mp c)) fun q => (e' θ).mpr q p,
    fun c p => (struct F).holds_imp.mp (h f) (fun n => n ((e φ).mp fun n => n p)) fun q => (e θ).mpr q c⟩
theorem ident_self {τ : Ty} (φ : den F τ) : holds (ident φ φ) := sound hF matricesOnly_built (q13_15 φ)
/-- φ!ẑ = Y says that φ! gives Y. -/
theorem eq1 (φ : den F (Ty.pred1 k.ty)) (Y : Sym (den F) (.cls k)) :
    holds (symEq (k := .cls k) (Arg.app (.cls k) φ) Y) ↔ ∀ θ, holds (Y (Arg.app k θ)) ↔ ¬¬ φ.1 θ.1 :=
  (holds_el (.cls k) _ _).trans ⟨fun h θ => ⟨fun y c => h fun ⟨_, g, h⟩ => (holds_el (.cls k) Y _).mp h fun ⟨_, g', h⟩ =>
        (given1.mp g' θ).mp y ((show ¬ _ ↔ ¬ _ from (same_of_given (.cls k) g θ).trans (ident1 hF h θ)).mp c),
      fun p => (struct F).stable _ fun c => h fun ⟨_, g, h⟩ => (holds_el (.cls k) Y _).mp h fun ⟨_, g', h⟩ =>
        c ((given1.mp g' θ).mpr (((same_of_given (.cls k) g θ).trans (ident1 hF h θ)).nn.mp p))⟩,
    fun h c => c ⟨φ, given_app (.cls k) φ, (holds_el (.cls k) Y _).mpr fun c => c ⟨φ, given1.mpr h, ident_self hF φ⟩⟩⟩
theorem eq2 (φ : den F (Ty.pred2 k.ty l.ty)) (Y : Sym (den F) (.rel k l)) :
    holds (symEq (k := .rel k l) (Arg.app (.rel k l) φ) Y) ↔ ∀ θ η, holds (Y (Arg.app k θ) (Arg.app l η)) ↔ ¬¬ φ.1 θ.1 η.1 :=
  (holds_el (.rel k l) _ _).trans ⟨fun h θ η => ⟨fun y c => h fun ⟨_, g, h⟩ => (holds_el (.rel k l) Y _).mp h fun ⟨_, g', h⟩ =>
        (given2.mp g' θ η).mp y ((show ¬ _ ↔ ¬ _ from (same_of_given (.rel k l) g θ η).trans (ident2 hF h θ η)).mp c),
      fun p => (struct F).stable _ fun c => h fun ⟨_, g, h⟩ => (holds_el (.rel k l) Y _).mp h fun ⟨_, g', h⟩ =>
        c ((given2.mp g' θ η).mpr (((same_of_given (.rel k l) g θ η).trans (ident2 hF h θ η)).nn.mp p))⟩,
    fun h c => c ⟨φ, given_app (.rel k l) φ, (holds_el (.rel k l) Y _).mpr fun c => c ⟨φ, given2.mpr h, ident_self hF φ⟩⟩⟩
end
theorem mem1 (φ : den F (Ty.pred1 k.ty)) (θ : den F k.ty) : holds (symMem (Arg.app k θ) (Arg.app (.cls k) φ)) ↔ ¬¬ φ.1 θ.1 :=
  (mem_of_given (given_app (.cls k) φ) (given_app k θ)).trans (val1 φ θ)
theorem rel2 (φ : den F (Ty.pred2 k.ty l.ty)) (θ : den F k.ty) (η : den F l.ty) :
    holds (symHolds (Arg.app k θ) (Arg.app (.rel k l) φ) (Arg.app l η)) ↔ ¬¬ φ.1 θ.1 η.1 :=
  (rel_of_given (given_app (.rel k l) φ) (given_app k θ) (given_app l η)).trans (val2 φ θ η)
/-- p is no theorem of S, if facts of the structure contradict it by the rules and with comprehension for matrices. -/
theorem refute (hF : Fit F) {S : Sys (den F)} (hS : MatricesOnly S) {e p : QF (den F)} (h : QThm (sysBuilt false) (imp e (.neg p))) (he : holds e)
    (hp : QThm S p) : False := (struct F).holds_imp.mp (sound hF matricesOnly_built h) he (sound hF hS hp)
end
end Far
end WithoutRed
end PM

import PM.WithoutRed.Far
import PM.WithoutRed.FromFacts
import PM.WithoutRed.Domain
import PM.WithoutRed.Contexts
/-!
  Structures in which a class or a relation of individuals is left out, where predicative functions of individuals are matrices
  (docs/REDUCIBILITY_MAP_RELATIONS.md).

  A product `R | S` and an image `R‘‘β` are formed with an apparent variable, `(∃y) . xRy . ySz` and `(∃y) . y ∈ β . xRy`. If predicative functions of
  individuals are matrices, neither need be given when R, S and β are; and most of what ✱34 and ✱37 say is false of a product or an image that is not.

  A structure of this kind is given by a choice (`Choice`): which functions of one individual are predicative, and which of two. The choice has to be closed
  under what a matrix can do (`Fit`): negation and conjunction, a function of one individual taken as one of two, the two arguments exchanged, one argument
  assigned, and both arguments made the same. Every function of classes and of relations is there. Then all theorems of a system are true in
  the structure, if its predicative functions of individuals are matrices (`MatrixIndividuals`), whatever functions of functions it grants (`sound`). In particular D, ᗡ, C and
  R_∈ are given (`D_true`, …), so that what fails there fails for want of a class or a relation of individuals alone. If the choice contains every function of one
  individual, it is enough that the functions of two are matrices (`sound_pairs`).

  A second structure from the same choice (m = true; the first has m = false) has fewer functions of functions. A function of a class α of individuals is there
  if it is built by negation and conjunction from the propositions `x ∈ α`, for some individuals x, or has the values of such a function (`Settled`); so with relations,
  and with two of these for arguments. A function of α and an individual z may be built from `z ∈ α` and from chosen functions of z besides. A matrix is of this kind, and
  it depends on the membership of finitely many individuals only. So a statement F!{x̂φ(x, y)}, F! being a matrix, comes to a matrix as a function of y, and
  F!(x̂φ(x, y), z) to one as a function of y and z (`mc_good`), and the theorems of a system are true in this structure also if it grants such statements as
  functions of individuals, functions of functions being matrices (`sound_contexts`). Here D, ᗡ, C and R_∈ are not given.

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
/-- g is built by negation and conjunction from some of the functions `val i`, or has the values of a function so built. -/
inductive Settled {T ι : Type} (val : ι → T → Prop) : (T → Prop) → Prop where
  | const (P : Prop) : Settled val fun _ => P
  | val (i : ι) : Settled val (val i)
  | neg {g : T → Prop} : Settled val g → Settled val fun t => ¬ g t
  | and {g g' : T → Prop} : Settled val g → Settled val g' → Settled val fun t => g t ∧ g' t
  | congr {g g' : T → Prop} : (∀ t, Eqv (g t) (g' t)) → Settled val g → Settled val g'
/-- a is the type of individuals. -/
inductive IsInd (I : Type) : (a : Ty) → (I → Full I a) → Prop where
  | mk : IsInd I .ind fun x => x
theorem IsInd.eq {I : Type} {a : Ty} {e : I → Full I a} : IsInd I a e → a = .ind
  | .mk => rfl
/-- a is the type of the classes of individuals, `val x` being whether x is a member, or of the relations between them, `val (x, y)` being whether x has the
    relation to y. -/
inductive Values (I : Type) : (a : Ty) → (ι : Type) → (ι → Full I a → Prop) → Prop where
  | cls : Values I (Ty.pred1 .ind) I fun x χ => χ x
  | rel : Values I (Ty.pred2 .ind .ind) (I × I) fun p ρ => ρ p.1 p.2
/-- The same with a further individual z: x and y may each be z (`none`). -/
inductive ValuesAt (I : Type) : (a : Ty) → (ι : Type) → (ι → I → Full I a → Prop) → Prop where
  | cls : ValuesAt I (Ty.pred1 .ind) (Option I) fun x z χ => χ (x.getD z)
  | rel : ValuesAt I (Ty.pred2 .ind .ind) (Option I × Option I) fun p z ρ => ρ (p.1.getD z) (p.2.getD z)
/-- a is the type of individuals, p being the individual itself. -/
inductive IsPt (I : Type) : (a : Ty) → (Full I a → I) → Prop where
  | mk : IsPt I .ind fun x => x
/-- what a function of a class or a relation x and of an individual z is built from: the values of x, also at z, and the chosen functions of z -/
def valAt {C : Choice} {T ι : Type} {A : Type} (val : ι → C.I → A → Prop) (x : T → A) (z : T → C.I) : ι ⊕ { χ // C.one χ } → T → Prop
  | .inl i, t => val i (z t) (x t)
  | .inr χ, t => χ.1 (z t)
section
variable (m : Bool) (C : Choice) {a b : Ty} {okA : Full C.I a → Prop} {okB : Full C.I b → Prop}
/-- which functions of one argument are predicative: those of an individual that are chosen; and, if m, those of a class or of a relation of individuals that are
    built from its values. Of other arguments all are. -/
def One (g : { x // okA x } → Prop) : Prop :=
  (∀ e, IsInd C.I a e → ∀ h : ∀ x, okA (e x), C.one fun x => g ⟨e x, h x⟩) ∧
  (m = true → ∀ ι val, Values C.I a ι val → Settled (fun (i : ι) (x : { x // okA x }) => val i x.1) g)
/-- the same for two arguments together; and for a class or a relation and an individual -/
structure Two (g : { x // okA x } → { y // okB y } → Prop) : Prop where
  ind : ∀ e e', IsInd C.I a e → IsInd C.I b e' → ∀ (h : ∀ x, okA (e x)) (h' : ∀ y, okB (e' y)), C.two fun x y => g ⟨e x, h x⟩ ⟨e' y, h' y⟩
  fns : m = true → ∀ ι val ι' val', Values C.I a ι val → Values C.I b ι' val' →
    Settled (T := { x // okA x } × { y // okB y }) (fun i : ι ⊕ ι' => i.elim (fun i p => val i p.1.1) fun i p => val' i p.2.1) fun p => g p.1 p.2
  left : m = true → ∀ ι val p, ValuesAt C.I a ι val → IsPt C.I b p →
    Settled (T := { x // okA x } × { y // okB y }) (valAt (C := C) val (fun t => t.1.1) fun t => p t.2.1) fun t => g t.1 t.2
  right : m = true → ∀ ι val p, IsPt C.I a p → ValuesAt C.I b ι val →
    Settled (T := { x // okA x } × { y // okB y }) (valAt (C := C) val (fun t => t.2.1) fun t => p t.1.1) fun t => g t.1 t.2
end
/-- which functions are there: of two arguments, those that are predicative of both together, and of each when the other is assigned -/
def ok (m : Bool) (C : Choice) : (a : Ty) → Full C.I a → Prop
  | .ind, _ => True
  | .fn1 a k, χ => k = 0 → One m C fun x : { x // ok m C a x } => χ x.1
  | .fn2 a b k, ρ => k = 0 → Two m C (fun (x : { x // ok m C a x }) (y : { y // ok m C b y }) => ρ x.1 y.1) ∧
      (∀ y : { y // ok m C b y }, One m C fun x : { x // ok m C a x } => ρ x.1 y.1) ∧ ∀ x : { x // ok m C a x }, One m C fun y : { y // ok m C b y } => ρ x.1 y.1
/-- the two structures of a choice -/
def struct (m : Bool) (C : Choice) : PStruct := ⟨fun a => { x : Full C.I a // ok m C a x }, fun f x => f.1 x.1, fun f x y => f.1 x.1 y.1⟩
abbrev den (m : Bool) (C : Choice) : Ty → Type := (struct m C).den
variable {m : Bool} {C : Choice} {a b : Ty}
abbrev holds : QF (den m C) → Prop := (struct m C).holds
/-- an individual -/
def pt (x : C.I) : den m C .ind := ⟨x, trivial⟩

/-! ## Matrices stay within the choice -/
section
variable {T ι : Type} {val : ι → T → Prop} {g g' : T → Prop}
/-- What is settled by these values is the same where they are. -/
theorem Settled.same (h : Settled val g) {t t' : T} (k : ∀ i, Eqv (val i t) (val i t')) : Eqv (g t) (g t') := by
  induction h with
  | const _ => exact Eqv.refl _
  | val i => exact k i
  | neg _ ih => exact ih.neg
  | and _ _ ih ih' => exact ih.and ih'
  | congr e _ ih => exact (e t).symm.trans (ih.trans (e t'))
theorem Settled.comap {T' ι' : Type} {val' : ι' → T' → Prop} (f : T' → T) (h : Settled val g) (k : ∀ i, Settled val' fun t => val i (f t)) :
    Settled val' fun t => g (f t) := by
  induction h with
  | const P => exact .const P
  | val i => exact k i
  | neg _ ih => exact ih.neg
  | and _ _ ih ih' => exact ih.and ih'
  | congr e _ ih => exact ih.congr fun t => e (f t)
end
section
variable (hF : Fit C)
theorem One.any (ha : a ≠ .ind) (g : den false C a → Prop) : One false C g := ⟨fun _ e => (ha e.eq).elim, fun h => nomatch h⟩
theorem Two.any (h : a = .ind → b = .ind → False) (g : den false C a → den false C b → Prop) : Two false C g :=
  ⟨fun _ _ e e' => (h e.eq e'.eq).elim, fun h => (nomatch h), fun h => (nomatch h), fun h => nomatch h⟩
theorem one_of {g : den m C .ind → Prop} (h : C.one fun x => g (pt x)) : One m C g := ⟨fun _ e _ => (match e with | .mk => h), fun _ _ _ e => nomatch e⟩
theorem one_to {g : den m C .ind → Prop} (h : One m C g) : C.one fun x => g (pt x) := h.1 _ .mk fun _ => trivial
theorem two_of {g : den m C .ind → den m C .ind → Prop} (h : C.two fun x y => g (pt x) (pt y)) : Two m C g :=
  ⟨fun _ _ e e' _ _ => (match e, e' with | .mk, .mk => h), fun _ _ _ _ _ e => (nomatch e), fun _ _ _ _ e => (nomatch e), fun _ _ _ _ _ e => nomatch e⟩
theorem two_to {g : den m C .ind → den m C .ind → Prop} (h : Two m C g) : C.two fun x y => g (pt x) (pt y) := h.ind _ _ .mk .mk (fun _ => trivial) fun _ => trivial
theorem one_fn (f : den m C (Ty.pred1 a)) : One m C fun x : den m C a => f.1 x.1 := f.2 rfl
theorem two_fn (f : den m C (Ty.pred2 a b)) : Two m C fun (x : den m C a) (y : den m C b) => f.1 x.1 y.1 := (f.2 rfl).1
theorem one_left (f : den m C (Ty.pred2 a b)) (z : den m C b) : One m C fun x : den m C a => f.1 x.1 z.1 := (f.2 rfl).2.1 z
theorem one_right (f : den m C (Ty.pred2 b a)) (z : den m C b) : One m C fun x : den m C a => f.1 z.1 x.1 := (f.2 rfl).2.2 z
include hF
theorem One.congr {g g' : den m C a → Prop} (h : ∀ x, Eqv (g x) (g' x)) (k : One m C g) : One m C g' :=
  ⟨fun e i o => hF.congr1 (fun _ => h _) (k.1 e i o), fun hm _ _ v => (k.2 hm _ _ v).congr h⟩
theorem One.const (P : Prop) : One m C fun _ : den m C a => P := ⟨fun _ _ _ => hF.const P, fun _ _ _ _ => .const P⟩
theorem One.neg {g : den m C a → Prop} (k : One m C g) : One m C fun x => ¬ g x := ⟨fun e i o => hF.neg1 (k.1 e i o), fun hm _ _ v => (k.2 hm _ _ v).neg⟩
theorem One.and {g g' : den m C a → Prop} (k : One m C g) (k' : One m C g') : One m C fun x => g x ∧ g' x :=
  ⟨fun e i o => hF.and1 (k.1 e i o) (k'.1 e i o), fun hm _ _ v => (k.2 hm _ _ v).and (k'.2 hm _ _ v)⟩
theorem Two.congr {g g' : den m C a → den m C b → Prop} (h : ∀ x y, Eqv (g x y) (g' x y)) (k : Two m C g) : Two m C g' :=
  ⟨fun e e' i i' o o' => hF.congr2 (fun _ _ => h _ _) (k.ind e e' i i' o o'), fun hm _ _ _ _ v v' => (k.fns hm _ _ _ _ v v').congr fun p => h p.1 p.2,
   fun hm _ _ _ v e => (k.left hm _ _ _ v e).congr fun p => h p.1 p.2, fun hm _ _ _ e v => (k.right hm _ _ _ e v).congr fun p => h p.1 p.2⟩
theorem Two.neg {g : den m C a → den m C b → Prop} (k : Two m C g) : Two m C fun x y => ¬ g x y :=
  ⟨fun e e' i i' o o' => hF.neg2 (k.ind e e' i i' o o'), fun hm _ _ _ _ v v' => (k.fns hm _ _ _ _ v v').neg, fun hm _ _ _ v e => (k.left hm _ _ _ v e).neg,
   fun hm _ _ _ e v => (k.right hm _ _ _ e v).neg⟩
theorem Two.and {g g' : den m C a → den m C b → Prop} (k : Two m C g) (k' : Two m C g') : Two m C fun x y => g x y ∧ g' x y :=
  ⟨fun e e' i i' o o' => hF.and2 (k.ind e e' i i' o o') (k'.ind e e' i i' o o'), fun hm _ _ _ _ v v' => (k.fns hm _ _ _ _ v v').and (k'.fns hm _ _ _ _ v v'),
   fun hm _ _ _ v e => (k.left hm _ _ _ v e).and (k'.left hm _ _ _ v e), fun hm _ _ _ e v => (k.right hm _ _ _ e v).and (k'.right hm _ _ _ e v)⟩
theorem Two.swap {g : den m C a → den m C b → Prop} (k : Two m C g) : Two m C fun y x => g x y :=
  ⟨fun e e' i i' o o' => hF.swap (k.ind e' e i' i o' o), fun hm _ _ _ _ v v' =>
    (k.fns hm _ _ _ _ v' v).comap (fun p : den m C b × den m C a => (p.2, p.1)) fun | .inl i => .val (Sum.inr i) | .inr i => .val (Sum.inl i),
   fun hm _ _ _ v e => (k.right hm _ _ _ e v).comap (fun p : den m C b × den m C a => (p.2, p.1)) fun | .inl i => .val (Sum.inl i) | .inr i => .val (Sum.inr i),
   fun hm _ _ _ e v => (k.left hm _ _ _ v e).comap (fun p : den m C b × den m C a => (p.2, p.1)) fun | .inl i => .val (Sum.inl i) | .inr i => .val (Sum.inr i)⟩
theorem One.fst {g : den m C a → Prop} (k : One m C g) : Two m C fun (x : den m C a) (_ : den m C b) => g x :=
  ⟨fun e _ i _ o _ => hF.fst (k.1 e i o), fun hm _ _ _ _ v _ => (k.2 hm _ _ v).comap (fun p : den m C a × den m C b => p.1) fun i => .val (Sum.inl i),
   fun hm _ _ _ v _ => (by
    cases v with
    | cls => exact (k.2 hm _ _ .cls).comap (fun p : den m C (Ty.pred1 .ind) × den m C b => p.1) fun i => .val (Sum.inl (some i))
    | rel => exact (k.2 hm _ _ .rel).comap (fun p : den m C (Ty.pred2 .ind .ind) × den m C b => p.1) fun i => .val (Sum.inl (some i.1, some i.2))),
   fun _ _ _ _ e _ => (by cases e; exact .val (Sum.inr (⟨fun x => g (pt x), one_to k⟩ : { χ // C.one χ })))⟩
theorem one_both (f : den m C (Ty.pred2 a a)) : One m C fun x : den m C a => f.1 x.1 x.1 :=
  ⟨fun e i o => hF.both ((two_fn f).ind e e i i o o), fun hm _ _ v =>
    ((two_fn f).fns hm _ _ _ _ v v).comap (fun x : den m C a => (x, x)) fun | .inl i => .val i | .inr i => .val i⟩
theorem written_one {ψ : den m C a → QF (den m C)} (h : Written false ψ) : One m C fun x => holds (ψ x) := by
  induction h with
  | const p => exact .const hF _
  | atom _ _ => exact .const hF False
  | app1 f => exact ((one_fn f).neg hF).neg hF
  | left f z => exact ((one_left f z).neg hF).neg hF
  | right f z => exact ((one_right f z).neg hF).neg hF
  | both f => exact ((one_both hF f).neg hF).neg hF
  | arg1 z => exact ⟨fun _ e => (nomatch e), fun _ _ _ v => by cases v; exact (Settled.val z.1).neg.neg⟩
  | arg2 z w => exact ⟨fun _ e => (nomatch e), fun _ _ _ v => by cases v; exact (Settled.val (z.1, w.1)).neg.neg⟩
  | neg _ ih => exact ih.neg hF
  | or _ _ ih1 ih2 => exact ((ih1.neg hF).and hF (ih2.neg hF)).neg hF
  | all hq => cases hq
theorem written_two {ψ : den m C a → den m C b → QF (den m C)} (h : Written2 false ψ) : Two m C fun x y => holds (ψ x y) := by
  -- a function applied to one of its arguments is not one of two individuals, nor of two functions of individuals; if it is one of a class or a relation and an
  -- individual, it is one of the values from which these are built
  have on1 {b : Ty} : Two m C fun (f : den m C (Ty.pred1 b)) (x : den m C b) => f.1 x.1 :=
    ⟨fun _ _ e => (nomatch e), fun _ _ _ _ _ v v' => (by cases v; cases v'), fun _ _ _ _ v e => (by cases v; cases e; exact .val (Sum.inl none)), fun _ _ _ _ e => nomatch e⟩
  have onL {b c : Ty} (w : den m C c) : Two m C fun (f : den m C (Ty.pred2 b c)) (x : den m C b) => f.1 x.1 w.1 :=
    ⟨fun _ _ e => (nomatch e), fun _ _ _ _ _ v v' => (by cases v; cases v'), fun _ _ _ _ v e => (by cases v; cases e; exact .val (Sum.inl (none, some w.1))),
     fun _ _ _ _ e => nomatch e⟩
  have onR {b c : Ty} (w : den m C b) : Two m C fun (f : den m C (Ty.pred2 b c)) (x : den m C c) => f.1 w.1 x.1 :=
    ⟨fun _ _ e => (nomatch e), fun _ _ _ _ _ v v' => (by cases v; cases v'), fun _ _ _ _ v e => (by cases v; cases e; exact .val (Sum.inl (some w.1, none))),
     fun _ _ _ _ e => nomatch e⟩
  have onB {b : Ty} : Two m C fun (f : den m C (Ty.pred2 b b)) (x : den m C b) => f.1 x.1 x.1 :=
    ⟨fun _ _ e => (nomatch e), fun _ _ _ _ _ v v' => (by cases v; cases v'), fun _ _ _ _ v e => (by cases v; cases e; exact .val (Sum.inl (none, none))),
     fun _ _ _ _ e => nomatch e⟩
  induction h with
  | fst h => exact (written_one hF h).fst hF
  | snd h => exact ((written_one hF h).fst hF).swap hF
  | atom _ _ _ _ => exact (One.const hF False).fst hF
  | app2 f => exact ((two_fn f).neg hF).neg hF
  | swap f => exact (((two_fn f).swap hF).neg hF).neg hF
  | on1 => exact (on1.neg hF).neg hF
  | on1' => exact ((on1.neg hF).neg hF).swap hF
  | onL w => exact ((onL w).neg hF).neg hF
  | onR w => exact ((onR w).neg hF).neg hF
  | onB => exact (onB.neg hF).neg hF
  | onL' w => exact (((onL w).neg hF).neg hF).swap hF
  | onR' w => exact (((onR w).neg hF).neg hF).swap hF
  | onB' => exact ((onB.neg hF).neg hF).swap hF
  | neg _ ih => exact ih.neg hF
  | or _ _ ih1 ih2 => exact ((ih1.neg hF).and hF (ih2.neg hF)).neg hF
  | all hq => cases hq

/-! ## Statements about a class or a relation -/
omit hF in
/-- places for k individuals filled with x, with y, and with given individuals -/
def Filled {k : Nat} (s : C.I → C.I → Vec (den m C) k) : Prop :=
  ∀ i : Pos k, (∀ x y, i.get (s x y) = pt x) ∨ (∀ x y, i.get (s x y) = pt y) ∨ ∃ z, ∀ x y, i.get (s x y) = z
omit hF in
/-- What P says of x and y, when they and given individuals are put for its places, is one of the functions chosen, whichever individuals are given. -/
def Good {k : Nat} (P : Vec (den m C) k → Prop) : Prop := ∀ s : C.I → C.I → Vec (den m C) k, Filled s → C.two fun x y => P (s x y)
omit hF in
theorem Filled.cons {k : Nat} {s : C.I → C.I → Vec (den m C) k} {t : C.I → C.I → den m C .ind} (h : Filled s)
    (h' : (∀ x y, t x y = pt x) ∨ (∀ x y, t x y = pt y) ∨ ∃ z, ∀ x y, t x y = z) : Filled (k := k + 1) fun x y => (t x y, s x y) := fun
  | none => h'
  | some i => h i
omit hF in
/-- a place or a fixed individual, when the places are filled -/
theorem Filled.view {k : Nat} {s : C.I → C.I → Vec (den m C) k} (hs : Filled s) {X : Vec (den m C) k → den m C .ind} (h : ViewV (den m C) k X) :
    (∀ x y, X (s x y) = pt x) ∨ (∀ x y, X (s x y) = pt y) ∨ ∃ z, ∀ x y, X (s x y) = z := match h with
  | .const c => .inr (.inr ⟨c, fun _ _ => rfl⟩)
  | .pos i => hs i
/-- A chosen function of one individual, or of two, is such a function of places and fixed individuals. -/
theorem good_one {k : Nat} {g : den m C .ind → Prop} (h : C.one fun x => g (pt x)) {X : Vec (den m C) k → den m C .ind} (hX : ViewV (den m C) k X) :
    Good fun v => g (X v) := fun _ hs =>
  have to {z w : den m C .ind} (e : z = w) : Eqv (g w) (g z) := e ▸ Eqv.refl _
  (hs.view hX).elim (fun e => hF.congr2 (fun x y => to (e x y)) (hF.fst h)) fun hs =>
    hs.elim (fun e => hF.congr2 (fun x y => to (e x y)) (hF.swap (hF.fst h))) fun ⟨_, e⟩ => hF.congr2 (fun x y => to (e x y)) (hF.fst (hF.const _))
theorem good_two {k : Nat} {g : den m C .ind → den m C .ind → Prop} (h : C.two fun x y => g (pt x) (pt y)) {X Y : Vec (den m C) k → den m C .ind}
    (hX : ViewV (den m C) k X) (hY : ViewV (den m C) k Y) : Good fun v => g (X v) (Y v) := fun _ hs =>
  have to {z w z' w' : den m C .ind} (e : z = z') (e' : w = w') : Eqv (g z' w') (g z w) := e ▸ e' ▸ Eqv.refl _
  have l (z : den m C .ind) : C.one fun x => g (pt x) z := hF.left h z.1
  have r (z : den m C .ind) : C.one fun y => g z (pt y) := hF.left (hF.swap h) z.1
  have b := hF.both h
  match hs.view hX, hs.view hY with
  | .inl e, .inl e' => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.fst b)
  | .inl e, .inr (.inl e') => hF.congr2 (fun x y => to (e x y) (e' x y)) h
  | .inl e, .inr (.inr ⟨z, e'⟩) => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.fst (l z))
  | .inr (.inl e), .inl e' => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.swap h)
  | .inr (.inl e), .inr (.inl e') => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.swap (hF.fst b))
  | .inr (.inl e), .inr (.inr ⟨z, e'⟩) => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.swap (hF.fst (l z)))
  | .inr (.inr ⟨z, e⟩), .inl e' => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.fst (r z))
  | .inr (.inr ⟨z, e⟩), .inr (.inl e') => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.swap (hF.fst (r z)))
  | .inr (.inr ⟨z, e⟩), .inr (.inr ⟨w, e'⟩) => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.fst (hF.const (g z w)))
theorem Good.congr {k : Nat} {P Q : Vec (den m C) k → Prop} (h : ∀ v, Eqv (P v) (Q v)) (p : Good P) : Good Q := fun s hs => hF.congr2 (fun x y => h (s x y)) (p s hs)
theorem Good.neg {k : Nat} {P : Vec (den m C) k → Prop} (p : Good P) : Good fun v => ¬ P v := fun s hs => hF.neg2 (p s hs)
theorem Good.and {k : Nat} {P Q : Vec (den m C) k → Prop} (p : Good P) (q : Good Q) : Good fun v => P v ∧ Q v := fun s hs => hF.and2 (p s hs) (q s hs)
theorem good_const {k : Nat} (P : Prop) : Good fun _ : Vec (den m C) k => P := fun _ _ => hF.fst (hF.const P)
/-- What is settled by values of θ, for θ depending on the places, is so chosen if these values are. -/
theorem Settled.good {k : Nat} {T ι : Type} {val : ι → T → Prop} {g : T → Prop} (h : Settled val g) (θ : Vec (den m C) k → T) (p : ∀ i, Good fun v => val i (θ v)) :
    Good fun v => g (θ v) := by
  induction h with
  | const P => exact good_const hF P
  | val i => exact p i
  | neg _ ih => exact ih.neg hF
  | and _ _ ih ih' => exact ih.and hF ih'
  | congr e _ ih => exact ih.congr hF fun v => e (θ v)
omit hF in
theorem filled_const {k : Nat} (v : Vec (den m C) k) : Filled fun _ _ => v := fun i => .inr (.inr ⟨i.get v, fun _ _ => rfl⟩)
omit hF in
/-- with places or fixed individuals for the first place, and for the first two -/
theorem Good.at1 {k : Nat} {P : Vec (den m C) (k + 1) → Prop} (p : Good P) {X : Vec (den m C) k → den m C .ind} (hX : ViewV (den m C) k X) :
    Good fun v => P (X v, v) := fun s hs => p (fun x y => (X (s x y), s x y)) (hs.cons (hs.view hX))
omit hF in
theorem Good.at2 {k : Nat} {P : Vec (den m C) (k + 2) → Prop} (p : Good P) {X Y : Vec (den m C) k → den m C .ind} (hX : ViewV (den m C) k X)
    (hY : ViewV (den m C) k Y) : Good fun v => P (X v, Y v, v) := fun s hs => p (fun x y => (X (s x y), Y (s x y), s x y)) ((hs.cons (hs.view hY)).cons (hs.view hX))
omit hF in
theorem vals_cls (g : den true C (Ty.pred1 .ind) → Prop) (h : One true C g) : Settled (fun (x : C.I) (χ : den true C (Ty.pred1 .ind)) => χ.1 x) g := h.2 rfl _ _ .cls
omit hF in
theorem vals_rel (g : den true C (Ty.pred2 .ind .ind) → Prop) (h : One true C g) :
    Settled (fun (p : C.I × C.I) (ρ : den true C (Ty.pred2 .ind .ind)) => ρ.1 p.1 p.2) g := h.2 rfl _ _ .rel
/-- The class x̂φ(x, v), and the relation x̂ŷφ(x, y, v), are there. -/
def clsAt {k : Nat} {φ : Vec (den true C) (k + 1) → QF (den true C)} (h : Good fun v => holds (φ v)) (v : Vec (den true C) k) : den true C (Ty.pred1 .ind) :=
  ⟨fun z : C.I => holds (φ (pt z, v)), fun _ => one_of (hF.both (h (fun x _ => (pt x, v)) ((filled_const v).cons (.inl fun _ _ => rfl))))⟩
def relAt {k : Nat} {φ : Vec (den true C) (k + 2) → QF (den true C)} (h : Good fun v => holds (φ v)) (v : Vec (den true C) k) : den true C (Ty.pred2 .ind .ind) :=
  have two : C.two fun z w => holds (φ (pt z, pt w, v)) :=
    h (fun x y => (pt x, pt y, v)) (((filled_const v).cons (t := fun _ y => pt y) (.inr (.inl fun _ _ => rfl))).cons (.inl fun _ _ => rfl))
  ⟨fun z w : C.I => holds (φ (pt z, pt w, v)), fun _ => ⟨two_of two, fun w => one_of (hF.left two w.1), fun z => one_of (hF.left (hF.swap two) z.1)⟩⟩
omit hF in
/-- F{α} comes to Fθ, if θ gives α, and F is predicative. -/
theorem holds_cls {F : den true C (Ty.pred1 .ind) → QF (den true C)} (h : One true C fun χ => holds (F χ)) {P : den true C .ind → QF (den true C)}
    (θ : den true C (Ty.pred1 .ind)) (e : ∀ x, holds (P x) ↔ ¬¬ θ.1 x.1) : holds (cls P F) ↔ holds (F θ) := by
  refine ⟨fun k => (struct true C).stable _ fun c => (struct true C).holds_ex.mp k fun ⟨χ, k⟩ => ?_, fun k => PStruct.ex_is θ (PStruct.and_is (fun x => (struct true C).holds_iff.mpr (e x).symm) k)⟩
  have ⟨k1, k2⟩ := (struct true C).holds_and.mp k
  exact ((vals_cls _ h).same (t := χ) (t' := θ) fun x => Eqv.of_nn (((struct true C).holds_iff.mp (k1 (pt x))).trans (e _))).mpr c k2
omit hF in
theorem holds_rel {F : den true C (Ty.pred2 .ind .ind) → QF (den true C)} (h : One true C fun χ => holds (F χ)) {P : den true C .ind → den true C .ind → QF (den true C)}
    (θ : den true C (Ty.pred2 .ind .ind)) (e : ∀ x y, holds (P x y) ↔ ¬¬ θ.1 x.1 y.1) : holds (rel P F) ↔ holds (F θ) := by
  refine ⟨fun k => (struct true C).stable _ fun c => (struct true C).holds_ex.mp k fun ⟨χ, k⟩ => ?_, fun k => PStruct.ex_is θ (PStruct.and_is (fun x y => (struct true C).holds_iff.mpr (e x y).symm) k)⟩
  have ⟨k1, k2⟩ := (struct true C).holds_and.mp k
  exact ((vals_rel _ h).same (t := χ) (t' := θ) fun p => Eqv.of_nn (((struct true C).holds_iff.mp (k1 (pt p.1) (pt p.2))).trans (e _ _))).mpr c k2
section
variable {k : Nat}
omit hF in
/-- The formulas that define A are good. -/
abbrev Cls1 {a : Ty} (A : Shape (den true C) k a) : Prop := ∀ φ, A.Cls φ → Good fun v => holds (φ v)
omit hF in
abbrev Rel1 {a : Ty} (A : Shape (den true C) k a) : Prop := ∀ φ, A.Rel φ → Good fun v => holds (φ v)
/-- What an argument stands for, as a function of the places, -/
def value : {a : Ty} → (A : Shape (den true C) k a) → Cls1 A → Rel1 A → Vec (den true C) k → den true C a
  | _, .term X _, _, _ => X
  | _, .cls φ, h, _ => clsAt hF (h φ rfl)
  | _, .rel φ, _, h => relAt hF (h φ rfl)
  | _, .fixed c, _, _ => fun _ => c
/-- g{A} comes to g of that, if g is predicative. -/
theorem put_value : {a : Ty} → (A : Shape (den true C) k a) → (a1 : Cls1 A) → (a2 : Rel1 A) → {g : den true C a → QF (den true C)} → One true C (fun x => holds (g x)) →
    (v : Vec (den true C) k) → (holds (A.put g v) ↔ holds (g (value hF A a1 a2 v)))
  | _, .term _ _, _, _, _, _, _ => Iff.rfl
  | _, .cls φ, a1, _, _, h, v => holds_cls h (P := fun z => φ (z, v)) (clsAt hF (a1 φ rfl) v) fun _ => ⟨fun k c => c k, (struct true C).stable _⟩
  | _, .rel φ, _, a2, _, h, v => holds_rel h (P := fun z w => φ (z, w, v)) (relAt hF (a2 φ rfl) v) fun _ _ => ⟨fun k c => c k, (struct true C).stable _⟩
  | _, .fixed _, _, _, _, _, _ => Iff.rfl
omit hF in
/-- `none` stands for the individual that is the other argument. -/
theorem point {Y : Vec (den true C) k → den true C .ind} (h : ViewV (den true C) k Y) : (i : Option C.I) → ViewV (den true C) k (b := .ind) fun v => pt (i.getD (Y v).1)
  | none => h
  | some z => .const (pt z)
/-- A predicative function of what A stands for is chosen, as a function of the places; -/
theorem one_value : {a : Ty} → (A : Shape (den true C) k a) → (a1 : Cls1 A) → (a2 : Rel1 A) → {g : den true C a → Prop} → One true C g →
    Good fun v => g (value hF A a1 a2 v)
  | _, .term _ hX, _, _, _, h => good_one hF (one_to h) hX
  | _, .cls φ, a1, _, _, h => (vals_cls _ h).good hF (clsAt hF (a1 φ rfl)) fun z => (a1 φ rfl).at1 (.const (pt z))
  | _, .rel φ, _, a2, _, h => (vals_rel _ h).good hF (relAt hF (a2 φ rfl)) fun p => (a2 φ rfl).at2 (.const (pt p.1)) (.const (pt p.2))
  | _, .fixed c, _, _, g, _ => good_const hF (g c)
/-- and one of what A and B stand for. -/
theorem two_value : {a b : Ty} → (A : Shape (den true C) k a) → (a1 : Cls1 A) → (a2 : Rel1 A) → (B : Shape (den true C) k b) → (b1 : Cls1 B) → (b2 : Rel1 B) →
    {g : den true C a → den true C b → Prop} → Two true C g → (∀ y, One true C fun x => g x y) → (∀ x, One true C (g x)) →
    Good fun v => g (value hF A a1 a2 v) (value hF B b1 b2 v)
  | _, _, .fixed c, _, _, B, b1, b2, _, _, _, r => one_value hF B b1 b2 (r c)
  | _, _, .term X hX, a1, a2, .fixed c, _, _, _, _, l, _ => one_value hF (.term X hX) a1 a2 (l c)
  | _, _, .cls φ, a1, a2, .fixed c, _, _, _, _, l, _ => one_value hF (.cls φ) a1 a2 (l c)
  | _, _, .rel φ, a1, a2, .fixed c, _, _, _, _, l, _ => one_value hF (.rel φ) a1 a2 (l c)
  | _, _, .term _ hX, _, _, .term _ hY, _, _, _, h, _, _ => good_two hF (two_to h) hX hY
  | _, _, .cls φ, a1, _, .cls χ, b1, _, _, h, _, _ =>
    (h.fns rfl _ _ _ _ .cls .cls).good hF (fun v => (clsAt hF (a1 φ rfl) v, clsAt hF (b1 χ rfl) v)) fun
      | .inl z => (a1 φ rfl).at1 (.const (pt z))
      | .inr z => (b1 χ rfl).at1 (.const (pt z))
  | _, _, .cls φ, a1, _, .rel χ, _, b2, _, h, _, _ =>
    (h.fns rfl _ _ _ _ .cls .rel).good hF (fun v => (clsAt hF (a1 φ rfl) v, relAt hF (b2 χ rfl) v)) fun
      | .inl z => (a1 φ rfl).at1 (.const (pt z))
      | .inr p => (b2 χ rfl).at2 (.const (pt p.1)) (.const (pt p.2))
  | _, _, .rel φ, _, a2, .cls χ, b1, _, _, h, _, _ =>
    (h.fns rfl _ _ _ _ .rel .cls).good hF (fun v => (relAt hF (a2 φ rfl) v, clsAt hF (b1 χ rfl) v)) fun
      | .inl p => (a2 φ rfl).at2 (.const (pt p.1)) (.const (pt p.2))
      | .inr z => (b1 χ rfl).at1 (.const (pt z))
  | _, _, .rel φ, _, a2, .rel χ, _, b2, _, h, _, _ =>
    (h.fns rfl _ _ _ _ .rel .rel).good hF (fun v => (relAt hF (a2 φ rfl) v, relAt hF (b2 χ rfl) v)) fun
      | .inl p => (a2 φ rfl).at2 (.const (pt p.1)) (.const (pt p.2))
      | .inr p => (b2 χ rfl).at2 (.const (pt p.1)) (.const (pt p.2))
  | _, _, .cls φ, a1, _, .term Y hY, _, _, _, h, _, _ =>
    (h.left rfl _ _ _ .cls .mk).good hF (fun v => (clsAt hF (a1 φ rfl) v, Y v)) fun
      | .inl i => (a1 φ rfl).at1 (point hY i)
      | .inr χ => good_one hF (g := fun x => χ.1 x.1) χ.2 hY
  | _, _, .rel φ, _, a2, .term Y hY, _, _, _, h, _, _ =>
    (h.left rfl _ _ _ .rel .mk).good hF (fun v => (relAt hF (a2 φ rfl) v, Y v)) fun
      | .inl p => (a2 φ rfl).at2 (point hY p.1) (point hY p.2)
      | .inr χ => good_one hF (g := fun x => χ.1 x.1) χ.2 hY
  | _, _, .term X hX, _, _, .cls φ, b1, _, _, h, _, _ =>
    (h.right rfl _ _ _ .mk .cls).good hF (fun v => (X v, clsAt hF (b1 φ rfl) v)) fun
      | .inl i => (b1 φ rfl).at1 (point hX i)
      | .inr χ => good_one hF (g := fun x => χ.1 x.1) χ.2 hX
  | _, _, .term X hX, _, _, .rel φ, _, b2, _, h, _, _ =>
    (h.right rfl _ _ _ .mk .rel).good hF (fun v => (X v, relAt hF (b2 φ rfl) v)) fun
      | .inl p => (b2 φ rfl).at2 (point hX p.1) (point hX p.2)
      | .inr χ => good_one hF (g := fun x => χ.1 x.1) χ.2 hX
end
/-- Formulas with places for individuals only, with statements about classes and relations -/
theorem mc_good {k : Nat} {φ : Vec (den true C) k → QF (den true C)} (h : Mc false k φ) : Good fun v => holds (φ v) := by
  induction h with
  | const p => exact good_const hF _
  | atom _ _ => exact good_const hF False
  | app1 f i => exact ((good_one hF (one_to (one_fn f)) (.pos i)).neg hF).neg hF
  | app2 f i j => exact ((good_two hF (two_to (two_fn f)) (.pos i) (.pos j)).neg hF).neg hF
  | left f i z => exact ((good_one hF (one_to (one_left f z)) (.pos i)).neg hF).neg hF
  | right f z i => exact ((good_one hF (one_to (one_right f z)) (.pos i)).neg hF).neg hF
  | neg _ ih => exact ih.neg hF
  | or _ _ ih1 ih2 => exact ((ih1.neg hF).and hF (ih2.neg hF)).neg hF
  | all hq => cases hq
  | @cls k φ F h _ ih =>
    have ih1 (χ) (hχ : (Shape.cls (k := k) φ).Cls χ) : Good fun v => holds (χ v) := by cases hχ; exact ih
    exact (one_value hF (.cls φ) ih1 (fun _ h => h.elim) (written_one hF h)).congr hF fun v => (Eqv.of (put_value hF (.cls φ) ih1 (fun _ h => h.elim) (written_one hF h) v)).symm
  | @rel k φ F h _ ih =>
    have ih2 (χ) (hχ : (Shape.rel (k := k) φ).Rel χ) : Good fun v => holds (χ v) := by cases hχ; exact ih
    exact (one_value hF (.rel φ) (fun _ h => h.elim) ih2 (written_one hF h)).congr hF fun v => (Eqv.of (put_value hF (.rel φ) (fun _ h => h.elim) ih2 (written_one hF h) v)).symm
  | @two k a b G A B hG _ _ _ _ a1 a2 b1 b2 =>
    -- G{A, B} comes to G of what A and B stand for
    have r (x) : One true C fun y => holds (G x y) := written_one hF (hG.sections.2 x)
    have l (y) : One true C fun x => holds (G x y) := written_one hF (hG.sections.1 y)
    refine (two_value hF A a1 a2 B b1 b2 (written_two hF hG) l r).congr hF fun v => (Eqv.of ?_).symm
    have inner (x) : holds (B.put (G x) v) ↔ holds (G x (value hF B b1 b2 v)) := put_value hF B b1 b2 (r x) v
    exact (put_value hF A a1 a2 ((l (value hF B b1 b2 v)).congr hF fun x => (Eqv.of (inner x)).symm) v).trans (inner _)

/-! ## The theorems of the systems within the bounds are true there -/
/-- if what the system admits as a predicative function is one of the structure -/
theorem sound_of {S : Sys (den m C)} (red : S.red = false)
    (h1 : S.compr = true → ∀ {a : Ty} (ψ : den m C a → QF (den m C)), S.style.adm1 0 ψ → One m C fun x => holds (ψ x))
    (h2 : S.compr = true → ∀ {a b : Ty} (ψ : den m C a → den m C b → QF (den m C)), S.style.adm2 0 ψ →
      Two m C (fun x y => holds (ψ x y)) ∧ (∀ y, One m C fun x => holds (ψ x y)) ∧ ∀ x, One m C fun y => holds (ψ x y))
    {p : QF (den m C)} (h : QThm S p) : holds p := by
  have st {p : QF (den m C)} {P : Prop} (h : holds p ↔ P) : holds p ↔ ¬¬ P :=
    ⟨fun k c => c (h.mp k), fun k => (struct m C).stable p fun c => k fun k => c (h.mpr k)⟩
  refine (struct m C).sound red (fun hc {a k} ψ hψ => ?_) (fun hc {a b k} ψ hψ => ?_) h
  · exact ⟨⟨fun x => ∃ h, holds (ψ ⟨x, h⟩), fun hk => by
      subst hk; exact One.congr hF (fun x => Eqv.of ⟨fun k => ⟨x.2, k⟩, fun ⟨_, k⟩ => k⟩) (h1 hc ψ hψ)⟩, fun x => st ⟨fun k => ⟨x.2, k⟩, fun ⟨_, k⟩ => k⟩⟩
  · refine ⟨⟨fun x y => ∃ h k, holds (ψ ⟨x, h⟩ ⟨y, k⟩), fun hk => ?_⟩, fun x y => st ⟨fun k => ⟨x.2, y.2, k⟩, fun ⟨_, _, k⟩ => k⟩⟩
    subst hk
    have ⟨k1, k2, k3⟩ := h2 hc ψ hψ
    have e (x : den m C a) (y : den m C b) : Eqv (holds (ψ x y)) (∃ h k, holds (ψ ⟨x.1, h⟩ ⟨y.1, k⟩)) := Eqv.of ⟨fun k => ⟨x.2, y.2, k⟩, fun ⟨_, _, k⟩ => k⟩
    exact ⟨Two.congr hF e k1, fun y => One.congr hF (fun x => e x y) (k2 y), fun x => One.congr hF (fun y => e x y) (k3 x)⟩
/-- Predicative functions of individuals are matrices, and any function of functions is there. -/
theorem sound {S : Sys (den false C)} (hS : MatrixIndividuals S) {p : QF (den false C)} (h : QThm S p) : holds p :=
  sound_of hF hS.red (fun hc {a} ψ hψ => (ind_or a).elim (fun e => by subst e; exact written_one hF (hS.one hc ψ hψ)) fun ha => One.any ha _)
    (fun hc {a b} ψ hψ => (ind_or a).elim (fun e => (ind_or b).elim
        (fun e' => by
          subst e; subst e'
          have w := hS.two hc ψ hψ
          exact ⟨written_two hF w, fun y => written_one hF (w.sections.1 y), fun x => written_one hF (w.sections.2 x)⟩)
        fun hb => by subst e; exact ⟨Two.any (fun _ => hb) _, fun y => written_one hF (hS.left hc hb ψ hψ y), fun _ => One.any hb _⟩)
      fun ha => (ind_or b).elim (fun e' => by subst e'; exact ⟨Two.any (fun e _ => ha e) _, fun _ => One.any ha _, fun x => written_one hF (hS.right hc ha ψ hψ x)⟩)
        fun hb => ⟨Two.any (fun e _ => ha e) _, fun _ => One.any ha _, fun _ => One.any hb _⟩) h
/-- Where every class of individuals is given, only the functions of two individuals have to be matrices. -/
theorem sound_pairs (all : ∀ χ, C.one χ) {S : Sys (den false C)} (hS : MatrixPairs S) {p : QF (den false C)} (h : QThm S p) : holds p :=
  have any1 {a : Ty} (g : den false C a → Prop) : One false C g := (ind_or a).elim (fun e => by subst e; exact one_of (all _)) fun ha => One.any ha _
  sound_of hF hS.red (fun _ _ _ _ => any1 _) (fun hc {a b} ψ hψ => ⟨(ind_or a).elim (fun e => (ind_or b).elim
      (fun e' => by subst e; subst e'; exact written_two hF (hS.two hc ψ hψ)) fun hb => Two.any (fun _ => hb) _) fun ha => Two.any (fun e _ => ha e) _,
    fun _ => any1 _, fun _ => any1 _⟩) h
/-- Functions of functions are matrices, and functions of individuals matrices with statements about classes and relations. -/
theorem sound_contexts {S : Sys (den true C)} (hS : MatrixContexts S) {p : QF (den true C)} (h : QThm S p) : holds p :=
  sound_of hF hS.fns.red
    (fun hc {a} ψ hψ => (ind_or a).elim (fun e => by
        subst e
        exact one_of (hF.both (mc_good hF (hS.one hc ψ hψ) (fun x _ => (pt x, ())) (Filled.cons (fun i => nomatch i) (.inl fun _ _ => rfl)))))
      fun ha => written_one hF (hS.fns.one hc ha ψ hψ))
    (fun hc {a b} ψ hψ => by
      have w (h : a = .ind → b = .ind → False) := hS.fns.two hc h ψ hψ
      have fin (w : Written2 false ψ) : Two true C (fun x y => holds (ψ x y)) ∧ (∀ y, One true C fun x => holds (ψ x y)) ∧ ∀ x, One true C fun y => holds (ψ x y) :=
        ⟨written_two hF w, fun y => written_one hF (w.sections.1 y), fun x => written_one hF (w.sections.2 x)⟩
      refine (ind_or a).elim (fun e => (ind_or b).elim (fun e' => ?_) fun hb => fin (w fun _ => hb)) fun ha => fin (w fun e _ => ha e)
      subst e; subst e'
      have two : C.two fun x y => holds (ψ (pt x) (pt y)) := mc_good hF (hS.two hc ψ hψ) (fun x y => (pt x, pt y, ()))
        (Filled.cons (Filled.cons (t := fun _ y => pt y) (fun i => nomatch i) (.inr (.inl fun _ _ => rfl))) (.inl fun _ _ => rfl))
      exact ⟨two_of two, fun y => one_of (hF.left two y.1), fun x => one_of (hF.left (hF.swap two) x.1)⟩) h
/-- What is proved with comprehension for the restricted collection of matrices is true in each of these structures. -/
theorem built {p : QF (den m C)} (h : QThm (sysBuilt false) p) : holds p := match m, p, h with
  | false, _, h => sound hF matrixIndividuals_built h
  | true, _, h => sound_contexts hF matrixContexts_built h
/-- p is no theorem of S, if facts of the structure contradict it by the rules and with comprehension for matrices. -/
theorem absurd {S : Sys (den m C)} (hS : ∀ {p : QF (den m C)}, QThm S p → holds p) {e p : QF (den m C)} (h : QThm (sysBuilt false) (imp e (.neg p)))
    (he : holds e) (hp : QThm S p) : False := (struct m C).holds_imp.mp (built hF h) he (hS hp)
theorem refute {S : Sys (den false C)} (hS : MatrixIndividuals S) {e p : QF (den false C)} (h : QThm (sysBuilt false) (imp e (.neg p))) (he : holds e)
    (hp : QThm S p) : False := absurd hF (sound hF hS) h he hp
theorem refute_contexts {S : Sys (den true C)} (hS : MatrixContexts S) {e p : QF (den true C)} (h : QThm (sysBuilt false) (imp e (.neg p))) (he : holds e)
    (hp : QThm S p) : False := absurd hF (sound_contexts hF hS) h he hp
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
variable {m : Bool} {C : Choice}
theorem ex_pt {P : C.I → Prop} : (¬¬ ∃ y : den m C .ind, P y.1) ↔ ¬¬ ∃ y, P y :=
  not_congr (not_congr ⟨fun ⟨y, h⟩ => ⟨y.1, h⟩, fun ⟨y, h⟩ => ⟨pt y, h⟩⟩)
/-- some individual, in a formula and in the structure -/
theorem ex_at {φ : den m C .ind → QF (den m C)} {P : C.I → Prop} (h : ∀ x, holds (φ x) ↔ ¬¬ P x.1) : holds (ex φ) ↔ ¬¬ ∃ x, P x := (ex_of h).trans ex_pt
/-- the class with given values, if it is one of those chosen -/
def cl (χ : C.I → Prop) (h : C.one χ) : den m C (Ty.pred1 .ind) := ⟨χ, fun _ => one_of h⟩
/-- A class of individuals is given if it is one of those chosen, and only then; and the same for a relation. -/
theorem has_one {φ : den m C .ind → QF (den m C)} {χ : C.I → Prop} (h : ∀ x, holds (φ x) ↔ ¬¬ χ x.1) (hχ : C.one χ) :
    holds (ex fun α : den m C (Ty.pred1 .ind) => .all fun x => iff (.app1 α x) (φ x)) := ex_is (cl χ hχ) fun x => (struct m C).holds_iff.mpr (h x).symm
section
variable (hF : Fit C)
include hF
theorem D_true : holds (GivenD (den false C) .ind .ind) := sound hF matrixIndividuals_onFunctions D_onFunctions
theorem convD_true : holds (GivenConvD (den false C) .ind .ind) := sound hF matrixIndividuals_onFunctions convD_onFunctions
theorem C_true : holds (GivenC (den false C) .ind) := sound hF matrixIndividuals_onFunctions C_onFunctions
theorem eps_true (R : den false C (Ty.pred2 .ind .ind)) : holds (GivenEps (pf2 R)) := sound hF matrixIndividuals_onFunctions (eps_onFunctions R)
theorem same_members_true : holds (SameMembers (den m C)) := built hF (same_members (low_built _))
/-- the relation with given values, if it is one of those chosen -/
def re (ρ : C.I → C.I → Prop) (h : C.two ρ) : den m C (Ty.pred2 .ind .ind) :=
  ⟨ρ, fun _ => ⟨two_of h, fun y => one_of (hF.left h y.1), fun x => one_of (hF.left (hF.swap h) x.1)⟩⟩
theorem has_two {φ : den m C .ind → den m C .ind → QF (den m C)} {ρ : C.I → C.I → Prop} (h : ∀ x y, holds (φ x y) ↔ ¬¬ ρ x.1 y.1) (hρ : C.two ρ) :
    holds (ex fun T : den m C (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (.app2 T x y) (φ x y)) := ex_is (re hF ρ hρ) fun x y => (struct m C).holds_iff.mpr (h x y).symm
theorem no_one {φ : den m C .ind → QF (den m C)} {χ : C.I → Prop} (h : ∀ x, holds (φ x) ↔ ¬¬ χ x.1) (hn : ¬ C.one χ) :
    holds (.neg (ex fun α : den m C (Ty.pred1 .ind) => .all fun x => iff (.app1 α x) (φ x))) := fun k => (struct m C).holds_ex.mp k fun ⟨α, k⟩ =>
  hn (hF.congr1 (fun x => Eqv.of_nn (((struct m C).holds_iff.mp (k (pt x))).trans (h _))) (one_to (α.2 rfl)))
theorem no_two {φ : den m C .ind → den m C .ind → QF (den m C)} {ρ : C.I → C.I → Prop} (h : ∀ x y, holds (φ x y) ↔ ¬¬ ρ x.1 y.1) (hn : ¬ C.two ρ) :
    holds (.neg (ex fun T : den m C (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (.app2 T x y) (φ x y))) := fun k => (struct m C).holds_ex.mp k fun ⟨T, k⟩ =>
  hn (hF.congr2 (fun x y => Eqv.of_nn (((struct m C).holds_iff.mp (k (pt x) (pt y))).trans (h _ _))) (two_to (two_fn T)))
/-- x = u, if the class of u alone is given -/
theorem ident_pt {u : C.I} (h : C.one fun x => x = u) (x : den m C .ind) : holds (ident x (pt u)) ↔ ¬¬ x.1 = u :=
  ⟨fun k n => (struct m C).holds_imp.mp (k (cl _ (hF.neg1 h))) (fun c => c n) fun c => c rfl,
   fun k => (struct m C).stable _ fun n => k fun e => n ((Subtype.ext e : x = pt u) ▸ built hF (q13_15 x))⟩
theorem pt_ident {u : C.I} (h : C.one fun x => x = u) (x : den m C .ind) : holds (ident (pt u) x) ↔ ¬¬ x.1 = u :=
  ⟨fun k n => (struct m C).holds_imp.mp (k (cl _ h)) (fun c => c rfl) n,
   fun k => (struct m C).stable _ fun n => k fun e => n ((Subtype.ext e : x = pt u) ▸ built hF (q13_15 x))⟩
end
/-! The facts as formulas -/
section
variable {V : Ty → Type}
/-- T has the values of `P | Q` -/
abbrev isProd (P Q T : V (Ty.pred2 .ind .ind)) : QF V := .all fun x => .all fun z => iff (.app2 T x z) (ex fun y => QF.and (.app2 P x y) (.app2 Q y z))
abbrev noProd (P Q : V (Ty.pred2 .ind .ind)) : QF V := .neg (ex fun T => isProd P Q T)
/-- the class x̂{(∃y) . xRy} is not given, and ŷ{(∃x) . xRy} is not -/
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
theorem prod_at (P Q : den m C (Ty.pred2 .ind .ind)) (x z : den m C .ind) :
    holds (ex fun y => QF.and (.app2 P x y) (.app2 Q y z)) ↔ ¬¬ ∃ y, P.1 x.1 y ∧ Q.1 y z.1 := ex_at (P := fun y => P.1 x.1 y ∧ Q.1 y z.1) fun _ => and_of Iff.rfl Iff.rfl
theorem dom_at (R : den m C (Ty.pred2 .ind .ind)) (x : den m C .ind) : holds (ex fun y => .app2 R x y) ↔ ¬¬ ∃ y, R.1 x.1 y := ex_at (P := fun y => R.1 x.1 y) fun _ => Iff.rfl
theorem cdom_at (R : den m C (Ty.pred2 .ind .ind)) (y : den m C .ind) : holds (ex fun x => .app2 R x y) ↔ ¬¬ ∃ x, R.1 x y.1 := ex_at (P := fun x => R.1 x y.1) fun _ => Iff.rfl
theorem noProd_true (hF : Fit C) {P Q : den m C (Ty.pred2 .ind .ind)} (h : ¬ C.two fun x z => ∃ y, P.1 x y ∧ Q.1 y z) : holds (noProd P Q) := no_two hF (prod_at P Q) h
theorem noDom_true (hF : Fit C) {R : den m C (Ty.pred2 .ind .ind)} (h : ¬ C.one fun x => ∃ y, R.1 x y) : holds (noDom R) := no_one hF (dom_at R) h
theorem noCdom_true (hF : Fit C) {R : den m C (Ty.pred2 .ind .ind)} (h : ¬ C.one fun y => ∃ x, R.1 x y) : holds (noCdom R) := no_one hF (cdom_at R) h
theorem allDom_true {R : den m C (Ty.pred2 .ind .ind)} (h : ∀ x, ∃ y, R.1 x y) : holds (allDom R) := fun x => (dom_at R x).mpr fun n => n (h x.1)
theorem allCdom_true {R : den m C (Ty.pred2 .ind .ind)} (h : ∀ y, ∃ x, R.1 x y) : holds (allCdom R) := fun y => (cdom_at R y).mpr fun n => n (h y.1)
theorem at_true {R : den m C (Ty.pred2 .ind .ind)} {x y : den m C .ind} (h : R.1 x.1 y.1) : holds (.app2 R x y) := fun n => n h
theorem some2_true {R : den m C (Ty.pred2 .ind .ind)} (x y : C.I) (h : R.1 x y) : holds (some2 R) := ex_is (pt x) (ex_is (pt y) fun n => n h)
theorem symm2_true {R : den m C (Ty.pred2 .ind .ind)} (h : ∀ x y, R.1 x y → R.1 y x) : holds (symm2 R) := fun x y => imp_of Iff.rfl Iff.rfl (h x.1 y.1)
/-- the universal class -/
def univ (hF : Fit C) : den m C (Ty.pred1 .ind) := cl (fun _ => True) (hF.const True)
def null (hF : Fit C) : den m C (Ty.pred1 .ind) := cl (fun _ => False) (hF.const False)
theorem univ_all (hF : Fit C) : holds (m := m) (.all fun x => .app1 (univ hF) x) := fun _ n => n trivial
theorem null_none (hF : Fit C) : holds (m := m) (.all fun x => .neg (.app1 (null hF) x)) := fun _ n => n id
/-- f‘y and nothing else has R to y, and f‘y is an individual whose unit class is given. -/
structure Fn (R : den m C (Ty.pred2 .ind .ind)) (f : C.I → C.I) : Prop where
  is : ∀ x y, R.1 x y ↔ x = f y
  one : ∀ y, C.one fun x => x = f y
section
variable (hF : Fit C) {R : den m C (Ty.pred2 .ind .ind)} {f : C.I → C.I} (hR : Fn R f)
include hF hR
theorem Fn.only (y : den m C .ind) : holds (only R y (pt (f y.1))) := fun x => iff_of Iff.rfl (ident_pt hF (hR.one y.1) x) (hR.is x.1 y.1)
theorem Fn.only_iff (y w : den m C .ind) : holds (Closed.only R y w) ↔ ¬¬ w.1 = f y.1 :=
  ⟨fun h => (pt_ident hF (hR.one y.1) w).mp (((struct m C).holds_iff.mp (h (pt (f y.1)))).mp fun n => n ((hR.is _ _).mpr rfl)),
   fun h => (struct m C).stable _ fun n => h fun e => n ((Subtype.ext e : w = pt (f y.1)) ▸ hR.only hF y)⟩
/-- what stands in the relation P to the one individual that has R to y -/
theorem Fn.then (P : den m C (Ty.pred2 .ind .ind)) (x y : den m C .ind) :
    holds (ex fun w => QF.and (Closed.only R y w) (.app2 P x w)) ↔ ¬¬ P.1 x.1 (f y.1) := by
  refine ⟨fun h c => (struct m C).holds_ex.mp h fun ⟨w, h⟩ => ?_, fun h => ex_is (pt (f y.1)) (and_is (hR.only hF y) h)⟩
  have ⟨h1, h2⟩ := (struct m C).holds_and.mp h
  exact (hR.only_iff hF y w).mp h1 fun e => h2 fun h2 => c (e ▸ h2)
end
theorem same_at (hF : Fit C) {φ θ : den m C (Ty.pred1 .ind)} (h : holds (ident φ θ)) (x : C.I) : Eqv (φ.1 x) (θ.1 x) :=
  Eqv.of_nn ((struct m C).holds_iff.mp ((struct m C).holds_imp.mp (same_members_true hF φ θ) h (pt x)))
/-- `β = x̂(Xx)` says that β has the members that X gives. -/
theorem clsEq_at (hF : Fit C) (β : den m C (Ty.pred1 .ind)) {X : den m C .ind → QF (den m C)} {χ : C.I → Prop} (hX : ∀ x, holds (X x) ↔ ¬¬ χ x.1) :
    holds (clsEq (pf β) X) ↔ ∀ x, Eqv (β.1 x) (χ x) := by
  constructor
  · intro h x
    exact stable fun c => (struct m C).holds_ex.mp h fun ⟨φ, h⟩ => have ⟨h1, h2⟩ := (struct m C).holds_and.mp h
      (struct m C).holds_ex.mp h2 fun ⟨θ, h⟩ => have ⟨h3, h4⟩ := (struct m C).holds_and.mp h
        c (Eqv.of_nn (((struct m C).holds_iff.mp (h1 (pt x))).symm.trans ((same_at hF h4 x).nn.trans (((struct m C).holds_iff.mp (h3 (pt x))).trans (hX _)))))
  · intro h
    exact ex_is β (and_is (fun x => (struct m C).holds_iff.mpr Iff.rfl) (ex_is β (and_is (fun x => (struct m C).holds_iff.mpr ((h x.1).nn.trans (hX x).symm))
      (built hF (q13_15 β)))))
where stable {P Q : Prop} (h : ¬¬ Eqv P Q) : Eqv P Q := ⟨fun n k => h fun e => e.mp n k, fun n k => h fun e => e.mpr n k⟩
/-- R⃖ is given, if it is so of an individual x, for each class β, whether β is the class of what x has the relation R to. -/
theorem from_true (hF : Fit C) (R : den false C (Ty.pred2 .ind .ind)) (h : ∀ χ, C.one χ → C.one fun x => ∀ y, Eqv (χ y) (R.1 x y)) : holds (GivenFrom (pf2 R)) :=
  let Φ : den false C (Ty.pred2 (Ty.pred1 .ind) .ind) := ⟨fun β x => ∀ y, Eqv (β y) (R.1 x y),
    fun _ => ⟨Two.any (a := Ty.pred1 .ind) (fun e _ => nomatch e) _, fun _ => One.any (a := Ty.pred1 .ind) (fun e => nomatch e) _, fun β => one_of (h β.1 (one_to (β.2 rfl)))⟩⟩
  have rel (x y : den false C .ind) : holds (relHolds x (pf2 R) y) ↔ ¬¬ R.1 x.1 y.1 :=
    ⟨fun h => ((struct false C).holds_iff.mp (built hF ((spared% q21_3 pred bare) R x y))).mp h,
     fun h => ((struct false C).holds_iff.mp (built hF ((spared% q21_3 pred bare) R x y))).mpr h⟩
  have app (β : den false C (Ty.pred1 .ind)) (x : den false C .ind) : (∀ y, Eqv (β.1 y) (R.1 x.1 y)) ↔ holds (relCIApp Φ (pf β) x) := by
    constructor
    · exact fun h => ex_is β (and_is (fun _ => (struct false C).holds_iff.mpr Iff.rfl) fun n => n h)
    · intro h y
      refine clsEq_at.stable fun c => (struct false C).holds_ex.mp h fun ⟨θ, h⟩ => ?_
      have ⟨h1, h2⟩ := (struct false C).holds_and.mp h
      exact h2 fun h2 => c ((Eqv.of_nn ((struct false C).holds_iff.mp (h1 (pt y)))).symm.trans (h2 y))
  ex_is Φ (and_is (fun β x => (struct false C).holds_iff.mpr ((clsEq_at hF β fun y => rel x y).trans (app β x))) (built hF T_thm))
/-- a fitting choice, by which every class of individuals is given -/
structure FitAll (C : Choice) : Prop extends Fit C where
  all : ∀ χ, C.one χ
theorem refute_pairs (hF : FitAll C) {S : Sys (den false C)} (hS : MatrixPairs S) {e p : QF (den false C)} (h : QThm (sysBuilt false) (imp e (.neg p)))
    (he : holds e) (hp : QThm S p) : False := absurd hF.toFit (sound_pairs hF.toFit hF.all hS) h he hp
end Closed
end WithoutRed
end PM
namespace SpareRed
open Lean Meta Elab Term PM PM.WithoutRed
/-- the proof that a proposition fails in the structure of a choice (`Closed.Choice`): fit says that the choice is fitting, vs are the values of the letters, e the
    facts, and he a proof that they are true -/
def failsIn (m : Name) (cond refute : Name) (c : Ident) (fit : Syntax) (vs : Array Syntax) (e he : Syntax) : TermElabM Expr := do
  let fit ← elabTerm fit none
  let ty ← whnfR (← inferType fit)
  unless ty.isAppOf ``Closed.Fit || ty.isAppOf ``Closed.FitAll do throwError "not a proof of Fit"
  failsFrom (← realizeGlobalConstNoOverloadWithInfo c) cond refute (mkApp2 (Lean.mkConst ``Closed.den) (Lean.mkConst m) ty.appArg!) #[none, some fit] vs e he
/-- where predicative functions of individuals are matrices, and nothing is asked of functions of functions -/
elab "lacks% " c:ident fit:term:max "[" vs:term,* "]" e:term:max he:term:max : term =>
  failsIn ``false ``MatrixIndividuals ``Closed.refute c fit vs.getElems e he
/-- where predicative functions are matrices, and statements about classes and relations are granted as functions of individuals -/
elab "lacksWithContexts% " c:ident fit:term:max "[" vs:term,* "]" e:term:max he:term:max : term =>
  failsIn ``true ``MatrixContexts ``Closed.refute_contexts c fit vs.getElems e he
/-- both -/
elab "lacksBoth% " c:ident fit:term:max "[" vs:term,* "]" e:term:max he:term:max : term => do
  mkAppM ``And.intro #[← failsIn ``false ``MatrixIndividuals ``Closed.refute c fit vs.getElems e he, ← failsIn ``true ``MatrixContexts ``Closed.refute_contexts c fit vs.getElems e he]
/-- where predicative functions of two individuals are matrices, and nothing is asked of other functions -/
elab "lacksOfPairs% " c:ident fit:term:max "[" vs:term,* "]" e:term:max he:term:max : term =>
  failsIn ``false ``MatrixPairs ``Closed.refute_pairs c fit vs.getElems e he
end SpareRed

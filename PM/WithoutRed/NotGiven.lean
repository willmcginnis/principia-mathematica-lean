import PM.WithoutRed.Far
import PM.WithoutRed.FromFacts
/-!
  Propositions of ✱32, ✱33, ✱35 and ✱37 that are no theorems when comprehension is granted for matrices only, whatever functions of individuals
  are granted: the first of three files (docs/REDUCIBILITY_MAP_RELATIONS.md). In each, D, ᗡ, C, R⃗, sg or a relation like them is given on one side
  of the proposition and not on the other, or is asserted to be given.

  First come classes and relations of individuals in a structure of PM/WithoutRed/Far.lean, in which only classes, relations and classes of
  relations are far out (`out`), and what it says there that D, ᗡ, C, F, sg, gs, R⃗, R⃖ or R_∈ is given: that `α = x̂{(∃y) . xRy}`, say, by which
  ✱33·01 defines D, is in the end the same as a function of α and R. Then structure A, in which the null relation and the relations of m to m
  alone, m ≥ n, are far out. Since x̂{(∃y) . xRy} is Λ for the first and not for the others, D is not given, and so there is no D‘R; and neither
  ᗡ nor C is given, nor sg nor gs; F is. Each refutation says which of these facts,
  with the values of the letters, contradict the proposition (`fails%`: the contradiction is a derivation in the calculus, which
  PM/WithoutRed/FromFacts.lean finds).
-/
namespace PM
namespace WithoutRed
open QF Far PStruct
open Arg (Sym)
namespace Far

/-! ## A sequence that goes far out -/
/-- What has a property for one number at most has it for none from some number on. -/
theorem rare {P : Nat → Prop} (h : ∀ m m', P m → P m' → m = m') : ¬¬ ∃ n, ∀ m, n ≤ m → ¬ P m := fun c =>
  c ⟨0, fun m _ hm => c ⟨m + 1, fun m' hm' h' => Nat.not_succ_le_self m (h m m' hm h' ▸ hm')⟩⟩
section
variable {T : Type}
/-- the limit, if there is one, and what the sequence has from the n-th on -/
def Tail (lim : T → Prop) (s : Nat → T) (n : Nat) (x : T) : Prop := lim x ∨ ∃ m, n ≤ m ∧ x = s m
theorem tail_down (lim : T → Prop) (s : Nat → T) : Down (Tail lim s) := fun _ _ _ e h => h.imp id fun ⟨m, h, k⟩ => ⟨m, Nat.le_trans e h, k⟩
/-- A property that has the value v at the limit and from some member of the sequence on is in the end the same. -/
theorem Tail.same {lim : T → Prop} {s : Nat → T} {P : T → Prop} (v : Prop) (hl : ∀ x, lim x → Eqv (P x) v) (h : ¬¬ ∃ n, ∀ m, n ≤ m → Eqv (P (s m)) v) :
    ¬¬ ∃ n, ∀ x x', Tail lim s n x → Tail lim s n x' → Eqv (P x) (P x') := fun c => h fun ⟨n, h⟩ =>
  have k (x : T) (hx : Tail lim s n x) : Eqv (P x) v := hx.elim (hl x) fun ⟨m, hm, e⟩ => e ▸ h m hm
  c ⟨n, fun x x' hx hx' => (k x hx).trans (k x' hx').symm⟩
/-- A property that the limit does not have, and that at most one member of the sequence has, is in the end the same. -/
theorem Tail.none {lim : T → Prop} {s : Nat → T} {P : T → Prop} (hl : ∀ x, lim x → ¬ P x) (h : ∀ m m', P (s m) → P (s m') → m = m') :
    ¬¬ ∃ n, ∀ x x', Tail lim s n x → Tail lim s n x' → Eqv (P x) (P x') :=
  Tail.same False (fun x hx => ⟨fun _ h => h, fun _ => hl x hx⟩) fun c => rare h fun ⟨n, h⟩ => c ⟨n, fun m hm => ⟨fun _ h => h, fun _ => h m hm⟩⟩
end
/-- what is far out: classes, relations, and classes of relations, and nothing else -/
def out (c : Nat → (Nat → Prop) → Prop) (r : Nat → (Nat → Nat → Prop) → Prop) (l : Nat → ((Nat → Nat → Prop) → Prop) → Prop) : Out
  | .fn1 .ind 0, n, χ => c n χ
  | .fn2 .ind .ind 0, n, ρ => r n ρ
  | .fn1 (.fn2 .ind .ind 0) 0, n, κ => l n κ
  | .ind, _, _ => False
  | .fn1 .ind (_ + 1), _, _ => False
  | .fn1 (.fn1 _ _) _, _, _ => False
  | .fn1 (.fn2 .ind .ind 0) (_ + 1), _, _ => False
  | .fn1 (.fn2 .ind .ind (_ + 1)) _, _, _ => False
  | .fn1 (.fn2 .ind (.fn1 _ _) _) _, _, _ => False
  | .fn1 (.fn2 .ind (.fn2 _ _ _) _) _, _, _ => False
  | .fn1 (.fn2 (.fn1 _ _) _ _) _, _, _ => False
  | .fn1 (.fn2 (.fn2 _ _ _) _ _) _, _, _ => False
  | .fn2 .ind .ind (_ + 1), _, _ => False
  | .fn2 .ind (.fn1 _ _) _, _, _ => False
  | .fn2 .ind (.fn2 _ _ _) _, _, _ => False
  | .fn2 (.fn1 _ _) _ _, _, _ => False
  | .fn2 (.fn2 _ _ _) _ _, _, _ => False
section
variable {c : Nat → (Nat → Prop) → Prop} {r : Nat → (Nat → Nat → Prop) → Prop} {l : Nat → ((Nat → Nat → Prop) → Prop) → Prop}
theorem out_fit (hc : Down c) (hr : Down r) (hl : Down l) (ec : ∀ x : Nat, ¬¬ ∃ n, ∀ χ χ', c n χ → c n χ' → Eqv (χ x) (χ' x))
    (er : ∀ x y : Nat, ¬¬ ∃ n, ∀ ρ ρ', r n ρ → r n ρ' → Eqv (ρ x y) (ρ' x y)) (el : ∀ ρ, ¬¬ ∃ n, ∀ κ κ', l n κ → l n κ' → Eqv (κ ρ) (κ' ρ))
    (ap : ∀ n κ ρ, l n κ → ¬ r n ρ) : Fit (out c r l) where
  ind := fun _ _ h => h
  down := fun
    | .ind => fun _ _ _ _ h => h
    | .fn1 .ind 0 => hc
    | .fn1 .ind (_ + 1) => fun _ _ _ _ h => h
    | .fn1 (.fn1 _ _) _ => fun _ _ _ _ h => h
    | .fn1 (.fn2 .ind .ind 0) 0 => hl
    | .fn1 (.fn2 .ind .ind 0) (_ + 1) => fun _ _ _ _ h => h
    | .fn1 (.fn2 .ind .ind (_ + 1)) _ => fun _ _ _ _ h => h
    | .fn1 (.fn2 .ind (.fn1 _ _) _) _ => fun _ _ _ _ h => h
    | .fn1 (.fn2 .ind (.fn2 _ _ _) _) _ => fun _ _ _ _ h => h
    | .fn1 (.fn2 (.fn1 _ _) _ _) _ => fun _ _ _ _ h => h
    | .fn1 (.fn2 (.fn2 _ _ _) _ _) _ => fun _ _ _ _ h => h
    | .fn2 .ind .ind 0 => hr
    | .fn2 .ind .ind (_ + 1) => fun _ _ _ _ h => h
    | .fn2 .ind (.fn1 _ _) _ => fun _ _ _ _ h => h
    | .fn2 .ind (.fn2 _ _ _) _ => fun _ _ _ _ h => h
    | .fn2 (.fn1 _ _) _ _ => fun _ _ _ _ h => h
    | .fn2 (.fn2 _ _ _) _ _ => fun _ _ _ _ h => h
  pred1 := fun {a k n f} h => by
    cases a with
    | ind => exact h
    | fn1 => exact h
    | fn2 a b j => cases a <;> cases b <;> cases j <;> exact h
  pred2 := fun {a b k n f} h => by cases a <;> cases b <;> exact h
  at1 := fun {a} z => by
    cases a with
    | ind => exact ec z.1
    | fn1 => exact fun c => c ⟨0, fun _ _ h => h.elim⟩
    | fn2 a b j => cases a <;> cases b <;> cases j <;> first | exact el z.1 | exact fun c => c ⟨0, fun _ _ h => h.elim⟩
  at2 := fun {a b} z w => by cases a <;> cases b <;> first | exact er z.1 w.1 | exact fun c => c ⟨0, fun _ _ h => h.elim⟩
  apart1 := fun {a n f x} h k => by
    cases a with
    | ind => exact k
    | fn1 => exact h
    | fn2 a b j => cases a <;> cases b <;> cases j <;> first | exact h.elim | exact ap n f x h k
  apart2 := fun {a b n f x} h k => by cases a <;> cases b <;> first | exact h.elim | exact k.elim
  apart2' := fun {a b n f x} h k => by cases a <;> cases b <;> first | exact h.elim | exact k.elim
end

/-! ## Classes and relations of individuals -/
/-- The same of the values of the structure -/
theorem Beyond.of {F : Out} {a : Ty} {P : Full a → Prop} (h : ¬¬ ∃ n, ∀ x x', F a n x → F a n x' → Eqv (P x) (P x')) :
    ¬¬ ∃ n, ∀ x x' : den F a, Beyond n x → Beyond n x' → Eqv (P x.1) (P x'.1) := fun c => h fun ⟨n, h⟩ => c ⟨n, fun x x' => h x.1 x'.1⟩
theorem Eqv.ex {T : Type} {P Q : T → Prop} (h : ∀ y, Eqv (P y) (Q y)) : Eqv (∃ y, P y) (∃ y, Q y) :=
  ⟨fun c ⟨y, q⟩ => (h y).mp (fun p => c ⟨y, p⟩) q, fun c ⟨y, p⟩ => (h y).mpr (fun q => c ⟨y, q⟩) p⟩
theorem Eqv.or {P Q R T : Prop} (h : Eqv P Q) (k : Eqv R T) : Eqv (P ∨ R) (Q ∨ T) :=
  ⟨fun c => fun | .inl q => h.mp (fun p => c (.inl p)) q | .inr t => k.mp (fun r => c (.inr r)) t,
   fun c => fun | .inl p => h.mpr (fun q => c (.inl q)) p | .inr r => k.mpr (fun t => c (.inr t)) r⟩
/-- the same members -/
def Is (χ χ' : Nat → Prop) : Prop := ∀ x, Eqv (χ x) (χ' x)
theorem Is.at_ {χ χ' : Nat → Prop} (h : Is χ χ') {x : Nat} (hx : χ x) : ¬¬ χ' x := fun c => (h x).mpr c hx
theorem Is.back {χ χ' : Nat → Prop} (h : Is χ χ') {x : Nat} (hx : χ' x) : ¬¬ χ x := fun c => (h x).mp c hx
theorem Is.stable {χ χ' : Nat → Prop} (h : ¬¬ Is χ χ') : Is χ χ' := fun x => ⟨fun c k => h fun e => (e x).mp c k, fun c k => h fun e => (e x).mpr c k⟩
/-- Λ, the class of m alone, that of m and n -/
def no1 : Nat → Prop := fun _ => False
def one (m : Nat) : Nat → Prop := fun x => x = m
def two (m n : Nat) : Nat → Prop := fun x => x = m ∨ x = n
def all1' : Nat → Prop := fun _ => True
/-- the null relation, the relation of m to n alone, the universal relation -/
def no2 : Nat → Nat → Prop := fun _ _ => False
def pair (m n : Nat) : Nat → Nat → Prop := fun x y => x = m ∧ y = n
def all2' : Nat → Nat → Prop := fun _ _ => True
/-- the domain, the converse domain and the field of ρ, what has ρ to y, what x has ρ to, and what has ρ to a member of χ -/
def dm (ρ : Nat → Nat → Prop) : Nat → Prop := fun x => ∃ y, ρ x y
def cd (ρ : Nat → Nat → Prop) : Nat → Prop := fun y => ∃ x, ρ x y
def fd (ρ : Nat → Nat → Prop) : Nat → Prop := fun x => ∃ y, ρ x y ∨ ρ y x
def col (ρ : Nat → Nat → Prop) (y : Nat) : Nat → Prop := fun x => ρ x y
def row (ρ : Nat → Nat → Prop) (x : Nat) : Nat → Prop := fun y => ρ x y
def im (ρ : Nat → Nat → Prop) (χ : Nat → Prop) : Nat → Prop := fun x => ∃ y, χ y ∧ ρ x y
variable {F : Out}
/-- the individual n -/
def num (n : Nat) : den F .ind := ⟨n, trivial⟩
theorem holds_letter (R : den F (Ty.pred2 .ind .ind)) (x y : den F .ind) : holds (relHolds x (pf2 R) y) ↔ ¬¬ R.1 x.1 y.1 := rel2 (k := I) (l := I) R x y
theorem holds_ex' {τ : Ty} {φ : den F τ → QF (den F)} {P : den F τ → Prop} (h : ∀ x, holds (φ x) ↔ ¬¬ P x) : holds (ex φ) ↔ ¬¬ ∃ x, P x :=
  (struct F).holds_ex.trans ⟨fun k c => k fun ⟨x, k⟩ => (h x).mp k fun k => c ⟨x, k⟩, fun k c => k fun ⟨x, k⟩ => c ⟨x, (h x).mpr fun n => n k⟩⟩
theorem holds_or' {p q : QF (den F)} {P Q : Prop} (h : holds p ↔ ¬¬ P) (k : holds q ↔ ¬¬ Q) : holds (.or p q) ↔ ¬¬ (P ∨ Q) :=
  ⟨fun c n => c ⟨fun hp => h.mp hp fun p => n (.inl p), fun hq => k.mp hq fun q => n (.inr q)⟩,
   fun c n => c fun | .inl p => n.1 (h.mpr fun n => n p) | .inr q => n.2 (k.mpr fun n => n q)⟩
theorem holds_and' {p q : QF (den F)} {P Q : Prop} (h : holds p ↔ ¬¬ P) (k : holds q ↔ ¬¬ Q) : holds (QF.and p q) ↔ ¬¬ (P ∧ Q) :=
  (struct F).holds_and.trans ⟨fun ⟨hp, hq⟩ n => h.mp hp fun p => k.mp hq fun q => n ⟨p, q⟩, fun c => ⟨h.mpr fun n => c fun a => n a.1, k.mpr fun n => c fun a => n a.2⟩⟩
theorem ex_num {P : Nat → Prop} : (¬¬ ∃ y : den F .ind, P y.1) ↔ ¬¬ ∃ y, P y :=
  not_congr (not_congr ⟨fun ⟨y, h⟩ => ⟨y.1, h⟩, fun ⟨y, h⟩ => ⟨⟨y, trivial⟩, h⟩⟩)
theorem holds_dm (R : den F (Ty.pred2 .ind .ind)) (x : den F .ind) : holds (ex fun y => relHolds x (pf2 R) y) ↔ ¬¬ dm R.1 x.1 :=
  (holds_ex' fun y => holds_letter R x y).trans (ex_num (P := fun y => R.1 x.1 y))
theorem holds_cd (R : den F (Ty.pred2 .ind .ind)) (y : den F .ind) : holds (ex fun x => relHolds x (pf2 R) y) ↔ ¬¬ cd R.1 y.1 :=
  (holds_ex' fun x => holds_letter R x y).trans (ex_num (P := fun x => R.1 x y.1))
theorem holds_fd (R : den F (Ty.pred2 .ind .ind)) (x : den F .ind) : holds (𝐅 x (pf2 R)) ↔ ¬¬ fd R.1 x.1 :=
  (holds_ex' fun y => holds_or' (holds_letter R x y) (holds_letter R y x)).trans (ex_num (P := fun y => R.1 x.1 y ∨ R.1 y x.1))
theorem holds_im (R : den F (Ty.pred2 .ind .ind)) (β : den F (Ty.pred1 .ind)) (x : den F .ind) : holds ((pf2 R ʻʻ pf β) x) ↔ ¬¬ im R.1 β.1 x.1 :=
  (holds_ex' fun y => holds_and' (mem1 (k := I) β y) (holds_letter R x y)).trans (ex_num (P := fun y => β.1 y ∧ R.1 x.1 y))

section
variable (hF : Fit F)
include hF
/-- the class and the relation with these values -/
def cl (χ : Nat → Prop) : den F (Ty.pred1 .ind) := ⟨χ, fun _ => local_ind hF fun x => χ x.1⟩
def re (ρ : Nat → Nat → Prop) : den F (Ty.pred2 .ind .ind) := ⟨ρ, fun _ => local_ind2 hF fun x y => ρ x.1 y.1⟩
/-- α = x̂(Xx) says that α has the members that X gives. -/
theorem cls_is (α : den F (Ty.pred1 .ind)) {X : den F .ind → QF (den F)} {χ : Nat → Prop} (hX : ∀ x, holds (X x) ↔ ¬¬ χ x.1) :
    holds (clsEq (pf α) X) ↔ Is χ α.1 :=
  (eq1 (k := I) hF α X).trans ⟨fun h x => Eqv.of_nn ((hX ⟨x, trivial⟩).symm.trans (h ⟨x, trivial⟩)), fun h θ => (hX θ).trans (h θ.1).nn⟩
/-! ## Which relations are given, in terms of these -/
theorem given_graph {l : Arg} {Ψ : Sym (den F) (.rel K l)} {Φ : den F l.ty → Nat → Prop} (h : ∀ α η, holds (Ψ (Arg.app K α) (Arg.app l η)) ↔ Is (Φ η) α.1) :
    holds (Arg.el (.rel K l) Ψ fun _ => T) ↔ ¬¬ Local2 (Same (F := F)) (Beyond (a := K.ty)) (Same (F := F)) (Beyond (a := l.ty)) fun α η => Is (Φ η) α.1 :=
  (el_T hF Ψ).trans (there2.trans (not_congr (not_congr ⟨fun k => k.congr fun α η => Eqv.of (h α η), fun k => k.congr fun α η => Eqv.of (h α η).symm⟩)))
theorem givenD : holds (GivenD (den F) .ind .ind) ↔ ¬¬ Local2 (Same (F := F)) (Beyond (a := K.ty)) (Same (F := F)) (Beyond (a := L.ty)) fun α R => Is (dm R.1) α.1 :=
  given_graph hF (l := L) (Ψ := 𝐃) fun α R => cls_is hF α (holds_dm R)
theorem givenConvD : holds (GivenConvD (den F) .ind .ind) ↔ ¬¬ Local2 (Same (F := F)) (Beyond (a := K.ty)) (Same (F := F)) (Beyond (a := L.ty)) fun α R => Is (cd R.1) α.1 :=
  given_graph hF (l := L) (Ψ := ᗡ) fun α R => cls_is hF α (holds_cd R)
theorem givenC : holds (GivenC (den F) .ind) ↔ ¬¬ Local2 (Same (F := F)) (Beyond (a := K.ty)) (Same (F := F)) (Beyond (a := L.ty)) fun α R => Is (fd R.1) α.1 :=
  given_graph hF (l := L) (Ψ := 𝐂) fun α R => cls_is hF α (holds_fd R)
theorem givenF : holds (GivenF (den F) .ind) ↔ ¬¬ Local2 (Same (F := F)) (Beyond (a := .ind)) (Same (F := F)) (Beyond (a := L.ty)) fun x R => ¬¬ fd R.1 x.1 :=
  (el_T hF (k := .rel I L) 𝐅).trans (there2.trans (not_congr (not_congr ⟨fun k => k.congr fun x R => Eqv.of (holds_fd R x), fun k => k.congr fun x R => Eqv.of (holds_fd R x).symm⟩)))
theorem givenTo (R : den F (Ty.pred2 .ind .ind)) : holds (GivenTo (pf2 R)) ↔ ¬¬ Local2 (Same (F := F)) (Beyond (a := K.ty)) (Same (F := F)) (Beyond (a := .ind)) fun α y => Is (col R.1 y.1) α.1 :=
  given_graph hF (l := I) (Ψ := (pf2 R)⃗) fun α y => cls_is hF α fun x => holds_letter R x y
theorem givenFrom (R : den F (Ty.pred2 .ind .ind)) : holds (GivenFrom (pf2 R)) ↔ ¬¬ Local2 (Same (F := F)) (Beyond (a := K.ty)) (Same (F := F)) (Beyond (a := .ind)) fun α x => Is (row R.1 x.1) α.1 :=
  given_graph hF (l := I) (Ψ := (pf2 R)⃖) fun α x => cls_is hF α fun y => holds_letter R x y
/-- sg and gs, as relations of a relation A of classes to individuals to R (✱32·03·04) -/
abbrev GivenSg (V : Ty → Type) : QF V := relAR (sg : ((V .ind → QF V) → V .ind → QF V) → (V .ind → V .ind → QF V) → QF V) fun _ => T
abbrev GivenGs (V : Ty → Type) : QF V := relAR (gs : ((V .ind → QF V) → V .ind → QF V) → (V .ind → V .ind → QF V) → QF V) fun _ => T
theorem givenSg : holds (GivenSg (den F)) ↔ ¬¬ Local2 (Same (F := F)) (Beyond (a := Ty.pred2 K.ty .ind)) (Same (F := F)) (Beyond (a := L.ty))
    fun W R => ∀ (θ : den F K.ty) (y : den F .ind), Is (col R.1 y.1) θ.1 ↔ ¬¬ W.1 θ.1 y.1 :=
  have e (W : den F (Ty.pred2 K.ty .ind)) (R : den F L.ty) : holds (sg (relCIApp W) (pf2 R)) ↔ ∀ (θ : den F K.ty) (y : den F .ind), Is (col R.1 y.1) θ.1 ↔ ¬¬ W.1 θ.1 y.1 :=
    (eq2 (k := K) (l := I) hF W (pf2 R)⃗).trans (forall_congr' fun θ => forall_congr' fun y => iff_both (cls_is hF θ fun x => holds_letter R x y) Iff.rfl)
  (el_T hF (k := .rel (.rel K I) L) sg).trans (there2.trans (not_congr (not_congr ⟨fun k => k.congr fun W R => Eqv.of (e W R), fun k => k.congr fun W R => Eqv.of (e W R).symm⟩)))
theorem givenGs : holds (GivenGs (den F)) ↔ ¬¬ Local2 (Same (F := F)) (Beyond (a := Ty.pred2 K.ty .ind)) (Same (F := F)) (Beyond (a := L.ty))
    fun W R => ∀ (θ : den F K.ty) (x : den F .ind), Is (row R.1 x.1) θ.1 ↔ ¬¬ W.1 θ.1 x.1 :=
  have e (W : den F (Ty.pred2 K.ty .ind)) (R : den F L.ty) : holds (gs (relCIApp W) (pf2 R)) ↔ ∀ (θ : den F K.ty) (x : den F .ind), Is (row R.1 x.1) θ.1 ↔ ¬¬ W.1 θ.1 x.1 :=
    (eq2 (k := K) (l := I) hF W (pf2 R)⃖).trans (forall_congr' fun θ => forall_congr' fun x => iff_both (cls_is hF θ fun y => holds_letter R x y) Iff.rfl)
  (el_T hF (k := .rel (.rel K I) L) gs).trans (there2.trans (not_congr (not_congr ⟨fun k => k.congr fun W R => Eqv.of (e W R), fun k => k.congr fun W R => Eqv.of (e W R).symm⟩)))
theorem givenEps (R : den F (Ty.pred2 .ind .ind)) : holds (GivenEps (pf2 R)) ↔ ¬¬ Local2 (Same (F := F)) (Beyond (a := K.ty)) (Same (F := F)) (Beyond (a := K.ty)) fun α β => Is (im R.1 β.1) α.1 :=
  given_graph hF (l := K) (Ψ := (pf2 R)₍∈₎) fun α β => cls_is hF α (holds_im R β)
end
/-! The same for relations with the same values -/
theorem dm_same {R R' : den F (Ty.pred2 .ind .ind)} (h : Same R R') : Is (dm R.1) (dm R'.1) := fun x => Eqv.ex fun y => h (num x) (num y)
theorem cd_same {R R' : den F (Ty.pred2 .ind .ind)} (h : Same R R') : Is (cd R.1) (cd R'.1) := fun y => Eqv.ex fun x => h (num x) (num y)
theorem fd_same {R R' : den F (Ty.pred2 .ind .ind)} (h : Same R R') : Is (fd R.1) (fd R'.1) := fun x => Eqv.ex fun y => (h (num x) (num y)).or (h (num y) (num x))
theorem im_same (ρ : Nat → Nat → Prop) {β β' : den F (Ty.pred1 .ind)} (h : Same β β') : Is (im ρ β.1) (im ρ β'.1) := fun _ => Eqv.ex fun y => (h (num y)).and (Eqv.refl _)
theorem Is.symm {χ χ' : Nat → Prop} (h : Is χ χ') : Is χ' χ := fun x => (h x).symm
theorem Is.trans {χ χ' ζ : Nat → Prop} (h : Is χ χ') (k : Is χ' ζ) : Is χ ζ := fun x => (h x).trans (k x)
theorem Is.congr {χ χ' ζ ζ' : Nat → Prop} (h : Is χ χ') (k : Is ζ ζ') : Is χ ζ ↔ Is χ' ζ' := ⟨fun e => h.symm.trans (e.trans k), fun e => h.trans (e.trans k.symm)⟩
theorem Is.of_same {α α' : den F (Ty.pred1 .ind)} (h : Same α α') : Is α.1 α'.1 := fun x => h (num x)
/-- Where one argument is an individual, there is a condition on the other alone, for each individual. -/
theorem of_ind {b : Ty} (hF : Fit F) {g : den F .ind → den F b → Prop} (e : ∀ x {y y'}, Same y y' → Eqv (g x y) (g x y'))
    (r : ∀ x, ¬¬ ∃ n, ∀ y y', Beyond n y → Beyond n y' → Eqv (g x y) (g x y')) :
    Local2 (Same (F := F)) (Beyond (a := .ind)) (Same (F := F)) (Beyond (a := b)) g :=
  ⟨fun {x x' _ _} h k => (Subtype.ext h : x = x') ▸ e x k, fun _ => (local_ind hF _).far, r, fun c => c ⟨0, fun _ _ _ _ h => (hF.ind _ _ h).elim⟩⟩
/-- Where nothing is far out, what has the same value for what is the same is in the end the same. -/
theorem still {a b : Ty} {g : den F a → den F b → Prop} (ha : ∀ n x, ¬ F a n x) (hb : ∀ n x, ¬ F b n x)
    (e : ∀ {x x' y y'}, Same x x' → Same y y' → Eqv (g x y) (g x' y')) : Local2 (Same (F := F)) (Beyond (a := a)) (Same (F := F)) (Beyond (a := b)) g :=
  ⟨e, fun _ c => c ⟨0, fun _ _ h => (ha _ _ h).elim⟩, fun _ c => c ⟨0, fun _ _ h => (hb _ _ h).elim⟩, fun c => c ⟨0, fun _ _ _ _ h => (ha _ _ h).elim⟩⟩
/-! What is not in the end the same -/
theorem not_left {a b : Ty} {g : den F a → den F b → Prop} (y : den F b) (h : ∀ n, ∃ x x', Beyond n x ∧ Beyond n x' ∧ g x y ∧ ¬ g x' y) :
    ¬ Local2 (Same (F := F)) (Beyond (a := a)) (Same (F := F)) (Beyond (a := b)) g := fun k => k.left y fun ⟨n, k⟩ =>
  have ⟨x, x', hx, hx', h1, h2⟩ := h n; (k x x' hx hx').mpr h2 h1
theorem not_right {a b : Ty} {g : den F a → den F b → Prop} (x : den F a) (h : ∀ n, ∃ y y', Beyond n y ∧ Beyond n y' ∧ g x y ∧ ¬ g x y') :
    ¬ Local2 (Same (F := F)) (Beyond (a := a)) (Same (F := F)) (Beyond (a := b)) g := fun k => k.right x fun ⟨n, k⟩ =>
  have ⟨y, y', hy, hy', h1, h2⟩ := h n; (k y y' hy hy').mpr h2 h1
theorem not_both {a b : Ty} {g : den F a → den F b → Prop} (h : ∀ n, ∃ x x' y y', Beyond n x ∧ Beyond n x' ∧ Beyond n y ∧ Beyond n y' ∧ g x y ∧ ¬ g x' y') :
    ¬ Local2 (Same (F := F)) (Beyond (a := a)) (Same (F := F)) (Beyond (a := b)) g := fun k => k.both fun ⟨n, k⟩ =>
  have ⟨x, x', y, y', hx, hx', hy, hy', h1, h2⟩ := h n; (k x x' y y' hx hx' hy hy').mpr h2 h1
/-! The facts as formulas -/
section
variable {V : Ty → Type} {a b : Ty}
abbrev all1 (α : V (Ty.pred1 a)) : QF V := .all fun x => .app1 α x
abbrev none1 (α : V (Ty.pred1 a)) : QF V := .all fun x => .neg (.app1 α x)
abbrev some1 (α : V (Ty.pred1 a)) : QF V := ex fun x => .app1 α x
abbrev all2 (R : V (Ty.pred2 a b)) : QF V := .all fun x => .all fun y => .app2 R x y
abbrev none2 (R : V (Ty.pred2 a b)) : QF V := .all fun x => .all fun y => .neg (.app2 R x y)
/-- there is a universal class, and an empty one; and a universal relation -/
abbrev hasAll1 (V : Ty → Type) (a : Ty) : QF V := ex fun α : V (Ty.pred1 a) => all1 α
abbrev hasNone1 (V : Ty → Type) (a : Ty) : QF V := ex fun α : V (Ty.pred1 a) => none1 α
abbrev hasAll2 (V : Ty → Type) : QF V := ex fun R : V (Ty.pred2 .ind .ind) => all2 R
end
theorem hand {p q : QF (den F)} (h : holds p) (k : holds q) : holds (QF.and p q) := (struct F).holds_and.mpr ⟨h, k⟩
theorem hex {τ : Ty} {φ : den F τ → QF (den F)} (d : den F τ) (h : holds (φ d)) : holds (ex φ) := (struct F).holds_ex.mpr fun c => c ⟨d, h⟩
theorem all_iff {τ : Ty} {φ ψ : den F τ → QF (den F)} (h : ∀ x, holds (φ x) ↔ holds (ψ x)) : holds (.all fun x => iff (φ x) (ψ x)) := fun x => (struct F).holds_iff.mpr (h x)
/-- If X = Y is true of two classes of things, one function gives both. -/
theorem eq_vals (hF : Fit F) {k : Arg} {X Y : Sym (den F) (.cls k)} (h : holds (symEq (k := .cls k) X Y)) :
    ¬¬ ∃ φ : den F (Ty.pred1 k.ty), (∀ θ, holds (X (Arg.app k θ)) ↔ ¬¬ φ.1 θ.1) ∧ ∀ θ, holds (Y (Arg.app k θ)) ↔ ¬¬ φ.1 θ.1 := fun c =>
  (holds_el (.cls k) X _).mp h fun ⟨φ, hX, h⟩ => (holds_el (.cls k) Y _).mp h fun ⟨_, hY, h⟩ =>
    c ⟨φ, given1.mp hX, fun θ => (given1.mp hY θ).trans (ident1 hF h θ).symm.nn⟩
theorem eq_of_vals (hF : Fit F) {k : Arg} {X Y : Sym (den F) (.cls k)} {φ : den F (Ty.pred1 k.ty)} (hX : Given (M := struct F) (.cls k) X φ)
    (hY : Given (M := struct F) (.cls k) Y φ) : holds (symEq (k := .cls k) X Y) :=
  (holds_el (.cls k) X _).mpr fun c => c ⟨φ, hX, (holds_el (.cls k) Y _).mpr fun c => c ⟨φ, hY, ident_self hF φ⟩⟩
/-- a class of individuals with these members -/
theorem cl_gives (hF : Fit F) {X : Sym (den F) K} {χ : Nat → Prop} (h : ∀ x, holds (X x) ↔ ¬¬ χ x.1) : Given (M := struct F) K X (cl hF χ) := given1.mpr h
/-- `[(ια)(Φα)] . G(ια)(Φα)`, where Φα says that α has these members -/
theorem descCls_is (hF : Fit F) {Φ G : (den F .ind → QF (den F)) → QF (den F)} (χ : Nat → Prop) (h : ∀ θ : den F (Ty.pred1 .ind), holds (Φ (pf θ)) ↔ Is χ θ.1)
    (hG : holds (G (pf (cl hF χ)))) : holds (descCls Φ G) := hex (cl hF χ) (hand (all_iff fun θ => (h θ).trans
      ((cls_is hF θ (X := pf (cl hF χ)) fun _ => Iff.rfl).symm)) hG)
theorem all_is (α : den F (Ty.pred1 .ind)) {φ : den F .ind → QF (den F)} {χ : Nat → Prop} (h : ∀ x, holds (φ x) ↔ ¬¬ χ x.1) :
    holds (.all fun x => iff (.app1 α x) (φ x)) ↔ ¬¬ Is χ α.1 :=
  ⟨fun k c => c fun x => (Eqv.of_nn (((struct F).holds_iff.mp (k (num x))).trans (h (num x)))).symm,
   fun k x => (struct F).holds_iff.mpr ((Is.stable k x.1).symm.nn.trans (h x).symm)⟩
/-- a class of the type a with all its members, or with none -/
def full (F : Out) (a : Ty) : den F (Ty.pred1 a) := ⟨fun _ => True, fun _ => .const True⟩
def empty (F : Out) (a : Ty) : den F (Ty.pred1 a) := ⟨fun _ => False, fun _ => .const False⟩
theorem full_all (a : Ty) : holds (all1 (full F a)) := fun _ n => n trivial
theorem empty_none (a : Ty) : holds (none1 (empty F a)) := fun _ n => n id
end Far
end WithoutRed
end PM
namespace SpareRed
open Lean Meta Elab Term PM PM.WithoutRed
/-- the proof that a proposition fails where predicative functions of functions are matrices: the structure, the values of the letters, the facts, and
    that they are true -/
elab "fails% " c:ident fit:term:max "[" vs:term,* "]" e:term:max he:term:max : term => do
  let fit ← elabTerm fit none
  let ty ← whnfR (← inferType fit)
  unless ty.isAppOf ``Far.Fit do throwError "not a proof of Fit"
  failsFrom (← realizeGlobalConstNoOverloadWithInfo c) ``MatricesOnly ``Far.refute (mkApp (Lean.mkConst ``Far.den) ty.appArg!) #[none, some fit] vs.getElems e he
end SpareRed
namespace PM
namespace WithoutRed
open QF Far PStruct
open Arg (Sym)
namespace Far
variable {F : Out}

/-! ## A. Relations that go far out: D, ᗡ, C, sg and gs are not given, and F is -/
abbrev nil {T : Type} : Nat → T → Prop := fun _ _ => False
theorem nil_down {T : Type} : Down (nil (T := T)) := fun _ _ _ _ h => h
theorem nil_same {T : Type} {P : T → Prop} : ¬¬ ∃ n, ∀ x x', nil n x → nil n x' → Eqv (P x) (P x') := fun c => c ⟨0, fun _ _ h => h.elim⟩
/-- the null relation, and the relations of m to m alone, m ≥ n -/
def A : Out := out nil (Tail (· = no2) fun m => pair m m) nil
theorem fitA : Fit A := out_fit nil_down (tail_down _ _) nil_down (fun _ => nil_same)
  (fun x y => Tail.none (P := fun ρ : Nat → Nat → Prop => ρ x y) (fun _ e => e ▸ id) fun _ _ h k => h.1.symm.trans k.1) (fun _ => nil_same) fun _ _ _ h => h.elim
/-- `α = x̂{(∃y) . xRy}`, by which ✱33·01 defines D, is true for Λ and the null relation, and not for Λ and a relation of m to m. So it is with the identities by which ᗡ and C are
    defined. -/
theorem A_no (Φ : (Nat → Nat → Prop) → Nat → Prop) (h0 : ∀ x, ¬ Φ no2 x) (h1 : ∀ n, Φ (pair n n) n) :
    ¬ Local2 (Same (F := A)) (Beyond (a := K.ty)) (Same (F := A)) (Beyond (a := L.ty)) fun α R => Is (Φ R.1) α.1 :=
  not_right (cl fitA no1) fun n => ⟨re fitA no2, re fitA (pair n n), .inl rfl, .inr ⟨n, Nat.le_refl n, rfl⟩, fun x => ⟨fun _ => id, fun _ => h0 x⟩, fun h => h.at_ (h1 n) id⟩
theorem A_D : holds (.neg (GivenD (den A) .ind .ind)) := fun h => (givenD fitA).mp h (A_no dm (fun _ ⟨_, h⟩ => h) fun n => ⟨n, rfl, rfl⟩)
theorem A_convD : holds (.neg (GivenConvD (den A) .ind .ind)) := fun h => (givenConvD fitA).mp h (A_no cd (fun _ ⟨_, h⟩ => h) fun n => ⟨n, rfl, rfl⟩)
theorem A_C : holds (.neg (GivenC (den A) .ind)) := fun h => (givenC fitA).mp h (A_no fd (fun _ ⟨_, h⟩ => h.elim id id) fun n => ⟨n, .inl ⟨rfl, rfl⟩⟩)
theorem A_F : holds (GivenF (den A) .ind) := (givenF fitA).mpr fun c => c (of_ind fitA (fun x _ _ k => (fd_same k x.1).neg.neg) fun x =>
  Beyond.of (F := A) (a := L.ty) (P := fun ρ => ¬¬ fd ρ x.1) (Tail.none (fun _ e n => n fun ⟨_, h⟩ => by rw [e] at h; exact h.elim id id)
    fun m m' h k => Decidable.of_not_not fun n => h fun ⟨_, h⟩ => k fun ⟨_, k⟩ => n ((h.elim (·.1) (·.2)).symm.trans (k.elim (·.1) (·.2)))))
/-- For the null relation nothing has it to anything: the relation of Λ to every y -/
def toNone : den A (Ty.pred2 (Ty.pred1 .ind) .ind) := ⟨fun θ _ => Is no1 θ, fun _ => still (fun _ _ h => h) (fun _ _ h => h) fun h _ =>
  Eqv.of (Is.congr (fun _ => Eqv.refl _) (Is.of_same h))⟩
/-- `A = R⃗` is true of this relation and the null relation, and not of it and a relation of m to m. -/
theorem A_sg : holds (.neg (GivenSg (den A))) := fun h => (givenSg fitA).mp h (not_right toNone fun n =>
  ⟨re fitA no2, re fitA (pair n n), .inl rfl, .inr ⟨n, Nat.le_refl n, rfl⟩, fun _ _ => ⟨fun h c => c h, Is.stable⟩,
    fun h => ((h (cl fitA no1) (num n)).mpr fun c => c fun _ => Eqv.refl _).at_ (x := n) ⟨rfl, rfl⟩ id⟩)
theorem A_gs : holds (.neg (GivenGs (den A))) := fun h => (givenGs fitA).mp h (not_right toNone fun n =>
  ⟨re fitA no2, re fitA (pair n n), .inl rfl, .inr ⟨n, Nat.le_refl n, rfl⟩, fun _ _ => ⟨fun h c => c h, Is.stable⟩,
    fun h => ((h (cl fitA no1) (num n)).mpr fun c => c fun _ => Eqv.refl _).at_ (x := n) ⟨rfl, rfl⟩ id⟩)
/-- the universal class, and the universal relation -/
abbrev V1 : den A (Ty.pred1 .ind) := cl fitA all1'
abbrev V2 : den A (Ty.pred2 .ind .ind) := re fitA all2'
theorem V1_all : holds (all1 V1) := fun _ n => n trivial
theorem V2_all : holds (all2 V2) := fun _ _ n => n trivial
theorem toNone_val : holds (.all fun α => .all fun y => iff (.app2 toNone α y) (.all fun x => iff (.app1 α x) (.app2 (re fitA no2) x y))) := fun _ _ =>
  (struct A).holds_iff.mpr ⟨fun h x => (struct A).holds_iff.mpr (Is.stable h x.1).symm.nn, fun h c => c fun x => (Eqv.of_nn ((struct A).holds_iff.mp (h (num x)))).symm⟩

end Far
/-- ✱33·51 `x ∈ C‘R . ≡ . xFR` -/
theorem not_33_51_functions : notTheorem% q33_51 MatricesOnly := fails% q33_51 fitA [num 0, V2]
  (fun V _ R => QF.and (QF.and (.neg (GivenC V .ind)) (GivenF V .ind)) (all2 R)) (hand (hand A_C A_F) V2_all)
/-- ✱35·92 `(∃α) . P = α ↑ α . ⊃ : R ⪽ P . ≡ . C‘R ⊂ C‘P` -/
theorem not_35_92_functions : notTheorem% q35_92 MatricesOnly := fails% q35_92 fitA [V2, V2]
  (fun V P R => QF.and (QF.and (.neg (GivenC V .ind)) (hasAll1 V .ind)) (QF.and (all2 R) (all2 P))) (hand (hand A_C (hex V1 V1_all)) (hand V2_all V2_all))
/-- ✱35·93 `(R) . φ(D‘R) . ≡ . (α) . φα` -/
theorem not_35_93_functions : notTheorem% q35_93 MatricesOnly := fails% q35_93 fitA [full A _]
  (fun V φ => QF.and (QF.and (.neg (GivenD V .ind .ind)) (hasAll2 V)) (all1 φ)) (hand (hand A_D (hex V2 V2_all)) (full_all _))
/-- ✱35·931 `(R) . φ(ᗡ‘R) . ≡ . (α) . φα` -/
theorem not_35_931_functions : notTheorem% q35_931 MatricesOnly := fails% q35_931 fitA [full A _]
  (fun V φ => QF.and (QF.and (.neg (GivenConvD V .ind .ind)) (hasAll2 V)) (all1 φ)) (hand (hand A_convD (hex V2 V2_all)) (full_all _))
/-- ✱35·932 `(R) . φ(C‘R) . ≡ . (α) . φα` -/
theorem not_35_932_functions : notTheorem% q35_932 MatricesOnly := fails% q35_932 fitA [full A _]
  (fun V φ => QF.and (QF.and (.neg (GivenC V .ind)) (hasAll2 V)) (all1 φ)) (hand (hand A_C (hex V2 V2_all)) (full_all _))
/-- ✱35·94 `(∃R) . φ(D‘R) . ≡ . (∃α) . φα` -/
theorem not_35_94_functions : notTheorem% q35_94 MatricesOnly := fails% q35_94 fitA [full A _]
  (fun V φ => QF.and (QF.and (.neg (GivenD V .ind .ind)) (hasAll1 V .ind)) (all1 φ)) (hand (hand A_D (hex V1 V1_all)) (full_all _))
/-- ✱35·941 `(∃R) . φ(ᗡ‘R) . ≡ . (∃α) . φα` -/
theorem not_35_941_functions : notTheorem% q35_941 MatricesOnly := fails% q35_941 fitA [full A _]
  (fun V φ => QF.and (QF.and (.neg (GivenConvD V .ind .ind)) (hasAll1 V .ind)) (all1 φ)) (hand (hand A_convD (hex V1 V1_all)) (full_all _))
/-- ✱35·942 `(∃R) . φ(C‘R) . ≡ . (∃α) . φα` -/
theorem not_35_942_functions : notTheorem% q35_942 MatricesOnly := fails% q35_942 fitA [full A _]
  (fun V φ => QF.and (QF.and (.neg (GivenC V .ind)) (hasAll1 V .ind)) (all1 φ)) (hand (hand A_C (hex V1 V1_all)) (full_all _))
/-- ✱32·22 `E!sg‘R` -/
theorem not_32_22_functions : notTheorem% q32_22 MatricesOnly := fails% q32_22 fitA [V2] (fun V _ => .neg (GivenSg V)) A_sg
/-- ✱32·221 `E!gs‘R` -/
theorem not_32_221_functions : notTheorem% q32_221 MatricesOnly := fails% q32_221 fitA [V2] (fun V _ => .neg (GivenGs V)) A_gs
/-- ✱32·24 `sg‘R̆ = gs‘R` -/
theorem not_32_24_functions : notTheorem% q32_24 MatricesOnly := fails% q32_24 fitA [V2] (fun V _ => .neg (GivenSg V)) A_sg
/-- ✱32·241 `gs‘R̆ = sg‘R` -/
theorem not_32_241_functions : notTheorem% q32_241 MatricesOnly := fails% q32_241 fitA [V2] (fun V _ => .neg (GivenSg V)) A_sg
/-- ✱32·2 `A sg R . ≡ . A = R⃗` -/
theorem not_32_2_functions : notTheorem% q32_2 MatricesOnly := fails% q32_2 fitA [toNone, re fitA no2]
  (fun V A R => QF.and (.neg (GivenSg V)) (.all fun α => .all fun y => iff (.app2 A α y) (.all fun x => iff (.app1 α x) (.app2 R x y)))) (hand A_sg toNone_val)
/-- ✱32·201 `A gs R . ≡ . A = R⃖` -/
theorem not_32_201_functions : notTheorem% q32_201 MatricesOnly := fails% q32_201 fitA [toNone, re fitA no2]
  (fun V A R => QF.and (.neg (GivenGs V)) (.all fun α => .all fun y => iff (.app2 A α y) (.all fun x => iff (.app1 α x) (.app2 R y x)))) (hand A_gs toNone_val)
/-- ✱37·31 `sg‘(P | Q) = P_∈ | Q⃗` -/
theorem not_37_31_functions : notTheorem% q37_31 MatricesOnly := fails% q37_31 fitA [V2, V2] (fun V _ _ => .neg (GivenSg V)) A_sg
/-- ✱37·311 `gs‘(P | Q) = (Q̆)_∈ | P⃖` -/
theorem not_37_311_functions : notTheorem% q37_311 MatricesOnly := fails% q37_311 fitA [V2, V2] (fun V _ _ => .neg (GivenGs V)) A_gs
/-- ✱37·74 `β ⊂ ᗡ‘R . ≡ : α ∈ R⃗‘‘β . ⊃_α . ∃!α` -/
theorem not_37_74_functions : notTheorem% q37_74 MatricesOnly := fails% q37_74 fitA [V2, V1]
  (fun V R β => QF.and (.neg (GivenConvD V .ind .ind)) (QF.and (all2 R) (all1 β))) (hand A_convD (hand V2_all V1_all))
/-- ✱37·75 `α ⊂ D‘R . ≡ : β ∈ R⃖‘‘α . ⊃_β . ∃!β` -/
theorem not_37_75_functions : notTheorem% q37_75 MatricesOnly := fails% q37_75 fitA [V2, V1]
  (fun V R α => QF.and (.neg (GivenD V .ind .ind)) (QF.and (all2 R) (all1 α))) (hand A_D (hand V2_all V1_all))
namespace Far
/-! For ✱37·24 the premiss is to be true: R_∈ is given, and D of it, relations of classes and of classes of classes being near nothing here. -/
section
variable (ρ : Nat → Nat → Prop)
/-- R_∈, and D‘R_∈ -/
def epsA : den A (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)) := ⟨fun θ η => Is (im ρ η) θ, fun _ => still (fun _ _ h => h) (fun _ _ h => h) fun h k =>
  Eqv.of (Is.congr (im_same ρ k) (Is.of_same h))⟩
def domEpsA : den A (Ty.pred1 (Ty.pred1 .ind)) := ⟨fun θ => ∃ η : den A (Ty.pred1 .ind), Is (im ρ η.1) θ, fun _ => ⟨fun h => Eqv.ex fun _ =>
  Eqv.of (Is.congr (fun _ => Eqv.refl _) (Is.of_same h)), fun c => c ⟨0, fun _ _ h => h.elim⟩⟩⟩
theorem epsA_given : Given (M := struct A) (.rel K K) (pf2 (re fitA ρ))₍∈₎ (epsA ρ) := given2.mpr fun θ η =>
  (cls_is fitA θ (holds_im (re fitA ρ) η)).trans ⟨fun h c => c h, Is.stable⟩
/-- `κ = D‘Φ` for a class of classes κ and a relation Φ of classes -/
theorem domCC (κ : den A (Ty.pred1 (Ty.pred1 .ind))) (Φ : den A (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind))) :
    holds (DomCC (clsApp κ) (relCCApp Φ)) ↔ ∀ θ : den A (Ty.pred1 .ind), (¬¬ ∃ η : den A (Ty.pred1 .ind), Φ.1 θ.1 η.1) ↔ ¬¬ κ.1 θ.1 :=
  (eq1 (k := K) fitA κ fun α => clsEx fun β => relCCHolds α (relCCApp Φ) β).trans
    (forall_congr' fun θ => iff_both (holds_ex' fun η => rel2 (k := K) (l := K) Φ θ η) Iff.rfl)
theorem domCC_given : ¬¬ ∃ ψ, Given (M := struct A) (.rel (.cls K) (.rel K K)) DomCC ψ := there2.mpr fun c =>
  c (still (fun _ _ h => h) (fun _ _ h => h) fun h k => Eqv.of ((domCC _ _).trans (Iff.trans (forall_congr' fun θ =>
    iff_both (Eqv.ex fun η => k θ η).nn (h θ).nn) (domCC _ _).symm)))
theorem premiss_37_24 (α : den A (Ty.pred1 .ind)) (h : ∃ η : den A (Ty.pred1 .ind), Is (im ρ η.1) α.1) :
    holds (descClsCls (clsClsDescFunCC DomCC (pf2 (re fitA ρ))₍∈₎) fun κ => pf α ∈ κ) :=
  (struct A).holds_ex.mpr fun c => domCC_given fun ⟨_, hψ⟩ => c ⟨domEpsA ρ, (struct A).holds_and.mpr ⟨fun κ => (struct A).holds_iff.mpr
    (Iff.trans (rel_of_given (k := .cls K) (l := .rel K K) hψ (given_app (.cls K) κ) (epsA_given ρ)) ((domCC κ (epsA ρ)).trans
      ((eq1 (k := K) fitA κ fun α => clsApp (domEpsA ρ) α).trans (forall_congr' fun θ => iff_both (val1 (k := K) (domEpsA ρ) θ) Iff.rfl)).symm)),
    (mem1 (k := K) (domEpsA ρ) α).mpr fun c => c h⟩⟩
end
theorem no_sub_dom {V : Ty → Type} {S : Sys V} (hS : Low false S) (R : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) :
    QThm S (imp (.neg (GivenD V .ind .ind)) (.neg (descCls (𝐃 ʻ pf2 R) fun γ => pf α ⊂ γ))) := byFacts% hS
end Far
/-- ✱37·24 `α ∈ D‘R_∈ . ⊃ . α ⊂ D‘R` -/
theorem not_37_24_functions : notTheorem% q37_24 MatricesOnly := fun _ hS h => refute fitA (hS _) (no_imp (no_sub_dom (low_built _) V2 V1))
  (hand (premiss_37_24 all2' V1 ⟨V1, fun _ => ⟨fun c _ => c ⟨0, trivial, trivial⟩, fun c _ => c trivial⟩⟩) A_D) (h _ V2 V1)
end WithoutRed
end PM

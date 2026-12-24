import PM.Reducibility.Extension
import PM.Models.Tables
import PM.Models.Cohen
import PM.Star12
import PM.Star20
/-!
  The axiom of reducibility with functions of a fixed n-th order in place of predicative ones (Introduction
  p. 61; claim B14 of docs/PM_CLAIMS.md).

  p. 61: "all the purposes served by the axiom of reducibility are equally well served if we assume that there
  is always a function of the nth order (where n is fixed) which is formally equivalent to φx̂, whatever may be
  the order of φx̂. Here we shall mean by "a function of the nth order" a function of the nth order relative to
  the arguments to φx̂; thus if these arguments are absolutely of the mth order, we assume the existence of a
  function formally equivalent to φx̂ whose absolute order is the m + nth. The axiom of reducibility in the
  form assumed above takes n = 1 …. It is also unnecessary that n should be the same for different values of
  m; what is necessary is that n should be constant so long as m is constant. What is needed is that, where
  extensional functions of functions are concerned, we should be able to deal with any a-function by means of
  some formally equivalent function of a given type, …; but it does not matter what the given type is."

  The statement: `fn1 a k` is the type of functions of an `a` of order k + 1 relative to it
  (`check_nth_order_p61`), so PM's n is an excess k = n − 1. `NthAx n n₂` is the axiom (∃f) : φx . ≡ₓ . f x
  with f of the type `fn1 a (n a)`, and its analogue for two variables with f of the type
  `fn2 a b (n₂ a b)`, where `n` gives the excess for each type of argument and `n₂` for each pair of types.
  A constant `n` is PM's first form; an `n` that depends on the order of the argument is PM's second. Here it may also
  differ at two types of argument of the same order, so "what is necessary" in PM's last clause is not
  needed for the results below. With excess 0 it is ✱12·1 and ✱12·11 (`nthAx_zero_iff`). φ is a schema, of
  any order, as in ✱12·1. The system with it in place of ✱12·1, ✱12·11 is `QThmWith S (NthAx n n₂)`, S a
  system without them.

  *The reading of "all the purposes" that is checked.* PM explains the purpose by extensional functions of
  functions: any function of a given argument can be dealt with by means of a formally equivalent one of a
  given type. One reading of the claim leaves the hierarchy as it is and changes only the order of the
  representative used. That reading is not stated here. What is checked is another: the theorems the axiom
  gives, each compared with the same formula in which the functions of n-th order take the place of the
  predicative ones, in PM's definitions of identity (✱13·01), of classes (✱20·01) and of relations
  (✱21·01), and in the types of the arguments and of the variables. That is a change of types,
  `Ty.relabel`, `QF.relabel`; it turns ✱13·01 and ✱20·01 into the definitions with n-th order functions
  (`check_relabel_ident`, `check_relabel_cls`). Whether it captures PM's use of representatives in a fixed
  hierarchy is a separate question.

  Results.
  - *Without comprehension the theorems correspond under an exchange of orders.* The numbered propositions of
    ✱13–✱25, as formalized here, use ✱12·1 and ✱12·11 where they need reducibility, and none uses the
    comprehension rule. Exchange, at each type of argument and at each pair of types, the predicative
    functions and those of the chosen order (`swap0`): a formula is a theorem of ✱1–✱11 with ✱12·1 and
    ✱12·11 if and only if its relabelling is a theorem of ✱1–✱11 with the n-th order form (`red_iff_nth`),
    and every formula is a theorem with the n-th order form if and only if the formula relabelled back is a
    theorem with ✱12·1 and ✱12·11 (`nth_iff_red`). The other rules of these systems impose no bound on
    orders.
  - *With comprehension, one direction.* Comprehension does consult orders, and the exchange, where it
    changes anything, does not meet the condition that `qthm_relabel` puts on a relabelling there; raising
    the excess of every function by the chosen amount, in the types of its arguments too, does. Every
    theorem of the full system, so relabelled, is a theorem of the system with comprehension and the n-th
    order form, in each of the four styles (`full_to_nth`). The converse, read at every variable family and
    for every formula there, is false if the chosen excess is above 0 at some type of argument or at some
    pair of types (`not_full_to_nth_converse`): raising leaves out some types of functions, and at a family
    with too few variables of such a type the system with the n-th order form proves every formula, while
    the system it is compared with does not (`full_to_nth_converse_fails`,
    `full_to_nth_converse_fails_empty`). These are families of the kind PM/Trap.lean describes, so this is
    no result about PM's claim. Open: the converse for formulas given uniformly at every family, and at
    families restricted so that comprehension at the types left out does no harm.
  - *With the types and definitions left as they are.* Suppose the chosen excesses are all above 0, for
    functions of one argument and of two. In each of the four styles, with or without comprehension, the
    n-th order form does not give ✱12·1 for a second-order function variable of individuals, as a schema
    uniform in the variable family and that variable (`not_nth_12_1`). Without comprehension it does not
    give ✱13·101 with ✱13·01's identity, as a schema uniform in the family, the function ψ of individuals
    and the two individuals (`not_nth_13_101`); with identity defined by functions of the chosen order,
    ✱13·101 is a theorem for every function (`identAt_imp_of_nth`). Conversely the full system proves every
    instance of the n-th order form in each of the four styles (`nthAx_of_full`), and ✱12·1 and ✱12·11
    without comprehension do not give it, if the excess chosen for functions of individuals is above 0, as a
    schema uniform in the family and the function φ of individuals (`not_red_nth`).
  Every declaration here uses no axiom.
-/
namespace PM
open QF

variable {V : Ty → Type}

/-- "There is always a function of the nth order (where n is fixed) which is formally equivalent to φx̂,
    whatever may be the order of φx̂" (p. 61), as a set of formulas: f is of the type `fn1 a (n a)`, of order
    n a + 1 relative to its argument; and the analogue for two variables. -/
inductive NthAx (n : Ty → Nat) (n₂ : Ty → Ty → Nat) : QF V → Prop where
  | one {a : Ty} (φ : V a → QF V) :
      NthAx n n₂ (ex (τ := .fn1 a (n a)) fun f => fiff φ fun x => .app1 f x)
  | two {a b : Ty} (φ : V a → V b → QF V) :
      NthAx n n₂ (ex (τ := .fn2 a b (n₂ a b)) fun f => .all fun x => .all fun y => iff (φ x y) (.app2 f x y))

/-- p. 61: "if these arguments are absolutely of the mth order, we assume the existence of a function …
    whose absolute order is the m + nth"; here n = k + 1. -/
theorem check_nth_order_p61 (a : Ty) (k : Nat) : (Ty.fn1 a k).ord = a.ord + (k + 1) :=
  (Nat.add_assoc a.ord 1 k).trans (congrArg (a.ord + ·) (Nat.add_comm 1 k))

/-- "The axiom of reducibility in the form assumed above takes n = 1" (p. 61): excess 0. -/
theorem nthAx_zero_iff (p : QF V) : NthAx (fun _ => 0) (fun _ _ => 0) p ↔ RedAx p :=
  ⟨fun h => match h with | .one φ => .one φ | .two φ => .two φ,
   fun h => match h with | .one φ => .one φ | .two φ => .two φ⟩

/-! ## From an order to a higher one, by comprehension -/

/-- A function of excess j formally equivalent to χ gives one of excess k ≥ j, if each function variable of
    excess j < k has a formally equivalent function of excess k. -/
theorem Arity.rep_raise1 {S : Sys V} {Ax : QF V → Prop} {a : Ty} {j k : Nat} (hjk : j ≤ k)
    {χ : V a → QF V} (h : QThmWith S Ax ((Arity.one a j).rep χ))
    (hg : j < k → ∀ g : V (.fn1 a j), QThmWith S Ax ((Arity.one a k).rep fun x => .app1 g x)) :
    QThmWith S Ax ((Arity.one a k).rep χ) :=
  match Nat.eq_or_lt_of_le hjk with
  | .inl e => e ▸ h
  | .inr hlt => show Der S Ax [] _ from .exElim h fun g =>
      Arity.rep_congr _ (fun x => .allElim .hyp x) (.lift _ (hg hlt g))

/-- The same for two arguments. -/
theorem Arity.rep_raise2 {S : Sys V} {Ax : QF V → Prop} {a b : Ty} {j k : Nat} (hjk : j ≤ k)
    {χ : V a × V b → QF V} (h : QThmWith S Ax ((Arity.two a b j).rep χ))
    (hg : j < k → ∀ g : V (.fn2 a b j), QThmWith S Ax ((Arity.two a b k).rep fun i => .app2 g i.1 i.2)) :
    QThmWith S Ax ((Arity.two a b k).rep χ) :=
  match Nat.eq_or_lt_of_le hjk with
  | .inl e => e ▸ h
  | .inr hlt => show Der S Ax [] _ from .exElim h fun g =>
      Arity.rep_congr _ (fun i => (Arity.two a b j).elim .hyp i) (.lift _ (hg hlt g))

/-- The style admits g x̂ as a function of excess k when g has a lower excess j < k (and likewise for two
    arguments). -/
structure Style.AdmitsLowerApp (st : Style V) : Prop where
  app1 : ∀ {a : Ty} {j k : Nat} (g : V (.fn1 a j)), j < k → st.adm1 k fun x => .app1 g x
  app2 : ∀ {a b : Ty} {j k : Nat} (g : V (.fn2 a b j)), j < k → st.adm2 k fun x y => .app2 g x y

/-- Each of the four styles does. -/
theorem admitsLowerApp_of (P : PredReading) (R : RealReading) : (Style.of P R : Style V).AdmitsLowerApp := by
  have hlt : ∀ m {j k : Nat}, j < k → m + j < m + k := fun m _ _ h => Nat.add_lt_add_left h m
  have h0 : ∀ {j k : Nat} {p : QF V}, j < k → k = 0 → IsMatrix p :=
    fun h e => absurd (e ▸ h) (Nat.not_lt_zero _)
  cases P <;> cases R
  · exact ⟨fun _ h _ => ⟨.app1 (Nat.le_of_lt (hlt _ h)), h0 h⟩,
      fun _ h _ _ => ⟨.app2 (Nat.le_of_lt (hlt _ h)), h0 h⟩⟩
  · exact ⟨fun _ h _ => ⟨.app1 (hlt _ h), h0 h⟩, fun _ h _ _ => ⟨.app2 (hlt _ h), h0 h⟩⟩
  · exact ⟨fun _ h _ => .app1 (Nat.le_of_lt (hlt _ h)), fun _ h _ _ => .app2 (Nat.le_of_lt (hlt _ h))⟩
  · exact ⟨fun _ h _ => .app1 (hlt _ h), fun _ h _ _ => .app2 (hlt _ h)⟩

/-- The full system proves the n-th order form, whatever the order chosen, in each of the four styles: ✱12·1
    gives a predicative function, and comprehension one of the chosen order formally equivalent to it. -/
theorem nthAx_of_full (P : PredReading) (R : RealReading) {n : Ty → Nat} {n₂ : Ty → Ty → Nat} {p : QF V}
    (h : NthAx n n₂ p) : QThm (Sys.full (Style.of P R)) p :=
  (qthmWith_red_iff true (Style.of P R) p).mp <| match h with
    | .one φ => Arity.rep_raise1 (Nat.zero_le _) (.ax (.one φ)) fun hlt g =>
        .base (.compr1 rfl _ ((admitsLowerApp_of P R).app1 g hlt))
    | .two φ => Arity.rep_raise2 (χ := fun i => φ i.1 i.2) (Nat.zero_le _) (.ax (.two φ)) fun hlt g =>
        .base (.compr2 rfl (fun x y => .app2 g x y) ((admitsLowerApp_of P R).app2 g hlt))

/-! ## Relabelling the orders

  `ρ b k` is the new excess of the functions of excess k of an argument whose (relabelled) type is b; `ρ₂`
  likewise for two arguments. -/

/-- Change the excess of every type of functions occurring in a type, by ρ and ρ₂. -/
def Ty.relabel (ρ : Ty → Nat → Nat) (ρ₂ : Ty → Ty → Nat → Nat) : Ty → Ty
  | .ind => .ind
  | .fn1 a k => .fn1 (a.relabel ρ ρ₂) (ρ (a.relabel ρ ρ₂) k)
  | .fn2 a b k => .fn2 (a.relabel ρ ρ₂) (b.relabel ρ ρ₂) (ρ₂ (a.relabel ρ ρ₂) (b.relabel ρ ρ₂) k)

/-- The family whose variables of type τ are the variables of V of the relabelled type. -/
abbrev Relabelled (ρ : Ty → Nat → Nat) (ρ₂ : Ty → Ty → Nat → Nat) (V : Ty → Type) : Ty → Type :=
  fun τ => V (τ.relabel ρ ρ₂)

section
variable (ρ : Ty → Nat → Nat) (ρ₂ : Ty → Ty → Nat → Nat)

/-- The same formula with its types relabelled: each application and each quantifier is kept, at the
    relabelled type. -/
def QF.relabel : QF (Relabelled ρ ρ₂ V) → QF V
  | .atom P xs => .atom P xs
  | @QF.app1 _ a k f x => @QF.app1 V (a.relabel ρ ρ₂) (ρ (a.relabel ρ ρ₂) k) f x
  | @QF.app2 _ a b k f x y =>
      @QF.app2 V (a.relabel ρ ρ₂) (b.relabel ρ ρ₂) (ρ₂ (a.relabel ρ ρ₂) (b.relabel ρ ρ₂) k) f x y
  | .neg p => .neg p.relabel
  | .or p q => .or p.relabel q.relabel
  | @QF.all _ τ φ => @QF.all V (τ.relabel ρ ρ₂) fun x => (φ x).relabel

/-- A theorem of a system with ✱12·1 and ✱12·11, relabelled, is a theorem of the system in which they are
    replaced by the form whose functions have the excess that ρ gives to 0. If the systems have
    comprehension, ρ may not give any excess less than that, and the style must admit applications of lower
    functions. -/
theorem qthm_relabel {c : Bool} {st : Style (Relabelled ρ ρ₂ V)} {st' : Style V}
    (hc : c = true → st'.AdmitsLowerApp ∧ (∀ b j, ρ b 0 ≤ ρ b j) ∧ ∀ a b j, ρ₂ a b 0 ≤ ρ₂ a b j)
    {p : QF (Relabelled ρ ρ₂ V)} (h : QThm ⟨c, true, st⟩ p) :
    QThmWith ⟨c, false, st'⟩ (NthAx (fun b => ρ b 0) fun a b => ρ₂ a b 0) (p.relabel ρ ρ₂) := by
  induction h with
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | taut p => exact .base (.taut _)
  | add p q => exact .base (.add _ _)
  | perm p q => exact .base (.perm _ _)
  | assoc p q r => exact .base (.assoc _ _ _)
  | sum p q r => exact .base (.sum _ _ _)
  | inst φ y => exact .base (.inst (fun x => QF.relabel (V := V) ρ ρ₂ (φ x)) y)
  | gen _ ih => exact .gen ih
  | distrib p φ =>
    exact .base (.distrib (p.relabel (V := V) ρ ρ₂) fun x => QF.relabel (V := V) ρ ρ₂ (φ x))
  | @red1 a _ φ => exact .ax (.one (a := a.relabel ρ ρ₂) fun x => QF.relabel (V := V) ρ ρ₂ (φ x))
  | @red2 a b _ φ =>
    exact .ax (.two (a := a.relabel ρ ρ₂) (b := b.relabel ρ ρ₂) fun x y =>
      QF.relabel (V := V) ρ ρ₂ (φ x y))
  | @compr1 a k hS ψ _ =>
    exact Arity.rep_raise1 (a := a.relabel ρ ρ₂) ((hc hS).2.1 _ k)
      (.ax (.one fun x => QF.relabel (V := V) ρ ρ₂ (ψ x))) fun hlt g =>
      .base (.compr1 (S := ⟨c, false, st'⟩) hS _ ((hc hS).1.app1 g hlt))
  | @compr2 a b k hS ψ _ =>
    exact Arity.rep_raise2 (a := a.relabel ρ ρ₂) (b := b.relabel ρ ρ₂)
      (χ := fun i => QF.relabel (V := V) ρ ρ₂ (ψ i.1 i.2)) ((hc hS).2.2 _ _ k)
      (.ax (.two (a := a.relabel ρ ρ₂) (b := b.relabel ρ ρ₂) fun x y =>
        QF.relabel (V := V) ρ ρ₂ (ψ x y))) fun hlt g =>
      .base (.compr2 (S := ⟨c, false, st'⟩) hS (fun x y => .app2 g x y) ((hc hS).1.app2 g hlt))

/-- The relabelling in the other direction, where ρ is its own inverse at each type of argument. -/
def Ty.unlabel : Ty → Ty
  | .ind => .ind
  | .fn1 b k => .fn1 (b.unlabel) (ρ b k)
  | .fn2 a b k => .fn2 (a.unlabel) (b.unlabel) (ρ₂ a b k)

variable {ρ ρ₂}

theorem Ty.relabel_unlabel (h1 : ∀ b k, ρ b (ρ b k) = k) (h2 : ∀ a b k, ρ₂ a b (ρ₂ a b k) = k) :
    ∀ τ : Ty, (τ.unlabel ρ ρ₂).relabel ρ ρ₂ = τ
  | .ind => rfl
  | .fn1 b k => by
    show Ty.fn1 ((b.unlabel ρ ρ₂).relabel ρ ρ₂) (ρ ((b.unlabel ρ ρ₂).relabel ρ ρ₂) (ρ b k)) = _
    rw [relabel_unlabel h1 h2 b, h1]
  | .fn2 a b k => by
    show Ty.fn2 ((a.unlabel ρ ρ₂).relabel ρ ρ₂) ((b.unlabel ρ ρ₂).relabel ρ ρ₂)
      (ρ₂ ((a.unlabel ρ ρ₂).relabel ρ ρ₂) ((b.unlabel ρ ρ₂).relabel ρ ρ₂) (ρ₂ a b k)) = _
    rw [relabel_unlabel h1 h2 a, relabel_unlabel h1 h2 b, h2]

theorem Ty.unlabel_relabel (h1 : ∀ b k, ρ b (ρ b k) = k) (h2 : ∀ a b k, ρ₂ a b (ρ₂ a b k) = k) :
    ∀ τ : Ty, (τ.relabel ρ ρ₂).unlabel ρ ρ₂ = τ
  | .ind => rfl
  | .fn1 b k => by
    show Ty.fn1 ((b.relabel ρ ρ₂).unlabel ρ ρ₂) (ρ _ (ρ _ k)) = _
    rw [unlabel_relabel h1 h2 b, h1]
  | .fn2 a b k => by
    show Ty.fn2 ((a.relabel ρ ρ₂).unlabel ρ ρ₂) ((b.relabel ρ ρ₂).unlabel ρ ρ₂) (ρ₂ _ _ (ρ₂ _ _ k)) = _
    rw [unlabel_relabel h1 h2 a, unlabel_relabel h1 h2 b, h2]

/-- A value at an equal type. -/
def reType {W : Ty → Type} {σ τ : Ty} (h : σ = τ) (x : W σ) : W τ := h ▸ x

theorem reType_reType {W : Ty → Type} {σ τ : Ty} (h : σ = τ) (h' : τ = σ) (x : W σ) :
    reType h' (reType h x) = x := by subst h; rfl

theorem reType_heq {W : Ty → Type} {σ τ : Ty} (h : σ = τ) (x : W σ) : HEq (reType h x) x := by
  subst h; exact HEq.rfl

/-- The formula relabelled in the other direction. Its variables pass between a type and the type
    relabelled back and forth, which are equal. -/
def QF.unlabel (h : ∀ τ : Ty, (τ.unlabel ρ ρ₂).relabel ρ ρ₂ = τ) : QF V → QF (Relabelled ρ ρ₂ V)
  | .atom P xs => .atom P xs
  | @QF.app1 _ a k f x => @QF.app1 (Relabelled ρ ρ₂ V) (a.unlabel ρ ρ₂) (ρ a k)
      (reType (W := V) (h (.fn1 a k)).symm f) (reType (W := V) (h a).symm x)
  | @QF.app2 _ a b k f x y => @QF.app2 (Relabelled ρ ρ₂ V) (a.unlabel ρ ρ₂) (b.unlabel ρ ρ₂) (ρ₂ a b k)
      (reType (W := V) (h (.fn2 a b k)).symm f) (reType (W := V) (h a).symm x) (reType (W := V) (h b).symm y)
  | .neg p => .neg (p.unlabel h)
  | .or p q => .or (p.unlabel h) (q.unlabel h)
  | @QF.all _ τ φ => @QF.all (Relabelled ρ ρ₂ V) (τ.unlabel ρ ρ₂) fun x =>
      (φ (reType (W := V) (h τ) x)).unlabel h

end

/-- Applications of equal functions to equal arguments, at equal types. -/
theorem app1_heq {W : Ty → Type} {a b : Ty} {j k : Nat} (ha : a = b) (hj : j = k) {f : W (.fn1 a j)}
    {g : W (.fn1 b k)} {x : W a} {y : W b} (hf : HEq f g) (hx : HEq x y) :
    QF.app1 f x = QF.app1 g y := by
  subst ha; subst hj; cases hf; cases hx; rfl

/-- The same for two arguments. -/
theorem app2_heq {W : Ty → Type} {a a' b b' : Ty} {j k : Nat} (ha : a = a') (hb : b = b') (hj : j = k)
    {f : W (.fn2 a b j)} {g : W (.fn2 a' b' k)} {x : W a} {x' : W a'} {y : W b} {y' : W b'}
    (hf : HEq f g) (hx : HEq x x') (hy : HEq y y') : QF.app2 f x y = QF.app2 g x' y' := by
  subst ha; subst hb; subst hj; cases hf; cases hx; cases hy; rfl

section
variable {W : Ty → Type} {S : Sys W} {Ax : QF W → Prop}

/-! Formulas provably equivalent part by part (✱4·2, ✱4·11, ✱4·39, ✱10·271). -/

theorem QThmWith.iffRefl (p : QF W) : QThmWith S Ax (iff p p) := .base (QL.t4_2 p)
theorem QThmWith.iffOfEq {p q : QF W} (h : p = q) : QThmWith S Ax (iff p q) := h ▸ .iffRefl p
theorem QThmWith.iffNeg {p q : QF W} (h : QThmWith S Ax (iff p q)) : QThmWith S Ax (iff (.neg p) (.neg q)) :=
  have h : Der S Ax [] (iff p q) := h
  show Der S Ax [] _ from .iffIntro (.negIntro (.absurd (.iffMpr (.weak (.weak h)) .hyp) .hyp1))
    (.negIntro (.absurd (.iffMp (.weak (.weak h)) .hyp) .hyp1))
theorem QThmWith.iffOr {p q p' q' : QF W} (h : QThmWith S Ax (iff p q)) (h' : QThmWith S Ax (iff p' q')) :
    QThmWith S Ax (iff (.or p p') (.or q q')) :=
  have h : Der S Ax [] (iff p q) := h
  have h' : Der S Ax [] (iff p' q') := h'
  show Der S Ax [] _ from .iffIntro
    (.orElim .hyp (.inl (.iffMp (.weak (.weak h)) .hyp)) (.inr (.iffMp (.weak (.weak h')) .hyp)))
    (.orElim .hyp (.inl (.iffMpr (.weak (.weak h)) .hyp)) (.inr (.iffMpr (.weak (.weak h')) .hyp)))
/-- Under (x), at equal types. -/
theorem QThmWith.iffAll {σ τ : Ty} (e : σ = τ) {φ : W σ → QF W} {ψ : W τ → QF W}
    (h : ∀ x, QThmWith S Ax (iff (φ x) (ψ (reType e x)))) : QThmWith S Ax (iff (.all φ) (.all ψ)) := by
  subst e
  exact show Der S Ax [] _ from .iffIntro
    (.allIntro fun x => .iffMp (.weak (h x)) (.allElim .hyp x))
    (.allIntro fun x => .iffMpr (.weak (h x)) (.allElim .hyp x))
theorem QThmWith.iffMp {p q : QF W} (h : QThmWith S Ax (iff p q)) (hp : QThmWith S Ax p) : QThmWith S Ax q :=
  Der.iffMp (Γ := []) h hp
theorem QThmWith.iffMpr {p q : QF W} (h : QThmWith S Ax (iff p q)) (hq : QThmWith S Ax q) : QThmWith S Ax p :=
  Der.iffMpr (Γ := []) h hq
end

section
variable {ρ : Ty → Nat → Nat} {ρ₂ : Ty → Ty → Nat → Nat}

/-- Relabelled back and forth, a formula is provably equivalent to itself, in every system. (It is the same
    formula up to equality of functions, which would need an axiom of Lean.) -/
theorem relabel_unlabel_iff {S : Sys V} {Ax : QF V → Prop} (h1 : ∀ b k, ρ b (ρ b k) = k)
    (h2 : ∀ a b k, ρ₂ a b (ρ₂ a b k) = k) (q : QF V) :
    QThmWith S Ax (iff ((q.unlabel (Ty.relabel_unlabel h1 h2)).relabel ρ ρ₂) q) := by
  have h := Ty.relabel_unlabel h1 h2
  induction q with
  | atom P xs => exact .iffRefl _
  | @app1 a k f x =>
    refine .iffOfEq (app1_heq (h a) ?_ (reType_heq (W := V) _ f) (reType_heq (W := V) _ x))
    rw [h a, h1]
  | @app2 a b k f x y =>
    refine .iffOfEq (app2_heq (h a) (h b) ?_ (reType_heq (W := V) _ f) (reType_heq (W := V) _ x)
      (reType_heq (W := V) _ y))
    rw [h a, h b, h2]
  | neg p ih => exact .iffNeg ih
  | or p q ihp ihq => exact .iffOr ihp ihq
  | @all τ φ ih => exact .iffAll (h τ) fun x => ih _

/-- The same in the other order. -/
theorem unlabel_relabel_iff {S : Sys (Relabelled ρ ρ₂ V)} {Ax : QF (Relabelled ρ ρ₂ V) → Prop}
    (h1 : ∀ b k, ρ b (ρ b k) = k)
    (h2 : ∀ a b k, ρ₂ a b (ρ₂ a b k) = k) (p : QF (Relabelled ρ ρ₂ V)) :
    QThmWith S Ax (iff ((p.relabel (V := V) ρ ρ₂).unlabel (Ty.relabel_unlabel h1 h2)) p) := by
  have h := Ty.unlabel_relabel h1 h2
  have h' := Ty.relabel_unlabel h1 h2
  induction p with
  | atom P xs => exact .iffRefl _
  | @app1 a k f x =>
    refine .iffOfEq (app1_heq (W := Relabelled ρ ρ₂ V) (h a) ?_ (reType_heq (W := V) _ f)
      (reType_heq (W := V) _ x))
    rw [h1]
  | @app2 a b k f x y =>
    refine .iffOfEq (app2_heq (W := Relabelled ρ ρ₂ V) (h a) (h b) ?_ (reType_heq (W := V) _ f)
      (reType_heq (W := V) _ x) (reType_heq (W := V) _ y))
    rw [h2]
  | neg p ih => exact .iffNeg ih
  | or p q ihp ihq => exact .iffOr ihp ihq
  | @all τ φ ih =>
    refine .iffAll (h τ) fun x => ?_
    have e : reType (W := V) (h' (τ.relabel ρ ρ₂)) x = reType (W := Relabelled ρ ρ₂ V) (h τ) x :=
      eq_of_heq ((reType_heq (W := V) _ x).trans (reType_heq (W := Relabelled ρ ρ₂ V) (h τ) x).symm)
    exact e ▸ ih _

/-- If j = k and some function of excess k is formally equivalent to χ, so is some function of excess j. It
    is stated with the changes of type along equalities (`reType`) that `QF.unlabel` inserts, for use in
    `qthm_unlabel`. -/
theorem QThmWith.rep1_reType {S : Sys (Relabelled ρ ρ₂ V)} {Ax : QF (Relabelled ρ ρ₂ V) → Prop}
    {a a' b : Ty} {j k : Nat} (hj : j = k) (ha : a.relabel ρ ρ₂ = a') (hb : (Ty.fn1 a j).relabel ρ ρ₂ = b)
    (χ : V (a.relabel ρ ρ₂) → QF (Relabelled ρ ρ₂ V))
    (h : QThmWith S Ax (ex (τ := .fn1 a k) fun f => fiff χ fun x => .app1 f x)) :
    QThmWith S Ax (ex (τ := .fn1 a j) fun f => .all (τ := a) fun x => iff (χ x)
      (@QF.app1 (Relabelled ρ ρ₂ V) a j (reType (W := V) hb.symm (reType (W := V) hb f))
        (reType (W := V) ha.symm (reType (W := V) ha x)))) := by
  subst hj
  exact show Der S Ax [] _ from .exElim h fun f => .exIntro f <| .allIntro fun x => by
    rw [reType_reType, reType_reType]; exact .allElim .hyp x

/-- The same for functions of two arguments. -/
theorem QThmWith.rep2_reType {S : Sys (Relabelled ρ ρ₂ V)} {Ax : QF (Relabelled ρ ρ₂ V) → Prop}
    {a a' b b' c : Ty} {j k : Nat} (hj : j = k) (ha : a.relabel ρ ρ₂ = a') (hb : b.relabel ρ ρ₂ = b')
    (hc : (Ty.fn2 a b j).relabel ρ ρ₂ = c)
    (χ : V (a.relabel ρ ρ₂) → V (b.relabel ρ ρ₂) → QF (Relabelled ρ ρ₂ V))
    (h : QThmWith S Ax (ex (τ := .fn2 a b k) fun f => .all fun x => .all fun y => iff (χ x y) (.app2 f x y))) :
    QThmWith S Ax (ex (τ := .fn2 a b j) fun f => .all (τ := a) fun x => .all (τ := b) fun y => iff (χ x y)
      (@QF.app2 (Relabelled ρ ρ₂ V) a b j (reType (W := V) hc.symm (reType (W := V) hc f))
        (reType (W := V) ha.symm (reType (W := V) ha x))
        (reType (W := V) hb.symm (reType (W := V) hb y)))) := by
  subst hj
  exact show Der S Ax [] _ from .exElim h fun f => .exIntro f <| .allIntro fun x => .allIntro fun y => by
    rw [reType_reType, reType_reType, reType_reType]
    exact ((Der.hyp (p := .all (τ := a) fun x => .all (τ := b) fun y =>
      iff (χ x y) (@QF.app2 (Relabelled ρ ρ₂ V) a b j f x y))).allElim x).allElim y

/-- Without comprehension, a theorem with the n-th order form, relabelled back, is a theorem with ✱12·1 and
    ✱12·11. -/
theorem qthm_unlabel {st : Style (Relabelled ρ ρ₂ V)} {st' : Style V} (h1 : ∀ b k, ρ b (ρ b k) = k)
    (h2 : ∀ a b k, ρ₂ a b (ρ₂ a b k) = k) {q : QF V}
    (hq : QThmWith (Sys.base st') (NthAx (fun b => ρ b 0) fun a b => ρ₂ a b 0) q) :
    QThmWith (Sys.base st) RedAx (q.unlabel (Ty.relabel_unlabel h1 h2)) := by
  have h := Ty.relabel_unlabel h1 h2
  induction hq with
  | base hq =>
    induction hq with
    | mp _ _ ih1 ih2 => exact .mp ih1 ih2
    | taut p => exact .base (.taut _)
    | add p q => exact .base (.add _ _)
    | perm p q => exact .base (.perm _ _)
    | assoc p q r => exact .base (.assoc _ _ _)
    | sum p q r => exact .base (.sum _ _ _)
    | @inst τ φ y =>
      have e := QThm.inst (S := Sys.base st) (τ := τ.unlabel ρ ρ₂)
        (fun x => (φ (reType (W := V) (h τ) x)).unlabel h) (reType (W := V) (h τ).symm y)
      rw [reType_reType] at e
      exact .base e
    | gen _ ih => exact .gen fun x => ih _
    | distrib p φ => exact .base (.distrib _ _)
    | compr1 hS => exact Bool.noConfusion hS
    | compr2 hS => exact Bool.noConfusion hS
    | red1 hS => exact Bool.noConfusion hS
    | red2 hS => exact Bool.noConfusion hS
  | ax hq =>
    cases hq with
    | @one a φ => exact .rep1_reType (h1 a 0) (h a) (h (.fn1 a (ρ a 0))) _ (.ax (.one _))
    | @two a b φ =>
      exact .rep2_reType (h2 a b 0) (h a) (h b) (h (.fn2 a b (ρ₂ a b 0))) _ (.ax (.two _))
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen _ ih => exact .gen fun x => ih _
end


/-! ## The n-th order axiom in place of ✱12·1 -/

/-- Exchange the excesses 0 and m. -/
def swap0 (m : Nat) : Nat → Nat
  | 0 => m
  | j + 1 => if j + 1 = m then 0 else j + 1

/-- It is its own inverse. -/
theorem swap0_swap0 (m : Nat) : ∀ j, swap0 m (swap0 m j) = j
  | 0 => by
    cases m with
    | zero => rfl
    | succ m => exact ite_eq_left rfl
  | j + 1 => by
    show swap0 m (if j + 1 = m then 0 else j + 1) = j + 1
    by_cases h : j + 1 = m
    · rw [ite_eq_left h]; exact h.symm
    · rw [ite_eq_right h]; exact ite_eq_right h

/-- **Theorem correspondence under an exchange of orders, without comprehension.** p is a theorem of ✱1–✱11
    with ✱12·1 and ✱12·11 if and only if p, with the predicative functions and the functions of the chosen
    order exchanged, is a theorem of ✱1–✱11 with the n-th order form in their place. The excess chosen may
    depend on the type of the argument. The variables of p are those of V at the exchanged types. -/
theorem red_iff_nth (st : (V : Ty → Type) → Style V) (n : Ty → Nat) (n₂ : Ty → Ty → Nat)
    (p : QF (Relabelled (fun b => swap0 (n b)) (fun a b => swap0 (n₂ a b)) V)) :
    QThm (Sys.reducibility (st _)) p ↔
      QThmWith (Sys.base (st V)) (NthAx n n₂)
        (p.relabel (V := V) (fun b => swap0 (n b)) fun a b => swap0 (n₂ a b)) :=
  ⟨fun h => qthm_relabel (c := false) _ _ (fun h => Bool.noConfusion h) h,
   fun h => (qthmWith_red_iff false _ p).mp <|
    (unlabel_relabel_iff (fun b => swap0_swap0 (n b)) (fun a b => swap0_swap0 (n₂ a b)) p).iffMp
      (qthm_unlabel (fun b => swap0_swap0 (n b)) (fun a b => swap0_swap0 (n₂ a b)) h)⟩

/-- The same read from the other side, for every formula q over V: q is a theorem with the n-th order form if
    and only if q, with those functions exchanged, is a theorem with ✱12·1 and ✱12·11. -/
theorem nth_iff_red (st : (V : Ty → Type) → Style V) (n : Ty → Nat) (n₂ : Ty → Ty → Nat) (q : QF V) :
    QThmWith (Sys.base (st V)) (NthAx n n₂) q ↔
      QThm (Sys.reducibility (st _))
        (q.unlabel (ρ := fun b => swap0 (n b)) (ρ₂ := fun a b => swap0 (n₂ a b))
          (Ty.relabel_unlabel (fun b => swap0_swap0 (n b)) fun a b => swap0_swap0 (n₂ a b))) :=
  ⟨fun h => (qthmWith_red_iff false _ _).mp
      (qthm_unlabel (fun b => swap0_swap0 (n b)) (fun a b => swap0_swap0 (n₂ a b)) h),
   fun h => (relabel_unlabel_iff (fun b => swap0_swap0 (n b)) (fun a b => swap0_swap0 (n₂ a b)) q).iffMp
      ((red_iff_nth st n n₂ _).mp h)⟩

/-- With comprehension: every theorem of the full system (in any style), with the excess of every function
    raised by the chosen amount, in the types of its arguments too, is a theorem of the system with
    comprehension, in each of the four styles, and the n-th order form in place of ✱12·1 and ✱12·11. -/
theorem full_to_nth (P : PredReading) (R : RealReading) (n : Ty → Nat) (n₂ : Ty → Ty → Nat)
    {st : Style (Relabelled (fun b j => n b + j) (fun a b j => n₂ a b + j) V)}
    {p : QF (Relabelled (fun b j => n b + j) (fun a b j => n₂ a b + j) V)} (h : QThm (Sys.full st) p) :
    QThmWith (Sys.predicative (Style.of P R)) (NthAx n n₂)
      (p.relabel (V := V) (fun b j => n b + j) fun a b j => n₂ a b + j) :=
  qthm_relabel (c := true) _ _ (fun _ => ⟨admitsLowerApp_of P R,
    fun _ j => Nat.add_le_add_left (Nat.zero_le j) _,
    fun _ _ j => Nat.add_le_add_left (Nat.zero_le j) _⟩) h

/-! ## With comprehension: at some variable families the converse of `full_to_nth` fails -/

/-- If a system gives a function of type ρ formally equivalent to p ∨ ∼p and one formally equivalent to its
    negation, then at a variable family with arguments for the functions of type ρ, and without two different
    variables of type ρ, every formula is a theorem. (Compare `trap_empty` and `trap_unit_compr`,
    PM/Trap.lean.) -/
theorem Arity.all_of_subsingleton {S : Sys V} {Ax : QF V → Prop} {ρ : Ty} {ι : Type} (A : Arity V ρ ι)
    (h : ∀ f g : V ρ, f = g) (i : ι) (htop : QThmWith S Ax (A.rep fun _ => QF.verum))
    (hbot : QThmWith S Ax (A.rep fun _ => .neg QF.verum)) (q : QF V) : QThmWith S Ax q :=
  show Der S Ax [] q from .exElim htop fun f => .exElim (.weak hbot) fun g => by
    have e := h f g
    subst e
    exact .absurd (.thm (QL.t2_11 _)) (.iffMpr (A.elim .hyp i) (.iffMp (A.elim .hyp1 i) (.thm (QL.t2_11 _))))

/-- The variables of M that satisfy K. -/
abbrev Kept (M : QModel) (K : ∀ τ, M.den τ → Prop) : Ty → Type := fun τ => {x : M.den τ // K τ x}

/-- If K leaves out no value of a relabelled type, the family `Relabelled ρ ρ₂ (Kept M K)` is that of a
    structure, with the application and abstraction of M at the relabelled types. -/
def QModel.relabel (M : QModel) {ρ : Ty → Nat → Nat} {ρ₂ : Ty → Ty → Nat → Nat} (K : ∀ τ, M.den τ → Prop)
    (hK : ∀ (τ : Ty) (x : M.den (τ.relabel ρ ρ₂)), K _ x) : QModel where
  den := Relabelled ρ ρ₂ (Kept M K)
  R P xs := M.R P (xs.map (·.1))
  ap1 f x := M.ap1 f.1 x.1
  ap2 f x y := M.ap2 f.1 x.1 y.1
  lam1 := fun {a k} g => ⟨M.lam1 fun x => g ⟨x, hK a x⟩, hK (.fn1 a k) _⟩
  lam2 := fun {a b k} g => ⟨M.lam2 fun x y => g ⟨x, hK a x⟩ ⟨y, hK b y⟩, hK (.fn2 a b k) _⟩
  -- a match in this proof and the next, and in that of `hA`, for a checker without eta for structures
  ap_lam1 _ x := match x with | ⟨_, _⟩ => M.ap_lam1 _ _
  ap_lam2 _ x y := match x, y with | ⟨_, _⟩, ⟨_, _⟩ => M.ap_lam2 _ _ _
  A τ g := M.A (τ.relabel ρ ρ₂) fun x => g ⟨x, hK τ x⟩
  hA _ _ := (M.hA _ _).trans ⟨fun h x => match x with | ⟨y, _⟩ => h y, fun h _ => h _⟩

/-- A value of every type, given one of the individuals. -/
def QModel.pick (M : QModel) (d : M.den .ind) : ∀ τ, M.den τ
  | .ind => d
  | .fn1 _ _ => M.lam1 fun _ => true
  | .fn2 _ _ _ => M.lam2 fun _ _ => true

/-- σ is a type of predicative functions that the relabelling of `full_to_nth` leaves out: the chosen
    excess is above 0 there, and every function type in a relabelled formula has at least the chosen
    excess. -/
inductive Omitted (n : Ty → Nat) (n₂ : Ty → Ty → Nat) : Ty → Prop where
  | one {b : Ty} : 0 < n b → Omitted n n₂ (Ty.pred1 b)
  | two {a b : Ty} : 0 < n₂ a b → Omitted n n₂ (Ty.pred2 a b)

theorem Omitted.relabel_ne {n : Ty → Nat} {n₂ : Ty → Ty → Nat} {σ : Ty} (h : Omitted n n₂ σ) (τ : Ty) :
    τ.relabel (fun b j => n b + j) (fun a b j => n₂ a b + j) ≠ σ := fun e => by
  cases h with
  | one h =>
    cases τ with
    | ind => exact Ty.noConfusion e
    | fn2 a b k => exact Ty.noConfusion e
    | fn1 a k =>
      injection e with e1 e2
      rw [e1] at e2
      exact absurd (Nat.lt_of_lt_of_le h (Nat.le_add_right _ k)) (e2 ▸ Nat.lt_irrefl 0)
  | two h =>
    cases τ with
    | ind => exact Ty.noConfusion e
    | fn1 a k => exact Ty.noConfusion e
    | fn2 a b k =>
      injection e with e1 e2 e3
      rw [e1, e2] at e3
      exact absurd (Nat.lt_of_lt_of_le h (Nat.le_add_right _ k)) (e3 ▸ Nat.lt_irrefl 0)

/-- The variables of `twoModel` (PM/Models/Finite.lean), except that at the type σ only those satisfying Q
    are kept. -/
abbrev thinned (σ : Ty) (Q : ∀ τ, twoModel.den τ → Prop) : Ty → Type := Kept twoModel fun τ x => τ = σ → Q τ x

/-- Let σ be an omitted type and let Q hold of at most one value of it. At the family `thinned σ Q` the
    system with comprehension and the n-th order form, in each of the four styles, proves every formula; at
    the family whose raised variables these are, the letter p is a theorem of no system. -/
theorem nth_apart_at_thinned (P : PredReading) (R : RealReading) {n : Ty → Nat} {n₂ : Ty → Ty → Nat} {σ : Ty}
    (h : Omitted n n₂ σ) (Q : ∀ τ, twoModel.den τ → Prop) (hQ : ∀ x y, Q σ x → Q σ y → x = y) :
    (∀ q : QF (thinned σ Q), QThmWith (Sys.predicative (Style.of P R)) (NthAx n n₂) q) ∧
    ∀ S : Sys (Relabelled (fun b j => n b + j) (fun a b j => n₂ a b + j) (thinned σ Q)),
      ¬ QThm S (.atom "p" []) := by
  constructor
  · have hs : ∀ f g : thinned σ Q σ, f = g := fun f g => Subtype.ext (hQ _ _ (f.2 rfl) (g.2 rfl))
    have hlt : ∀ m : Nat, m < m + 1 + 0 := Nat.lt_succ_self
    have pick : ∀ τ : Ty, τ.ord < σ.ord → thinned σ Q τ := fun τ hτ =>
      ⟨twoModel.pick true τ, fun e => absurd (e ▸ hτ) (Nat.lt_irrefl _)⟩
    cases h with
    | @one b _ =>
      exact (Arity.one b 0).all_of_subsingleton hs (pick b (hlt _))
        (.base (comprehension1 _ (adm1_boolFormula P R 0 fun _ => true)))
        (.base (comprehension1 _ (adm1_boolFormula P R 0 fun _ => false)))
    | @two a b _ =>
      exact (Arity.two a b 0).all_of_subsingleton hs
        (pick a (Nat.lt_of_le_of_lt (le_max_left' _ _) (hlt _)),
          pick b (Nat.lt_of_le_of_lt (le_max_right' _ _) (hlt _)))
        (.base (comprehension2 _ (adm2_boolFormula P R 0 fun _ _ => true)))
        (.base (comprehension2 _ (adm2_boolFormula P R 0 fun _ _ => false)))
  · exact fun S => not_qthm_of_countermodel
      (twoModel.relabel (ρ := fun b j => n b + j) (ρ₂ := fun a b j => n₂ a b + j)
        (fun τ x => τ = σ → Q τ x) fun τ _ e => absurd e (h.relabel_ne τ))
      (p := .atom "p" []) rfl (S := S)

/-- **The converse of `full_to_nth` fails at some variable family**, if the chosen excess is above 0 at some
    type of argument or at some pair of types. There is a family V, with a variable of every type, at which
    the system with comprehension and the n-th order form, in each of the four styles, proves every formula,
    while the letter p, which the raising of excesses leaves as it is, is a theorem of no system at the family
    of the unraised formulas. V has the variables of `twoModel`, but a single one at one type of predicative
    functions that does not occur in a raised formula; comprehension at that type then gives a contradiction.
    So this is a fact about that family, and not about formulas given uniformly at every family. -/
theorem full_to_nth_converse_fails (P : PredReading) (R : RealReading) {n : Ty → Nat} {n₂ : Ty → Ty → Nat}
    (h : (∃ b, 0 < n b) ∨ ∃ a b, 0 < n₂ a b) : ∃ V : Ty → Type, (∀ τ, Nonempty (V τ)) ∧
      (∀ q : QF V, QThmWith (Sys.predicative (Style.of P R)) (NthAx n n₂) q) ∧
      ∀ S : Sys (Relabelled (fun b j => n b + j) (fun a b j => n₂ a b + j) V), ¬ QThm S (.atom "p" []) :=
  have ⟨σ, hσ⟩ : ∃ σ, Omitted n n₂ σ := match h with
    | .inl ⟨_, h⟩ => ⟨_, .one h⟩
    | .inr ⟨_, _, h⟩ => ⟨_, .two h⟩
  ⟨thinned σ fun τ x => x = twoModel.pick true τ, fun τ => ⟨twoModel.pick true τ, fun _ => rfl⟩,
    nth_apart_at_thinned P R hσ _ fun _ _ hx hy => hx.trans hy.symm⟩

/-- The same with a family that has no variable of the omitted type at all, for a type of functions of one
    argument, for example the predicative functions of individuals if the excess chosen there is above 0. -/
theorem full_to_nth_converse_fails_empty (P : PredReading) (R : RealReading) {n : Ty → Nat}
    {n₂ : Ty → Ty → Nat} {b : Ty} (h : 0 < n b) : ∃ V : Ty → Type, (V (Ty.pred1 b) → False) ∧
      (∀ q : QF V, QThmWith (Sys.predicative (Style.of P R)) (NthAx n n₂) q) ∧
      ∀ S : Sys (Relabelled (fun b j => n b + j) (fun a b j => n₂ a b + j) V), ¬ QThm S (.atom "p" []) :=
  ⟨thinned (Ty.pred1 b) fun _ _ => False, fun x => x.2 rfl,
    nth_apart_at_thinned P R (.one h) _ fun _ _ hx => hx.elim⟩

/-- So the converse of `full_to_nth`, read at every variable family and for every formula there, is false, in
    each of the four styles, if the chosen excess is above 0 at some type of argument or at some pair of
    types. -/
theorem not_full_to_nth_converse (P : PredReading) (R : RealReading) (st : (V : Ty → Type) → Style V)
    {n : Ty → Nat} {n₂ : Ty → Ty → Nat} (h : (∃ b, 0 < n b) ∨ ∃ a b, 0 < n₂ a b) :
    ¬ ∀ (V : Ty → Type) (p : QF (Relabelled (fun b j => n b + j) (fun a b j => n₂ a b + j) V)),
      QThmWith (Sys.predicative (Style.of P R)) (NthAx n n₂)
        (p.relabel (V := V) (fun b j => n b + j) fun a b j => n₂ a b + j) → QThm (Sys.full (st _)) p :=
  fun hc => have ⟨V, _, h1, h2⟩ := full_to_nth_converse_fails P R h
    h2 _ (hc V _ (h1 _))

/-! ## The definitions with n-th order functions -/

/-- ✱13·01 with functions of excess k: (φ) . φx ⊃ φy. -/
@[reducible] def identAt (k : Nat) {a : Ty} (x y : V a) : QF V :=
  .all (τ := .fn1 a k) fun φ => imp (.app1 φ x) (.app1 φ y)
/-- ✱20·01 with functions of excess k: (∃φ) : φx . ≡ₓ . ψx : f(φẑ). -/
@[reducible] def clsAt (k : Nat) {a : Ty} (ψ : V a → QF V) (f : V (.fn1 a k) → QF V) : QF V :=
  ex (τ := .fn1 a k) fun φ => QF.and (fiff (fun x => .app1 φ x) ψ) (f φ)

section
variable {ρ : Ty → Nat → Nat} {ρ₂ : Ty → Ty → Nat → Nat} {a : Ty}
/-- ✱13·01 relabelled is identity by functions of the new order. -/
theorem check_relabel_ident (x y : Relabelled ρ ρ₂ V a) :
    (ident (V := Relabelled ρ ρ₂ V) x y).relabel (V := V) ρ ρ₂ =
      identAt (V := V) (a := a.relabel ρ ρ₂) (ρ (a.relabel ρ ρ₂) 0) x y := rfl
/-- ✱20·01 relabelled is a class defined by functions of the new order. -/
theorem check_relabel_cls (ψ : Relabelled ρ ρ₂ V a → QF (Relabelled ρ ρ₂ V))
    (f : Relabelled ρ ρ₂ V (Ty.pred1 a) → QF (Relabelled ρ ρ₂ V)) :
    (cls ψ f).relabel (V := V) ρ ρ₂ =
      clsAt (V := V) (a := a.relabel ρ ρ₂) (ρ (a.relabel ρ ρ₂) 0)
        (fun x => QF.relabel (V := V) ρ ρ₂ (ψ x)) fun φ => QF.relabel (V := V) ρ ρ₂ (f φ) := rfl
end

/-- ✱13·101 with identity defined by functions of the chosen order: a theorem of every system with the n-th
    order form, for every ψ. (PM's proof, p. 177, with the n-th order form in its line (1).) -/
theorem identAt_imp_of_nth {S : Sys V} {n : Ty → Nat} {n₂ : Ty → Ty → Nat} {a : Ty} (ψ : V a → QF V)
    (x y : V a) : QThmWith S (NthAx n n₂) (imp (identAt (n a) x y) (imp (ψ x) (ψ y))) :=
  Arity.respects_of_rep (A := Arity.one a (n a)) (Γ := []) (.ax (.one ψ)) x y

/-! ## With the definitions left as they are -/

/-- A function of excess above 0 has order at least 2. -/
theorem one_lt_order_of_excess (m : Nat) {k : Nat} (h : 0 < k) : 1 < m + 1 + k :=
  Nat.add_le_add (Nat.succ_le_succ (Nat.zero_le m)) h

/-- The n-th order form is valid in the Cohen model (PM/Models/Cohen.lean) when the chosen excess is above 0
    at every type of argument and, for functions of two arguments, at every pair of types: a function of order
    at least 2 takes any truth value there. -/
theorem Cohen.nthAx_valid {n : Ty → Nat} {n₂ : Ty → Ty → Nat} (hn : ∀ a, 0 < n a) (hn₂ : ∀ a b, 0 < n₂ a b)
    {p : QF Cohen.den} (h : NthAx n n₂ p) : (Cohen.eval p).Valid :=
  match h with
  | @NthAx.one _ _ _ a φ =>
    Cohen.TV.valid_ex (f := fun f : Cohen.den (.fn1 a (n a)) => Cohen.eval (fiff φ fun x => .app1 f x))
      (fun x => Cohen.Val.mk _ (Cohen.eval (φ x)) fun hb => absurd (Nat.le_of_ble_eq_true hb)
        (Nat.not_le_of_lt (one_lt_order_of_excess a.ord (hn a))))
      (Cohen.TV.valid_all fun _ => Cohen.TV.valid_iff fun s => (Cohen.Val.tv_mk _ _ _ s).symm)
  | @NthAx.two _ _ _ a b φ =>
    Cohen.TV.valid_ex (f := fun f : Cohen.den (.fn2 a b (n₂ a b)) =>
        Cohen.eval (.all fun x => .all fun y => iff (φ x y) (.app2 f x y)))
      (fun x y => Cohen.Val.mk _ (Cohen.eval (φ x y)) fun hb => absurd (Nat.le_of_ble_eq_true hb)
        (Nat.not_le_of_lt (one_lt_order_of_excess (max a.ord b.ord) (hn₂ a b))))
      (Cohen.TV.valid_all fun _ => Cohen.TV.valid_all fun _ => Cohen.TV.valid_iff fun s =>
        (Cohen.Val.tv_mk _ _ _ s).symm)

/-- If the chosen order is above the lowest at every type of argument and, for functions of two arguments, at
    every pair of types, ✱12·1 for a second-order function variable of individuals is not a theorem of the
    system with the n-th order form, with comprehension (`c = true`) or without it, in each of the four
    styles, as a schema uniform in the variable family and g. -/
theorem not_nth_12_1 (P : PredReading) (R : RealReading) (c : Bool) {n : Ty → Nat} {n₂ : Ty → Ty → Nat}
    (hn : ∀ a, 0 < n a) (hn₂ : ∀ a b, 0 < n₂ a b) :
    ¬ ∀ (V : Ty → Type) (g : V (.fn1 .ind 1)), QThmWith (V := V) ⟨c, false, Style.of P R⟩ (NthAx n n₂)
      (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 g x) fun x => .app1 f x) := by
  intro h
  refine Cohen.not_valid_red1_generic ?_
  have h := h Cohen.den Cohen.generic
  generalize ex (V := Cohen.den) (τ := Ty.pred1 .ind) _ = p at h ⊢
  induction h with
  | base h => exact Cohen.sound rfl (adm1_lvl P R) (adm2_lvl P R) h
  | ax h => exact Cohen.nthAx_valid hn hn₂ h
  | mp _ _ ih1 ih2 => exact Cohen.TV.valid_mp ih1 ih2
  | gen _ ih => exact Cohen.TV.valid_all ih

/-- The n-th order form is true in a structure with all truth tables at the chosen excesses. -/
theorem nthAx_tableStruct {u₁ u₂ : Nat → Bool} {n : Ty → Nat} {n₂ : Ty → Ty → Nat}
    (hn : ∀ a, u₁ (n a) = true) (hn₂ : ∀ a b, u₂ (n₂ a b) = true) {p : QF (tableStruct u₁ u₂).den}
    (h : NthAx n n₂ p) : p.evalS (tableStruct u₁ u₂) = true :=
  match h with
  | .one φ => tableStruct_rep1 (hn _) φ
  | .two φ => tableStruct_rep2 (hn₂ _ _) φ

/-- If the chosen order is above the lowest at every type of argument and, for functions of two arguments, at
    every pair of types, ✱13·101 with ✱13·01's identity is not a theorem of ✱1–✱11 with the n-th order form,
    whatever the style, as a schema uniform in the variable family, ψ, x and y: in the structure whose
    predicative functions are the constants. With identity defined by functions of the chosen order it is a
    theorem (`identAt_imp_of_nth`). -/
theorem not_nth_13_101 (st : (V : Ty → Type) → Style V) {n : Ty → Nat} {n₂ : Ty → Ty → Nat}
    (hn : ∀ a, 0 < n a) (hn₂ : ∀ a b, 0 < n₂ a b) :
    ¬ ∀ (V : Ty → Type) (ψ : V .ind → QF V) (x y : V .ind),
      QThmWith (Sys.base (st V)) (NthAx n n₂) (imp (ident x y) (imp (ψ x) (ψ y))) := fun h =>
  let M := tableStruct (Nat.ble 1) (Nat.ble 1)
  let p : QF M.den := imp (ident (V := M.den) (a := .ind) (true : Bool) (false : Bool))
    (imp (.atom "ψ" [true]) (.atom "ψ" [false]))
  have h1 : p.evalS M = true := qthmWith_sound M (S := Sys.base (st M.den)) (fun _ h => qsound_base _ rfl rfl h)
    (fun _ h => nthAx_tableStruct (fun a => Nat.ble_eq_true_of_le (hn a))
      (fun a b => Nat.ble_eq_true_of_le (hn₂ a b)) h)
    (h M.den (fun x => .atom "ψ" [x]) (true : Bool) (false : Bool))
  Bool.noConfusion ((show p.evalS M = false from rfl).symm.trans h1)

/-- If the chosen order is above the lowest for functions of individuals, ✱12·1 and ✱12·11 without
    comprehension do not give the n-th order form, whatever the style, as a schema uniform in the variable
    family and φ: in the structure whose functions of a higher order are the constants. -/
theorem not_red_nth (st : (V : Ty → Type) → Style V) {n : Ty → Nat} (hn : 0 < n .ind) :
    ¬ ∀ (V : Ty → Type) (φ : V .ind → QF V), QThm (Sys.reducibility (st V))
      (ex (τ := .fn1 .ind (n .ind)) fun f => fiff φ fun x => .app1 f x) := fun h =>
  have hu : Nat.beq 0 (n .ind) = false := match n .ind, hn with
    | _ + 1, _ => rfl
  have h1 := qsound_struct (tableStruct (Nat.beq 0 ·) (Nat.beq 0 ·)) (S := Sys.reducibility (st _))
    (fun _ h => Bool.noConfusion h) (fun _ h => Bool.noConfusion h)
    (fun φ _ => tableStruct_rep1 (k := 0) rfl φ) (fun φ _ => tableStruct_rep2 (k := 0) rfl φ)
    (h _ fun x => .atom "φ" [x])
  Bool.noConfusion ((tableStruct_not_rep1 (u₁ := (Nat.beq 0 ·)) (u₂ := (Nat.beq 0 ·)) hu).symm.trans h1)

end PM

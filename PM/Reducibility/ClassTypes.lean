import PM.Reducibility.Classes
/-!
  Classes as objects of types of their own, and PM's proof of the axiom of reducibility from their
  existence (Introduction pp. 60–61, ✱12 pp. 173–174; claim B12 of docs/PM_CLAIMS.md;
  docs/CLASSES_GIVE_REDUCIBILITY.md).

  p. 60: "if we assume the existence of classes, the axiom of reducibility can be proved. For in that case,
  given any function φẑ of whatever order, there is a class α consisting of just those objects which satisfy
  φẑ. Hence "φx̂" is equivalent to "x belongs to α." But "x belongs to α" is a statement containing no apparent
  variable, and is therefore a predicative function of x."

  Types. `CTy I` has the individuals and functions of `Ty` (PM/Quant.lean) and, for each type a and each i
  in I, a type `cls i a` of classes of objects of type a; for a and b, a type `rel i a b` of relations. So a
  class is neither an individual (p. 173: "if there are classes, they must be something radically different
  from individuals") nor a function. Classes as a third kind of object are our reconstruction: PM's hierarchy has
  individuals, which are "neither propositions nor functions" (p. 53), and functions, and PM mentions only as an
  alternative the view that classes are "in some real sense objects" (p. 25). Classes may be members of classes and
  arguments of functions. The index i is there to compare two assumptions. In PM's there is one type of classes for
  each type of member, whatever the order of the function that determines the class: I is `Unit`. In the other there
  are classes of each order (I is `Nat`, PM/Reducibility/ExistenceOfClasses.lean): a function determines one at each
  order at which comprehension admits it, and "x belongs to α" has the order of α.

  Formulas. `CQF V` has the formulas of `QF V` and two more, both primitive and without parts:
  x ∈ α (`mem1`) and xRy (`mem2`).

  Orders. `CTy.ord o` counts a class of index i as `o i` above the lowest order for its members, as it would
  a function; for PM's classes o is 0. So "x belongs to α", for a fixed α, is of the lowest order for x: "this
  statement is of the first order, since it involves no allusion to a variable function" (p. 173). A fixed α does
  not raise the order, as a fixed φ does not in φ!x (p. 55; `Lvl`, PM/Pred/RealOwnOrder.lean). The p. 54 reading
  of real variables (`LvlArg`) is not built here. If it counted α as a variable function of that order, x̂ ∈ α would
  not be predicative, against the sentence of p. 173.

  Systems. `CThm S` has the primitive propositions of ✱1–✱11 (✱10's method) and, where the system S grants
  them, comprehension, ✱12·1 and ✱12·11, the existence of classes and relations (`cls1`, `cls2`), and the
  identity of classes with the same members (`ext1`, `ext2`; p. 80, second requisite).

  Results of this file, in any system S:
  - `red1_of_classes`: if a function φ determines a class of index i, and comprehension admits x̂ ∈ α as
    predicative for the classes α of that index, then ✱12·1 at φ, by PM's proof; `red2_of_relations`, ✱12·11 from
    relations; `red1_of_relations`, ✱12·1 from relations and no classes, φx being equivalent to xRx where R is the
    relation determined by φx as a function of x and y;
  - `existence_red1`, `existence_red2`: both for the system `CSys.existence`, in which nothing else is
    assumed;
  - `existence_iff`: `CSys.existence` proves the same formulas as the system in which the existence of classes
    is replaced by ✱12·1, ✱12·11 and "every predicative function determines a class".
  The deduction is PM's; G. Landini gives it in symbols, for classes of individuals (Russell's Hidden Substitutional
  Theory, 1998, pp. 293–294).
  Every declaration here uses no axiom.
-/
namespace PM

-- No injectivity lemmas are generated for `CTy`, `CQF` and `CSys`: none is used, and Lean's would use `propext`.
set_option genInjectivity false in
/-- The types of PM/Quant.lean with types of classes, `cls i a`, and of relations, `rel i a b`. -/
inductive CTy (I : Type) where
  | ind : CTy I
  | fn1 : CTy I → Nat → CTy I
  | fn2 : CTy I → CTy I → Nat → CTy I
  | cls : I → CTy I → CTy I
  | rel : I → CTy I → CTy I → CTy I

variable {I : Type}

/-- The order of a type, as `Ty.ord`; a class of index i counts as a function of order `o i` above the
    lowest order for its members. -/
def CTy.ord (o : I → Nat) : CTy I → Nat
  | .ind => 0
  | .fn1 a k => a.ord o + 1 + k
  | .fn2 a b k => max (a.ord o) (b.ord o) + 1 + k
  | .cls i a => a.ord o + 1 + o i
  | .rel i a b => max (a.ord o) (b.ord o) + 1 + o i

set_option genInjectivity false in
/-- Formulas, as `QF`, with x ∈ α and xRy. -/
inductive CQF (V : CTy I → Type) where
  | atom : String → List (V .ind) → CQF V
  | app1 {a : CTy I} {k : Nat} : V (.fn1 a k) → V a → CQF V
  | app2 {a b : CTy I} {k : Nat} : V (.fn2 a b k) → V a → V b → CQF V
  /-- x ∈ α. -/
  | mem1 {i : I} {a : CTy I} : V a → V (.cls i a) → CQF V
  /-- xRy. -/
  | mem2 {i : I} {a b : CTy I} : V a → V (.rel i a b) → V b → CQF V
  | neg  : CQF V → CQF V
  | or   : CQF V → CQF V → CQF V
  | all  {τ : CTy I} : (V τ → CQF V) → CQF V

namespace CQF
variable {V : CTy I → Type}
@[reducible] def imp (p q : CQF V) : CQF V := .or (.neg p) q                      -- ✱1·01
@[reducible] def and (p q : CQF V) : CQF V := .neg (.or (.neg p) (.neg q))        -- ✱3·01
@[reducible] def iff (p q : CQF V) : CQF V := CQF.and (CQF.imp p q) (CQF.imp q p)  -- ✱4·01
@[reducible] def ex {τ : CTy I} (φ : V τ → CQF V) : CQF V := .neg (.all fun x => .neg (φ x))  -- ✱10·01
@[reducible] def fiff {τ : CTy I} (φ ψ : V τ → CQF V) : CQF V := .all fun x => CQF.iff (φ x) (ψ x)  -- ✱10·03

/-- `(∃f) : φx . ≡ₓ . f x`, f of the type `fn1 a k`; for k = 0 it is ✱12·1 at φ. -/
@[reducible] def rep1 {a : CTy I} (k : Nat) (φ : V a → CQF V) : CQF V :=
  ex (τ := .fn1 a k) fun f => fiff φ fun x => .app1 f x
/-- `(∃f) : φ(x, y) . ≡ₓ,ᵧ . f(x, y)`, f of the type `fn2 a b k`; for k = 0 it is ✱12·11 at φ. -/
@[reducible] def rep2 {a b : CTy I} (k : Nat) (φ : V a → V b → CQF V) : CQF V :=
  ex (τ := .fn2 a b k) fun f => .all fun x => .all fun y => iff (φ x y) (.app2 f x y)
/-- "There is a class α consisting of just those objects which satisfy φẑ" (p. 60): `(∃α) : φx . ≡ₓ . x ∈ α`,
    α of the type `cls i a`. -/
@[reducible] def hasClass (i : I) {a : CTy I} (φ : V a → CQF V) : CQF V :=
  ex (τ := .cls i a) fun α => fiff φ fun x => .mem1 x α
/-- The same for relations: `(∃R) : φ(x, y) . ≡ₓ,ᵧ . xRy`. -/
@[reducible] def hasRel (i : I) {a b : CTy I} (φ : V a → V b → CQF V) : CQF V :=
  ex (τ := .rel i a b) fun R => .all fun x => .all fun y => iff (φ x y) (.mem2 x R y)
end CQF
open CQF

set_option genInjectivity false in
/-- A system: which rules it has beyond those of ✱1–✱11. `adm1`, `adm2` say what comprehension admits, as
    `Style` does; `cls1 i φ` that the class of index i determined by φ is assumed to exist, `cls2 i φ` the
    relation. -/
structure CSys (V : CTy I → Type) where
  compr : Bool
  red : Bool
  ext : Bool
  adm1 : {a : CTy I} → Nat → (V a → CQF V) → Prop
  adm2 : {a b : CTy I} → Nat → (V a → V b → CQF V) → Prop
  cls1 : {a : CTy I} → I → (V a → CQF V) → Prop
  cls2 : {a b : CTy I} → I → (V a → V b → CQF V) → Prop

/-- Asserted propositions: the rules of `QThm` (PM/Quant.lean) over the formulas `CQF`, with the existence
    and the identity of classes and relations where the system grants them. -/
inductive CThm {V : CTy I → Type} (S : CSys V) : CQF V → Prop where
  | mp      {p q : CQF V} : CThm S p → CThm S (imp p q) → CThm S q                  -- ✱1·1
  | taut    (p : CQF V)     : CThm S (imp (.or p p) p)                                -- ✱1·2
  | add     (p q : CQF V)   : CThm S (imp q (.or p q))                                -- ✱1·3
  | perm    (p q : CQF V)   : CThm S (imp (.or p q) (.or q p))                        -- ✱1·4
  | assoc   (p q r : CQF V) : CThm S (imp (.or p (.or q r)) (.or q (.or p r)))        -- ✱1·5
  | sum     (p q r : CQF V) : CThm S (imp (imp q r) (imp (.or p q) (.or p r)))        -- ✱1·6
  | inst    {τ : CTy I} (φ : V τ → CQF V) (y : V τ) : CThm S (imp (.all φ) (φ y))     -- ✱10·1
  | gen     {τ : CTy I} {φ : V τ → CQF V} : (∀ y, CThm S (φ y)) → CThm S (.all φ)    -- ✱10·11
  | distrib {τ : CTy I} (p : CQF V) (φ : V τ → CQF V) :
      CThm S (imp (.all fun x => .or p (φ x)) (.or p (.all φ)))                       -- ✱10·12
  /-- Comprehension at the functions of type `fn1 a k`. -/
  | compr1  {a : CTy I} {k : Nat} (_ : S.compr = true) (ψ : V a → CQF V) (_ : S.adm1 k ψ) : CThm S (rep1 k ψ)
  | compr2  {a b : CTy I} {k : Nat} (_ : S.compr = true) (ψ : V a → V b → CQF V) (_ : S.adm2 k ψ) :
      CThm S (rep2 k ψ)
  /-- ✱12·1. -/
  | red1    {a : CTy I} (_ : S.red = true) (φ : V a → CQF V) : CThm S (rep1 0 φ)
  /-- ✱12·11. -/
  | red2    {a b : CTy I} (_ : S.red = true) (φ : V a → V b → CQF V) : CThm S (rep2 0 φ)
  /-- The class determined by φ exists (p. 60). -/
  | cls1    {a : CTy I} (i : I) (φ : V a → CQF V) (_ : S.cls1 i φ) : CThm S (hasClass i φ)
  /-- The relation determined by φ exists. -/
  | cls2    {a b : CTy I} (i : I) (φ : V a → V b → CQF V) (_ : S.cls2 i φ) : CThm S (hasRel i φ)
  /-- Classes with the same members are identical (p. 80, second requisite), identity as in ✱13·01. -/
  | ext1    {i : I} {a : CTy I} (_ : S.ext = true) (α β : V (.cls i a)) :
      CThm S (imp (fiff (fun x => .mem1 x α) fun x => .mem1 x β)
        (.all (τ := .fn1 (.cls i a) 0) fun f => imp (.app1 f α) (.app1 f β)))
  | ext2    {i : I} {a b : CTy I} (_ : S.ext = true) (R R' : V (.rel i a b)) :
      CThm S (imp (.all fun x => .all fun y => iff (.mem2 x R y) (.mem2 x R' y))
        (.all (τ := .fn1 (.rel i a b) 0) fun f => imp (.app1 f R) (.app1 f R')))

/-! ## Derivations

  ✱1–✱5 for these formulas, and derivations from hypotheses, as `liftThm` (PM/Quant.lean) and `Der`
  (PM/Reducibility/Extension.lean) give them for `QF`. -/

variable {V : CTy I → Type} {S : CSys V}

/-- Replace the propositional variables of a ✱1–✱5 formula by formulas. -/
def F.toC (σ : String → CQF V) : F → CQF V
  | .var s  => σ s
  | .neg p  => .neg (F.toC σ p)
  | .or p q => .or (F.toC σ p) (F.toC σ q)

/-- A theorem of ✱1–✱5 is a theorem with any formulas for its letters. -/
theorem liftC {p : F} (h : Thm p) (σ : String → CQF V) : CThm S (p.toC σ) := by
  induction h with
  | mp _ _ ih1 ih2 => exact CThm.mp ih1 ih2
  | taut p => exact CThm.taut _
  | add p q => exact CThm.add _ _
  | perm p q => exact CThm.perm _ _
  | assoc p q r => exact CThm.assoc _ _ _
  | sum p q r => exact CThm.sum _ _ _

/-- The substitution p, q, r ↦ the given formulas. -/
def subst3 (p q r : CQF V) : String → CQF V :=
  fun x => if x = "q" then q else if x = "r" then r else p

/-- `cimps [q₁, …, qₙ] p` is qₙ ⊃ (… ⊃ (q₁ ⊃ p)), as `QF.imps`. -/
def CQF.imps : List (CQF V) → CQF V → CQF V
  | [], p => p
  | q :: Γ, p => CQF.imps Γ (imp q p)

/-- p follows from the formulas of Γ in the system S. -/
def CDer (S : CSys V) (Γ : List (CQF V)) (p : CQF V) : Prop := CThm S (CQF.imps Γ p)

namespace CDer

/-- ✱2·02. -/
theorem thm : {Γ : List (CQF V)} → {p : CQF V} → CThm S p → CDer S Γ p
  | [], _, h => h
  | q :: Γ, p, h => thm (Γ := Γ) (.mp h (liftC (PM.t2_02 (.var "p") (.var "q")) (subst3 q p p)))

/-- ✱1·1 under hypotheses (✱2·77). -/
theorem mp : {Γ : List (CQF V)} → {p q : CQF V} → CDer S Γ (imp p q) → CDer S Γ p → CDer S Γ q
  | [], _, _, h, hp => CThm.mp hp h
  | r :: Γ, p, q, h, hp =>
    mp (Γ := Γ) (mp (Γ := Γ) (thm (liftC (PM.t2_77 (.var "p") (.var "q") (.var "r")) (subst3 r p q))) h) hp

variable {Γ : List (CQF V)} {p q r : CQF V}

theorem hyp : CDer S (p :: Γ) p := thm (Γ := Γ) (liftC (PM.t2_08 (.var "p")) (subst3 p p p))
theorem weak (h : CDer S Γ p) : CDer S (q :: Γ) p :=
  mp (Γ := Γ) (thm (liftC (PM.t2_02 (.var "p") (.var "q")) (subst3 q p p))) h
/-- ✱2·18. -/
theorem byContra (h : CDer S (.neg p :: Γ) p) : CDer S Γ p :=
  mp (thm (liftC (PM.t2_18 (.var "p")) (subst3 p p p))) h
/-- ✱2·01. -/
theorem negIntro (h : CDer S (p :: Γ) (.neg p)) : CDer S Γ (.neg p) :=
  mp (thm (liftC (PM.t2_01 (.var "p")) (subst3 p p p))) h
/-- ✱2·21. -/
theorem absurd (h1 : CDer S Γ p) (h2 : CDer S Γ (.neg p)) : CDer S Γ q :=
  mp (mp (thm (liftC (PM.t2_21 (.var "p") (.var "q")) (subst3 p q p))) h2) h1
/-- ✱3·2. -/
theorem andIntro (h1 : CDer S Γ p) (h2 : CDer S Γ q) : CDer S Γ (CQF.and p q) :=
  mp (mp (thm (liftC (PM.t3_2 (.var "p") (.var "q")) (subst3 p q p))) h1) h2
/-- ✱3·26. -/
theorem left (h : CDer S Γ (CQF.and p q)) : CDer S Γ p :=
  mp (thm (liftC (PM.t3_26 (.var "p") (.var "q")) (subst3 p q p))) h
/-- ✱3·27. -/
theorem right (h : CDer S Γ (CQF.and p q)) : CDer S Γ q :=
  mp (thm (liftC (PM.t3_27 (.var "p") (.var "q")) (subst3 p q p))) h
/-- ✱4·01. -/
theorem iffIntro (h1 : CDer S (p :: Γ) q) (h2 : CDer S (q :: Γ) p) : CDer S Γ (CQF.iff p q) :=
  andIntro (Γ := Γ) h1 h2
theorem iffMp (h : CDer S Γ (CQF.iff p q)) (hp : CDer S Γ p) : CDer S Γ q := mp (left h) hp
theorem iffMpr (h : CDer S Γ (CQF.iff p q)) (hq : CDer S Γ q) : CDer S Γ p := mp (right h) hq
/-- ✱4·22. -/
theorem iffTrans (h1 : CDer S Γ (CQF.iff p q)) (h2 : CDer S Γ (CQF.iff q r)) : CDer S Γ (CQF.iff p r) :=
  iffIntro (iffMp (weak h2) (iffMp (weak h1) hyp)) (iffMpr (weak h1) (iffMpr (weak h2) hyp))

/-- ✱10·11 under hypotheses (✱10·12). -/
theorem allIntro {τ : CTy I} : {Γ : List (CQF V)} → {φ : V τ → CQF V} → (∀ x, CDer S Γ (φ x)) →
    CDer S Γ (.all φ)
  | [], _, h => CThm.gen h
  | r :: Γ, φ, h =>
    mp (Γ := Γ) (thm (.distrib (.neg r) φ)) (allIntro (Γ := Γ) (φ := fun x => .or (.neg r) (φ x)) h)
/-- ✱10·1. -/
theorem allElim {τ : CTy I} {φ : V τ → CQF V} (h : CDer S Γ (.all φ)) (y : V τ) : CDer S Γ (φ y) :=
  mp (thm (.inst φ y)) h
/-- ✱10·24. -/
theorem exIntro {τ : CTy I} {φ : V τ → CQF V} (y : V τ) (h : CDer S Γ (φ y)) : CDer S Γ (ex φ) :=
  negIntro (absurd (weak h) (allElim (φ := fun x => .neg (φ x)) hyp y))
/-- ✱10·23. -/
theorem exElim {τ : CTy I} {φ : V τ → CQF V} (h : CDer S Γ (ex φ)) (h' : ∀ y, CDer S (φ y :: Γ) q) :
    CDer S Γ q :=
  byContra (absurd (p := .all fun x => .neg (φ x))
    (allIntro fun y => negIntro (absurd (mp (weak (weak (h' y))) hyp) (weak hyp))) (weak h))

end CDer

/-- If φ is formally equivalent to some A(z), and each A(z) to some B(w), then φ is to some B(w); for
    functions of one argument. -/
theorem CThm.ex_trans1 {a τ σ : CTy I} {φ : V a → CQF V} {A : V τ → V a → CQF V} {B : V σ → V a → CQF V}
    (h : CThm S (ex fun z => fiff φ (A z))) (h' : ∀ z, CThm S (ex fun w => fiff (A z) (B w))) :
    CThm S (ex fun w => fiff φ (B w)) :=
  CDer.exElim (Γ := []) h fun z => CDer.exElim (CDer.thm (h' z)) fun w => CDer.exIntro w <|
    CDer.allIntro fun x => .iffTrans (CDer.allElim (.weak .hyp) x) (CDer.allElim .hyp x)

/-- The same for functions of two arguments. -/
theorem CThm.ex_trans2 {a b τ σ : CTy I} {φ : V a → V b → CQF V} {A : V τ → V a → V b → CQF V}
    {B : V σ → V a → V b → CQF V}
    (h : CThm S (ex fun z => .all fun x => .all fun y => iff (φ x y) (A z x y)))
    (h' : ∀ z, CThm S (ex fun w => .all fun x => .all fun y => iff (A z x y) (B w x y))) :
    CThm S (ex fun w => .all fun x => .all fun y => iff (φ x y) (B w x y)) :=
  CDer.exElim (Γ := []) h fun z => CDer.exElim (CDer.thm (h' z)) fun w => CDer.exIntro w <|
    CDer.allIntro fun x => CDer.allIntro fun y =>
      .iffTrans (CDer.allElim (φ := fun y => iff (φ x y) (A z x y)) (CDer.allElim (.weak .hyp) x) y)
        (CDer.allElim (φ := fun y => iff (A z x y) (B w x y)) (CDer.allElim .hyp x) y)

/-! ## PM's proof -/

/-- **p. 60: "if we assume the existence of classes, the axiom of reducibility can be proved."** Suppose the
    function φx̂, of whatever order, determines a class α (`hcls`), and that comprehension admits x̂ ∈ α as a
    predicative function of x (`hmem`: it is "a statement containing no apparent variable, and is therefore a
    predicative function of x"). Then ✱12·1 at φ is a theorem: φx is equivalent to x ∈ α for some α, and x ∈ α
    to f!x for some f. -/
theorem red1_of_classes {a : CTy I} (i : I) (hc : S.compr = true)
    (hmem : ∀ α : V (.cls i a), S.adm1 0 fun x => .mem1 x α)
    (φ : V a → CQF V) (hcls : S.cls1 i φ) : CThm S (rep1 0 φ) :=
  .ex_trans1 (.cls1 i φ hcls) fun α => .compr1 hc _ (hmem α)

/-- The same proof for relations and ✱12·11. PM states the remark of p. 60 for classes only; p. 174 calls
    ✱12·11 "the axiom of relations". -/
theorem red2_of_relations {a b : CTy I} (i : I) (hc : S.compr = true)
    (hmem : ∀ R : V (.rel i a b), S.adm2 0 fun x y => .mem2 x R y)
    (φ : V a → V b → CQF V) (hrel : S.cls2 i φ) : CThm S (rep2 0 φ) :=
  .ex_trans2 (.cls2 i φ hrel) fun R => .compr2 hc _ (hmem R)

/-- ✱12·1 from relations alone. Let R be the relation determined by φx as a function of x and y (`hrel`). Then φx is
    equivalent to xRy for every y, so to xRx, and if comprehension admits x̂Rx̂ as a predicative function of x
    (`hmem`), ✱12·1 at φ is a theorem. This argument is ours. -/
theorem red1_of_relations {a : CTy I} (i : I) (hc : S.compr = true)
    (hmem : ∀ R : V (.rel i a a), S.adm1 0 fun x => .mem2 x R x)
    (φ : V a → CQF V) (hrel : S.cls2 i fun x (_ : V a) => φ x) : CThm S (rep1 0 φ) :=
  CDer.exElim (Γ := []) (.cls2 i (fun x (_ : V a) => φ x) hrel) fun R =>
    CDer.exElim (CDer.thm (.compr1 hc (fun x => .mem2 x R x) (hmem R))) fun f => CDer.exIntro f <|
      CDer.allIntro fun x => .iffTrans
        (CDer.allElim (φ := fun y => iff (φ x) (.mem2 x R y)) (CDer.allElim (.weak .hyp) x) x)
        (CDer.allElim .hyp x)

/-! ## The order check and the two readings of "predicative" -/

/-- `Lvl` (PM/Pred/RealOwnOrder.lean) for these formulas: p may be a value of a function of order n. A fixed
    function, class or relation counts with its own order (p. 55), an apparent variable has order below n. -/
inductive CLvl (o : I → Nat) : CQF V → Nat → Prop where
  | atom {P : String} {xs : List (V .ind)} {n : Nat} : 0 < n → CLvl o (.atom P xs) n
  | app1 {a : CTy I} {k n : Nat} {f : V (.fn1 a k)} {x : V a} : (CTy.fn1 a k).ord o ≤ n → CLvl o (.app1 f x) n
  | app2 {a b : CTy I} {k n : Nat} {f : V (.fn2 a b k)} {x : V a} {y : V b} :
      (CTy.fn2 a b k).ord o ≤ n → CLvl o (.app2 f x y) n
  | mem1 {i : I} {a : CTy I} {n : Nat} {x : V a} {α : V (.cls i a)} :
      (CTy.cls i a).ord o ≤ n → CLvl o (.mem1 x α) n
  | mem2 {i : I} {a b : CTy I} {n : Nat} {x : V a} {R : V (.rel i a b)} {y : V b} :
      (CTy.rel i a b).ord o ≤ n → CLvl o (.mem2 x R y) n
  | neg {p : CQF V} {n : Nat} : CLvl o p n → CLvl o (.neg p) n
  | or {p q : CQF V} {n : Nat} : CLvl o p n → CLvl o q n → CLvl o (.or p q) n
  | all {τ : CTy I} {n : Nat} {φ : V τ → CQF V} : τ.ord o < n → (∀ y, CLvl o (φ y) n) → CLvl o (.all φ) n

/-- A matrix: a formula with no apparent variable (p. 169), as `IsMatrix`. -/
inductive CIsMatrix : CQF V → Prop where
  | atom {P : String} {xs : List (V .ind)} : CIsMatrix (.atom P xs)
  | app1 {a : CTy I} {k : Nat} {f : V (.fn1 a k)} {x : V a} : CIsMatrix (.app1 f x)
  | app2 {a b : CTy I} {k : Nat} {f : V (.fn2 a b k)} {x : V a} {y : V b} : CIsMatrix (.app2 f x y)
  | mem1 {i : I} {a : CTy I} {x : V a} {α : V (.cls i a)} : CIsMatrix (.mem1 x α)
  | mem2 {i : I} {a b : CTy I} {x : V a} {R : V (.rel i a b)} {y : V b} : CIsMatrix (.mem2 x R y)
  | neg {p : CQF V} : CIsMatrix p → CIsMatrix (.neg p)
  | or {p q : CQF V} : CIsMatrix p → CIsMatrix q → CIsMatrix (.or p q)

/-- p may be a value of a predicative function (k = 0) or of one k above the lowest order, whose order is n:
    as `Style.matrix` (a matrix, p. 172) and `Style.lowestOrder` (p. 56), with the order check above. -/
def CAdm (P : PredReading) (o : I → Nat) (k n : Nat) (p : CQF V) : Prop :=
  match P with
  | .matrix => CLvl o p n ∧ (k = 0 → CIsMatrix p)
  | .lowestOrder => CLvl o p n

/-- What comprehension admits at `fn1 a k`, in either reading of "predicative". -/
@[reducible] def CAdm1 (P : PredReading) (o : I → Nat) {a : CTy I} (k : Nat) (ψ : V a → CQF V) : Prop :=
  ∀ x, CAdm P o k ((CTy.fn1 a k).ord o) (ψ x)
/-- What comprehension admits at `fn2 a b k`. -/
@[reducible] def CAdm2 (P : PredReading) (o : I → Nat) {a b : CTy I} (k : Nat) (ψ : V a → V b → CQF V) : Prop :=
  ∀ x y, CAdm P o k ((CTy.fn2 a b k).ord o) (ψ x y)

/-- x̂ ∈ α is a predicative function of x in both readings, for a class α of index i with `o i` = 0: it has no
    apparent variable, and its order is the lowest for x. -/
theorem mem1_admitted (P : PredReading) {o : I → Nat} {i : I} (hi : o i = 0) {a : CTy I} (α : V (.cls i a)) :
    CAdm1 P o 0 fun x => .mem1 x α := by
  have h : (CTy.cls i a).ord o ≤ (CTy.fn1 a 0).ord o := by
    show a.ord o + 1 + o i ≤ a.ord o + 1 + 0
    rw [hi]; exact Nat.le_refl _
  cases P
  · exact fun x => ⟨.mem1 h, fun _ => .mem1⟩
  · exact fun x => .mem1 h

/-- The same for relations. -/
theorem mem2_admitted (P : PredReading) {o : I → Nat} {i : I} (hi : o i = 0) {a b : CTy I}
    (R : V (.rel i a b)) : CAdm2 P o 0 fun x y => .mem2 x R y := by
  have h : (CTy.rel i a b).ord o ≤ (CTy.fn2 a b 0).ord o := by
    show max (a.ord o) (b.ord o) + 1 + o i ≤ max (a.ord o) (b.ord o) + 1 + 0
    rw [hi]; exact Nat.le_refl _
  cases P
  · exact fun x y => ⟨.mem2 h, fun _ => .mem2⟩
  · exact fun x y => .mem2 h

/-- x̂Rx̂ is a predicative function of x in both readings, for the same relations R, between objects of one type. -/
theorem mem2_self_admitted (P : PredReading) {o : I → Nat} {i : I} (hi : o i = 0) {a : CTy I}
    (R : V (.rel i a a)) : CAdm1 P o 0 fun x => .mem2 x R x := by
  have h : (CTy.rel i a a).ord o ≤ (CTy.fn1 a 0).ord o := by
    show max (a.ord o) (a.ord o) + 1 + o i ≤ a.ord o + 1 + 0
    rw [hi]; exact Nat.succ_le_succ (max_le' (Nat.le_refl _) (Nat.le_refl _))
  cases P
  · exact fun x => ⟨.mem2 h, fun _ => .mem2⟩
  · exact fun x => .mem2 h

/-! ## The assumption that there are classes -/

/-- PM's classes: one type of classes for each type of member. -/
abbrev CTy.Cls (a : CTy Unit) : CTy Unit := .cls () a
/-- One type of relations for each two types. -/
abbrev CTy.Rel (a b : CTy Unit) : CTy Unit := .rel () a b

section Existence
variable {V : CTy Unit → Type}

/-- **The assumption that there are classes** (p. 60). ✱1–✱11 and comprehension, without ✱12·1 and ✱12·11;
    every function, of whatever order and whatever type of argument, determines a class, and every function of
    two arguments a relation. P is the reading of "predicative"; e says whether classes with the same
    members are identical. -/
abbrev CSys.existence (P : PredReading) (e : Bool) : CSys V where
  compr := true
  red := false
  ext := e
  adm1 := CAdm1 P fun _ => 0
  adm2 := CAdm2 P fun _ => 0
  cls1 _ _ := True
  cls2 _ _ := True

/-- ✱12·1 is a theorem if classes exist, for every function of an argument of any type, classes
    included. -/
theorem existence_red1 (P : PredReading) (e : Bool) {a : CTy Unit} (φ : V a → CQF V) :
    CThm (CSys.existence P e) (rep1 0 φ) :=
  red1_of_classes () rfl (mem1_admitted (o := fun _ => 0) P rfl) φ trivial

/-- ✱12·11 is a theorem if relations exist. -/
theorem existence_red2 (P : PredReading) (e : Bool) {a b : CTy Unit} (φ : V a → V b → CQF V) :
    CThm (CSys.existence P e) (rep2 0 φ) :=
  red2_of_relations () rfl (mem2_admitted (o := fun _ => 0) P rfl) φ trivial

/-- ✱12·1, ✱12·11 and comprehension, with classes and relations for the predicative functions f!x̂ and
    f!(x̂, ŷ) only. -/
abbrev CSys.redPredicative (P : PredReading) (e : Bool) : CSys V where
  compr := true
  red := true
  ext := e
  adm1 := CAdm1 P fun _ => 0
  adm2 := CAdm2 P fun _ => 0
  cls1 {a} _ φ := ∃ f : V (.fn1 a 0), φ = fun x => .app1 f x
  cls2 {a b} _ φ := ∃ f : V (.fn2 a b 0), φ = fun x y => .app2 f x y

/-- **What the assumption of classes consists of.** It proves the same formulas as the axiom of reducibility
    together with "every predicative function determines a class" (and relation). -/
theorem existence_iff (P : PredReading) (e : Bool) (p : CQF V) :
    CThm (CSys.existence P e) p ↔ CThm (CSys.redPredicative P e) p := by
  constructor
  · intro h
    induction h with
    | mp _ _ ih1 ih2 => exact .mp ih1 ih2
    | taut p => exact .taut p
    | add p q => exact .add p q
    | perm p q => exact .perm p q
    | assoc p q r => exact .assoc p q r
    | sum p q r => exact .sum p q r
    | inst φ y => exact .inst φ y
    | gen _ ih => exact .gen ih
    | distrib p φ => exact .distrib p φ
    | compr1 _ ψ h => exact .compr1 rfl ψ h
    | compr2 _ ψ h => exact .compr2 rfl ψ h
    | red1 h => cases h
    | red2 h => cases h
    | cls1 i φ _ => exact .ex_trans1 (.red1 rfl φ) fun f => .cls1 i _ ⟨f, rfl⟩
    | cls2 i φ _ => exact .ex_trans2 (.red2 rfl φ) fun f => .cls2 i _ ⟨f, rfl⟩
    | ext1 h α β => exact .ext1 (S := CSys.redPredicative P e) h α β
    | ext2 h R R' => exact .ext2 (S := CSys.redPredicative P e) h R R'
  · intro h
    induction h with
    | mp _ _ ih1 ih2 => exact .mp ih1 ih2
    | taut p => exact .taut p
    | add p q => exact .add p q
    | perm p q => exact .perm p q
    | assoc p q r => exact .assoc p q r
    | sum p q r => exact .sum p q r
    | inst φ y => exact .inst φ y
    | gen _ ih => exact .gen ih
    | distrib p φ => exact .distrib p φ
    | compr1 _ ψ h => exact .compr1 rfl ψ h
    | compr2 _ ψ h => exact .compr2 rfl ψ h
    | red1 _ φ => exact existence_red1 P e φ
    | red2 _ φ => exact existence_red2 P e φ
    | cls1 i φ _ => exact .cls1 i φ trivial
    | cls2 i φ _ => exact .cls2 i φ trivial
    | ext1 h α β => exact .ext1 (S := CSys.existence P e) h α β
    | ext2 h R R' => exact .ext2 (S := CSys.existence P e) h R R'

end Existence

end PM

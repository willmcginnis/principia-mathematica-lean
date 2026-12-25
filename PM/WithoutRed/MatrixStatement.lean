import PM.WithoutRed.IdentityByMatrices
import PM.WithoutRed.Written
import PM.KindRelations
import PM.Star42
/-!
  Five propositions of PM, asserted for all types, and what they give back of ✱12·1 and ✱12·11 where "predicative" means a matrix: the statement.

  What is granted. "A function is said to be predicative when it is a matrix" (✱12, p. 172). A system S that meets `Matrices` grants that every matrix
  in one or two letters is a value of φ!, a function that predicative letters stand for. PM says that φ!x "represents any value of any elementary function of
  one variable" (p. 170). That this needs no axiom is our reading (PM/Rules/Comprehension.lean). Some of the letters may be assigned, whatever their orders, as in
  f!(φ!ẑ, ψ!ẑ, … x, y, …) (pp. 171 and 172; cf. p. 55). That "in practice" a function of the same order, taking arguments of the same type, may stand where a matrix does (p. 172) is not used. Nothing more is asked of S: neither ✱12·1 nor ✱12·11.

  The propositions (`Five`), for letters that stand for predicative functions:
    ✱32·11   x̂(xRy) = R⃗'y                    ✱34·1    x(R | S)z . ≡ . (∃y) . xRy . ySz
    ✱33·11   D'R = x̂{(∃y) . xRy}             ✱42·12   ṡ'ṡ''λ = ṡ's'λ
    ✱33·111  ᗡ'R = ŷ{(∃x) . xRy}
  They are asserted for individuals, classes of these, relations between any two of these kinds, and so on (`OfInd`). No proposition about a class of functions
  or a relation between functions is asserted, so this is within what PM does with classes and relations; but the kinds that a proposition joins need not be of the same
  order, as they are not in ✱55·291 and ✱62·24 (p. 269 asks only that what stands in the middle be of one type).

  The formulas (`KFrm`) are built by ∼, ∨ and quantifiers over the given individuals, classes and relations of every such kind (✱20·07, ✱21·07), from
    x ∈ α,   xRy,   X = Y,
  where each letter may be an argument, an apparent variable, or a letter assigned, and the signs are PM's: ✱20·02 and ✱20·081, ✱21·02 and
  ✱21·081, ✱13·01, with the hats eliminated by ✱20·01, ✱20·08, ✱21·01, ✱21·08. The conclusion (`KRep`), for a formula A in one place or two:
    (∃φ) : A(X) . ≡_X . φ!X          (∃φ) : A(X, Y) . ≡_{X,Y} . φ!(X, Y)
  that is, the class or the relation that A defines is given. For individuals this has the printed form of ✱12·1 and ✱12·11, and is asserted of
  the functions so made only (`KRep.ind`). For classes and relations it has the form of ✱20·7·701·702·703, which PM calls analogues
  of ✱12·1 and ✱12·11, and of ✱21·7·701 to ✱21·705; the first is ✱20·112, (∃g) :. f{ẑ(φ!z)} . ≡_φ . g!{ẑ(φ!z)}: φ!X, for a class X, says something of a function that determines X.

  What escapes.
  - A matrix with three arguments. (∃y, z) . χ(x, y, z), from PM's example χ(x, y, z …) (p. 54), is not among the formulas, and need not have a predicative equivalent though the five hold:
    that is an argument on paper, not in Lean. PM does not assume the axiom for three variables, as "not indispensable for our purpose" (p. 174). An
    elementary proposition with one or two of the arguments is had by a letter, since a matrix gives it.
  - A function of the function that determines a class. (x) . ∼φ!x depends on the class ẑ(φ!z) only, and as a function of the class it has a predicative equivalent; as a function of φ!ẑ it
    need not have one. This too is on paper only.
  - A letter that stands for a second-order function (`not_letter_five`, PM/WithoutRed/MatrixLetter.lean).
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)

/-- individuals, classes, and relations, built from individuals -/
class inductive OfInd : Arg → Prop where
  | ind : OfInd (.ind .ind)
  | cls {k : Arg} : OfInd k → OfInd (.cls k)
  | rel {k l : Arg} : OfInd k → OfInd l → OfInd (.rel k l)
instance : OfInd (.ind .ind) := .ind
instance {k : Arg} [h : OfInd k] : OfInd (.cls k) := .cls h
instance {k l : Arg} [h : OfInd k] [h' : OfInd l] : OfInd (.rel k l) := .rel h h'

/-! ## The five propositions -/
section Five
variable {V : Ty → Type} (S : Sys V)
/-- ✱32·11 `x̂(xRy) = R⃗'y`, R⃗'y having the identity as its scope -/
def Five32_11 : Prop := ∀ (k l : Arg) [OfInd k] [OfInd l] (r : V (Arg.rel k l).ty) (y : V l.ty),
  let R : Sym V (.rel k l) := Arg.app (.rel k l) r
  QThm S (symDesc (symFn R⃗ₖ (Arg.app l y)) fun γ => symRefCls R (Arg.app l y) =ₖ γ)
/-- ✱33·11 `D'R = x̂{(∃y) . xRy}` -/
def Five33_11 : Prop := ∀ (k l : Arg) [OfInd k] [OfInd l] (r : V (Arg.rel k l).ty),
  let R : Sym V (.rel k l) := Arg.app (.rel k l) r
  QThm S (symDesc (symFn 𝐃ₖ R) fun γ => γ =ₖ symDomCls R)
/-- ✱33·111 `ᗡ'R = ŷ{(∃x) . xRy}` -/
def Five33_111 : Prop := ∀ (k l : Arg) [OfInd k] [OfInd l] (r : V (Arg.rel k l).ty),
  let R : Sym V (.rel k l) := Arg.app (.rel k l) r
  QThm S (symDesc (symFn ᗡₖ R) fun γ => γ =ₖ symCdomCls R)
/-- ✱34·1 `x(R | S)z . ≡ . (∃y) . xRy . ySz` -/
def Five34_1 : Prop := ∀ (k l m : Arg) [OfInd k] [OfInd l] [OfInd m] (r : V (Arg.rel k l).ty) (r' : V (Arg.rel l m).ty) (x : V k.ty) (z : V m.ty),
  let R : Sym V (.rel k l) := Arg.app (.rel k l) r
  let R' : Sym V (.rel l m) := Arg.app (.rel l m) r'
  QThm S (iff (symHolds (Arg.app k x) (R ❘ₖ R') (Arg.app m z))
    (symEx fun Y => QF.and (symHolds (Arg.app k x) R Y) (symHolds Y R' (Arg.app m z))))
/-- ✱42·12 `ṡ'ṡ''λ = ṡ's'λ` -/
def Five42_12 : Prop := ∀ (k l : Arg) [OfInd k] [OfInd l] (c : V (Arg.cls (.cls (.rel k l))).ty),
  let lam : Sym V (.cls (.cls (.rel k l))) := Arg.app (.cls (.cls (.rel k l))) c
  QThm S (ṡʻ𝐬̇ₖ ʻʻₖ lam =ₖ ṡʻsʻlam)
/-- the five together -/
structure Five : Prop where
  arrow : Five32_11 S
  dom : Five33_11 S
  cdom : Five33_111 S
  prod : Five34_1 S
  sum : Five42_12 S
end Five

/-! ## The formulas -/
-- No injectivity lemmas are generated for these types: none is used.
set_option genInjectivity false in
/-- the kinds of the places of a formula, one or more, the last bound first -/
inductive Cx where
  | one (k : Arg) (h : OfInd k) : Cx
  | cons (k : Arg) (h : OfInd k) (Γ : Cx) : Cx
set_option genInjectivity false in
/-- a place of the kind j -/
inductive KPlace : Cx → Arg → Type where
  | one {k : Arg} {h : OfInd k} : KPlace (.one k h) k
  | z {k : Arg} {h : OfInd k} {Γ : Cx} : KPlace (.cons k h Γ) k
  | s {k : Arg} {h : OfInd k} {Γ : Cx} {j : Arg} : KPlace Γ j → KPlace (.cons k h Γ) j
/-- things for the places: functions that give them -/
def KValues (V : Ty → Type) : Cx → Type
  | .one k _ => V k.ty
  | .cons k _ Γ => V k.ty × KValues V Γ
def KPlace.get {V : Ty → Type} : {Γ : Cx} → {j : Arg} → KPlace Γ j → KValues V Γ → V j.ty
  | _, _, .one, e => e
  | _, _, .z, e => e.1
  | _, _, .s i, e => i.get e.2
set_option genInjectivity false in
/-- a place, or a letter assigned -/
inductive KTerm (V : Ty → Type) (Γ : Cx) (j : Arg) where
  | place : KPlace Γ j → KTerm V Γ j
  | letter : V j.ty → KTerm V Γ j
def KTerm.get {V : Ty → Type} {Γ : Cx} {j : Arg} : KTerm V Γ j → KValues V Γ → V j.ty
  | .place i, e => i.get e
  | .letter c, _ => c
set_option genInjectivity false in
inductive KFrm (V : Ty → Type) : Cx → Type where
  /-- x ∈ α -/
  | mem {Γ : Cx} {k : Arg} (h : OfInd k) (x : KTerm V Γ k) (α : KTerm V Γ (.cls k)) : KFrm V Γ
  /-- xRy -/
  | holds {Γ : Cx} {k l : Arg} (h : OfInd k) (h' : OfInd l) (x : KTerm V Γ k) (R : KTerm V Γ (.rel k l)) (y : KTerm V Γ l) : KFrm V Γ
  /-- X = Y -/
  | eq {Γ : Cx} {k : Arg} (h : OfInd k) (x y : KTerm V Γ k) : KFrm V Γ
  | neg {Γ : Cx} : KFrm V Γ → KFrm V Γ
  | or {Γ : Cx} : KFrm V Γ → KFrm V Γ → KFrm V Γ
  /-- (X), X being an apparent letter of the kind k -/
  | all {Γ : Cx} (k : Arg) (h : OfInd k) : KFrm V (.cons k h Γ) → KFrm V Γ
/-- the formula in PM's signs, at the things in its places -/
def KFrm.den {V : Ty → Type} : {Γ : Cx} → KFrm V Γ → KValues V Γ → QF V
  | _, @KFrm.mem _ _ k _ x α, e => Arg.app k (x.get e) ∈ₖ Arg.app (.cls k) (α.get e)
  | _, @KFrm.holds _ _ k l _ _ x R y, e => symHolds (Arg.app k (x.get e)) (Arg.app (.rel k l) (R.get e)) (Arg.app l (y.get e))
  | _, @KFrm.eq _ _ k _ x y, e => Arg.app k (x.get e) =ₖ Arg.app k (y.get e)
  | _, .neg A, e => .neg (A.den e)
  | _, .or A B, e => .or (A.den e) (B.den e)
  | _, .all k _ A, e => .all fun z : V k.ty => A.den (z, e)

variable {V : Ty → Type} {S : Sys V} {k l : Arg}
/-! ## What is given -/
/-- The class X̂(φX) is given: `(∃α) : φX . ≡_X . α!X`. -/
abbrev Given1 (S : Sys V) (φ : V k.ty → QF V) : Prop :=
  QThm S (ex fun α : V (Arg.cls k).ty => .all fun x => iff (φ x) (Arg.app (.cls k) α (Arg.app k x)))
/-- The relation X̂Ŷ(φ(X, Y)) is given. -/
abbrev Given2 (S : Sys V) (φ : V k.ty → V l.ty → QF V) : Prop :=
  QThm S (ex fun r : V (Arg.rel k l).ty => .all fun x => .all fun y => iff (φ x y) (Arg.app (.rel k l) r (Arg.app k x) (Arg.app l y)))
/-- Every formula in one place and in two defines a class or a relation that is given. -/
structure KRep (S : Sys V) : Prop where
  one : ∀ (k : Arg) (h : OfInd k) (A : KFrm V (.one k h)), Given1 (k := k) S fun x => A.den x
  two : ∀ (k l : Arg) (h : OfInd k) (h' : OfInd l) (A : KFrm V (.cons l h' (.one k h))), Given2 (k := k) (l := l) S fun x y => A.den (y, x)
/-- For individuals this has the printed form of ✱12·1 and ✱12·11, for the functions that these formulas define. -/
theorem KRep.ind (h : KRep S) : (∀ A : KFrm V (.one (.ind .ind) .ind), Rep1 S fun x : V .ind => A.den x) ∧
    ∀ A : KFrm V (.cons (.ind .ind) .ind (.one (.ind .ind) .ind)), Rep2 S fun x y : V .ind => A.den (y, x) :=
  ⟨h.one (.ind .ind) .ind, h.two (.ind .ind) (.ind .ind) .ind .ind⟩
end WithoutRed
end PM

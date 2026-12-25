import PM.Star36
import PM.Kinds
/-!
  ✱37: plural descriptive functions (1910 print, pp. 293–310; summary pp. 293–296, numbered items pp. 296–310). The
  print has 138 numbered items: the definitions ✱37·01 to ✱37·05 (p. 296) and ✱37·371 (p. 303), and 132 propositions,
  ✱37·1 to ✱37·82. All 132 are proved here, six of them with a premise that PM does not print (below).

  "We now introduce the notation 'R''β' to mean 'the terms which have the relation R to members of β.' Thus if β is the
  class of great men, and R is the relation of wife to husband, R''β will mean 'wives of great men'" (p. 293):
    ✱37·01   R''β = x̂{(∃y) . y ∈ β . xRy}      Df   (`QF.relImg R β`, `R ʻʻ β`)
    ✱37·02   R_∈ = α̂β̂(α = R''β)                Df   (`QF.relEps R`, `R₍∈₎`)
    ✱37·03   R̆_∈ = Cnv'R_∈                     Df   (`QF.relEpsConv R`, the condition of the description)
    ✱37·04   R'''κ = R_∈''κ                     Df   (`QF.relImgEps R κ`, `R ʻʻʻ κ`)
    ✱37·05   E!!R''β . = : y ∈ β . ⊃_y . E!R'y  Df   (`QF.imgExists R β`, `E‼ R ʻʻ β`)
    ✱37·371  R_∈² = (R_∈)²                      Df   (`QF.relEpsSq R`)
  Each is a macro, as in the earlier files. ✱37·03 and ✱37·371 serve "merely for the avoidance of brackets" (pp. 293,
  303). No proposition of ✱37 has R̆_∈; the propositions have (R̆)_∈, which is `R̆₍∈₎`.

  Kinds of argument. R relates terms (individuals, in the Lean types), but PM uses the sign '' for relations of other
  kinds as well. Four are needed, each with its own macro for ✱37·01, and Lean chooses by the types of R and β:
    a term to a term     R''β, ✱37·01 as above              (`QF.relImg`)
    a class to a term    R⃗''β, R⃖''β; R, Q in ✱37·355        (`QF.relImgCI`)
    a term to a class    R''κ, P''κ in ✱37·351, ✱37·354      (`QF.relImgIC`)
    a class to a class   R_∈''κ; P, Q in ✱37·352, ✱37·5      (`QF.relImgCC`)
  R'y, D'R, ᗡ'R, Cnv'R, P | Q and = are extended in the same way to the kinds that occur. PM's proofs for these kinds
  are one proof read at another type ("we shall only give a few preliminary propositions", p. 308, "applications of
  ✱37·6 ff."). In Lean the proposition for relations between terms is not one for relations between classes, and its
  analogue is proved once for all these kinds, in PM/Kinds.lean: `Kind.s37_6` is ✱37·6's, and so on. A docstring says
  "the analogue" where one of these is used in place of the proposition that PM cites. The types of α and β, of x and
  y, may be two, except where PM's notation asks for one: a square, a field, R ⥏ α, and ✱37·47, ✱37·73 and ✱37·731,
  which set R and R̆, or R⃗ and R⃖, on one class.

  Scope, as in PM/Star33.lean: the smallest printed proposition a description occurs in, and of several the one
  written first has the larger scope. In R''D'Q, PM's R''(D'Q), the description D'Q is inside an argument, and it has
  the whole identity or membership as its scope. In P_∈'Q⃗'z and P'Q'z the inner description has the scope xP(Q'z) or
  αP_∈(Q⃗'z), as in PM/Star30.lean.

  Premises. In the six cases below `ClsExpr` covers expressions of classes of terms. A Lean variable can stand for any
  function of the required type. ✱37·706 and ✱37·707 have the premise that ψ, and ✱37·71, ✱37·711, ✱37·712 and ✱37·713
  the premise that κ, is extensional: PM treats this as automatic (✱20·11, p. 200), and `clsExpr_ext` proves it for
  every expression that `ClsExpr` builds. Without it the six are not theorems for every Lean function (the
  counter-models at the end of the file). For κ less is enough, that some φ! gives it: the four are proved so in
  PM/WiderStatements.lean (`check_star37_71_given` and the three after it), and the forms here follow, since an
  extensional κ is given by some φ! (`qgivenOfClsExt`). For an apparent κ the premise is ✱20·11 and nothing is assumed
  (`check_star37_712_apparent`). The other 126 have no premise that PM does not print: in ✱37·12 and ✱37·5, Q, and in
  ✱37·351 to ✱37·355, R, P, Q and S, may be any Lean function of the arguments, and so may ψ in ✱37·708 and ✱37·709.

  A chain p . ≡ . q . ≡ . r (✱37·103, ·264, ·461, ·462, ·47, ·73, ·731) is the product of its two links, and so is the
  chain of identities ✱37·411. Products and sums of four (✱37·212, ·222) are grouped from the left.

  Statements and Dem. lines were read from the page images of a scan of the 1910 print (pp. 293–310) and compared with
  the Gutenberg #78050 transcription, and the print is followed. In statements the transcription has a Latin a for the
  first α of ✱37·202, R̆'Λ for R̆''Λ in the second part of ✱37·29, a bracket too many in ✱37·311 (the print has
  (Q̆)_∈), one too few in ✱37·79, and no curly brackets in ✱37·341. In the print itself:
  - ✱37·354 has "⊢ ." where the dots of ✱37·353 and ✱37·355 are "⊢ :" (p. 303).
  - In ✱37·67's Dem., line (3), (R | S)'γ and R'S'γ stand for (R | S)'z and R'S'z (p. 308).
  - In ✱37·68's Dem., the last line, R''z stands for R''γ (p. 308). Neither the Errata page of Vol I nor Whitehead and
    Russell's lists in Vol II and Vol III have an entry for these pages.

  Each proof is written from PM's Dem., with differences that its docstring describes in part, or, where PM gives only
  a bracketed hint, is built from the hint, not always in its order. For "Similar proof" and "Proof as in" the proof
  followed is that of the proposition named in the docstring, with differences that it describes in part. A step that
  PM takes on D'R, ᗡ'R, C'R, R⃗'y or R⃖'x as on a class is made by putting the class for the description.
  `data/star37_ledger.json` records, per proposition, which cited propositions are used, which are not and what stands
  in their place, and which further ones the proof uses. Steps done silently are those of PM/Star11.lean's header and
  of PM/Star14.lean's.

  Names: `q37_1` is ✱37·1, and so on. PM's relation S is `S'`, `S` being the system of rules.
-/
namespace PM
open QF

namespace QF
variable {V : Ty → Type}
/-- ✱37·01 `R''β = x̂{(∃y) . y ∈ β . xRy}` Df: "the terms which have the relation R to members of β" (p. 293). -/
@[reducible] def relImg {a b : Ty} (R : V a → V b → QF V) (β : V b → QF V) : V a → QF V :=
  fun x => ex fun y => QF.and (y ∈ β) (relHolds x R y)
/-- ✱37·05 `E!!R''β . = : y ∈ β . ⊃_y . E!R'y` Df: "the symbol 'E!!R''β' must be treated as a whole" (p. 294). -/
@[reducible] def imgExists {a b : Ty} (R : V a → V b → QF V) (β : V b → QF V) : QF V :=
  fimp (fun y => y ∈ β) fun y => exists1 (descFun R y)
/-- φ!(x, β), a predicative function φ of an individual and a class: ✱20·01 for β. -/
@[reducible] def relICApp {a b : Ty} (φ : V (Ty.pred2 a (Ty.pred1 b))) (x : V a) (β : V b → QF V) : QF V :=
  cls β fun θ => .app2 φ x θ
/-- ✱21·08 for an individual and a class. -/
@[reducible] def relIC {a b : Ty} (Ψ : V a → (V b → QF V) → QF V) (f : V (Ty.pred2 a (Ty.pred1 b)) → QF V) : QF V :=
  ex (τ := Ty.pred2 a (Ty.pred1 b)) fun φ =>
    QF.and (.all fun x => clsAll fun β => iff (Ψ x β) (relICApp φ x β)) (f φ)
/-- `x{x̂β̂ψ(x, β)}β`: ✱21·081 with ✱21·08. -/
@[reducible] def relICHolds {a b : Ty} (x : V a) (Ψ : V a → (V b → QF V) → QF V) (β : V b → QF V) : QF V :=
  relIC Ψ fun φ => relICApp φ x β
/-- R = S for relations of a class to a class. -/
@[reducible] def relCCEq {a b : Ty} (Ψ Χ : (V a → QF V) → (V b → QF V) → QF V) : QF V :=
  relCC Ψ fun φ => relCC Χ fun θ => ident φ θ
/-- κ = λ for classes of classes: ✱13·01 with ✱20·08 for each. -/
@[reducible] def clsClsEq {a : Ty} (κ l : (V a → QF V) → QF V) : QF V := clsCls κ fun φ => clsCls l fun θ => ident φ θ
/-- ✱22·01 `κ ⊂ λ` for classes of classes. -/
@[reducible] def clsClsSubset {a : Ty} (κ l : (V a → QF V) → QF V) : QF V := clsAll fun α => imp (α ∈ κ) (α ∈ l)
/-- ✱24·03 `∃!κ` for a class of classes. -/
@[reducible] def clsClsNonempty {a : Ty} (κ : (V a → QF V) → QF V) : QF V := clsEx fun α => α ∈ κ
/-- ✱24·01 V, the class of classes `α̂(α = α)`. -/
@[reducible] def clsClsUniv {a : Ty} : (V a → QF V) → QF V := fun α => clsEq α α
/-- ✱24·02 Λ, the class of no classes, −V. -/
@[reducible] def clsClsEmpty {a : Ty} : (V a → QF V) → QF V := fun α => .neg (α ∈ (clsClsUniv : (V a → QF V) → QF V))
/-- (κ) . Fκ, an apparent class of classes: ✱20·07 one type up. -/
@[reducible] def clsClsAll {a : Ty} (F : ((V a → QF V) → QF V) → QF V) : QF V := .all
    (τ := Ty.pred1 (Ty.pred1 a)) fun φ => F fun α => clsApp φ α
/-- `[(ικ)(Φκ)] . G(ικ)(Φκ)`, a description of a class of classes: ✱20·072 one type up, with ✱14·01. -/
@[reducible] def descClsCls {a : Ty} (Φ G : ((V a → QF V) → QF V) → QF V) : QF V :=
  ex (τ := Ty.pred1 (Ty.pred1 a)) fun θ => QF.and (clsClsAll fun κ => iff (Φ κ) (clsClsEq κ fun α => clsApp θ α))
      (G fun α => clsApp θ α)

/-- ✱37·01 for a relation R of a class to a term: `R''β = α̂{(∃y) . y ∈ β . αRy}`. -/
@[reducible] def relImgCI {a b : Ty} (R : (V a → QF V) → V b → QF V) (β : V b → QF V) : (V a → QF V) → QF V :=
  fun α => ex fun y => QF.and (y ∈ β) (relCIHolds α R y)
/-- ✱37·01 for a relation R of a class to a class: `R''κ = α̂{(∃β) . β ∈ κ . αRβ}`. -/
@[reducible] def relImgCC {a b : Ty} (R : (V a → QF V) → (V b → QF V) → QF V) (κ : (V b → QF V) → QF V) :
    (V a → QF V) → QF V :=
  fun α => clsEx fun β => QF.and (β ∈ κ) (relCCHolds α R β)
/-- ✱37·01 for a relation R of a term to a class: `R''κ = x̂{(∃β) . β ∈ κ . xRβ}`. -/
@[reducible] def relImgIC {a b : Ty} (R : V a → (V b → QF V) → QF V) (κ : (V b → QF V) → QF V) : V a → QF V :=
  fun x => clsEx fun β => QF.and (β ∈ κ) (relICHolds x R β)
/-- ✱37·02 `R_∈ = α̂β̂(α = R''β)` Df: "the relation which holds between two classes α and β when α consists of all
    terms which have the relation R to some member of β" (p. 293). -/
@[reducible] def relEps {a b : Ty} (R : V a → V b → QF V) : (V a → QF V) → (V b → QF V) → QF V := fun α β => clsEq α
    (relImg R β)
/-- ✱37·04 `R'''κ = R_∈''κ` Df: "all classes which have the relation R_∈ to some member of κ" (p. 294). -/
@[reducible] def relImgEps {a b : Ty} (R : V a → V b → QF V) (κ : (V b → QF V) → QF V) : (V a → QF V) → QF V :=
    relImgCC (relEps R) κ
/-- ✱34·01 `P | Q` for P and Q relations of a class to a class. -/
@[reducible] def relProdCC {a b c : Ty} (P : (V a → QF V) → (V b → QF V) → QF V)
    (Q : (V b → QF V) → (V c → QF V) → QF V) :
    (V a → QF V) → (V c → QF V) → QF V := fun α γ => clsEx fun β => QF.and (relCCHolds α P β) (relCCHolds β Q γ)
/-- ✱34·01 `P | Q` for a relation P of a class to a class and a relation Q of a class to a term. -/
@[reducible] def relProdCCCI {a b c : Ty} (P : (V a → QF V) → (V b → QF V) → QF V) (Q : (V b → QF V) → V c → QF V) :
    (V a → QF V) → V c → QF V := fun α z => clsEx fun β => QF.and (relCCHolds α P β) (relCIHolds β Q z)
/-- ✱37·371 `R_∈² = (R_∈)²` Df, the square being ✱34·02 for a relation between classes. -/
@[reducible] def relEpsSq {a : Ty} (R : V a → V a → QF V) : (V a → QF V) → (V a → QF V) → QF V := relProdCC (relEps R)
    (relEps R)
/-- ✱30·01 `Q'β`, the condition, for a relation Q of a class to a class. -/
@[reducible] def clsDescFunCC {a b : Ty} (Q : (V a → QF V) → (V b → QF V) → QF V) (β : V b → QF V) :
    (V a → QF V) → QF V := fun α => relCCHolds α Q β
/-- ✱30·01 `R'β`, the condition, for a relation R of a term to a class. -/
@[reducible] def descFunIC {a b : Ty} (R : V a → (V b → QF V) → QF V) (β : V b → QF V) : V a → QF V := fun x =>
    relICHolds x R β
/-- ✱30·01 `R'S'z`, the condition, for a relation R of a class to a term, S'z having the scope αR(S'z). -/
@[reducible] def clsDescFunIDesc {a b : Ty} (R : (V a → QF V) → V b → QF V) (d : V b → QF V) : (V a → QF V) → QF V :=
    fun α => desc d fun w => relCIHolds α R w
/-- ✱33·01, D for relations of a class to a class. -/
@[reducible] def DomCC {a b : Ty} : ((V a → QF V) → QF V) → ((V a → QF V) → (V b → QF V) → QF V) → QF V :=
  fun κ Q => clsClsEq κ fun α => clsEx fun β => relCCHolds α Q β
/-- ✱33·02, ᗡ for relations of a class to a class. -/
@[reducible] def ConvDomCC {a b : Ty} : ((V b → QF V) → QF V) → ((V a → QF V) → (V b → QF V) → QF V) → QF V :=
  fun κ Q => clsClsEq κ fun β => clsEx fun α => relCCHolds α Q β
/-- ✱33·01, D for relations of a class to a term. -/
@[reducible] def DomCI {a b : Ty} : ((V a → QF V) → QF V) → ((V a → QF V) → V b → QF V) → QF V :=
  fun κ Q => clsClsEq κ fun α => ex fun y => relCIHolds α Q y
/-- ✱30·01, the condition of `D'Q` and `ᗡ'Q`, for Q a relation of a class to a class: κΨQ, the relation Ψ being taken
    by ✱21·08 for its arguments (`Kind.relOf`). -/
@[reducible] def clsClsDescFunCC {a b c : Ty} (Ψ : ((V a → QF V) → QF V) → ((V b → QF V) → (V c → QF V) → QF V) → QF V)
    (Q : (V b → QF V) → (V c → QF V) → QF V) : ((V a → QF V) → QF V) → QF V :=
  fun κ => Kind.holds clsCls relCC (Kind.relOf clsApp clsCls relCCApp relCC) κ Ψ Q
/-- ✱30·01, the condition of `D'Q`, for Q a relation of a class to a term. -/
@[reducible] def clsClsDescFunCI {a b c : Ty} (Ψ : ((V a → QF V) → QF V) → ((V b → QF V) → V c → QF V) → QF V)
    (Q : (V b → QF V) → V c → QF V) : ((V a → QF V) → QF V) → QF V :=
  fun κ => Kind.holds clsCls relCI (Kind.relOf clsApp clsCls relCIApp relCI) κ Ψ Q
/-- ✱31·01, Cnv for relations of a class to a term. -/
@[reducible] def CnvCI {a b : Ty} : (V b → (V a → QF V) → QF V) → ((V a → QF V) → V b → QF V) → QF V :=
  fun T Q => .all fun y => clsAll fun α => iff (relICHolds y T α) (relCIHolds α Q y)
/-- ✱30·01, the condition of `Cnv'Q`, for Q a relation of a class to a term. -/
@[reducible] def relDescFunCI {a b : Ty} (Q : (V a → QF V) → V b → QF V) : (V b → (V a → QF V) → QF V) → QF V :=
  fun T => Kind.holds relIC relCI (Kind.relOf relICApp relIC relCIApp relCI) T CnvCI Q
/-- ✱21·072 for a description of a relation of a term to a class: `[(ιR)(ΦR)] . G(ιR)(ΦR)`, with ✱14·01. -/
@[reducible] def descIC {a b : Ty} (Φ G : (V a → (V b → QF V) → QF V) → QF V) : QF V :=
  ex (τ := Ty.pred2 a (Ty.pred1 b)) fun θ => QF.and (.all fun χ => iff (Φ (relICApp χ))
    (relIC (relICApp χ) fun φ => relIC (relICApp θ) fun η => ident φ η)) (G (relICApp θ))
/-- ✱31·01, Cnv for relations of a class to a class. -/
@[reducible] def CnvCC {a b : Ty} : ((V b → QF V) → (V a → QF V) → QF V) →
    ((V a → QF V) → (V b → QF V) → QF V) → QF V :=
  fun T Q => clsAll fun β => clsAll fun α => iff (relCCHolds β T α) (relCCHolds α Q β)
/-- ✱37·03 `R̆_∈ = Cnv'R_∈` Df, the condition of the description Cnv'(R_∈). -/
@[reducible] def relEpsConv {a b : Ty} (R : V a → V b → QF V) : ((V b → QF V) → (V a → QF V) → QF V) → QF V :=
  fun T => Kind.holds relCC relCC (Kind.relOf relCCApp relCC relCCApp relCC) T CnvCC (relEps R)
/-- ✱21·072 for a description of a relation of a class to a class. -/
@[reducible] def descCC {a b : Ty} (Φ G : ((V a → QF V) → (V b → QF V) → QF V) → QF V) : QF V :=
  Kind.desc relCCApp relCC Φ G
end QF

/-! PM's signs (scoped to `PM`). Each unfolds to the macro it names. `ʻʻ`, `ʻ`, `❘` and `⊂` are read by Lean according to
    the types of what stands beside them; where it needs the types to be given, the macro is written. ʻʻ and ʻʻʻ group
    to the right: `P ʻʻ Q ʻʻ γ` is P''(Q''γ). -/
/-- `R ʻʻ β`: `relImg R β` (✱37·01). -/
scoped infixr:80 " ʻʻ " => QF.relImg
/-- `E‼ R ʻʻ β`: `imgExists R β` (✱37·05). -/
scoped notation:50 "E‼ " R:81 " ʻʻ " β:80 => QF.imgExists R β

/-- `R ʻʻ β` for a relation of a class to a term. -/
scoped infixr:80 " ʻʻ " => QF.relImgCI
/-- `R ʻʻ κ` for a relation of a class to a class. -/
scoped infixr:80 " ʻʻ " => QF.relImgCC
/-- `R ʻʻ κ` for a relation of a term to a class. -/
scoped infixr:80 " ʻʻ " => QF.relImgIC
/-- `R ʻʻʻ κ`: `relImgEps R κ` (✱37·04). -/
scoped infixr:80 " ʻʻʻ " => QF.relImgEps
/-- `R₍∈₎`: `relEps R` (✱37·02). -/
scoped postfix:max "₍∈₎" => QF.relEps
/-- `κ ⊂ l` for classes of classes. -/
scoped infix:50 " ⊂ " => QF.clsClsSubset
/-- `Q ʻ β`, a class, for a class β. -/
scoped infixr:80 " ʻ " => QF.clsDescFunCC
/-- `R ʻ β`, a term, for a class β. -/
scoped infixr:80 " ʻ " => QF.descFunIC
/-- `R ʻ (S ʻ z)`, a class, for a term S'z. -/
scoped infixr:80 " ʻ " => QF.clsDescFunIDesc
/-- `P ❘ Q` for relations between classes. -/
scoped infixl:75 " ❘ " => QF.relProdCC
/-- `P ❘ Q`, Q a relation of a class to a term. -/
scoped infixl:75 " ❘ " => QF.relProdCCCI

variable {V : Ty → Type} {S : Sys V} {a b c d : Ty}

/-! ## Steps used throughout, each listed in the ledger where used -/

/-- x ∈ F(δ) with the class φ put for the description (ιδ)(Φδ) in it, F being an expression whose value is a class. -/
theorem qdescMemF [Reducibility S] {Φ : (V b → QF V) → QF V} {φ : V b → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (F : (V b → QF V) → V a → QF V) (hF : ∀ z, ClsExpr fun δ => F δ z) (x : V a) :
    QThm S (iff (descCls Φ fun δ => x ∈ F δ) (x ∈ F φ)) :=
  qdescClsAt h (fun δ => x ∈ F δ) (clsExpr_ext (.clsOf hF fun _ => .const _))

/-- Classes put for both descriptions in (ιγ)(Φγ) = F(ιδ)(Φ'δ). -/
theorem qdescEqFAt [Reducibility S] {Φ : (V a → QF V) → QF V} {φ : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    {Φ' : (V b → QF V) → QF V} {φ' : V b → QF V} (h' : QThm S (descCls Φ' fun γ => clsEq γ φ'))
    (F : (V b → QF V) → V a → QF V) (hF : ∀ z, ClsExpr fun δ => F δ z) :
    QThm S (iff (descCls Φ fun γ => descCls Φ' fun δ => clsEq γ (F δ)) (clsEq φ (F φ'))) :=
  qdescClsAt2 h h' (fun γ δ => clsEq γ (F δ)) (fun _ => clsExt_cls _) (fun γ => clsExpr_ext (.clsEq_of γ hF))

/-- "⊃ ⊢ . Prop" for (ιγ)(Φγ) = F(ιδ)(Φ'δ): ✱10·11 and ✱20·43, for the classes put for the two descriptions. -/
theorem qdescEqFI [Reducibility S] {Φ : (V a → QF V) → QF V} {φ : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    {Φ' : (V b → QF V) → QF V} {φ' : V b → QF V} (h' : QThm S (descCls Φ' fun γ => clsEq γ φ'))
    (F : (V b → QF V) → V a → QF V) (hF : ∀ z, ClsExpr fun δ => F δ z)
    (k : ∀ x, QThm S (iff (descCls Φ fun γ => x ∈ γ) (descCls Φ' fun δ => x ∈ F δ))) :
    QThm S (descCls Φ fun γ => descCls Φ' fun δ => clsEq γ (F δ)) :=
  QThm.mp (QThm.mp (q10_11 fun x => qiffTrans (qiffSymm (qdescClsAtCls h fun ψ => mem x ψ))
    (qiffTrans (k x) (qdescMemF h' F hF x))) (qiffMpr (q20_43 φ (F φ')))) (qiffMpr (qdescEqFAt h h' F hF))

/-- The class put for the description in ψ = F(ιδ)(Φδ). -/
theorem qclsEqFAt [Reducibility S] {Φ : (V b → QF V) → QF V} {φ : V b → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (ψ : V a → QF V) (F : (V b → QF V) → V a → QF V) (hF : ∀ z, ClsExpr fun δ => F δ z) :
    QThm S (iff (descCls Φ fun δ => clsEq ψ (F δ)) (clsEq ψ (F φ))) :=
  qdescClsAt h (fun δ => clsEq ψ (F δ)) (clsExpr_ext (.clsEq_of ψ hF))

/-- "⊃ ⊢ . Prop" for (ιγ)(Φγ) = ψ, ψ a class: ✱10·11 and ✱20·43. -/
theorem qdescEqI [Reducibility S] {Φ : (V a → QF V) → QF V} {φ ψ : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (k : ∀ x, QThm S (iff (descCls Φ fun γ => x ∈ γ) (x ∈ ψ))) : QThm S (descCls Φ fun γ => clsEq γ ψ) :=
  qdescEqClsI h fun x => qiffTrans (k x) (q20_3 ψ x)

/-- "⊃ ⊢ . Prop" for an identity of classes: ✱10·11 and ✱20·43. -/
theorem qclsEqI [Reducibility S] {φ ψ : V a → QF V} (k : ∀ x, QThm S (iff (x ∈ φ) (x ∈ ψ))) : QThm S (clsEq φ ψ) :=
  QThm.mp (q10_11 k) (qiffMpr (q20_43 φ ψ))

/-- The same under a hypothesis: ✱10·11·21 and ✱20·43. -/
theorem qclsEqIH [Reducibility S] {H : QF V} {φ ψ : V a → QF V} (k : ∀ x, QThm S (imp H (iff (x ∈ φ) (x ∈ ψ)))) :
    QThm S (imp H (clsEq φ ψ)) := qsyl (q10_11_21 k) (qiffMpr (q20_43 φ ψ))

/-- From fψ to (∃γ) . fγ for a class ψ that need not be given by a predicative function, f extensional. -/
theorem qclsExOf [Reducibility S] {G : (V a → QF V) → QF V} (hG : ClsExpr G) (ψ : V a → QF V) : QThm S
    (imp (G ψ) (clsEx G)) :=
  qclsExAt G ψ fun φ => qsyl (clsExpr_ext hG (pf φ) ψ) (QL.t3_27 _ _)

/-! ## ✱37·1 to ✱37·29: elementary properties -/

/-- ✱37·1 `⊢ : x ∈ R''β . ≡ . (∃y) . y ∈ β . xRy` [✱20·3 . (✱37·01)] -/
theorem q37_1 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (x : V a) :
    QThm S (iff (x ∈ R ʻʻ β) (ex fun y => QF.and (y ∈ β) (relHolds x R y))) :=
  q20_3 _ x

/-- `relIC` eliminates x̂β̂ψ(x, β) as ✱21·08 asks, x an individual and β a class. -/
theorem isRel_relIC : Kind.IsRel S (fun x : V a => x) (fun x f => f x) pf cls (relIC (V := V) (a := a) (b := b)) :=
    fun _ _ => QL.t4_2 _

/-- So the relations of a term to a class are a kind (PM/Kinds.lean). -/
theorem kind_relIC [Reducibility S] : Kind.IsKind S relICApp (relIC (V := V) (a := a) (b := b)) := isRel_relIC.kind

/-- αR_∈β, as an expression of α, is extensional. -/
theorem qepsExtL (R : V a → V b → QF V) (β : V b → QF V) : ClsExt S fun α => R₍∈₎ α β := clsExt_cls _

/-- αR_∈β, as an expression of β, is extensional. -/
theorem qepsExtR (R : V a → V b → QF V) (α : V a → QF V) : ClsExt S fun β => R₍∈₎ α β := clsExpr_ext
    (.clsEq_of α fun _ => by cls_expr)

/-- ✱37·101 `⊢ : αR_∈β . ≡ . α = R''β` [✱21·3 . (✱37·02)]. ✱21·3 is used in its form for a relation between classes
    (`qrelCC21_3`), which asks that α = R''β be extensional in α and in β; it is (`qepsExtL`, `qepsExtR`). -/
theorem q37_101 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (β : V b → QF V) :
    QThm S (iff (relCCHolds α R₍∈₎ β) (clsEq α (R ʻʻ β))) := qrelCC21_3 R₍∈₎ (qepsExtL R) (qepsExtR R) α β

/-- ✱37·102 `⊢ : α(R̆)_∈β . ≡ . α = R̆''β` [✱37·101]: ✱37·101 for R̆. -/
theorem q37_102 [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) (β : V a → QF V) :
    QThm S (iff (relCCHolds α R̆₍∈₎ β) (clsEq α (R̆ ʻʻ β))) := q37_101 R̆ α β

/-- Q''κ, Q a relation of a class to a class, is an extensional expression of a class. -/
theorem clsExt_relImgCC (Q : (V a → QF V) → (V b → QF V) → QF V) (κ : (V b → QF V) → QF V) : ClsExt S (Q ʻʻ κ) :=
  clsExpr_ext (.ex fun _ => .and (.const _) (.ex fun _ => .and (.const _) (.cls fun _ => .const _)))

/-- ✱37·103 `⊢ : α ∈ R'''κ . ≡ . (∃β) . β ∈ κ . α = R''β . ≡ . α ∈ R_∈''κ` [✱37·1·101 . (✱37·04)]. α ∈ R'''κ and α ∈
    R_∈''κ are one expression by ✱37·04. ✱37·1 is for a relation between terms; here its analogue for one between
    classes is had from ✱20·3 for a class of classes (`qcls20_3`). -/
theorem q37_103 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (κ : (V b → QF V) → QF V) :
    QThm S (QF.and (iff (α ∈ R ʻʻʻ κ) (clsEx fun β => QF.and (β ∈ κ) (clsEq α (R ʻʻ β))))
      (iff (clsEx fun β => QF.and (β ∈ κ) (clsEq α (R ʻʻ β))) (α ∈ R₍∈₎ ʻʻ κ))) :=
  have h : QThm S (iff (α ∈ R ʻʻʻ κ) (clsEx fun β => QF.and (β ∈ κ) (clsEq α (R ʻʻ β)))) :=
    qiffTrans (qcls20_3 (R ʻʻʻ κ) (clsExt_relImgCC R₍∈₎ κ) α) (q10_11_281 fun θ => qandCongrR _ (q37_101 R α (pf θ)))
  qandI h (qiffSymm h)

/-- ✱37·1 with a description for β: `x ∈ R''(ιβ)(Φβ) . ≡ . (∃y) . y ∈ (ιβ)(Φβ) . xRy`. -/
theorem qimgDesc [Reducibility S] (R : V a → V b → QF V) {Φ : (V b → QF V) → QF V} {φ : V b → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (x : V a) :
    QThm S (iff (descCls Φ fun β => x ∈ R ʻʻ β) (ex fun y => QF.and (descCls Φ fun β => y ∈ β) (relHolds x R y))) :=
  qiffTrans (qdescMemF h (fun β => R ʻʻ β) (fun _ => by cls_expr) x)
    (qiffTrans (q37_1 R φ x) (q10_11_281 fun y => qandCongrL _ (qiffSymm (qdescClsAtCls h fun ψ => mem y ψ))))

/-- ✱37·104 `⊢ :. E!!R''β . ≡ : y ∈ β . ⊃_y . E!R'y` [✱4·2 . (✱37·05)] -/
theorem q37_104 (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (iff (E‼ R ʻʻ β) (fimp (fun y => y ∈ β) fun y => exists1 (R ʻ y))) := QL.t4_2 _

/-- ✱37·105 `⊢ : x ∈ R̆''β . ≡ . (∃y) . y ∈ β . yRx` [✱37·1 . ✱31·11] -/
theorem q37_105 [Reducibility S] (R : V a → V b → QF V) (β : V a → QF V) (x : V b) :
    QThm S (iff (x ∈ R̆ ʻʻ β) (ex fun y => QF.and (y ∈ β) (relHolds y R x))) :=
  qiffTrans (q37_1 R̆ β x) (q10_11_281 fun y => qandCongrR _ (q31_11 R x y))

/-- ✱37·105 with a description for β. -/
theorem qconvImgDesc [Reducibility S] (R : V a → V b → QF V) {Φ : (V a → QF V) → QF V} {φ : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (y : V b) :
    QThm S (iff (descCls Φ fun β => y ∈ R̆ ʻʻ β) (ex fun x => QF.and (descCls Φ fun β => x ∈ β) (relHolds x R y))) :=
  qiffTrans (qimgDesc R̆ h y) (q10_11_281 fun x => qandCongrR _ (q31_11 R y x))

/-- ✱20·22 for two asserted identities. -/
theorem qclsEqTransI [Reducibility S] {α β γ : V a → QF V} (h : QThm S (clsEq α β)) (h' : QThm S (clsEq β γ)) :
    QThm S (clsEq α γ) := QThm.mp (qandI h h') (q20_22 _ _ _)

/-- ✱37·106 `⊢ :. E!R'x . ⊃ : x ∈ R̆''β . ≡ . R'x ∈ β`. PM's Dem., line by line; ✱30·4 is multiplied by y ∈ β under
    Hp, and carried under (∃y). -/
theorem q37_106 [Reducibility S] (R : V a → V b → QF V) (β : V a → QF V) (x : V b) :
    QThm S (imp (exists1 (R ʻ x)) (iff (x ∈ R̆ ʻʻ β) (desc (R ʻ x) fun z => z ∈ β))) :=
  let H : QF V := exists1 (R ʻ x)
  show QThm S (imp H (iff (x ∈ R̆ ʻʻ β) (desc (R ʻ x) fun z => z ∈ β))) from
  calc (x ∈ R̆ ʻʻ β)
      ≡ ex (fun y => QF.and (y ∈ β) (relHolds y R x)) := q37_105 R β x            -- [✱37·105]
    _ ≡[H] ex (fun y => QF.and (y ∈ β) (desc (R ʻ x) fun z => ident y z)) :=
        Kind.qimpEx fun y => qsyl (qimpIffSymm (q30_4 R y x)) (qandCongrRImp _ _ _)  -- [✱30·4]
    _ ≡ desc (R ʻ x) (fun z => z ∈ β) :=
        qiffSymm (qiffTrans (q14_205 (R ʻ x) fun z => z ∈ β) (q10_11_281 fun _ => QL.t4_3 _ _))  -- [✱14·205]

/-- ✱37·11 `⊢ . R_∈'β = R''β` [✱37·101 . ✱30·3]. ✱30·3 is used in its form for a class (`qcls30_3`), which has the
    description second, and the identity is turned (`q20_59`). -/
theorem q37_11 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (descCls (R₍∈₎ ʻ β) fun γ => clsEq γ (R ʻʻ β)) :=
  QThm.mp (QThm.mp (q10_11 fun θ => q37_101 R (pf θ) β) (qiffMpr (qcls30_3 (R₍∈₎ ʻ β) _))) (qiffMp (q20_59 _ _))

/-- ✱37·111 `⊢ . E!R_∈'β` [✱37·11 . ✱14·21]. The step of ✱14·21 is `qdescClsE`, its analogue for a description of a
    class. -/
theorem q37_111 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) : QThm S (exists1Cls (R₍∈₎ ʻ β)) :=
  QThm.mp (q37_11 R β) (qdescClsE _ _)

/-- ✱37·12 `⊢ : (β) . R''β = Q'β . ≡ . R_∈ = Q` [✱30·42 . ✱37·111·11]. ✱30·42 is for relations between terms; its
    analogue for the kinds of argument here is `Kind.IsRel.s30_42`, which is used at the expression R''β and does without
    ✱37·111·11. Q is real, any Lean function of two classes: each member gives that Q is identical with a predicative
    relation, so that no premise is needed. -/
theorem q37_12 [Reducibility S] (R : V a → V b → QF V) (Q : (V a → QF V) → (V b → QF V) → QF V) :
    QThm S (iff (clsAll fun β => descCls (Q ʻ β) fun γ => clsEq (R ʻʻ β) γ) (relCCEq R₍∈₎ Q)) :=
  Kind.isRel_relCC.s30_42 Kind.kind_cls Kind.kind_cls (F := QF.relImg R) (fun β => Kind.red_cls (R ʻʻ β))
    (fun X => Kind.ext_cls (qepsExtR R X)) Q Kind.exists_pred1

/-- ✱37·13 `⊢ : P = Q . ⊃ . P''β = Q''β`. PM's Dem., line by line; for "[Fact]", which stands on an equivalence, ✱4·36
    is used. -/
theorem q37_13 [Reducibility S] (P Q : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (relEq P Q) (clsEq (P ʻʻ β) (Q ʻʻ β))) :=
  calc relEq P Q
      ⊃ all2 (fun x y => iff (relHolds x P y) (relHolds x Q y)) := qiffMp (q21_43 P Q)  -- [✱21·43]
    _ ⊃ all2 (fun x y => iff (QF.and (y ∈ β) (relHolds x P y)) (QF.and (y ∈ β) (relHolds x Q y))) :=
        q10_11_27 fun _ => q10_11_27 fun _ => qandCongrRImp _ _ _
    _ ⊃ .all (fun x => iff (ex fun y => QF.and (y ∈ β) (relHolds x P y))
        (ex fun y => QF.and (y ∈ β) (relHolds x Q y))) :=
        q10_11_27 fun _ => q10_281 _ _                                            -- [✱10·281]
    _ ⊃ .all (fun x => iff (x ∈ P ʻʻ β) (x ∈ Q ʻʻ β)) :=
        qiffMpr (q10_11_271 fun x => qiffIffCongr (q37_1 P β x) (q37_1 Q β x))    -- [✱37·1]
    _ ⊃ clsEq (P ʻʻ β) (Q ʻʻ β) := qiffMpr (q20_43 _ _)

/-- ✱21·43 for two relations of a class to a class, given by extensional expressions. -/
theorem qrelCC21_43 [Reducibility S] {A B : (V a → QF V) → (V b → QF V) → QF V} (h1 : ∀ β, ClsExt S fun α => A α β)
    (h2 : ∀ α, ClsExt S (A α)) (k1 : ∀ β, ClsExt S fun α => B α β) (k2 : ∀ α, ClsExt S (B α)) :
    QThm S (iff (relCCEq A B) (clsAll fun α => clsAll fun β => iff (relCCHolds α A β) (relCCHolds α B β))) :=
  Kind.isRel_relCC.s21_43 Kind.kind_cls Kind.kind_cls (fun β => Kind.ext_cls (h1 β)) (fun α => Kind.ext_cls (h2 α))
    (fun β => Kind.ext_cls (k1 β)) fun α => Kind.ext_cls (k2 α)

/-- ✱37·131 `⊢ : P = Q . ⊃ . P_∈ = Q_∈`. PM's Dem., line by line; from the last line to P_∈ = Q_∈ is ✱21·43 for
    relations between classes (`qrelCC21_43`). -/
theorem q37_131 [Reducibility S] (P Q : V a → V b → QF V) : QThm S (imp (relEq P Q) (relCCEq P₍∈₎ Q₍∈₎)) :=
  qsyl (qsyl (q10_11_21 fun θ => q10_11_21 fun η => qsyl (q37_13 P Q (pf η)) (qclsEqR _ _ (pf θ)))
      (qiffMpr (q10_11_271 fun θ => q10_11_271 fun η => qiffIffCongr (q37_101 P (pf θ) (pf η))
          (q37_101 Q (pf θ) (pf η)))))
    (qiffMpr (qrelCC21_43 (qepsExtL P) (qepsExtR P) (qepsExtL Q) (qepsExtR Q)))

/-- ✱37·14 `⊢ : P = Q . ≡ . P_∈ = Q_∈`. PM's Dem., line by line. For "[✱13·183]" ✱20·25 is used, its form for classes,
    and for "✱21·15" ✱21·43 for relations between classes. In "[✱10·1]" (β) is used at ẑ(z = w), a class that need not
    be given by a predicative function (`qclsAllAtExt`). -/
theorem q37_14 [Reducibility S] (P Q : V a → V b → QF V) : QThm S (iff (relEq P Q) (relCCEq P₍∈₎ Q₍∈₎)) :=
  let G : (V b → QF V) → QF V := fun β => .all fun x => iff (ex fun y => QF.and (y ∈ β) (relHolds x P y))
    (ex fun y => QF.and (y ∈ β) (relHolds x Q y))
  have h1 : ∀ w, QThm S (imp (relCCEq P₍∈₎ Q₍∈₎) (.all fun x => iff (relHolds x P w) (relHolds x Q w))) := fun w =>
    have k : ∀ (T : V a → V b → QF V) x, QThm S (iff (ex fun y => QF.and (y ∈ fun z => ident z w) (relHolds x T y))
        (relHolds x T w)) := fun T x =>
      qiffTrans (q10_11_281 fun y => qandCongrL _ (q20_3 (fun z => ident z w) y)) (q13_195 (fun y => relHolds x T y) w)
    calc relCCEq P₍∈₎ Q₍∈₎
        ≡ clsAll (fun α => clsAll fun β => iff (clsEq α (P ʻʻ β)) (clsEq α (Q ʻʻ β))) :=
          qiffTrans (qrelCC21_43 (qepsExtL P) (qepsExtR P) (qepsExtL Q) (qepsExtR Q))
            (q10_11_271 fun θ => q10_11_271 fun η => qiffIffCongr (q37_101 P (pf θ) (pf η)) (q37_101 Q (pf θ) (pf η)))
      _ ≡ clsAll (fun β => clsEq (P ʻʻ β) (Q ʻʻ β)) := qiffTrans (q11_2 _) (q10_11_271 fun _ => q20_25 _ _)  -- [✱11·2]
      _ ≡ clsAll G := q10_11_271 fun η => qiffTrans (q20_43 _ _) (q10_11_271 fun x =>
          qiffIffCongr (q37_1 P (pf η) x) (q37_1 Q (pf η) x))                     -- [✱37·1]
      _ ⊃ G (fun z => ident z w) := qclsAllAtExt G (clsExpr_ext (.all fun _ => .iff
          (.ex fun _ => .and (.clsMem _) (.const _)) (.ex fun _ => .and (.clsMem _) (.const _)))) _
      _ ⊃ .all (fun x => iff (relHolds x P w) (relHolds x Q w)) := qiffMp
          (q10_11_271 fun x => qiffIffCongr (k P x) (k Q x))
  have h2 : QThm S (imp (relCCEq P₍∈₎ Q₍∈₎) (relEq P Q)) :=
    qsyl (qsyl (q10_11_21 h1) (qiffMp (q11_2 _))) (qiffMpr (q21_43 P Q))
  qiffI (q37_131 P Q) h2

/-- ✱37·15 `⊢ . R''α ⊂ D'R`. PM's Dem., line by line. -/
theorem q37_15 [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) :
    QThm S (descCls (𝐃 ʻ R) fun γ => R ʻʻ α ⊂ γ) :=
  QThm.mp (q10_11 fun x =>
    calc (x ∈ R ʻʻ α)
        ⊃ ex (fun y => QF.and (y ∈ α) (relHolds x R y)) := qiffMp (q37_1 R α x)   -- [✱37·1]
      _ ⊃ ex (fun y => relHolds x R y) := qsyl (q10_5 _ _) (QL.t3_27 _ _)         -- [✱10·5]
      _ ⊃ descCls (𝐃 ʻ R) (fun γ => x ∈ γ) := qiffMpr (q33_13 R x)) (qiffMpr (qdescSubsetR (q33_11 R) (R ʻʻ α)))

/-- f(ᗡ'R) . ≡ . f(D'R̆), f extensional: ✱33·2. -/
theorem qcdomByConv [Reducibility S] (R : V a → V b → QF V) (G : (V b → QF V) → QF V) (hG : ClsExt S G) :
    QThm S (iff (descCls (ᗡ ʻ R) G) (descCls (𝐃 ʻ R̆) G)) :=
  qiffTrans (qdescClsAt (q33_111 R) G hG)
      (qiffTrans (QThm.mp (QThm.mp (q33_2 R) (qiffMp (qdescEq2 (q33_111 R) (q33_11 R̆))))
    (qcls20_18 G hG _ _)) (qiffSymm (qdescClsAt (q33_11 R̆) G hG)))

/-- f(D'R) . ≡ . f(ᗡ'R̆), f extensional: ✱33·21. -/
theorem qdomByConv [Reducibility S] (R : V a → V b → QF V) (G : (V a → QF V) → QF V) (hG : ClsExt S G) :
    QThm S (iff (descCls (𝐃 ʻ R) G) (descCls (ᗡ ʻ R̆) G)) :=
  qiffTrans (qdescClsAt (q33_11 R) G hG)
      (qiffTrans (QThm.mp (QThm.mp (q33_21 R) (qiffMp (qdescEq2 (q33_11 R) (q33_111 R̆))))
    (qcls20_18 G hG _ _)) (qiffSymm (qdescClsAt (q33_111 R̆) G hG)))

/-- ✱37·16 `⊢ . R̆''α ⊂ ᗡ'R` [✱37·15 (R̆/R) . ✱33·2] -/
theorem q37_16 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) :
    QThm S (descCls (ᗡ ʻ R) fun γ => R̆ ʻʻ α ⊂ γ) :=
  QThm.mp (q37_15 R̆ α) (qiffMpr (qcdomByConv R _ (clsExpr_ext (.clsSubset_right _))))

/-- ✱37·17 `⊢ :. R''β ⊂ α . ≡ : y ∈ β . xRy . ⊃_{x,y} . x ∈ α`. PM's Dem., line by line. -/
theorem q37_17 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (α : V a → QF V) :
    QThm S (iff (R ʻʻ β ⊂ α) (fimp2 (fun x y => QF.and (y ∈ β) (relHolds x R y)) fun x _ => x ∈ α)) :=
  calc (R ʻʻ β ⊂ α)
      ≡ fimp (fun x => ex fun y => QF.and (y ∈ β) (relHolds x R y)) (fun x => x ∈ α) :=
        q10_11_271 fun x => QThm.mp (q37_1 R β x) (QL.t4_84 _ _ _)                -- [✱37·1]
    _ ≡ fimp2 (fun x y => QF.and (y ∈ β) (relHolds x R y)) (fun x _ => x ∈ α) := q10_11_271 fun _ => qiffSymm
        (q10_23 _ _)                                                              -- [✱10·23]

/-- ✱37·171 `⊢ :. R̆''α ⊂ β . ≡ : x ∈ α . xRy . ⊃_{x,y} . y ∈ β`. PM's Dem., line by line; the order of x and y is
    changed by ✱11·2. -/
theorem q37_171 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (β : V b → QF V) :
    QThm S (iff (R̆ ʻʻ α ⊂ β) (fimp2 (fun x y => QF.and (x ∈ α) (relHolds x R y)) fun _ y => y ∈ β)) :=
  calc (R̆ ʻʻ α ⊂ β)
      ≡ fimp (fun y => ex fun x => QF.and (x ∈ α) (relHolds x R y)) (fun y => y ∈ β) :=
        q10_11_271 fun y => QThm.mp (q37_105 R α y) (QL.t4_84 _ _ _)              -- [✱37·105]
    _ ≡ fimp2 (fun x y => QF.and (x ∈ α) (relHolds x R y)) (fun _ y => y ∈ β) :=
        qiffTrans (q10_11_271 fun _ => qiffSymm (q10_23 _ _)) (q11_2 _)           -- [✱10·23]

/-- ✱37·18 `⊢ : y ∈ β . ⊃ . R⃗'y ⊂ R''β`. PM's Dem., line by line, with ✱10·24 for the step to (∃y). -/
theorem q37_18 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (y : V b) :
    QThm S (imp (y ∈ β) (descCls (R⃗ ʻ y) fun γ => γ ⊂ R ʻʻ β)) :=
  qsyl (q10_11_21 fun x => QThm.mp
      (calc QF.and (y ∈ β) (descCls (R⃗ ʻ y) fun γ => x ∈ γ)
          ⊃ QF.and (y ∈ β) (relHolds x R y) := qiffMp (qandCongrR _ (q32_18 R x y))  -- [✱32·18]
        _ ⊃ ex (fun y => QF.and (y ∈ β) (relHolds x R y)) := q10_24 (fun y => QF.and (y ∈ β) (relHolds x R y)) y
        _ ⊃ (x ∈ R ʻʻ β) := qiffMpr (q37_1 R β x)) (QL.t3_3 _ _ _))               -- [✱37·1]
    (qiffMpr (qdescSubsetL (q32_13 R y) (R ʻʻ β)))

/-- ✱37·181 `⊢ : x ∈ α . ⊃ . R⃖'x ⊂ R̆''α` [Proof as in ✱37·18], with ✱32·181 and ✱37·105 for ✱32·18 and ✱37·1. -/
theorem q37_181 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (x : V a) :
    QThm S (imp (x ∈ α) (descCls (R⃖ ʻ x) fun γ => γ ⊂ R̆ ʻʻ α)) :=
  qsyl (q10_11_21 fun y => QThm.mp
      (calc QF.and (x ∈ α) (descCls (R⃖ ʻ x) fun γ => y ∈ γ)
          ⊃ QF.and (x ∈ α) (relHolds x R y) := qiffMp (qandCongrR _ (q32_181 R x y))  -- [✱32·181]
        _ ⊃ ex (fun x => QF.and (x ∈ α) (relHolds x R y)) := q10_24 (fun x => QF.and (x ∈ α) (relHolds x R y)) x
        _ ⊃ (y ∈ R̆ ʻʻ α) := qiffMpr (q37_105 R α y)) (QL.t3_3 _ _ _))            -- [✱37·105]
    (qiffMpr (qdescSubsetL (q32_131 R x) (R̆ ʻʻ α)))

/-- ✱37·2 `⊢ : α ⊂ β . ⊃ . P''α ⊂ P''β`. PM's Dem., line by line. -/
theorem q37_2 [Reducibility S] (P : V a → V b → QF V) (α β : V b → QF V) :
    QThm S (imp (α ⊂ β) (P ʻʻ α ⊂ P ʻʻ β)) :=
  q10_11_21 fun x =>
    calc (α ⊂ β)
        ⊃ fimp (fun y => y ∈ α) (fun y => y ∈ β) := qiffMp (q22_1 α β)            -- [✱22·1]
      _ ⊃ fimp (fun y => QF.and (y ∈ α) (relHolds x P y)) (fun y => QF.and (y ∈ β) (relHolds x P y)) := q10_31 _ _ _
      _ ⊃ imp (ex fun y => QF.and (y ∈ α) (relHolds x P y)) (ex fun y => QF.and (y ∈ β) (relHolds x P y)) := q10_28 _ _
      _ ⊃ imp (x ∈ P ʻʻ α) (x ∈ P ʻʻ β) := qiffMpr (qimpIffCongr (q37_1 P α x) (q37_1 P β x))  -- [✱37·1]

/-- ✱37·201 `⊢ : P ⪽ Q . ⊃ . P''α ⊂ Q''α` [Similar proof]: the lines of ✱37·2, xPy . ⊃ . xQy being multiplied by y ∈
    α. -/
theorem q37_201 [Reducibility S] (P Q : V a → V b → QF V) (α : V b → QF V) :
    QThm S (imp (P ⪽ Q) (P ʻʻ α ⊂ Q ʻʻ α)) :=
  q10_11_27 fun x =>
    calc fimp (fun y => relHolds x P y) (fun y => relHolds x Q y)
        ⊃ fimp (fun y => QF.and (y ∈ α) (relHolds x P y)) (fun y => QF.and (y ∈ α) (relHolds x Q y)) :=
          q10_11_27 fun _ => qfactL _ _ _
      _ ⊃ imp (ex fun y => QF.and (y ∈ α) (relHolds x P y)) (ex fun y => QF.and (y ∈ α) (relHolds x Q y)) := q10_28 _ _
      _ ⊃ imp (x ∈ P ʻʻ α) (x ∈ Q ʻʻ α) := qiffMpr (qimpIffCongr (q37_1 P α x) (q37_1 Q α x))  -- [✱37·1]

/-- ✱37·202 `⊢ : α ⊂ β . P ⪽ Q . ⊃ . P''α ⊂ Q''β` [✱37·2·201], the two inclusions being joined by ✱22·44. -/
theorem q37_202 [Reducibility S] (P Q : V a → V b → QF V) (α β : V b → QF V) :
    QThm S (imp (QF.and (α ⊂ β) (P ⪽ Q)) (P ʻʻ α ⊂ Q ʻʻ β)) :=
  qsyl (qcomp (qsyl (QL.t3_26 _ _) (q37_2 P α β)) (qsyl (QL.t3_27 _ _) (q37_201 P Q β))) (q22_44 _ _ _)

/-- ✱37·21 `⊢ . P''(α ∩ β) ⊂ P''α ∩ P''β`. PM's Dem., line by line; for "[✱10·5]" the factor xPy is first given to
    both y ∈ α and y ∈ β. -/
theorem q37_21 [Reducibility S] (P : V a → V b → QF V) (α β : V b → QF V) :
    QThm S (P ʻʻ (α ∩ β) ⊂ P ʻʻ α ∩ P ʻʻ β) :=
  q10_11 fun x =>
    calc (x ∈ P ʻʻ (α ∩ β))
        ≡ ex (fun y => QF.and (y ∈ α ∩ β) (relHolds x P y)) := q37_1 P (α ∩ β) x  -- [✱37·1]
      _ ≡ ex (fun y => QF.and (QF.and (y ∈ α) (y ∈ β)) (relHolds x P y)) :=
          q10_11_281 fun y => qandCongrL _ (q22_33 α β y)                         -- [✱22·33]
      _ ⊃ QF.and (ex fun y => QF.and (y ∈ α) (relHolds x P y)) (ex fun y => QF.and (y ∈ β) (relHolds x P y)) :=
          qsyl (q10_11_28 fun _ => qcomp (QThm.mp (QL.t3_26 _ _) (QL.t3_45 _ _ _))
              (QThm.mp (QL.t3_27 _ _) (QL.t3_45 _ _ _)))
            (q10_5 _ _)                                                           -- [✱10·5]
      _ ⊃ QF.and (x ∈ P ʻʻ α) (x ∈ P ʻʻ β) := qiffMpr (qandIffCongr (q37_1 P α x) (q37_1 P β x))  -- [✱37·1]
      _ ⊃ (x ∈ P ʻʻ α ∩ P ʻʻ β) := qiffMpr (q22_33 _ _ x)                         -- [✱22·33]

/-- ✱37·211 `⊢ . (P ∩̇ Q)''α ⊂ P''α ∩ Q''α` [Similar proof]: the lines of ✱37·21, with ✱23·33 for the first ✱22·33. -/
theorem q37_211 [Reducibility S] (P Q : V a → V b → QF V) (α : V b → QF V) :
    QThm S ((P ∩̇ Q) ʻʻ α ⊂ P ʻʻ α ∩ Q ʻʻ α) :=
  q10_11 fun x =>
    calc (x ∈ (P ∩̇ Q) ʻʻ α)
        ≡ ex (fun y => QF.and (y ∈ α) (relHolds x (P ∩̇ Q) y)) := q37_1 (P ∩̇ Q) α x  -- [✱37·1]
      _ ≡ ex (fun y => QF.and (y ∈ α) (QF.and (relHolds x P y) (relHolds x Q y))) :=
          q10_11_281 fun y => qandCongrR _ (q23_33 P Q x y)                       -- [✱23·33]
      _ ⊃ QF.and (ex fun y => QF.and (y ∈ α) (relHolds x P y)) (ex fun y => QF.and (y ∈ α) (relHolds x Q y)) :=
          qsyl (q10_11_28 fun _ => qcomp (QThm.mp (QL.t3_26 _ _) (qfactL _ _ _))
              (QThm.mp (QL.t3_27 _ _) (qfactL _ _ _)))
            (q10_5 _ _)                                                           -- [✱10·5]
      _ ⊃ QF.and (x ∈ P ʻʻ α) (x ∈ Q ʻʻ α) := qiffMpr (qandIffCongr (q37_1 P α x) (q37_1 Q α x))  -- [✱37·1]
      _ ⊃ (x ∈ P ʻʻ α ∩ Q ʻʻ α) := qiffMpr (q22_33 _ _ x)                         -- [✱22·33]

/-- ✱37·212 `⊢ . (P ∩̇ Q)''(α ∩ β) ⊂ P''α ∩ P''β ∩ Q''α ∩ Q''β` [✱37·21·211]. The product of four is grouped from the
    left; the two inclusions are multiplied by ✱22·49 and joined by ✱22·44. -/
theorem q37_212 [Reducibility S] (P Q : V a → V b → QF V) (α β : V b → QF V) :
    QThm S ((P ∩̇ Q) ʻʻ (α ∩ β) ⊂ P ʻʻ α ∩ P ʻʻ β ∩ Q ʻʻ α ∩ Q ʻʻ β) :=
  QThm.mp (QThm.mp (qandI (q37_211 P Q (α ∩ β)) (QThm.mp (qandI (q37_21 P α β) (q37_21 Q α β)) (q22_49 _ _ _ _)))
    (q22_44 _ _ _)) (qiffMp (QThm.mp (qclsEqSymm (q22_52 _ _ _)) (q22_55 _ _ _)))

/-- ✱37·22 `⊢ . P''(α ∪ β) = P''α ∪ P''β`. PM's Dem., line by line. -/
theorem q37_22 [Reducibility S] (P : V a → V b → QF V) (α β : V b → QF V) :
    QThm S (clsEq (P ʻʻ (α ∪ β)) (P ʻʻ α ∪ P ʻʻ β)) :=
  qclsEqI fun x =>
    calc (x ∈ P ʻʻ (α ∪ β))
        ≡ ex (fun y => QF.and (y ∈ α ∪ β) (relHolds x P y)) := q37_1 P (α ∪ β) x  -- [✱37·1]
      _ ≡ ex (fun y => QF.and (.or (y ∈ α) (y ∈ β)) (relHolds x P y)) := q10_11_281 fun y => qandCongrL _ (q22_34 α β y)
      _ ≡ ex (fun y => .or (QF.and (y ∈ α) (relHolds x P y)) (QF.and (y ∈ β) (relHolds x P y))) :=
          q10_11_281 fun _ => qandOrL _ _ _
      _ ≡ .or (ex fun y => QF.and (y ∈ α) (relHolds x P y)) (ex fun y => QF.and (y ∈ β) (relHolds x P y)) :=
          qiffSymm (q10_42 _ _)                                                   -- [✱10·42]
      _ ≡ .or (x ∈ P ʻʻ α) (x ∈ P ʻʻ β) := qiffSymm (qorIffCongr (q37_1 P α x) (q37_1 P β x))  -- [✱37·1]
      _ ≡ (x ∈ P ʻʻ α ∪ P ʻʻ β) := qiffSymm (q22_34 _ _ x)                        -- [✱22·34]

/-- ✱37·221 `⊢ . (P ⊍ Q)''α = P''α ∪ Q''α` [Similar proof]: the lines of ✱37·22, with ✱23·34 for the first ✱22·34. -/
theorem q37_221 [Reducibility S] (P Q : V a → V b → QF V) (α : V b → QF V) :
    QThm S (clsEq ((P ⊍ Q) ʻʻ α) (P ʻʻ α ∪ Q ʻʻ α)) :=
  qclsEqI fun x =>
    calc (x ∈ (P ⊍ Q) ʻʻ α)
        ≡ ex (fun y => QF.and (y ∈ α) (relHolds x (P ⊍ Q) y)) := q37_1 (P ⊍ Q) α x  -- [✱37·1]
      _ ≡ ex (fun y => QF.and (y ∈ α) (.or (relHolds x P y) (relHolds x Q y))) :=
          q10_11_281 fun y => qandCongrR _ (q23_34 P Q x y)                       -- [✱23·34]
      _ ≡ ex (fun y => .or (QF.and (y ∈ α) (relHolds x P y)) (QF.and (y ∈ α) (relHolds x Q y))) :=
          q10_11_281 fun _ => QL.t4_4 _ _ _                                       -- [✱4·4]
      _ ≡ .or (ex fun y => QF.and (y ∈ α) (relHolds x P y)) (ex fun y => QF.and (y ∈ α) (relHolds x Q y)) :=
          qiffSymm (q10_42 _ _)                                                   -- [✱10·42]
      _ ≡ .or (x ∈ P ʻʻ α) (x ∈ Q ʻʻ α) := qiffSymm (qorIffCongr (q37_1 P α x) (q37_1 Q α x))  -- [✱37·1]
      _ ≡ (x ∈ P ʻʻ α ∪ Q ʻʻ α) := qiffSymm (q22_34 _ _ x)                        -- [✱22·34]

/-- ✱37·222 `⊢ . (P ⊍ Q)''(α ∪ β) = P''α ∪ P''β ∪ Q''α ∪ Q''β` [✱37·22·221]. The sum of four is grouped from the left
    (✱22·7). -/
theorem q37_222 [Reducibility S] (P Q : V a → V b → QF V) (α β : V b → QF V) :
    QThm S (clsEq ((P ⊍ Q) ʻʻ (α ∪ β)) (P ʻʻ α ∪ P ʻʻ β ∪ Q ʻʻ α ∪ Q ʻʻ β)) :=
  show (P ⊍ Q) ʻʻ (α ∪ β) ≐ P ʻʻ α ∪ P ʻʻ β ∪ Q ʻʻ α ∪ Q ʻʻ β from
  calc (P ⊍ Q) ʻʻ (α ∪ β)
      ≐ P ʻʻ (α ∪ β) ∪ Q ʻʻ (α ∪ β) := q37_221 P Q (α ∪ β)                        -- [✱37·221]
    _ ≐ (P ʻʻ α ∪ P ʻʻ β) ∪ (Q ʻʻ α ∪ Q ʻʻ β) := qclsUnionCongr (q37_22 P α β) (q37_22 Q α β)  -- [✱37·22]
    _ ≐ P ʻʻ α ∪ P ʻʻ β ∪ Q ʻʻ α ∪ Q ʻʻ β := qclsEqSymm (q22_7 _ _ _)

/-- ✱37·23 `⊢ . D'R_∈ = α̂{(∃β) . α = R''β}` [✱37·101 . ✱33·11]. ✱33·11 is used in its form for a relation between
    classes (`Kind.IsRel.domIs`). -/
theorem q37_23 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descClsCls (clsClsDescFunCC DomCC R₍∈₎) fun κ => clsClsEq κ fun α => clsEx fun β => clsEq α (R ʻʻ β)) :=
  have h1 := Kind.isRel_relCC.domIs Kind.kind_cls Kind.kind_cls Kind.isCls_clsCls
    (fun β => Kind.ext_cls (qepsExtL R β)) (fun α => Kind.ext_cls (qepsExtR R α))   -- ✱33·11
  have h2 : QThm S (clsClsEq (fun α => clsEx fun β => relCCHolds α R₍∈₎ β) fun α => clsEx fun β => clsEq α (R ʻʻ β)) :=
    Kind.isCls_clsCls.eqI Kind.kind_cls (Kind.ext_dom Kind.kind_cls Kind.isRel_relCC R₍∈₎)
      fun θ => q10_11_281 fun η => q37_101 R (pf θ) (pf η)                        -- ✱37·101
  QThm.mp h2 (qiffMpr (Kind.kind_clsCls.descPut h1 (Kind.ext_eqL Kind.kind_clsCls _)))

/-- `α ∈ D'R_∈ . ≡ . (∃β) . α = R''β`: ✱37·23 with ✱20·3 for a class of classes. -/
theorem qmemDomEps [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) :
    QThm S (iff (descClsCls (clsClsDescFunCC DomCC R₍∈₎) fun κ => α ∈ κ) (clsEx fun β => clsEq α (R ʻʻ β))) :=
  qiffTrans (Kind.kind_clsCls.descPut (q37_23 R) (G := fun κ => clsClsMem α κ) (Kind.ext_el Kind.kind_clsCls _))
    (qcls20_3 (fun α => clsEx fun β : V b → QF V => clsEq α (R ʻʻ β))
        (clsExpr_ext (.ex fun _ => .cls fun _ => .const _)) α)

/-- ✱37·231 `⊢ . ᗡ'R_∈ = Cls`. PM's Dem., line by line; its explicit ẑ(φ!z) is `pf φ`. ✱33·131 is used in its form for
    a relation between classes (`Kind.IsRel.cdomIs`, with ✱20·3), and "(3).(4)" is ✱20·43 for classes of classes. -/
theorem q37_231 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descClsCls (clsClsDescFunCC ConvDomCC R₍∈₎) fun κ => clsClsEq κ Cls) :=
  let D : (V b → QF V) → QF V := fun β => clsEx fun α => relCCHolds α R₍∈₎ β
  have h0 := Kind.isRel_relCC.cdomIs Kind.kind_cls Kind.kind_cls Kind.isCls_clsCls
    (fun β => Kind.ext_cls (qepsExtL R β)) (fun α => Kind.ext_cls (qepsExtR R α))   -- ✱33·111
  have hD : ClsExt S D := clsExpr_ext
      (.ex fun _ => .ex fun _ => .and (.const _) (.ex fun _ => .and (.const _) (.cls fun _ => .const _)))
  have h1 : ∀ φ : V (Ty.pred1 b), QThm S (iff (pf φ ∈ D) (clsEx fun α => clsEq α (R ʻʻ pf φ))) := fun φ =>
    qiffTrans (qcls20_3 D hD (pf φ)) (q10_11_281 fun θ => q37_101 R (pf θ) (pf φ))  -- ✱37·101 (1)
  have h2 : ∀ φ : V (Ty.pred1 b), QThm S (clsEx fun α => clsEq α (R ʻʻ pf φ)) := fun φ =>
    QThm.mp (q20_2 (R ʻʻ pf φ)) (qclsExOf (G := fun α => clsEq α (R ʻʻ pf φ)) (.cls fun _ => .const _) (R ʻʻ pf φ))
                                                                                  -- (2)
  have h3 : ∀ φ : V (Ty.pred1 b), QThm S (iff (pf φ ∈ D) (pf φ ∈ Cls)) := fun φ =>
    qiffI (QThm.mp (q20_41 (pf φ)) (QL.t2_02 _ _)) (QThm.mp (QThm.mp (h2 φ) (qiffMpr (h1 φ))) (QL.t2_02 _ _))
                                                                                  -- (3).(4)
  have h4 : QThm S (clsClsEq D Cls) := Kind.isCls_clsCls.eqI Kind.kind_cls (Kind.ext_cls hD) fun φ =>
    qiffTrans (qiffSymm (qcls20_3 D hD (pf φ))) (qiffTrans (h3 φ) (qcls20_3 Cls clsExt_Cls (pf φ)))
  QThm.mp h4 (qiffMpr (Kind.kind_clsCls.descPut h0 (Kind.ext_eqL Kind.kind_clsCls _)))

/-- ✱37·24 `⊢ : α ∈ D'R_∈ . ⊃ . α ⊂ D'R`. PM's Dem., line by line; ✱37·23 stands for "✱33·13 . ✱37·101" in the first
    line, ✱37·1 is not used in the second, where R''β is put by its definition (✱37·01), and for "[✱11·55]" the
    factor xRy is brought outside (∃β) by ✱10·35. -/
theorem q37_24 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) :
    QThm S (imp (descClsCls (clsClsDescFunCC DomCC R₍∈₎) fun κ => α ∈ κ) (descCls (𝐃 ʻ R) fun γ => α ⊂ γ)) :=
  have s : QThm S (imp (clsEx fun β => fimp (fun x => x ∈ α) fun x => ex fun y => QF.and (y ∈ β) (relHolds x R y))
      (fimp (fun x => x ∈ α) fun x => clsEx fun β => ex fun y => QF.and (y ∈ β) (relHolds x R y))) :=
    QThm.mp Kind.exists_pred1 (QThm.mp (q10_11 fun φ => QThm.mp (q11_61 (fun x => x ∈ α)
      (fun x θ => ex fun y => QF.and (y ∈ pf θ) (relHolds x R y)) φ) (QL.t2_02 _ _)) (qiffMp (q10_23 _ _)))
  calc descClsCls (clsClsDescFunCC DomCC R₍∈₎) (fun κ => α ∈ κ)
      ≡ clsEx (fun β => clsEq α (R ʻʻ β)) := qmemDomEps R α                       -- ✱33·13.✱37·101
    _ ≡ clsEx (fun β => fiff (fun x => x ∈ α) fun x => ex fun y => QF.and (y ∈ β) (relHolds x R y)) :=
        q10_11_281 fun _ => q20_33 α _                                            -- [✱20·33.✱37·1]
    _ ⊃ fimp (fun x => x ∈ α) (fun x => clsEx fun β => ex fun y => QF.and (y ∈ β) (relHolds x R y)) :=
        qsyl (q10_11_28 fun _ => q10_11_27 fun _ => QL.t3_26 _ _) s                -- [✱11·61]
    _ ⊃ fimp (fun x => x ∈ α) (fun x => ex fun y => relHolds x R y) := q10_11_27 fun x => QThm.mp
        (calc clsEx (fun β => ex fun y => QF.and (y ∈ β) (relHolds x R y))
            ≡ ex (fun y => clsEx fun β => QF.and (y ∈ β) (relHolds x R y)) := q11_23 _  -- [✱11·23]
          _ ≡ ex (fun y => QF.and (relHolds x R y) (clsEx fun β => y ∈ β)) :=
              q10_11_281 fun _ => qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _) (q10_35 _ _)  -- [✱11·55]
          _ ⊃ ex (fun y => relHolds x R y) := qsyl (q10_5 _ _) (QL.t3_26 _ _))     -- [✱10·5]
        (QL.t2_05 _ _ _)
    _ ⊃ descCls (𝐃 ʻ R) (fun γ => α ⊂ γ) := qsyl (q10_11_27 fun x => QThm.mp (qiffMpr (q33_13 R x)) (QL.t2_05 _ _ _))
        (qiffMpr (qdescSubsetR (q33_11 R) α))                                     -- [✱33·13]

/-- `(∃y) . y ∈ β . xRy . ≡ . (∃y) . y ∈ β . y ∈ ᗡ'R . xRy`: "✱33·14 . ✱4·71". -/
theorem qimgFactor [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (x : V a) :
    QThm S (iff (ex fun y => QF.and (y ∈ β) (relHolds x R y))
      (ex fun y => QF.and (QF.and (y ∈ β) (descCls (ᗡ ʻ R) fun γ => y ∈ γ)) (relHolds x R y))) :=
  q10_11_281 fun y => qiffTrans (qandCongrR _ (qcdomFactor R x y)) (qiffSymm (QL.t4_32 _ _ _))

/-- ✱37·25 `⊢ . D'R = R''ᗡ'R . ᗡ'R = R̆''D'R`. PM's Dem., line by line; for ✱37·105, ✱37·1 for R̆ and ✱31·11 are
    used, with a description for the class (`qconvImgDesc`). -/
theorem q37_25 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (QF.and (descCls (𝐃 ʻ R) fun γ => descCls (ᗡ ʻ R) fun δ => clsEq γ (R ʻʻ δ))
      (descCls (ᗡ ʻ R) fun γ => descCls (𝐃 ʻ R) fun δ => clsEq γ (R̆ ʻʻ δ))) :=
  have h1 : ∀ x, QThm S (iff (descCls (𝐃 ʻ R) fun γ => x ∈ γ) (descCls (ᗡ ʻ R) fun δ => x ∈ R ʻʻ δ)) := fun x =>
    calc descCls (𝐃 ʻ R) (fun γ => x ∈ γ)
        ≡ ex (fun y => relHolds x R y) := q33_13 R x                              -- [✱33·13]
      _ ≡ ex (fun y => QF.and (descCls (ᗡ ʻ R) fun δ => y ∈ δ) (relHolds x R y)) :=
          q10_11_281 fun y => qcdomFactor R x y
      _ ≡ descCls (ᗡ ʻ R) (fun δ => x ∈ R ʻʻ δ) := qiffSymm (qimgDesc R (q33_111 R) x)
  have h2 : ∀ y, QThm S (iff (descCls (ᗡ ʻ R) fun γ => y ∈ γ) (descCls (𝐃 ʻ R) fun δ => y ∈ R̆ ʻʻ δ)) := fun y =>
    calc descCls (ᗡ ʻ R) (fun γ => y ∈ γ)
        ≡ ex (fun x => relHolds x R y) := q33_131 R y                             -- [✱33·131]
      _ ≡ ex (fun x => QF.and (descCls (𝐃 ʻ R) fun δ => x ∈ δ) (relHolds x R y)) :=
          q10_11_281 fun x => qdomFactor R x y
      _ ≡ descCls (𝐃 ʻ R) (fun δ => y ∈ R̆ ʻʻ δ) := qiffSymm (qconvImgDesc R (q33_11 R) y)
  qandI (qdescEqFI (q33_11 R) (q33_111 R) (fun δ => R ʻʻ δ) (fun _ => by cls_expr) h1)
    (qdescEqFI (q33_111 R) (q33_11 R) (fun δ => R̆ ʻʻ δ) (fun _ => by cls_expr) h2)

/-- ✱37·26 `⊢ . R''β = R''(β ∩ ᗡ'R)`. PM's Dem., line by line; the class is put for ᗡ'R where ✱22·33 is used. -/
theorem q37_26 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (descCls (ᗡ ʻ R) fun δ => clsEq (R ʻʻ β) (R ʻʻ (β ∩ δ))) :=
  QThm.mp (qclsEqI fun x =>
    calc (x ∈ R ʻʻ β)
        ≡ ex (fun y => QF.and (y ∈ β) (relHolds x R y)) := q37_1 R β x            -- [✱37·1]
      _ ≡ ex (fun y => QF.and (QF.and (y ∈ β) (descCls (ᗡ ʻ R) fun δ => y ∈ δ)) (relHolds x R y)) := qimgFactor R β x
      _ ≡ ex (fun y => QF.and (y ∈ β ∩ cdomCls R) (relHolds x R y)) :=
          q10_11_281 fun y => qandCongrL _
              (qiffTrans (qandCongrR _ (qcdomMemAt R y)) (qiffSymm (q22_33 β (cdomCls R) y)))  -- [✱22·33]
      _ ≡ (x ∈ R ʻʻ (β ∩ cdomCls R)) := qiffSymm (q37_1 R (β ∩ cdomCls R) x))     -- [✱37·1]
    (qiffMpr (qclsEqFAt (q33_111 R) (R ʻʻ β) (fun δ => R ʻʻ (β ∩ δ)) fun _ => by cls_expr))

/-- ✱37·26 with the class put for ᗡ'R. -/
theorem qimgCdom [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (clsEq (R ʻʻ β) (R ʻʻ (β ∩ cdomCls R))) :=
  QThm.mp (q37_26 R β) (qiffMp (qclsEqFAt (q33_111 R) (R ʻʻ β) (fun δ => R ʻʻ (β ∩ δ)) fun _ => by cls_expr))

/-- ✱37·261 `⊢ . R̆''β = R̆''(β ∩ D'R)` [✱37·26 . ✱33·21] -/
theorem q37_261 [Reducibility S] (R : V a → V b → QF V) (β : V a → QF V) :
    QThm S (descCls (𝐃 ʻ R) fun δ => clsEq (R̆ ʻʻ β) (R̆ ʻʻ (β ∩ δ))) :=
  QThm.mp (q37_26 R̆ β) (qiffMpr (qdomByConv R _ (clsExpr_ext (.clsEq_of _ fun _ => by cls_expr))))

/-- ✱37·261 with the class put for D'R. -/
theorem qconvImgDom [Reducibility S] (R : V a → V b → QF V) (β : V a → QF V) :
    QThm S (clsEq (R̆ ʻʻ β) (R̆ ʻʻ (β ∩ domCls R))) :=
  QThm.mp (q37_261 R β) (qiffMp (qclsEqFAt (q33_11 R) (R̆ ʻʻ β) (fun δ => R̆ ʻʻ (β ∩ δ)) fun _ => by cls_expr))

/-- The class put for both descriptions in α ∩ (ιγ)(Φγ) = β ∩ (ιγ)(Φγ). -/
theorem qdescInterEq2At [Reducibility S] {Φ : (V a → QF V) → QF V} {φ : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (α β : V a → QF V) :
    QThm S (iff (descCls Φ fun γ => descCls Φ fun δ => clsEq (α ∩ γ) (β ∩ δ)) (clsEq (α ∩ φ) (β ∩ φ))) :=
  qdescClsAt2 h h (fun γ δ => clsEq (α ∩ γ) (β ∩ δ))
    (fun _ => clsExpr_ext (.clsOf (fun _ => by cls_expr) fun _ => .const _))
    (fun _ => clsExpr_ext (.clsEq_of _ fun _ => by cls_expr))

/-- ✱37·262 `⊢ : α ∩ ᗡ'R = β ∩ ᗡ'R . ⊃ . R''α = R''β` [✱37·26], used for α and for β. -/
theorem q37_262 [Reducibility S] (R : V a → V b → QF V) (α β : V b → QF V) :
    QThm S (imp (descCls (ᗡ ʻ R) fun γ => descCls (ᗡ ʻ R) fun δ => clsEq (α ∩ γ) (β ∩ δ)) (clsEq (R ʻʻ α) (R ʻʻ β))) :=
  let H : QF V := clsEq (α ∩ cdomCls R) (β ∩ cdomCls R)
  have h : R ʻʻ α ≐[H] R ʻʻ β :=
    calc R ʻʻ α
        ≐ R ʻʻ (α ∩ cdomCls R) := qimgCdom R α
      _ ≐[H] R ʻʻ (β ∩ cdomCls R) := qclsEqCongr (fun X => R ʻʻ X) _ _ (fun _ => by cls_expr)
      _ ≐ R ʻʻ β := qclsEqSymm (qimgCdom R β)
  qsyl (qiffMp (qdescInterEq2At (q33_111 R) α β)) h

/-- ✱37·263 `⊢ : α ∩ D'R = β ∩ D'R . ⊃ . R̆''α = R̆''β` [✱37·261], used for α and for β. -/
theorem q37_263 [Reducibility S] (R : V a → V b → QF V) (α β : V a → QF V) :
    QThm S (imp (descCls (𝐃 ʻ R) fun γ => descCls (𝐃 ʻ R) fun δ => clsEq (α ∩ γ) (β ∩ δ))
        (clsEq (R̆ ʻʻ α) (R̆ ʻʻ β))) :=
  let H : QF V := clsEq (α ∩ domCls R) (β ∩ domCls R)
  have h : R̆ ʻʻ α ≐[H] R̆ ʻʻ β :=
    calc R̆ ʻʻ α
        ≐ R̆ ʻʻ (α ∩ domCls R) := qconvImgDom R α
      _ ≐[H] R̆ ʻʻ (β ∩ domCls R) := qclsEqCongr (fun X => R̆ ʻʻ X) _ _ (fun _ => by cls_expr)
      _ ≐ R̆ ʻʻ β := qclsEqSymm (qconvImgDom R β)
  qsyl (qiffMp (qdescInterEq2At (q33_11 R) α β)) h

/-- ✱37·264 `⊢ : ∃!α ∩ R''β . ≡ . (∃x, y) . x ∈ α . y ∈ β . xRy . ≡ . ∃!β ∩ R̆''α`. PM's Dem., line by line. -/
theorem q37_264 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (β : V b → QF V) :
    QThm S (QF.and
      (iff (clsNonempty (α ∩ R ʻʻ β)) (ex2 fun x y => QF.and (QF.and (x ∈ α) (y ∈ β)) (relHolds x R y)))
      (iff (ex2 fun x y => QF.and (QF.and (x ∈ α) (y ∈ β)) (relHolds x R y)) (clsNonempty (β ∩ R̆ ʻʻ α)))) :=
  have h1 : QThm S
      (iff (clsNonempty (α ∩ R ʻʻ β)) (ex fun x => QF.and (x ∈ α) (ex fun y => QF.and (y ∈ β) (relHolds x R y)))) :=
    q10_11_281 fun x => qiffTrans (q22_33 α (R ʻʻ β) x) (qandCongrR _ (q37_1 R β x))
  have h2 : QThm S (iff (clsNonempty (α ∩ R ʻʻ β)) (ex2 fun x y => QF.and (QF.and (x ∈ α) (y ∈ β)) (relHolds x R y))) :=
    qiffTrans h1 (qiffTrans (qiffSymm (q11_55 _ _)) (q10_11_281 fun _ => q10_11_281 fun _ => qiffSymm (QL.t4_32 _ _ _)))
  have h3 : QThm S (iff (clsNonempty (α ∩ R ʻʻ β)) (clsNonempty (β ∩ R̆ ʻʻ α))) :=
    calc clsNonempty (α ∩ R ʻʻ β)
        ≡ ex (fun x => QF.and (x ∈ α) (ex fun y => QF.and (y ∈ β) (relHolds x R y))) := h1
      _ ≡ ex (fun y => QF.and (y ∈ β) (ex fun x => QF.and (x ∈ α) (relHolds x R y))) :=
          qiffTrans (Kind.qexSwap (fun x => x ∈ α) (fun y => y ∈ β) fun y x => relHolds x R y)
              (q10_11_281 fun _ => QL.t4_3 _ _)
      _ ≡ ex (fun y => QF.and (y ∈ β) (y ∈ R̆ ʻʻ α)) := q10_11_281 fun y => qandCongrR _ (qiffSymm (q37_105 R α y))
      _ ≡ clsNonempty (β ∩ R̆ ʻʻ α) := q10_11_281 fun y => qiffSymm (q22_33 β (R̆ ʻʻ α) y)  -- [✱22·33]
  qandI h2 (qiffTrans (qiffSymm h2) h3)

/-- ✱37·265 `⊢ . R''α = R''(α ∩ C'R) . R̆''α = R̆''(α ∩ C'R)`. PM's Dem., line by line, for the classes put for C'R
    and ᗡ'R; for ✱22·481 the lines of ✱20·18 are used; the second part is (1) for R̆, with ✱33·22. -/
theorem q37_265 [Reducibility S] (R : V a → V a → QF V) (α : V a → QF V) :
    QThm S (QF.and (descCls (𝐂 ʻ R) fun γ => clsEq (R ʻʻ α) (R ʻʻ (α ∩ γ)))
      (descCls (𝐂 ʻ R) fun γ => clsEq (R̆ ʻʻ α) (R̆ ʻʻ (α ∩ γ)))) :=
  have h1 : ∀ R : V a → V a → QF V, QThm S (clsEq (R ʻʻ α) (R ʻʻ (α ∩ fldCls R))) := fun R =>
    have k : α ∩ cdomCls R ≐ (α ∩ fldCls R) ∩ cdomCls R :=
      calc α ∩ cdomCls R
          ≐ α ∩ (fldCls R ∩ cdomCls R) :=
            QThm.mp (qclsEqTransI (qclsEqSymm (QThm.mp (qcdomFld R) (qiffMp (q22_621 _ _)))) (q22_51 _ _))
              (qclsEqCongr (fun X => α ∩ X) _ _ (fun _ => by cls_expr))           -- [✱22·621]
        _ ≐ (α ∩ fldCls R) ∩ cdomCls R := qclsEqSymm (q22_52 _ _ _)
    QThm.mp k (qsyl (qiffMpr (qdescInterEq2At (q33_111 R) α (α ∩ fldCls R))) (q37_262 R α (α ∩ fldCls R)))
  have p : ∀ T : V a → V a → QF V, QThm S (iff (descCls (𝐂 ʻ R) fun γ => clsEq (T ʻʻ α) (T ʻʻ (α ∩ γ)))
      (clsEq (T ʻʻ α) (T ʻʻ (α ∩ fldCls R)))) := fun T =>
    qclsEqFAt (q33_112 R) (T ʻʻ α) (fun δ => T ʻʻ (α ∩ δ)) fun _ => by cls_expr
  have c : fldCls R̆ ≐ fldCls R := qclsEqSymm (QThm.mp (q33_22 R) (qiffMp (qdescEq2 (q33_112 R) (q33_112 R̆))))
  have h2 : R̆ ʻʻ α ≐ R̆ ʻʻ (α ∩ fldCls R) :=
    calc R̆ ʻʻ α
        ≐ R̆ ʻʻ (α ∩ fldCls R̆) := h1 R̆
      _ ≐ R̆ ʻʻ (α ∩ fldCls R) := QThm.mp c (qclsEqCongr (fun X => R̆ ʻʻ (α ∩ X)) _ _ (fun _ => by cls_expr))
  qandI (QThm.mp (h1 R) (qiffMpr (p R))) (QThm.mp h2 (qiffMpr (p R̆)))

/-- ✱37·27 `⊢ : ᗡ'R ⊂ β . ⊃ . D'R = R''β` [✱22·621 . ✱37·25·26] -/
theorem q37_27 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (descCls (ᗡ ʻ R) fun γ => γ ⊂ β) (descCls (𝐃 ʻ R) fun γ => clsEq γ (R ʻʻ β))) :=
  let H : QF V := cdomCls R ⊂ β
  have h : domCls R ≐[H] R ʻʻ β :=
    calc domCls R
        ≐ R ʻʻ cdomCls R := QThm.mp (QThm.mp (q37_25 R) (QL.t3_26 _ _)) (qiffMp (qdescEqFAt (q33_11 R) (q33_111 R)
            (fun δ => R ʻʻ δ) fun _ => by cls_expr))                              -- [✱37·25]
      _ ≐[H] R ʻʻ (cdomCls R ∩ β) := qsyl (qsyl (qiffMp (q22_621 _ _)) (qiffMp (q20_21 _ _)))
          (qclsEqCongr (fun X => R ʻʻ X) _ _ (fun _ => by cls_expr))              -- [✱22·621]
      _ ≐ R ʻʻ (β ∩ cdomCls R) := QThm.mp (q22_51 _ _) (qclsEqCongr (fun X => R ʻʻ X) _ _ (fun _ => by cls_expr))
      _ ≐ R ʻʻ β := qclsEqSymm (qimgCdom R β)
  qsyl (qiffMp (qdescClsAt (q33_111 R) (fun γ => γ ⊂ β) (clsExpr_ext (.clsSubset_left β))))
    (qsyl h (qiffMpr (qdescEqL (q33_11 R) _)))

/-- ✱37·271 `⊢ : D'R ⊂ α . ⊃ . ᗡ'R = R̆''α` [✱22·621 . ✱37·25·261] -/
theorem q37_271 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) :
    QThm S (imp (descCls (𝐃 ʻ R) fun γ => γ ⊂ α) (descCls (ᗡ ʻ R) fun γ => clsEq γ (R̆ ʻʻ α))) :=
  let H : QF V := domCls R ⊂ α
  have h : cdomCls R ≐[H] R̆ ʻʻ α :=
    calc cdomCls R
        ≐ R̆ ʻʻ domCls R := QThm.mp (QThm.mp (q37_25 R) (QL.t3_27 _ _)) (qiffMp (qdescEqFAt (q33_111 R) (q33_11 R)
            (fun δ => R̆ ʻʻ δ) fun _ => by cls_expr))                             -- [✱37·25]
      _ ≐[H] R̆ ʻʻ (domCls R ∩ α) := qsyl (qsyl (qiffMp (q22_621 _ _)) (qiffMp (q20_21 _ _)))
          (qclsEqCongr (fun X => R̆ ʻʻ X) _ _ (fun _ => by cls_expr))             -- [✱22·621]
      _ ≐ R̆ ʻʻ (α ∩ domCls R) := QThm.mp (q22_51 _ _) (qclsEqCongr (fun X => R̆ ʻʻ X) _ _ (fun _ => by cls_expr))
      _ ≐ R̆ ʻʻ α := qclsEqSymm (qconvImgDom R α)
  qsyl (qiffMp (qdescClsAt (q33_11 R) (fun γ => γ ⊂ α) (clsExpr_ext (.clsSubset_left α))))
    (qsyl h (qiffMpr (qdescEqL (q33_111 R) _)))

/-- ✱37·28 `⊢ . R''V = D'R . R̆''V = ᗡ'R` [✱37·27·271 . ✱24·11], both turned (`q20_59`). -/
theorem q37_28 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (QF.and (descCls (𝐃 ʻ R) fun γ => clsEq (R ʻʻ 𝐕) γ) (descCls (ᗡ ʻ R) fun γ => clsEq (R̆ ʻʻ 𝐕) γ)) :=
  qandI
    (QThm.mp (QThm.mp
        (QThm.mp (qsubsetUniv _) (qiffMpr (qdescClsAt (q33_111 R) (fun γ => γ ⊂ 𝐕) (clsExpr_ext (.clsSubset_left _)))))
      (q37_27 R 𝐕)) (qiffMpr (q20_59 _ _)))
    (QThm.mp (QThm.mp
        (QThm.mp (qsubsetUniv _) (qiffMpr (qdescClsAt (q33_11 R) (fun γ => γ ⊂ 𝐕) (clsExpr_ext (.clsSubset_left _)))))
      (q37_271 R 𝐕)) (qiffMpr (q20_59 _ _)))

/-- ✱37·29 `⊢ . R''Λ = Λ . R̆''Λ = Λ`. PM's Dem., line by line. -/
theorem q37_29 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (QF.and (clsEq (R ʻʻ Λ) Λ) (clsEq (R̆ ʻʻ Λ) Λ)) :=
  have h2 : ∀ {a b : Ty} (R : V a → V b → QF V), QThm S (clsEq (R ʻʻ Λ) Λ) := fun R =>
    have h1 : ∀ x, QThm S (imp (ex fun y => QF.and (y ∈ Λ) (relHolds x R y)) (ex fun y => y ∈ Λ)) := fun _ =>
      qsyl (q10_5 _ _) (QL.t3_26 _ _)
    have h1' : ∀ x, QThm S (.neg (ex fun y => QF.and (y ∈ Λ) (relHolds x R y))) := fun x =>
      QThm.mp q24_53 (QThm.mp (h1 x) (QL.t2_16 _ _))
    have k : QThm S (.neg (clsNonempty (R ʻʻ Λ))) :=
      QThm.mp (q10_11 fun x => QThm.mp (h1' x) (qiffMpr (qiffNeg (q37_1 R Λ x)))) (qiffMpr (q10_252 _))
    QThm.mp k (qiffMp (q24_51 _))
  qandI (h2 R) (h2 R̆)

/-! ## ✱37·3 to ✱37·39: relative products -/

/-- ✱37·3 `⊢ . {sg'(P | Q)}'z = P''Q⃗'z`. PM's Dem., line by line, for the classes put for the two descriptions;
    "✱32·23·13" is `qsgReferents`. -/
theorem q37_3 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) (z : V c) :
    QThm S (descCls ((sg ʻ (P ❘ Q)) ʻ z) fun γ => descCls (Q⃗ ʻ z) fun δ => clsEq γ (P ʻʻ δ)) :=
  have h : (fun x => relHolds x (P ❘ Q) z) ≐ P ʻʻ (fun y => relHolds y Q z) :=
    calc (fun x => relHolds x (P ❘ Q) z)
        ≐ (fun x => ex fun y => QF.and (relHolds x P y) (relHolds y Q z)) := qclsEqOf fun x => q34_1 P Q x z  -- [✱34·1]
      _ ≐ (fun x => ex fun y => QF.and (relHolds x P y) (descCls (Q⃗ ʻ z) fun γ => y ∈ γ)) :=
          qclsEqOf fun x => q10_11_281 fun y => qandCongrR _ (qiffSymm (q32_18 Q y z))  -- [✱32·18]
      _ ≐ P ʻʻ (fun y => relHolds y Q z) :=
          qclsEqOf fun x => q10_11_281 fun y => qiffTrans (QL.t4_3 _ _)
              (qandCongrL _ (qdescClsAtCls (q32_13 Q z) fun ψ => mem y ψ))        -- [✱32·13]
  QThm.mp h (qiffMpr (qdescEqFAt (qsgReferents (P ❘ Q) z) (q32_13 Q z) (fun δ => P ʻʻ δ) fun _ => by cls_expr))

/-- ✱37·301 `⊢ . {gs'(P | Q)}'x = Q̆''P⃖'x` [Similar proof]: the lines of ✱37·3, with ✱32·181 for ✱32·18, and ✱31·11
    for the step to Q̆. -/
theorem q37_301 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) (x : V a) :
    QThm S (descCls ((gs ʻ (P ❘ Q)) ʻ x) fun γ => descCls (P⃖ ʻ x) fun δ => clsEq γ (Q̆ ʻʻ δ)) :=
  have h : (fun z => relHolds x (P ❘ Q) z) ≐ Q̆ ʻʻ (fun y => relHolds x P y) :=
    calc (fun z => relHolds x (P ❘ Q) z)
        ≐ (fun z => ex fun y => QF.and (relHolds x P y) (relHolds y Q z)) := qclsEqOf fun z => q34_1 P Q x z  -- [✱34·1]
      _ ≐ (fun z => ex fun y => QF.and (descCls (P⃖ ʻ x) fun γ => y ∈ γ) (relHolds y Q z)) :=
          qclsEqOf fun z => q10_11_281 fun y => qandCongrL _ (qiffSymm (q32_181 P x y))  -- [✱32·181]
      _ ≐ Q̆ ʻʻ (fun y => relHolds x P y) :=
          qclsEqOf fun z => q10_11_281 fun y => qandIffCongr (qdescClsAtCls (q32_131 P x) fun ψ => mem y ψ)
              (qiffSymm (q31_11 Q z y))
  QThm.mp h (qiffMpr (qdescEqFAt (qgsRelata (P ❘ Q) x) (q32_131 P x) (fun δ => Q̆ ʻʻ δ) fun _ => by cls_expr))

/-- f{(sg'R)'y} . ≡ . f(R⃗'y): R⃗ put for sg'R in the condition α(sg'R)y (`qsgAt`). -/
theorem qsgFn [Reducibility S] (R : V a → V b → QF V) (y : V b) (G : (V a → QF V) → QF V) :
    QThm S (iff (descCls ((sg ʻ R) ʻ y) G) (descCls (R⃗ ʻ y) G)) := qdescClsCongr G fun θ => qsgAt R
        (relCIExt_holds (pf θ) y)

/-- f{(gs'R)'x} . ≡ . f(R⃖'x): R⃖ put for gs'R in the condition β(gs'R)x (`qgsAt`). -/
theorem qgsFn [Reducibility S] (R : V a → V b → QF V) (x : V a) (G : (V b → QF V) → QF V) :
    QThm S (iff (descCls ((gs ʻ R) ʻ x) G) (descCls (R⃖ ʻ x) G)) := qdescClsCongr G fun θ => qgsAt R
        (relCIExt_holds (pf θ) x)

/-- The first conclusion of ✱37·302, for any z. -/
theorem qreferentsOfProd [Reducibility S] (R : V a → V c → QF V) (P : V a → V b → QF V) (Q : V b → V c → QF V)
    (z : V c) :
    QThm S (imp (relEq R (P ❘ Q)) (descCls (R⃗ ʻ z) fun γ => descCls (Q⃗ ʻ z) fun δ => clsEq γ (P ʻʻ δ))) :=
  have k := QThm.mp (q37_3 P Q z) (qiffMp (qsgFn (P ❘ Q) z _))
  have r : QThm S (imp (relEq R (P ❘ Q)) (relCIEq R⃗ (P ❘ Q)⃗)) := qiffMpr (q32_14 R (P ❘ Q))
  qsyl r (qsyl (Sym.s21_18 relCIEquiv_equiv (relCIExt_descFun z _) _ _)
      (qsyl (QL.t3_27 _ _) (QThm.mp k (QL.t2_27 _ _))))

/-- The second conclusion of ✱37·302, for any x. -/
theorem qrelataOfProd [Reducibility S] (R : V a → V c → QF V) (P : V a → V b → QF V) (Q : V b → V c → QF V) (x : V a) :
    QThm S (imp (relEq R (P ❘ Q)) (descCls (R⃖ ʻ x) fun γ => descCls (P⃖ ʻ x) fun δ => clsEq γ (Q̆ ʻʻ δ))) :=
  have k := QThm.mp (q37_301 P Q x) (qiffMp (qgsFn (P ❘ Q) x _))
  have r : QThm S (imp (relEq R (P ❘ Q)) (relCIEq R⃖ (P ❘ Q)⃖)) := qiffMpr (q32_15 R (P ❘ Q))
  qsyl r (qsyl (Sym.s21_18 relCIEquiv_equiv (relCIExt_descFun x _) _ _)
      (qsyl (QL.t3_27 _ _) (QThm.mp k (QL.t2_27 _ _))))

/-- ✱37·302 `⊢ : R = P | Q . ⊃ . R⃗'z = P''Q⃗'z . R⃖'x = Q̆''P⃖'x` [✱37·3·301 . ✱32·23·231·16]. The step from R to P |
    Q is ✱32·14·15 for ✱32·16, and that from sg' and gs' to the arrows is `qsgFn` and `qgsFn` for ✱32·23·231. -/
theorem q37_302 [Reducibility S] (R : V a → V c → QF V) (P : V a → V b → QF V) (Q : V b → V c → QF V) (x : V a)
    (z : V c) :
    QThm S (imp (relEq R (P ❘ Q)) (QF.and (descCls (R⃗ ʻ z) fun γ => descCls (Q⃗ ʻ z) fun δ => clsEq γ (P ʻʻ δ))
      (descCls (R⃖ ʻ x) fun γ => descCls (P⃖ ʻ x) fun δ => clsEq γ (Q̆ ʻʻ δ)))) :=
  qcomp (qreferentsOfProd R P Q z) (qrelataOfProd R P Q x)

/-- `P_∈'(ιβ)(Φβ) = P''φ` for a description (ιβ)(Φβ) that is the class φ; it has the scope αP_∈(ιβ)(Φβ) in P_∈'( ). -/
theorem qepsFn2 [Reducibility S] (P : V a → V b → QF V) {Φ : (V b → QF V) → QF V} {φ : V b → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) :
    QThm S (descCls (fun α => descCls Φ fun β => relCCHolds α P₍∈₎ β) fun γ => clsEq γ (P ʻʻ φ)) :=
  Kind.kind_cls.descIs (Φ := fun α => descCls Φ fun β => relCCHolds α P₍∈₎ β) (Kind.red_cls (P ʻʻ φ)) fun χ =>
    qiffTrans (qdescClsAt h (fun β => relCCHolds (pf χ) P₍∈₎ β)
      (clsExpr_ext (.ex fun _ => .and (.const _) (.ex fun _ => .and (.const _) (.cls fun _ => .const _)))))
          (q37_101 P (pf χ) φ)

/-- ✱37·31 `⊢ . sg'(P | Q) = P_∈ | Q⃗`. PM's Dem., with ✱34·42, which is for relations between terms, in its analogue
    `Kind.s34_42`, and with ✱37·11 as ✱37·101 inside the condition of P_∈'Q⃗'z (`qepsFn2`). -/
theorem q37_31 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (descCI (sg ʻ (P ❘ Q)) fun T => relCIEq T (P₍∈₎ ❘ Q⃗)) :=
  have h1 : ∀ z : V c, QThm S
      (descCls ((P ❘ Q)⃗ ʻ z) fun γ => descCls (fun α => descCls (Q⃗ ʻ z) fun β => relCCHolds α P₍∈₎ β)
      fun δ => clsEq γ δ) := fun z =>
    QThm.mp (QThm.mp (QThm.mp (q37_3 P Q z) (qiffMp (qsgFn (P ❘ Q) z _)))
      (qiffMp (qdescEqFAt (q32_13 (P ❘ Q) z) (q32_13 Q z) (fun δ => P ʻʻ δ) fun _ => by cls_expr)))
      (qiffMpr (qdescEq2 (q32_13 (P ❘ Q) z) (qepsFn2 P (q32_13 Q z))))             -- ✱37·11·3 (1)
  QThm.mp (QThm.mp (q10_11 h1) (Kind.s34_42 Kind.kind_cls Kind.kind_cls Kind.isKind_ind Kind.isRel_relCI
      (fun z => Kind.ext_cls (qreferentsExt (P ❘ Q) z)) (fun α => Kind.ext_ind _) P₍∈₎ Q⃗))  -- (1).✱34·42
    (qiffMpr (qsgAt (P ❘ Q) (G := fun T => relCIEq T (P₍∈₎ ❘ Q⃗)) (Sym.ext_eqL relCIEquiv_equiv _)))

/-- ✱37·311 `⊢ . gs'(P | Q) = (Q̆)_∈ | P⃖` [Similar proof]: the lines of ✱37·31, with ✱37·301 for ✱37·3. -/
theorem q37_311 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (descCI (gs ʻ (P ❘ Q)) fun T => relCIEq T (Q̆₍∈₎ ❘ P⃖)) :=
  have h1 : ∀ x : V a, QThm S
      (descCls ((P ❘ Q)⃖ ʻ x) fun γ => descCls (fun α => descCls (P⃖ ʻ x) fun β => relCCHolds α Q̆₍∈₎ β)
      fun δ => clsEq γ δ) := fun x =>
    QThm.mp (QThm.mp (QThm.mp (q37_301 P Q x) (qiffMp (qgsFn (P ❘ Q) x _)))
      (qiffMp (qdescEqFAt (q32_131 (P ❘ Q) x) (q32_131 P x) (fun δ => Q̆ ʻʻ δ) fun _ => by cls_expr)))
      (qiffMpr (qdescEq2 (q32_131 (P ❘ Q) x) (qepsFn2 Q̆ (q32_131 P x))))
  QThm.mp (QThm.mp (q10_11 h1) (Kind.s34_42 Kind.kind_cls Kind.kind_cls Kind.isKind_ind Kind.isRel_relCI
      (fun x => Kind.ext_cls (qrelataExt (P ❘ Q) x)) (fun α => Kind.ext_ind _) Q̆₍∈₎ P⃖))
    (qiffMpr (qgsAt (P ❘ Q) (G := fun T => relCIEq T (Q̆₍∈₎ ❘ P⃖)) (Sym.ext_eqL relCIEquiv_equiv _)))

/-- ✱37·32 `⊢ . D'(P | Q) = P''D'Q . ᗡ'(P | Q) = Q̆''ᗡ'P`. PM's Dem., line by line; the second part is had for the
    classes put for the descriptions. -/
theorem q37_32 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (QF.and (descCls (𝐃 ʻ (P ❘ Q)) fun γ => descCls (𝐃 ʻ Q) fun δ => clsEq γ (P ʻʻ δ))
      (descCls (ᗡ ʻ (P ❘ Q)) fun γ => descCls (ᗡ ʻ P) fun δ => clsEq γ (Q̆ ʻʻ δ))) :=
  have h1 : ∀ {a b c : Ty} (P : V a → V b → QF V) (Q : V b → V c → QF V),
      QThm S (descCls (𝐃 ʻ (P ❘ Q)) fun γ => descCls (𝐃 ʻ Q) fun δ => clsEq γ (P ʻʻ δ)) := fun P Q =>
    qdescEqFI (q33_11 (P ❘ Q)) (q33_11 Q) (fun δ => P ʻʻ δ) (fun _ => by cls_expr) fun x =>
      calc descCls (𝐃 ʻ (P ❘ Q)) (fun γ => x ∈ γ)
          ≡ ex2 (fun z y => QF.and (relHolds x P y) (relHolds y Q z)) :=
            qiffTrans (q33_13 (P ❘ Q) x) (q10_11_281 fun z => q34_1 P Q x z)      -- [✱33·13.✱34·1]
        _ ≡ ex2 (fun y z => QF.and (relHolds x P y) (relHolds y Q z)) := q11_23 _  -- [✱11·23]
        _ ≡ ex (fun y => QF.and (relHolds x P y) (ex fun z => relHolds y Q z)) := q11_55 _ _  -- [✱11·55]
        _ ≡ ex (fun y => QF.and (relHolds x P y) (descCls (𝐃 ʻ Q) fun δ => y ∈ δ)) :=
            q10_11_281 fun y => qandCongrR _ (qiffSymm (q33_13 Q y))              -- [✱33·13]
        _ ≡ descCls (𝐃 ʻ Q) (fun δ => x ∈ P ʻʻ δ) :=
            qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _) (qiffSymm (qimgDesc P (q33_11 Q) x))
  have h3 : cdomCls (P ❘ Q) ≐ Q̆ ʻʻ cdomCls P :=
    calc cdomCls (P ❘ Q)
        ≐ domCls (P ❘ Q)̆ := QThm.mp (q33_2 (P ❘ Q)) (qiffMp (qdescEq2 (q33_111 _) (q33_11 _)))  -- [✱33·2]
      _ ≐ domCls (Q̆ ❘ P̆) := QThm.mp (QThm.mp (q34_2 P Q) (qiffMp (qcnvAtRel (P ❘ Q) _))) (qdomCongr _ _)  -- [✱34·2]
      _ ≐ Q̆ ʻʻ domCls P̆ := QThm.mp (h1 Q̆ P̆)
          (qiffMp (qdescEqFAt (q33_11 _) (q33_11 _) (fun δ : V b → QF V => Q̆ ʻʻ δ) fun _ => by cls_expr))
      _ ≐ Q̆ ʻʻ cdomCls P := QThm.mp (qclsEqSymm (QThm.mp (q33_2 P) (qiffMp (qdescEq2 (q33_111 _) (q33_11 _)))))
          (qclsEqCongr (fun X : V b → QF V => Q̆ ʻʻ X) _ _ (fun _ => by cls_expr))  -- [✱33·2]
  qandI (h1 P Q) (QThm.mp h3 (qiffMpr (qdescEqFAt (q33_111 _) (q33_111 P) (fun δ => Q̆ ʻʻ δ) fun _ => by cls_expr)))

/-- The first identity of ✱37·32, for the classes. -/
theorem qdomProd [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) : QThm S
    (clsEq (domCls (P ❘ Q)) (P ʻʻ domCls Q)) :=
  QThm.mp (QThm.mp (q37_32 P Q) (QL.t3_26 _ _))
      (qiffMp (qdescEqFAt (q33_11 _) (q33_11 Q) (fun δ => P ʻʻ δ) fun _ => by cls_expr))

/-- The second identity of ✱37·32, for the classes. -/
theorem qcdomProd [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (clsEq (cdomCls (P ❘ Q)) (Q̆ ʻʻ cdomCls P)) :=
  QThm.mp (QThm.mp (q37_32 P Q) (QL.t3_27 _ _))
      (qiffMp (qdescEqFAt (q33_111 _) (q33_111 P) (fun δ => Q̆ ʻʻ δ) fun _ => by cls_expr))

/-- ✱37·321 `⊢ : ᗡ'P ⊂ D'Q . ⊃ . D'(P | Q) = D'P` [✱37·32·27] -/
theorem q37_321 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (imp (descCls (ᗡ ʻ P) fun γ => descCls (𝐃 ʻ Q) fun δ => γ ⊂ δ)
      (descCls (𝐃 ʻ (P ❘ Q)) fun γ => descCls (𝐃 ʻ P) fun δ => clsEq γ δ)) :=
  let H : QF V := cdomCls P ⊂ domCls Q
  have h : domCls (P ❘ Q) ≐[H] domCls P :=
    calc domCls (P ❘ Q)
        ≐ P ʻʻ domCls Q := qdomProd P Q
      _ ≐[H] domCls P := qsyl
          (qsyl (qiffMpr (qdescClsAt (q33_111 P) (fun γ => γ ⊂ domCls Q) (clsExpr_ext (.clsSubset_left _))))
          (qsyl (q37_27 P (domCls Q)) (qiffMp (qdescEqL (q33_11 P) _)))) (qiffMp (q20_21 _ _))  -- [✱37·27]
  qsyl (qiffMp (qdescSubsetAt (q33_111 P) (q33_11 Q))) (qsyl h (qiffMpr (qdescEq2 (q33_11 _) (q33_11 P))))

/-- ✱37·322 `⊢ : D'Q ⊂ ᗡ'P . ⊃ . ᗡ'(P | Q) = ᗡ'Q` [✱37·32·271] -/
theorem q37_322 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (imp (descCls (𝐃 ʻ Q) fun γ => descCls (ᗡ ʻ P) fun δ => γ ⊂ δ)
      (descCls (ᗡ ʻ (P ❘ Q)) fun γ => descCls (ᗡ ʻ Q) fun δ => clsEq γ δ)) :=
  let H : QF V := domCls Q ⊂ cdomCls P
  have h : cdomCls (P ❘ Q) ≐[H] cdomCls Q :=
    calc cdomCls (P ❘ Q)
        ≐ Q̆ ʻʻ cdomCls P := qcdomProd P Q
      _ ≐[H] cdomCls Q := qsyl
          (qsyl (qiffMpr (qdescClsAt (q33_11 Q) (fun γ => γ ⊂ cdomCls P) (clsExpr_ext (.clsSubset_left _))))
          (qsyl (q37_271 Q (cdomCls P)) (qiffMp (qdescEqL (q33_111 Q) _)))) (qiffMp (q20_21 _ _))  -- [✱37·271]
  qsyl (qiffMp (qdescSubsetAt (q33_11 Q) (q33_111 P))) (qsyl h (qiffMpr (qdescEq2 (q33_111 _) (q33_111 Q))))

/-- ✱37·323 `⊢ : ᗡ'P = D'Q . ⊃ . D'(P | Q) = D'P . ᗡ'(P | Q) = ᗡ'Q` [✱37·321·322], Hp giving both inclusions by
    ✱22·41. -/
theorem q37_323 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (imp (descCls (ᗡ ʻ P) fun γ => descCls (𝐃 ʻ Q) fun δ => clsEq γ δ)
      (QF.and (descCls (𝐃 ʻ (P ❘ Q)) fun γ => descCls (𝐃 ʻ P) fun δ => clsEq γ δ)
        (descCls (ᗡ ʻ (P ❘ Q)) fun γ => descCls (ᗡ ʻ Q) fun δ => clsEq γ δ))) :=
  have k := qiffMp (qdescEq2 (q33_111 P) (q33_11 Q))
  have s : QThm S (imp (clsEq (cdomCls P) (domCls Q)) (QF.and (cdomCls P ⊂ domCls Q) (domCls Q ⊂ cdomCls P))) :=
      qiffMpr (q22_41 _ _)
  qcomp (qsyl k (qsyl s (qsyl (QL.t3_26 _ _) (qsyl (qiffMpr (qdescSubsetAt (q33_111 P) (q33_11 Q))) (q37_321 P Q)))))
    (qsyl k (qsyl s (qsyl (QL.t3_27 _ _) (qsyl (qiffMpr (qdescSubsetAt (q33_11 Q) (q33_111 P))) (q37_322 P Q)))))

/-- ✱37·33 `⊢ . (P | Q)''γ = P''Q''γ`. PM's Dem., line by line. -/
theorem q37_33 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) (γ : V c → QF V) :
    QThm S (clsEq ((P ❘ Q) ʻʻ γ) (P ʻʻ Q ʻʻ γ)) :=
  qclsEqI fun x =>
    calc (x ∈ (P ❘ Q) ʻʻ γ)
        ≡ ex (fun z => QF.and (z ∈ γ) (relHolds x (P ❘ Q) z)) := q37_1 (P ❘ Q) γ x  -- [✱37·1]
      _ ≡ ex2 (fun z y => QF.and (z ∈ γ) (QF.and (relHolds x P y) (relHolds y Q z))) :=
          qiffTrans (q10_11_281 fun z => qandCongrR _ (q34_1 P Q x z)) (qiffSymm (q11_55 _ _))  -- [✱34·1.✱11·55]
      _ ≡ ex2 (fun y z => QF.and (relHolds x P y) (QF.and (relHolds y Q z) (z ∈ γ))) :=
          qiffTrans (q11_23 _) (q10_11_281 fun _ => q10_11_281 fun _ => qiffTrans (QL.t4_3 _ _) (QL.t4_32 _ _ _))
      _ ≡ ex (fun y => QF.and (relHolds x P y) (ex fun z => QF.and (relHolds y Q z) (z ∈ γ))) := q11_55 _ _  -- [✱11·55]
      _ ≡ ex (fun y => QF.and (relHolds x P y) (y ∈ Q ʻʻ γ)) :=
          q10_11_281 fun y => qandCongrR _ (qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _) (qiffSymm (q37_1 Q γ y)))
      _ ≡ (x ∈ P ʻʻ Q ʻʻ γ) := qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _) (qiffSymm (q37_1 P (Q ʻʻ γ) x))  -- [✱37·1]

/-- ✱37·34 `⊢ . (P | Q)_∈ = P_∈ | Q_∈`. PM's Dem., line by line, with ✱34·42, which is for relations between terms, in
    its analogue `Kind.s34_42`. -/
theorem q37_34 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (relCCEq (P ❘ Q)₍∈₎ (P₍∈₎ ❘ Q₍∈₎)) :=
  have h1 : ∀ γ : V c → QF V, QThm S (descCls ((P ❘ Q)₍∈₎ ʻ γ) fun ξ =>
      descCls (fun α => descCls (Q₍∈₎ ʻ γ) fun β => relCCHolds α P₍∈₎ β) fun η => clsEq ξ η) := fun γ =>
    QThm.mp (q37_33 P Q γ) (qiffMpr (qdescEq2 (q37_11 (P ❘ Q) γ) (qepsFn2 P (q37_11 Q γ))))
  QThm.mp (q10_11 fun θ => h1 (pf θ)) (Kind.s34_42 Kind.kind_cls Kind.kind_cls Kind.kind_cls Kind.isRel_relCC
    (fun γ => Kind.ext_cls (qepsExtL (P ❘ Q) γ)) (fun α => Kind.ext_cls (qepsExtR (P ❘ Q) α)) P₍∈₎ Q₍∈₎)

/-- ✱37·341 `⊢ . {Cnv'(P | Q)}_∈ = (Q̆)_∈ | (P̆)_∈` [✱34·2 . ✱37·34]. Cnv'(P | Q) = Q̆ | P̆ is carried to ( )_∈ by
    ✱37·131. -/
theorem q37_341 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (descRel (Cnv ʻ (P ❘ Q)) fun T => relCCEq T₍∈₎ (Q̆₍∈₎ ❘ P̆₍∈₎)) :=
  have e : RelExt S fun T : V c → V a → QF V => relCCEq T₍∈₎ (Q̆₍∈₎ ❘ P̆₍∈₎) := fun T U =>
    qsyl (q21_13 T U) (qsyl (q37_131 T U) (Kind.kind_relCC.congrL _ _ _))
  have k : QThm S (relEq (P ❘ Q)̆ (Q̆ ❘ P̆)) := QThm.mp (q34_2 P Q) (qiffMp (qcnvAtRel (P ❘ Q) _))
  QThm.mp (QThm.mp (q37_34 Q̆ P̆) (qiffMpr (QThm.mp (QThm.mp k (q37_131 _ _)) (Kind.kind_relCC.congrL _ _ _))))
    (qiffMpr (qcnvAt (P ❘ Q) (fun T => relCCEq T₍∈₎ (Q̆₍∈₎ ❘ P̆₍∈₎)) e))

/-- ✱37·35 `⊢ : (z) . R'z = P'Q'z . ⊃ . (γ) . R''γ = P''Q''γ`. PM's Dem., line by line. -/
theorem q37_35 [Reducibility S] (R : V a → V c → QF V) (P : V a → V b → QF V) (Q : V b → V c → QF V) :
    QThm S (imp (.all fun z => desc2 (R ʻ z) (P ʻ Q ʻ z) fun u v => ident u v)
      (clsAll fun γ => clsEq (R ʻʻ γ) (P ʻʻ Q ʻʻ γ))) :=
  qsyl (q34_42 R P Q) (q10_11_21 fun θ =>
    let H : QF V := relEq R (P ❘ Q)
    show R ʻʻ pf θ ≐[H] P ʻʻ Q ʻʻ pf θ from
    calc R ʻʻ pf θ
        ≐[H] (P ❘ Q) ʻʻ pf θ := q37_13 R (P ❘ Q) (pf θ)                           -- [✱37·13]
      _ ≐ P ʻʻ Q ʻʻ pf θ := q37_33 P Q (pf θ))                                    -- [✱37·33]

/-- f(Q_∈'α) . ≡ . f(Q''α), f extensional: ✱37·11. -/
theorem qepsDesc [Reducibility S] (Q : V b → V c → QF V) (α : V c → QF V) {G : (V b → QF V) → QF V}
    (hG : Kind.Ext S cls G) :
    QThm S (iff (descCls (Q₍∈₎ ʻ α) G) (G (Q ʻʻ α))) := Kind.kind_cls.descPut (q37_11 Q α) hG

/-- ✱37·351 `⊢ : (α) . R'α = P'Q''α . ⊃ . (κ) . R''κ = P''Q'''κ` [✱37·35 (Q_∈/Q) . ✱37·11 . (✱37·04)]. R and P are
    relations of a term to a class. ✱37·35 is for relations between terms; its analogue `Kind.s37_35` is used with
    Q_∈. -/
theorem q37_351 [Reducibility S] (R : V a → (V b → QF V) → QF V) (P : V a → (V c → QF V) → QF V)
    (Q : V c → V b → QF V) :
    QThm S (imp (clsAll fun α => desc2 (R ʻ α) (P ʻ (Q ʻʻ α)) fun u v => ident u v)
      (clsClsAll fun κ => clsEq (R ʻʻ κ) (P ʻʻ (Q ʻʻʻ κ)))) :=
  qsyl (qiffMpr (q10_11_271 fun θ => q10_11_281 fun _ => qandCongrR _ (Kind.descCongr _ fun x =>
      qepsDesc Q (pf θ) (isRel_relIC.ext_holdsR Kind.isKind_ind Kind.kind_cls P x))))  -- ✱37·11
    (q10_11_21 fun _ =>
        Kind.s37_35 Kind.isKind_ind Kind.isCls_cls Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCC isRel_relIC
      R P Q₍∈₎ _)                                                                 -- ✱37·35

/-- ✱37·352 `⊢ : (α) . R''α = P'Q''α . ⊃ . (κ) . R'''κ = P''Q'''κ` [✱37·351 (R_∈/R) . ✱37·11 . (✱37·04)]. P is a
    relation of a class to a class. In ✱37·351 R relates a term to a class, and R_∈ relates a class to a class; the
    analogue `Kind.s37_35` of ✱37·35 is used with R_∈ and Q_∈. -/
theorem q37_352 [Reducibility S] (R : V a → V b → QF V) (P : (V a → QF V) → (V c → QF V) → QF V)
    (Q : V c → V b → QF V) :
    QThm S (imp (clsAll fun α => descCls (P ʻ (Q ʻʻ α)) fun γ => clsEq (R ʻʻ α) γ)
      (clsClsAll fun κ => clsClsEq (R ʻʻʻ κ) (P ʻʻ (Q ʻʻʻ κ)))) :=
  have k : ∀ α : V b → QF V, QThm S (iff (descCls (P ʻ (Q ʻʻ α)) fun γ => clsEq (R ʻʻ α) γ)
      (descCls (R₍∈₎ ʻ α) fun ξ => descCls (fun x => descCls (Q₍∈₎ ʻ α) fun β => relCCHolds x P β) fun η =>
          clsEq ξ η)) := fun α =>
    qiffTrans (qdescClsCongr (fun γ => clsEq (R ʻʻ α) γ) fun θ => qiffSymm (qepsDesc Q α
        (Kind.isRel_relCC.ext_holdsR Kind.kind_cls Kind.kind_cls P (pf θ))))
      (qiffSymm
          (qepsDesc R α
              (G := fun ξ => descCls (fun x => descCls (clsDescFunCC Q₍∈₎ α) fun β => relCCHolds x P β) fun η =>
                  clsEq ξ η)
        (Kind.ext_desc (p := pf) (el := cls) (F := fun X Y => clsEq Y X)
          (fun x => descCls (clsDescFunCC Q₍∈₎ α) fun β => relCCHolds x P β) fun θ => Kind.ext_eqL Kind.kind_cls
              (pf θ))))              -- ✱37·11
  qsyl (qiffMp (q10_11_271 fun θ => k (pf θ))) (q10_11_21 fun _ =>
    Kind.s37_35 Kind.kind_cls Kind.isCls_clsCls Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCC Kind.isRel_relCC R₍∈₎ P Q₍∈₎ _)

/-- ✱37·353 `⊢ : (z) . R'S'z = P'Q'z . ⊃ . (γ) . R''S''γ = P''Q''γ`. PM's Dem., line by line; the last step, under
    (γ), is ✱20·23. -/
theorem q37_353 [Reducibility S] (R : V a → V d → QF V) (S' : V d → V c → QF V) (P : V a → V b → QF V)
    (Q : V b → V c → QF V) :
    QThm S (imp (.all fun z => desc2 (R ʻ S' ʻ z) (P ʻ Q ʻ z) fun u v => ident u v)
      (clsAll fun γ => clsEq (R ʻʻ S' ʻʻ γ) (P ʻʻ Q ʻʻ γ))) :=
  let H : QF V := .all fun z => desc2 (R ʻ S' ʻ z) (P ʻ Q ʻ z) fun u v => ident u v
  have h1 : QThm S (imp H (.all fun z => desc2 ((R ❘ S') ʻ z) (P ʻ Q ʻ z) fun u v => ident u v)) :=
    q10_11_27 fun z =>
      have t : QThm S (imp (desc2 (R ʻ S' ʻ z) (P ʻ Q ʻ z) fun u v => ident u v)
          (desc2 (R ʻ S' ʻ z) ((R ❘ S') ʻ z) fun u v => ident u v)) := qsyl (q14_21 _ _) (q34_41 R S' z)
      qsyl (qcomp (qsyl t (qiffMp (q14_131 _ _))) (QL.t2_08 _)) (q14_144 _ _ _)
  qsyl h1 (qsyl (q37_35 (R ❘ S') P Q) (q10_11_27 fun θ =>
    qsyl (QThm.mp (q37_33 R S' (pf θ)) (QL.t3_2 _ _)) (q20_23 _ _ _)))

/-- ✱37·354 `⊢ : (α) . R'S'α = P'Q''α . ⊃ . (κ) . R''S''κ = P''Q'''κ` [✱37·353 (Q_∈/Q)]. S and P are relations of a
    term to a class. The analogue `Kind.s37_353` is used with Q_∈, and Q_∈'α is Q''α by ✱37·11, which the hint does
    not name. -/
theorem q37_354 [Reducibility S] (R : V a → V d → QF V) (S' : V d → (V b → QF V) → QF V) (P : V a → (V c → QF V) → QF V)
    (Q : V c → V b → QF V) :
    QThm S (imp (clsAll fun α => desc2 (R ʻ (S' ʻ α)) (P ʻ (Q ʻʻ α)) fun u v => ident u v)
      (clsClsAll fun κ => clsEq (R ʻʻ (S' ʻʻ κ)) (P ʻʻ (Q ʻʻʻ κ)))) :=
  qsyl (qiffMpr (q10_11_271 fun θ => q10_11_281 fun _ => qandCongrR _ (Kind.descCongr _ fun x =>
      qepsDesc Q (pf θ) (isRel_relIC.ext_holdsR Kind.isKind_ind Kind.kind_cls P x))))  -- ✱37·11
    (q10_11_21 fun _ =>
        Kind.s37_353 Kind.isKind_ind Kind.isCls_cls Kind.kind_cls Kind.isCls_clsCls Kind.isKind_ind Kind.isCls_cls
      Kind.isRel_relCC isRel_relIC Kind.isRel_rel R S' P Q₍∈₎ _)                   -- ✱37·353

/-- ✱37·355 `⊢ : (z) . R'S'z = P''Q'z . ⊃ . (γ) . R''S''γ = P'''Q''γ` [✱37·353 (P_∈/P)]. R and Q are relations of a
    class to a term. The analogue `Kind.s37_353` is used with P_∈; Hp gives R'S'z = P_∈'Q'z by ✱37·101, which the hint
    does not name. -/
theorem q37_355 [Reducibility S] (R : (V a → QF V) → V d → QF V) (S' : V d → V c → QF V) (P : V a → V b → QF V)
    (Q : (V b → QF V) → V c → QF V) :
    QThm S (imp (.all fun z => descCls (R ʻ (S' ʻ z)) fun γ => descCls (Q ʻ z) fun δ => clsEq γ (P ʻʻ δ))
      (clsAll fun γ => clsClsEq (R ʻʻ (S' ʻʻ γ)) (P ʻʻʻ (Q ʻʻ γ)))) :=
  have k : ∀ z : V c, QThm S (imp (descCls (R ʻ (S' ʻ z)) fun γ => descCls (Q ʻ z) fun δ => clsEq γ (P ʻʻ δ))
      (descCls (R ʻ (S' ʻ z)) fun γ => descCls (fun x => descCls (Q ʻ z) fun β => relCCHolds x P₍∈₎ β) fun η =>
          clsEq γ η)) := fun z =>
    q10_11_28 fun θ => QThm.mp (qsyl (Kind.descThru (Φ := clsDescFun Q z) (F := QF.relImg P) Kind.kind_cls Kind.kind_cls
        (fun X => Kind.ext_cls (qepsExtR P X)) θ)
      (qiffMpr (qdescClsCongr (Φ := fun x => descCls (clsDescFun Q z) fun β => relCCHolds x P₍∈₎ β)
        (Φ' := fun x => descCls (clsDescFun Q z) fun β => clsEq x (P ʻʻ β)) (fun η => clsEq (pf θ) η) fun χ =>
          q10_11_281 fun η => qandCongrR _ (q37_101 P (pf χ) (pf η)))))
      (qfactL _ _ _)
  qsyl (q10_11_27 k) (q10_11_21 fun _ => Kind.s37_353 Kind.kind_cls Kind.isCls_clsCls Kind.kind_cls Kind.isCls_clsCls
    Kind.isKind_ind Kind.isCls_cls Kind.isRel_relCI Kind.isRel_rel Kind.isRel_relCI R S' P₍∈₎ Q _)

/-- ✱37·36 `⊢ . D'R² = R''D'R . ᗡ'R² = R̆''ᗡ'R` [✱37·32], with (✱34·02). -/
theorem q37_36 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (QF.and (descCls (𝐃 ʻ R²) fun γ => descCls (𝐃 ʻ R) fun δ => clsEq γ (R ʻʻ δ))
      (descCls (ᗡ ʻ R²) fun γ => descCls (ᗡ ʻ R) fun δ => clsEq γ (R̆ ʻʻ δ))) :=
  q37_32 R R

/-- ✱37·37 `⊢ . (R²)_∈ = (R_∈)²` [✱37·34], with (✱34·02). -/
theorem q37_37 [Reducibility S] (R : V a → V a → QF V) : QThm S (relCCEq R²₍∈₎ (relEpsSq R)) := q37_34 R R

/-- ✱37·38 `⊢ . R²⃗'x = R''R⃗'x` [✱37·3], with (✱34·02); the first member has the arrow, where ✱37·3 has sg', and
    `qsgFn` passes from the one to the other. The print has the arrow over R only, with ² after it; it is read as the
    arrow of R², since (R⃗)² is not significant: R⃗ relates classes to terms. -/
theorem q37_38 [Reducibility S] (R : V a → V a → QF V) (x : V a) :
    QThm S (descCls (R²⃗ ʻ x) fun γ => descCls (R⃗ ʻ x) fun δ => clsEq γ (R ʻʻ δ)) :=
  QThm.mp (q37_3 R R x) (qiffMp (qsgFn R² x _))

/-- ✱37·39 `⊢ . R²''α = R''R''α` [✱37·33], with (✱34·02). -/
theorem q37_39 [Reducibility S] (R : V a → V a → QF V) (α : V a → QF V) : QThm S (clsEq (R² ʻʻ α) (R ʻʻ R ʻʻ α)) :=
  q37_33 R R α

/-! ## ✱37·4 to ✱37·52: limited domains and converse domains -/

/-- ✱37·4 `⊢ . ᗡ'(α ↿ R) = R̆''α`. PM's Dem., line by line. -/
theorem q37_4 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) :
    QThm S (descCls (ᗡ ʻ (α ↿ R)) fun γ => clsEq γ (R̆ ʻʻ α)) :=
  qdescEqI (q33_111 (α ↿ R)) fun y =>
    calc descCls (ᗡ ʻ (α ↿ R)) (fun γ => y ∈ γ)
        ≡ ex (fun x => QF.and (x ∈ α) (relHolds x R y)) :=
          qiffTrans (q33_131 (α ↿ R) y) (q10_11_281 fun x => q35_1 α R x y)       -- [✱33·131.✱35·1]
      _ ≡ (y ∈ R̆ ʻʻ α) := qiffSymm (q37_105 R α y)                               -- [✱37·105]

/-- ✱37·401 `⊢ . D'(R ↾ β) = R''β` [Similar proof]: the lines of ✱37·4, with ✱33·13, ✱35·101 and ✱37·1. -/
theorem q37_401 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (descCls (𝐃 ʻ (R ↾ β)) fun γ => clsEq γ (R ʻʻ β)) :=
  qdescEqI (q33_11 (R ↾ β)) fun x =>
    calc descCls (𝐃 ʻ (R ↾ β)) (fun γ => x ∈ γ)
        ≡ ex (fun y => QF.and (y ∈ β) (relHolds x R y)) :=
          qiffTrans (q33_13 (R ↾ β) x) (q10_11_281 fun y => qiffTrans (q35_101 R β x y) (QL.t4_3 _ _))
      _ ≡ (x ∈ R ʻʻ β) := qiffSymm (q37_1 R β x)                                  -- [✱37·1]

/-- ✱37·402 `⊢ . D'(α ↿ R ↾ β) = α ∩ R''β . ᗡ'(α ↿ R ↾ β) = β ∩ R̆''α`. PM's Dem., line by line; "Similarly" is with
    ✱33·131 and ✱37·105. -/
theorem q37_402 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (QF.and (descCls (𝐃 ʻ (α ↿ R ↾ β)) fun γ => clsEq γ (α ∩ R ʻʻ β))
      (descCls (ᗡ ʻ (α ↿ R ↾ β)) fun γ => clsEq γ (β ∩ R̆ ʻʻ α))) :=
  qandI
    (qdescEqI (q33_11 (α ↿ R ↾ β)) fun x =>
      calc descCls (𝐃 ʻ (α ↿ R ↾ β)) (fun γ => x ∈ γ)
          ≡ ex (fun y => QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β)) :=
            qiffTrans (q33_13 (α ↿ R ↾ β) x) (q10_11_281 fun y => q35_102 α R β x y)  -- [✱33·13.✱35·102]
        _ ≡ QF.and (x ∈ α) (ex fun y => QF.and (relHolds x R y) (y ∈ β)) :=
            qiffTrans (q10_11_281 fun _ => QL.t4_32 _ _ _) (q10_35 _ _)           -- [✱10·35]
        _ ≡ QF.and (x ∈ α) (x ∈ R ʻʻ β) :=
            qandCongrR _ (qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _) (qiffSymm (q37_1 R β x)))  -- [✱37·1]
        _ ≡ (x ∈ α ∩ R ʻʻ β) := qiffSymm (q22_33 α _ x))                          -- [✱22·33]
    (qdescEqI (q33_111 (α ↿ R ↾ β)) fun y =>
      calc descCls (ᗡ ʻ (α ↿ R ↾ β)) (fun γ => y ∈ γ)
          ≡ ex (fun x => QF.and (QF.and (x ∈ α) (relHolds x R y)) (y ∈ β)) :=
            qiffTrans (q33_131 (α ↿ R ↾ β) y) (q10_11_281 fun x => q35_102 α R β x y)  -- [✱35·102]
        _ ≡ QF.and (y ∈ β) (ex fun x => QF.and (x ∈ α) (relHolds x R y)) :=
            qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _) (q10_35 _ _)              -- [✱10·35]
        _ ≡ QF.and (y ∈ β) (y ∈ R̆ ʻʻ α) := qandCongrR _ (qiffSymm (q37_105 R α y))
        _ ≡ (y ∈ β ∩ R̆ ʻʻ α) := qiffSymm (q22_33 β _ y))                         -- [✱22·33]

/-- ✱37·41 `⊢ . D'(R ⥏ α) = α ∩ R''α . ᗡ'(R ⥏ α) = α ∩ R̆''α` [✱37·402 . ✱36·11] -/
theorem q37_41 [Reducibility S] (R : V a → V a → QF V) (α : V a → QF V) :
    QThm S (QF.and (descCls (𝐃 ʻ (R ⥏ α)) fun γ => clsEq γ (α ∩ R ʻʻ α))
      (descCls (ᗡ ʻ (R ⥏ α)) fun γ => clsEq γ (α ∩ R̆ ʻʻ α))) :=
  have k := q37_402 α R α
  qandI
    (QThm.mp (qclsEqTransI (QThm.mp (q36_11 R α) (qdomCongr _ _))
        (QThm.mp (QThm.mp k (QL.t3_26 _ _)) (qiffMp (qdescEqL (q33_11 _) _))))
      (qiffMpr (qdescEqL (q33_11 _) _)))
    (QThm.mp (qclsEqTransI (QThm.mp (q36_11 R α) (qcdomCongr _ _))
        (QThm.mp (QThm.mp k (QL.t3_27 _ _)) (qiffMp (qdescEqL (q33_111 _) _))))
      (qiffMpr (qdescEqL (q33_111 _) _)))

/-- ✱37·401 with the class put for D'(R ↾ β). -/
theorem qdomLimImg [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) : QThm S
    (clsEq (domCls (R ↾ β)) (R ʻʻ β)) :=
  QThm.mp (q37_401 R β) (qiffMp (qdescEqL (q33_11 _) _))

/-- ✱37·411 `⊢ . (α ↿ R)''β = D'(α ↿ R ↾ β) = α ∩ R''β`. PM's Dem., line by line. -/
theorem q37_411 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (QF.and (descCls (𝐃 ʻ (α ↿ R ↾ β)) fun γ => clsEq ((α ↿ R) ʻʻ β) γ)
      (descCls (𝐃 ʻ (α ↿ R ↾ β)) fun γ => clsEq γ (α ∩ R ʻʻ β))) :=
  have h1 : (α ↿ R) ʻʻ β ≐ domCls (α ↿ R ↾ β) :=
    calc (α ↿ R) ʻʻ β
        ≐ domCls ((α ↿ R) ↾ β) := qclsEqSymm (qdomLimImg (α ↿ R) β)
      _ ≐ domCls (α ↿ R ↾ β) := QThm.mp (qrelEqSymm (qlimBothL α R β)) (qdomCongr _ _)
  qandI (QThm.mp (QThm.mp (qclsEqSymm h1) (qiffMpr (qdescEqL (q33_11 _) _))) (qiffMpr (q20_59 _ _)))
    (QThm.mp (q37_402 α R β) (QL.t3_26 _ _))

/-- The first and last members of ✱37·411. -/
theorem qlimDomImg [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (clsEq ((α ↿ R) ʻʻ β) (α ∩ R ʻʻ β)) :=
  have k := q37_411 α R β
  qclsEqTransI
      (qclsEqSymm (QThm.mp (QThm.mp (QThm.mp k (QL.t3_26 _ _)) (qiffMp (q20_59 _ _))) (qiffMp (qdescEqL (q33_11 _) _))))
    (QThm.mp (QThm.mp k (QL.t3_27 _ _)) (qiffMp (qdescEqL (q33_11 _) _)))

/-- ✱37·412 `⊢ . (R ↾ α)''β = R''(α ∩ β)`. PM's Dem., line by line. -/
theorem q37_412 [Reducibility S] (R : V a → V b → QF V) (α β : V b → QF V) :
    QThm S (clsEq ((R ↾ α) ʻʻ β) (R ʻʻ (α ∩ β))) :=
  show (R ↾ α) ʻʻ β ≐ R ʻʻ (α ∩ β) from
  calc (R ↾ α) ʻʻ β
      ≐ domCls ((R ↾ α) ↾ β) := qclsEqSymm (qdomLimImg (R ↾ α) β)
    _ ≐ domCls (R ↾ (α ∩ β)) := QThm.mp (q35_31 R α β) (qdomCongr _ _)            -- [✱35·31]
    _ ≐ R ʻʻ (α ∩ β) := qdomLimImg R (α ∩ β)

/-- ✱37·413 `⊢ . (R ⥏ α)''β = α ∩ R''(α ∩ β)`. PM's Dem., line by line; that R ⥏ α is α ↿ (R ↾ α) is ✱35·21, and
    ✱37·13 carries it to ( )''β. -/
theorem q37_413 [Reducibility S] (R : V a → V a → QF V) (α β : V a → QF V) :
    QThm S (clsEq ((R ⥏ α) ʻʻ β) (α ∩ R ʻʻ (α ∩ β))) :=
  show (R ⥏ α) ʻʻ β ≐ α ∩ R ʻʻ (α ∩ β) from
  calc (R ⥏ α) ʻʻ β
      ≐ (α ↿ (R ↾ α)) ʻʻ β := QThm.mp (qlimBothR α R α) (q37_13 _ _ β)
    _ ≐ α ∩ (R ↾ α) ʻʻ β := qlimDomImg α (R ↾ α) β
    _ ≐ α ∩ R ʻʻ (α ∩ β) := QThm.mp (q37_412 R α β) (qclsEqCongr (fun X => α ∩ X) _ _ (fun _ => by cls_expr))

/-- ✱37·42 `⊢ : R''β ⊂ α . ⊃ . (α ↿ R)''β = R''β` [✱37·411 . ✱22·621] -/
theorem q37_42 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (R ʻʻ β ⊂ α) (clsEq ((α ↿ R) ʻʻ β) (R ʻʻ β))) :=
  let H : QF V := R ʻʻ β ⊂ α
  show (α ↿ R) ʻʻ β ≐[H] R ʻʻ β from
  calc (α ↿ R) ʻʻ β
      ≐ α ∩ R ʻʻ β := qlimDomImg α R β
    _ ≐ R ʻʻ β ∩ α := q22_51 _ _
    _ ≐[H] R ʻʻ β := qiffMp (q22_621 _ _)                                         -- [✱22·621]

/-- ✱37·421 `⊢ : β ⊂ α . ⊃ . (R ↾ α)''β = R''β` [✱37·412 . ✱22·621] -/
theorem q37_421 [Reducibility S] (R : V a → V b → QF V) (α β : V b → QF V) :
    QThm S (imp (β ⊂ α) (clsEq ((R ↾ α) ʻʻ β) (R ʻʻ β))) :=
  let H : QF V := β ⊂ α
  show (R ↾ α) ʻʻ β ≐[H] R ʻʻ β from
  calc (R ↾ α) ʻʻ β
      ≐ R ʻʻ (α ∩ β) := q37_412 R α β                                             -- [✱37·412]
    _ ≐ R ʻʻ (β ∩ α) := QThm.mp (q22_51 _ _) (qclsEqCongr (fun X => R ʻʻ X) _ _ (fun _ => by cls_expr))
    _ ≐[H] R ʻʻ β := qsyl (qiffMp (q22_621 _ _)) (qclsEqCongr (fun X => R ʻʻ X) _ _ (fun _ => by cls_expr))

/-- `α = β . ⊃ : ∃!α . ≡ . ∃!β` -/
theorem qnonemptyCongr [Reducibility S] (α β : V a → QF V) : QThm S
    (imp (clsEq α β) (iff (clsNonempty α) (clsNonempty β))) :=
  qcls20_18 (fun α => clsNonempty α) (clsExpr_ext (.ex fun _ => .clsMem _)) α β

/-- ✱37·43 `⊢ :. β ⊂ ᗡ'R . ⊃ : ∃!R''β . ≡ . ∃!β`. PM's Dem., line by line. ✱33·24 has C'R in it and is stated for one
    type; its steps for D' and ᗡ' are used (`qdomNonempty`, `qcdomNonempty`), for a relation whose terms may be of two
    types. -/
theorem q37_43 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (descCls (ᗡ ʻ R) fun γ => β ⊂ γ) (iff (clsNonempty (R ʻʻ β)) (clsNonempty β))) :=
  let H : QF V := descCls (ᗡ ʻ R) fun γ => β ⊂ γ
  show QThm S (imp H (iff (clsNonempty (R ʻʻ β)) (clsNonempty β))) from
  calc clsNonempty (R ʻʻ β)
      ≡ descCls (𝐃 ʻ (R ↾ β)) (fun γ => clsNonempty γ) :=
        qiffSymm (qdescClsAt (q37_401 R β) (fun γ => clsNonempty γ) (clsExpr_ext (.ex fun _ => .clsMem _)))
    _ ≡ descCls (ᗡ ʻ (R ↾ β)) (fun γ => clsNonempty γ) := qiffTrans (qdomNonempty (R ↾ β))
        (qiffSymm (qcdomNonempty (R ↾ β)))
    _ ≡ clsNonempty (cdomCls (R ↾ β)) := qdescClsAt (q33_111 (R ↾ β)) (fun γ => clsNonempty γ)
        (clsExpr_ext (.ex fun _ => .clsMem _))
    _ ≡[H] clsNonempty β := qsyl (q35_65 R β) (qsyl (qiffMp (qdescEqL (q33_111 _) β)) (qnonemptyCongr _ _))  -- [✱35·65]

/-- ✱37·431 `⊢ :. α ⊂ D'R . ⊃ : ∃!R̆''α . ≡ . ∃!α` [Proof as in ✱37·43], with ✱37·4 and ✱35·62 for ✱37·401 and ✱35·65.
    -/
theorem q37_431 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) :
    QThm S (imp (descCls (𝐃 ʻ R) fun γ => α ⊂ γ) (iff (clsNonempty (R̆ ʻʻ α)) (clsNonempty α))) :=
  let H : QF V := descCls (𝐃 ʻ R) fun γ => α ⊂ γ
  show QThm S (imp H (iff (clsNonempty (R̆ ʻʻ α)) (clsNonempty α))) from
  calc clsNonempty (R̆ ʻʻ α)
      ≡ descCls (ᗡ ʻ (α ↿ R)) (fun γ => clsNonempty γ) :=
        qiffSymm (qdescClsAt (q37_4 α R) (fun γ => clsNonempty γ) (clsExpr_ext (.ex fun _ => .clsMem _)))
    _ ≡ descCls (𝐃 ʻ (α ↿ R)) (fun γ => clsNonempty γ) := qiffTrans (qcdomNonempty (α ↿ R))
        (qiffSymm (qdomNonempty (α ↿ R)))
    _ ≡ clsNonempty (domCls (α ↿ R)) := qdescClsAt (q33_11 (α ↿ R)) (fun γ => clsNonempty γ)
        (clsExpr_ext (.ex fun _ => .clsMem _))
    _ ≡[H] clsNonempty α := qsyl (q35_62 α R) (qsyl (qiffMp (qdescEqL (q33_11 _) α)) (qnonemptyCongr _ _))

/-- `(ιγ)(Φγ) = V . ⊃ . β ⊂ (ιγ)(Φγ)`, by ✱24·11. -/
theorem qsubsetOfUniv [Reducibility S] {Φ : (V a → QF V) → QF V} {φ : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (β : V a → QF V) : QThm S (imp (descCls Φ fun γ => clsEq γ 𝐕) (descCls Φ fun γ => β ⊂ γ)) :=
  qsyl (qsyl (qiffMp (qdescEqL h 𝐕))
      (qsyl (q22_55 φ 𝐕 β) (qsyl (QL.t3_27 _ _) (QThm.mp (qsubsetUniv β) (QL.t2_27 _ _)))))
    (qiffMpr (qdescClsAt h (fun γ => β ⊂ γ) (clsExpr_ext (.clsSubset_right β))))

/-- ✱37·44 `⊢ :. ᗡ'R = V . ⊃ : ∃!R''β . ≡ . ∃!β` [✱37·43 . ✱24·11] -/
theorem q37_44 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (descCls (ᗡ ʻ R) fun γ => clsEq γ 𝐕) (iff (clsNonempty (R ʻʻ β)) (clsNonempty β))) :=
  qsyl (qsubsetOfUniv (q33_111 R) β) (q37_43 R β)

/-- ✱37·441 `⊢ :. D'R = V . ⊃ : ∃!R̆''α . ≡ . ∃!α` [Proof as in ✱37·44], with ✱37·431. -/
theorem q37_441 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) :
    QThm S (imp (descCls (𝐃 ʻ R) fun γ => clsEq γ 𝐕) (iff (clsNonempty (R̆ ʻʻ α)) (clsNonempty α))) :=
  qsyl (qsubsetOfUniv (q33_11 R) α) (q37_431 R α)

/-- ✱33·431 at a class β that need not be given by a predicative function. -/
theorem qsubsetCdom [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (.all fun y => exists1 (R ʻ y)) (descCls (ᗡ ʻ R) fun γ => β ⊂ γ)) :=
  qsyl (q33_431 R) (qclsAllAtExt (fun β => descCls (ᗡ ʻ R) fun γ => β ⊂ γ)
    (clsExpr_ext (.ex fun θ => .and (.const _) (.clsSubset_left (pf θ)))) β)

/-- ✱37·45 `⊢ :. (y) . E!R'y . ⊃ : ∃!R''β . ≡ . ∃!β` [✱33·431 . ✱37·43] -/
theorem q37_45 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (.all fun y => exists1 (R ʻ y)) (iff (clsNonempty (R ʻʻ β)) (clsNonempty β))) :=
  qsyl (qsubsetCdom R β) (q37_43 R β)

/-- ✱37·451 `⊢ :. (x) . E!R̆'x . ⊃ : ∃!R̆''α . ≡ . ∃!α` [Proof as in ✱37·45], with ✱33·431 for R̆, ✱33·21 and ✱37·431.
    -/
theorem q37_451 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) :
    QThm S (imp (.all fun x => exists1 (R̆ ʻ x)) (iff (clsNonempty (R̆ ʻʻ α)) (clsNonempty α))) :=
  qsyl (qsyl (qsubsetCdom R̆ α) (qiffMpr (qdomByConv R (fun γ => α ⊂ γ) (clsExpr_ext (.clsSubset_right α)))))
      (q37_431 R α)

/-- ✱37·46 `⊢ : x ∈ R''α . ≡ . ∃!α ∩ R⃖'x` [✱37·1 . ✱32·181] -/
theorem q37_46 [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) (x : V a) :
    QThm S (iff (x ∈ R ʻʻ α) (descCls (R⃖ ʻ x) fun γ => clsNonempty (α ∩ γ))) :=
  calc (x ∈ R ʻʻ α)
      ≡ ex (fun y => QF.and (y ∈ α) (relHolds x R y)) := q37_1 R α x              -- [✱37·1]
    _ ≡ ex (fun y => QF.and (y ∈ α) (descCls (R⃖ ʻ x) fun γ => y ∈ γ)) := q10_11_281 fun y => qandCongrR _
        (qiffSymm (q32_181 R x y))                                                -- [✱32·181]
    _ ≡ descCls (R⃖ ʻ x) (fun γ => clsNonempty (α ∩ γ)) :=
        qiffTrans
            (q10_11_281 fun y => qiffTrans (qandCongrR _ (qdescClsAtCls (q32_131 R x) fun ψ => mem y ψ))
                (qiffSymm (q22_33 α _ y)))
          (qiffSymm (qdescClsAt (q32_131 R x) (fun γ => clsNonempty (α ∩ γ))
            (clsExpr_ext (.ex fun _ => .clsOf (fun _ => by cls_expr) fun _ => .const _))))

/-- The steps of ✱37·461 after ✱37·46, for any description of a class in the place of R⃖'x. -/
theorem qnmemImg [Reducibility S] {p : QF V} {Φ : (V b → QF V) → QF V} {φ : V b → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (α : V b → QF V) (k : QThm S (iff p (descCls Φ fun γ => clsNonempty (α ∩ γ)))) :
    QThm S (QF.and (iff (.neg p) (descCls Φ fun γ => clsEq (α ∩ γ) Λ))
      (iff (descCls Φ fun γ => clsEq (α ∩ γ) Λ) (descCls Φ fun γ => γ ⊂ −α))) :=
  have a1 : QThm S (iff (.neg p) (clsEq (α ∩ φ) Λ)) :=
    qiffTrans (qiffNeg (qiffTrans k (qdescClsAt h (fun γ => clsNonempty (α ∩ γ))
      (clsExpr_ext (.ex fun _ => .clsOf (fun _ => by cls_expr) fun _ => .const _))))) (q24_51 _)
  have a2 : QThm S (iff (clsEq (α ∩ φ) Λ) (φ ⊂ −α)) :=
    qiffTrans (QThm.mp (q22_51 α φ) (qclsEqL _ _ Λ)) (qiffSymm (q24_311 φ α))
  have b1 := qdescInterRNullAt h α
  have b2 := qdescClsAt h (fun γ => γ ⊂ −α) (clsExpr_ext (.clsSubset_left (−α)))
  qandI (qiffTrans a1 (qiffSymm b1)) (qiffTrans b1 (qiffTrans a2 (qiffSymm b2)))

/-- ✱37·461 `⊢ : x ∼∈ R''α . ≡ . α ∩ R⃖'x = Λ . ≡ . R⃖'x ⊂ −α` [✱37·46 . ✱24·311], with ✱24·51 for the denial of ∃!. -/
theorem q37_461 [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) (x : V a) :
    QThm S (QF.and (iff (nmem x (R ʻʻ α)) (descCls (R⃖ ʻ x) fun γ => clsEq (α ∩ γ) Λ))
      (iff (descCls (R⃖ ʻ x) fun γ => clsEq (α ∩ γ) Λ) (descCls (R⃖ ʻ x) fun γ => γ ⊂ −α))) :=
  qnmemImg (q32_131 R x) α (q37_46 R α x)

/-- f{(R̆)⃖'x} . ≡ . f(R⃗'x), f extensional: ✱32·241. -/
theorem qrelataConv [Reducibility S] (R : V a → V b → QF V) (x : V b) (G : (V a → QF V) → QF V) :
    QThm S (iff (descCls (R̆⃖ ʻ x) G) (descCls (R⃗ ʻ x) G)) :=
  have e : QThm S (relCIEq R̆⃖ R⃗) := QThm.mp (q32_241 R) (qiffMp (qdescCIEq (fun _ => qgsAt R̆) fun _ => qsgAt R))
  QThm.mp e (Sym.s21_18 relCIEquiv_equiv (relCIExt_descFun x G) _ _)

/-- ✱37·462 `⊢ : x ∼∈ R̆''α . ≡ . α ∩ R⃗'x = Λ . ≡ . R⃗'x ⊂ −α` [✱37·461 . ✱32·241] -/
theorem q37_462 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (x : V b) :
    QThm S (QF.and (iff (nmem x (R̆ ʻʻ α)) (descCls (R⃗ ʻ x) fun γ => clsEq (α ∩ γ) Λ))
      (iff (descCls (R⃗ ʻ x) fun γ => clsEq (α ∩ γ) Λ) (descCls (R⃗ ʻ x) fun γ => γ ⊂ −α))) :=
  have e1 := qrelataConv R x (fun γ => clsEq (α ∩ γ) Λ)
  have e2 := qrelataConv R x (fun γ => γ ⊂ −α)
  have k := q37_461 R̆ α x
  qandI (qiffTrans (QThm.mp k (QL.t3_26 _ _)) e1) (qiffTrans (qiffSymm e1) (qiffTrans (QThm.mp k (QL.t3_27 _ _)) e2))

/-- ✱37·47 `⊢ : ∃!α . ≡ . ∃!R'''α . ≡ . ∃!R̆'''α`, α a class of classes. PM's Dem., line by line. ✱37·45 is for a
    relation between terms; its analogue `Kind.s37_45` is used for R_∈. -/
theorem q37_47 [Reducibility S] (R : V a → V a → QF V) (α : (V a → QF V) → QF V) :
    QThm S (QF.and (iff (clsClsNonempty α) (clsClsNonempty (R ʻʻʻ α)))
      (iff (clsClsNonempty (R ʻʻʻ α)) (clsClsNonempty (R̆ ʻʻʻ α)))) :=
  have h1 : ∀ R : V a → V a → QF V, QThm S (iff (clsClsNonempty (R ʻʻʻ α)) (clsClsNonempty α)) := fun R =>
    QThm.mp (q10_11 fun θ => q37_111 R (pf θ))
      (Kind.s37_45 Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCC R₍∈₎ α)         -- ✱37·45·111 (1)
  qandI (qiffSymm (h1 R)) (qiffTrans (h1 R) (qiffSymm (h1 R̆)))                    -- (1).(2)

/-- ✱37·5 `⊢ : (β) . P''β = Q'β . ⊃ . (κ) . P'''κ = Q''κ`. PM's Dem., line by line. For ✱37·13 its analogue
    `Kind.s37_13` is used, for relations between classes. Q is any Lean function of two classes, as in ✱37·12. -/
theorem q37_5 [Reducibility S] (P : V a → V b → QF V) (Q : (V a → QF V) → (V b → QF V) → QF V) :
    QThm S (imp (clsAll fun β => descCls (Q ʻ β) fun γ => clsEq (P ʻʻ β) γ)
        (clsClsAll fun κ => clsClsEq (P ʻʻʻ κ) (Q ʻʻ κ))) :=
  qsyl (qiffMp (q37_12 P Q))                                                      -- ✱37·12
    (q10_11_21 fun _ => Kind.s37_13 Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCC P₍∈₎ Q _)  -- [✱37·13]

/-- ✱37·501 `⊢ . β ∩ ᗡ'R ⊂ R̆''R''β`. PM's Dem., line by line. -/
theorem q37_501 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (descCls (ᗡ ʻ R) fun δ => β ∩ δ ⊂ R̆ ʻʻ R ʻʻ β) :=
  have h1 : ∀ y, QThm S (imp (y ∈ β) (imp (descCls (ᗡ ʻ R) fun δ => y ∈ δ) (y ∈ R̆ ʻʻ R ʻʻ β))) := fun y =>
    calc (y ∈ β)
        ⊃ fimp (fun x => relHolds x R y) (fun x => x ∈ R ʻʻ β) :=
          q10_11_21 fun x => QThm.mp
              (qsyl (q10_24 (fun y => QF.and (y ∈ β) (relHolds x R y)) y) (qiffMpr (q37_1 R β x)))
            (QL.t3_3 _ _ _)                                                       -- [✱10·21·24.✱37·1]
      _ ⊃ fimp (fun x => relHolds x R y) (fun x => QF.and (relHolds x R y) (x ∈ R ʻʻ β)) :=
          q10_11_27 fun _ => qiffMp (QL.t4_7 _ _)                                 -- [✱4·7]
      _ ⊃ imp (ex fun x => relHolds x R y) (ex fun x => QF.and (relHolds x R y) (x ∈ R ʻʻ β)) := q10_28 _ _  -- [✱10·28]
      _ ⊃ imp (descCls (ᗡ ʻ R) fun δ => y ∈ δ) (y ∈ R̆ ʻʻ R ʻʻ β) :=
          qiffMpr (qimpIffCongr (q33_131 R y) (qiffTrans (q37_105 R (R ʻʻ β) y) (q10_11_281 fun _ => QL.t4_3 _ _)))
  QThm.mp (q10_11 fun y => qsyl (qiffMp (qiffTrans (q22_33 β (cdomCls R) y) (qandCongrR _ (qiffSymm (qcdomMemAt R y)))))
      (QThm.mp (h1 y) (QL.t3_31 _ _ _)))
    (qiffMpr (qdescClsAt (q33_111 R) (fun δ => β ∩ δ ⊂ R̆ ʻʻ R ʻʻ β)
      (clsExpr_ext (.all fun _ => .imp (.clsOf (fun _ => by cls_expr) fun _ => .const _) (.const _)))))

/-- ✱37·502 `⊢ . α ∩ D'R ⊂ R''R̆''α` [Similar proof]: the lines of ✱37·501, with ✱33·13 for ✱33·131 and with ✱37·1 and
    ✱37·105 exchanged. -/
theorem q37_502 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) :
    QThm S (descCls (𝐃 ʻ R) fun δ => α ∩ δ ⊂ R ʻʻ R̆ ʻʻ α) :=
  have h1 : ∀ x, QThm S (imp (x ∈ α) (imp (descCls (𝐃 ʻ R) fun δ => x ∈ δ) (x ∈ R ʻʻ R̆ ʻʻ α))) := fun x =>
    calc (x ∈ α)
        ⊃ fimp (fun y => relHolds x R y) (fun y => y ∈ R̆ ʻʻ α) :=
          q10_11_21 fun y => QThm.mp
              (qsyl (q10_24 (fun x => QF.and (x ∈ α) (relHolds x R y)) x) (qiffMpr (q37_105 R α y)))
            (QL.t3_3 _ _ _)                                                       -- [✱10·21·24.✱37·105]
      _ ⊃ fimp (fun y => relHolds x R y) (fun y => QF.and (relHolds x R y) (y ∈ R̆ ʻʻ α)) :=
          q10_11_27 fun _ => qiffMp (QL.t4_7 _ _)                                 -- [✱4·7]
      _ ⊃ imp (ex fun y => relHolds x R y) (ex fun y => QF.and (relHolds x R y) (y ∈ R̆ ʻʻ α)) := q10_28 _ _
      _ ⊃ imp (descCls (𝐃 ʻ R) fun δ => x ∈ δ) (x ∈ R ʻʻ R̆ ʻʻ α) :=
          qiffMpr (qimpIffCongr (q33_13 R x) (qiffTrans (q37_1 R (R̆ ʻʻ α) x) (q10_11_281 fun _ => QL.t4_3 _ _)))
  QThm.mp (q10_11 fun x => qsyl (qiffMp (qiffTrans (q22_33 α (domCls R) x) (qandCongrR _ (qiffSymm (qdomMemAt R x)))))
      (QThm.mp (h1 x) (QL.t3_31 _ _ _)))
    (qiffMpr (qdescClsAt (q33_11 R) (fun δ => α ∩ δ ⊂ R ʻʻ R̆ ʻʻ α)
      (clsExpr_ext (.all fun _ => .imp (.clsOf (fun _ => by cls_expr) fun _ => .const _) (.const _)))))

/-- β ⊂ (ιγ)(Φγ) . ≡ . β ⊂ μ from β ∩ (ιγ)(Φγ) ⊂ μ and μ ⊂ (ιγ)(Φγ): (1) and (2) of ✱37·51's Dem. -/
theorem qsubsetBetween [Reducibility S] {Φ : (V a → QF V) → QF V} {φ : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    {β M : V a → QF V} (h1 : QThm S (descCls Φ fun δ => β ∩ δ ⊂ M)) (h2 : QThm S (descCls Φ fun γ => M ⊂ γ)) :
    QThm S (iff (descCls Φ fun γ => β ⊂ γ) (β ⊂ M)) :=
  have p := qdescClsAt h (fun γ => β ⊂ γ) (clsExpr_ext (.clsSubset_right β))
  have k1 : QThm S (β ∩ φ ⊂ M) := QThm.mp h1 (qiffMp (qdescClsAt h (fun δ => β ∩ δ ⊂ M)
    (clsExpr_ext (.all fun _ => .imp (.clsOf (fun _ => by cls_expr) fun _ => .const _) (.const _)))))
  have k2 : QThm S (M ⊂ φ) := QThm.mp h2 (qiffMp (qdescClsAt h (fun γ => M ⊂ γ) (clsExpr_ext (.clsSubset_right M))))
  qiffI (qsyl (qiffMp p)
      (qsyl (qiffMp (q22_621 β φ)) (qsyl (q22_54 _ _ M) (qsyl (QL.t3_26 _ _) (QThm.mp k1 (QL.t2_27 _ _))))))
    (qsyl (qsyl (QThm.mp k2 (QL.t3_21 _ _)) (q22_44 β M φ)) (qiffMpr p))

/-- ✱37·51 `⊢ : β ⊂ ᗡ'R . ≡ . β ⊂ R̆''R''β`. PM's Dem., line by line. -/
theorem q37_51 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (iff (descCls (ᗡ ʻ R) fun γ => β ⊂ γ) (β ⊂ R̆ ʻʻ R ʻʻ β)) :=
  qsubsetBetween (q33_111 R) (q37_501 R β) (q37_16 R (R ʻʻ β))

/-- ✱37·52 `⊢ : α ⊂ D'R . ≡ . α ⊂ R''R̆''α` [Similar proof]: the lines of ✱37·51, with ✱37·502 and ✱37·15. -/
theorem q37_52 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) :
    QThm S (iff (descCls (𝐃 ʻ R) fun γ => α ⊂ γ) (α ⊂ R ʻʻ R̆ ʻʻ α)) :=
  qsubsetBetween (q33_11 R) (q37_502 R α) (q37_15 R (R̆ ʻʻ α))

/-! ## ✱37·6 to ✱37·69: the hypothesis E!!R''β -/

/-- Under E!!R''β: from E!R'y . ⊃ : py . ≡ . qy to y ∈ β . py . ≡ . y ∈ β . qy (✱37·104 and ✱5·32). -/
theorem qimgExistsAt {R : V a → V b → QF V} {β : V b → QF V} {p q : V b → QF V}
    (k : ∀ y : V b, QThm S (imp (exists1 (R ʻ y)) (iff (p y) (q y)))) (y : V b) :
    QThm S (imp (E‼ R ʻʻ β) (iff (QF.and (y ∈ β) (p y)) (QF.and (y ∈ β) (q y)))) :=
  calc (E‼ R ʻʻ β)
      ⊃ fimp (fun y => y ∈ β) (fun y : V b => exists1 (R ʻ y)) := qiffMp (q37_104 R β)
    _ ⊃ imp (y ∈ β) (exists1 (R ʻ y)) := q10_1 (fun y : V b => imp (y ∈ β) (exists1 (R ʻ y))) y
    _ ⊃ imp (y ∈ β) (iff (p y) (q y)) := QThm.mp (k y) (QL.t2_05 _ _ _)
    _ ⊃ iff (QF.and (y ∈ β) (p y)) (QF.and (y ∈ β) (q y)) := qiffMp (QL.t5_32 _ _ _)

/-- ✱37·6 `⊢ : E!!R''β . ⊃ . R''β = x̂{(∃y) . y ∈ β . x = R'y}`. PM's Dem., line by line. -/
theorem q37_6 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (E‼ R ʻʻ β) (clsEq (R ʻʻ β) fun x => ex fun y => QF.and (y ∈ β) (desc (R ʻ y) fun z => ident x z))) :=
  let H : QF V := E‼ R ʻʻ β
  qsyl (q10_11_21 fun x =>
    show QThm S (imp H (iff (x ∈ R ʻʻ β) (ex fun y => QF.and (y ∈ β) (desc (R ʻ y) fun z => ident x z)))) from
    qimpIffSymm (
    calc ex (fun y => QF.and (y ∈ β) (desc (R ʻ y) fun z => ident x z))
        ≡[H] ex (fun y => QF.and (y ∈ β) (relHolds x R y)) := Kind.qimpEx fun y => qimgExistsAt (fun y => q30_4 R x y) y
      _ ≡ (x ∈ R ʻʻ β) := qiffSymm (q37_1 R β x))) (qiffMpr (q20_33 _ _))         -- [✱37·1.✱20·33]

/-- ✱37·601 `⊢ : (x) . E!R'x . ⊃ . R''V = x̂{(∃y) . x = R'y}`. PM's Dem., line by line. -/
theorem q37_601 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (imp (.all fun x => exists1 (R ʻ x))
        (clsEq (R ʻʻ 𝐕) fun x => ex fun y => desc (R ʻ y) fun z => ident x z)) :=
  have h1 : QThm S (imp (.all fun x => exists1 (R ʻ x))
      (clsEq (R ʻʻ 𝐕) fun x => ex fun y => QF.and (y ∈ 𝐕) (desc (R ʻ y) fun z => ident x z))) :=
    calc .all (fun x => exists1 (R ʻ x))
        ⊃ fimp (fun x => x ∈ 𝐕) (fun x => exists1 (R ʻ x)) := q10_11_27 fun _ => QL.t2_02 _ _  -- [✱10·27.✱2·02]
      _ ⊃ (E‼ R ʻʻ 𝐕) := qiffMpr (q37_104 R 𝐕)                                    -- [✱37·104]
      _ ⊃ clsEq (R ʻʻ 𝐕) (fun x => ex fun y => QF.and (y ∈ 𝐕) (desc (R ʻ y) fun z => ident x z)) := q37_6 R 𝐕
  have k : ∀ y : V b, QThm S (y ∈ (𝐕 : V b → QF V)) := fun y => QThm.mp q24_104
      (q10_1 (fun y => y ∈ (𝐕 : V b → QF V)) y)
  have h2 : QThm S (clsEq (fun x => ex fun y => QF.and (y ∈ 𝐕) (desc (R ʻ y) fun z => ident x z))
      fun x => ex fun y => desc (R ʻ y) fun z => ident x z) :=
    qclsEqOf fun _ => q10_11_281 fun y => qiffTrans (QL.t4_3 _ _) (qiffSymm (QThm.mp (k y) (QL.t4_73 _ _)))
  qsyl (qsyl h1 (QThm.mp h2 (QL.t3_21 _ _))) (q20_22 _ _ _)

/-- The first three lines of ✱37·63's Dem. -/
theorem qimgImp [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) (ψ : V a → QF V) :
    QThm S (iff (fimp (fun x => x ∈ R ʻʻ α) ψ) (fimp (fun y => y ∈ α) fun y => fimp (fun x => relHolds x R y) ψ)) :=
  calc fimp (fun x => x ∈ R ʻʻ α) ψ
      ≡ fimp (fun x => ex fun y => QF.and (y ∈ α) (relHolds x R y)) ψ :=
        q10_11_271 fun x => QThm.mp (q37_1 R α x) (QL.t4_84 _ _ _)
    _ ≡ fimp2 (fun x y => QF.and (y ∈ α) (relHolds x R y)) (fun x _ => ψ x) := q10_11_271 fun _ => qiffSymm (q10_23 _ _)
    _ ≡ fimp (fun y => y ∈ α) (fun y => fimp (fun x => relHolds x R y) ψ) :=
        qiffTrans (q11_2 _) (q11_62 (fun y => y ∈ α) (fun y x => relHolds x R y) fun _ x => ψ x)

/-- (2) of the Dem.s of ✱37·61 and ✱37·63, under y ∈ α: `E!!R''α . ⊃ :. y ∈ α . ⊃_y : xRy . ⊃_x . ψx :. ≡ : y ∈ α .
    ⊃_y . ψ(R'y)`. The equivalence of ✱30·33 is taken under y ∈ α by ✱5·74. -/
theorem qimgExistsImp [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) (ψ : V a → QF V) :
    QThm S (imp (E‼ R ʻʻ α) (iff (fimp (fun y => y ∈ α) fun y => fimp (fun x => relHolds x R y) ψ)
      (fimp (fun y => y ∈ α) fun y => desc (R ʻ y) ψ))) :=
  Kind.qimpAll fun y =>
    calc (E‼ R ʻʻ α)
        ⊃ imp (y ∈ α) (exists1 (R ʻ y)) := qsyl (qiffMp (q37_104 R α))
            (q10_1 (fun y => imp (y ∈ α) (exists1 (R ʻ y))) y)
      _ ⊃ imp (y ∈ α) (iff (fimp (fun x => relHolds x R y) ψ) (desc (R ʻ y) ψ)) :=
          QThm.mp (qimpIffSymm (qsyl (q30_33 R y ψ) (QL.t4_22 _ _ _))) (QL.t2_05 _ _ _)
      _ ⊃ iff (imp (y ∈ α) (fimp (fun x => relHolds x R y) ψ)) (imp (y ∈ α) (desc (R ʻ y) ψ)) := qiffMp (QL.t5_74 _ _ _)

/-- ✱37·61 `⊢ :: E!!R''β . ⊃ :. R''β ⊂ α . ≡ : y ∈ β . ⊃_y . R'y ∈ α`. PM's Dem., line by line. -/
theorem q37_61 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (β : V b → QF V) :
    QThm S (imp (E‼ R ʻʻ β) (iff (R ʻʻ β ⊂ α) (fimp (fun y => y ∈ β) fun y => desc (R ʻ y) fun z => z ∈ α))) :=
  have h1 : QThm S (iff (R ʻʻ β ⊂ α) (fimp (fun y => y ∈ β) fun y => fimp (fun x => relHolds x R y) fun x => x ∈ α)) :=
    calc (R ʻʻ β ⊂ α)
        ≡ fimp2 (fun x y => QF.and (y ∈ β) (relHolds x R y)) (fun x _ => x ∈ α) := q37_17 R β α  -- [✱37·17]
      _ ≡ fimp (fun y => y ∈ β) (fun y => fimp (fun x => relHolds x R y) fun x => x ∈ α) :=
          qiffTrans (q11_2 _) (q11_62 (fun y => y ∈ β) (fun y x => relHolds x R y) fun _ x => x ∈ α)  -- [✱11·2·62]
  qimpIffTransL h1 (qimgExistsImp R β fun x => x ∈ α)

/-- ✱37·62 `⊢ : E!R'y . y ∈ α . ⊃ . R'y ∈ R''α`. PM's Dem., line by line. -/
theorem q37_62 [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) (y : V b) :
    QThm S (imp (QF.and (exists1 (R ʻ y)) (y ∈ α)) (desc (R ʻ y) fun z => z ∈ R ʻʻ α)) :=
  have h1 : QThm S (imp (exists1 (R ʻ y)) (iff (desc (R ʻ y) fun z => z ∈ R ʻʻ α)
      (fimp (fun x => relHolds x R y) fun x => x ∈ R ʻʻ α))) := qsyl (q30_33 R y fun z => z ∈ R ʻʻ α) (QL.t4_22 _ _ _)
  have h2 : ∀ x, QThm S (imp (y ∈ α) (imp (relHolds x R y) (x ∈ R ʻʻ α))) := fun x =>
    qsyl (QL.t3_2 _ _) (QThm.mp (qsyl (q10_24 (fun y => QF.and (y ∈ α) (relHolds x R y)) y) (qiffMpr (q37_1 R α x)))
      (QL.t2_05 _ _ _))
  have h3 : QThm S (imp (y ∈ α) (fimp (fun x => relHolds x R y) fun x => x ∈ R ʻʻ α)) := q10_11_21 h2
  qimpMpH (qsyl (QL.t3_27 _ _) h3) (qsyl (QL.t3_26 _ _) (qsyl h1 (QL.t3_27 _ _)))

/-- ✱37·63 `⊢ :: E!!R''α . ⊃ :. x ∈ R''α . ⊃_x . ψx : ≡ : y ∈ α . ⊃_y . ψ(R'y)`. PM's Dem., line by line. -/
theorem q37_63 [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) (ψ : V a → QF V) :
    QThm S (imp (E‼ R ʻʻ α) (iff (fimp (fun x => x ∈ R ʻʻ α) ψ) (fimp (fun y => y ∈ α) fun y => desc (R ʻ y) ψ))) :=
  qimpIffTransL (qimgImp R α ψ) (qimgExistsImp R α ψ)

/-- ✱37·64 `⊢ :. E!!R''α . ⊃ : (∃y) . y ∈ α . ψ(R'y) . ≡ . (∃x) . x ∈ R''α . ψx`. PM's Dem., line by line. -/
theorem q37_64 [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) (ψ : V a → QF V) :
    QThm S (imp (E‼ R ʻʻ α)
        (iff (ex fun y => QF.and (y ∈ α) (desc (R ʻ y) ψ)) (ex fun x => QF.and (x ∈ R ʻʻ α) (ψ x)))) :=
  let H : QF V := E‼ R ʻʻ α
  have h1 : ∀ y, QThm S (imp H (iff (QF.and (y ∈ α) (desc (R ʻ y) ψ))
      (QF.and (y ∈ α) (ex fun x => QF.and (relHolds x R y) (ψ x))))) := fun y =>
    qimgExistsAt (fun y => qsyl (q30_33 R y ψ) (QL.t3_26 _ _)) y
  show QThm S (imp H (iff (ex fun y => QF.and (y ∈ α) (desc (R ʻ y) ψ)) (ex fun x => QF.and (x ∈ R ʻʻ α) (ψ x)))) from
  calc ex (fun y => QF.and (y ∈ α) (desc (R ʻ y) ψ))
      ≡[H] ex (fun y => QF.and (y ∈ α) (ex fun x => QF.and (relHolds x R y) (ψ x))) := Kind.qimpEx h1
    _ ≡ ex (fun x => QF.and (ex fun y => QF.and (y ∈ α) (relHolds x R y)) (ψ x)) :=
        qiffTrans (q10_11_281 fun _ => qandCongrR _ (q10_11_281 fun _ => QL.t4_3 _ _))
          (Kind.qexSwap (fun y => y ∈ α) ψ fun x y => relHolds x R y)             -- [✱10·281]
    _ ≡ ex (fun x => QF.and (x ∈ R ʻʻ α) (ψ x)) := q10_11_281 fun x => qandCongrL _ (qiffSymm (q37_1 R α x))

/-- The step "[✱13·194]" of ✱37·65's Dem.: beside xRy and z = x, zRy is dropped (✱13·194·193). -/
theorem qdropSame [Reducibility S] (φ : V a → QF V) (p q : QF V) (x z : V a) :
    QThm S (iff (QF.and (QF.and (QF.and (QF.and p (φ z)) q) (φ x)) (ident z x))
        (QF.and (QF.and (QF.and p q) (φ x)) (ident z x))) :=
  have k : QThm S (iff (QF.and (QF.and (φ z) (φ x)) (ident z x)) (QF.and (φ x) (ident z x))) :=
    qiffTrans (qiffSymm (q13_194 φ z x)) (q13_193 φ z x)
  calc QF.and (QF.and (QF.and (QF.and p (φ z)) q) (φ x)) (ident z x)
      ≡ QF.and (QF.and p q) (QF.and (QF.and (φ z) (φ x)) (ident z x)) :=
        qiffTrans (qandCongrL _ (qiffTrans (qandCongrL _ (qandSwapR p (φ z) q)) (QL.t4_32 _ _ _))) (QL.t4_32 _ _ _)
    _ ≡ QF.and (QF.and p q) (QF.and (φ x) (ident z x)) := qandCongrR _ k
    _ ≡ QF.and (QF.and (QF.and p q) (φ x)) (ident z x) := qiffSymm (QL.t4_32 _ _ _)

/-- ✱37·65 `⊢ : E!!R''β . α ⊂ R''β . ⊃ . α = R''(R̆''α ∩ β)`. PM's Dem., line by line; for "✱11·55" ✱10·35 is
    used twice. -/
theorem q37_65 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (β : V b → QF V) :
    QThm S (imp (QF.and (E‼ R ʻʻ β) (α ⊂ R ʻʻ β)) (clsEq α (R ʻʻ (R̆ ʻʻ α ∩ β)))) :=
  let H : QF V := QF.and (E‼ R ʻʻ β) (α ⊂ R ʻʻ β)
  let K : V a → V b → V a → QF V := fun x y z => QF.and (QF.and (QF.and (z ∈ α) (relHolds z R y)) (y ∈ β))
      (relHolds x R y)
  have h1 : ∀ x y z, QThm S (imp H (imp (y ∈ β) (imp (QF.and (relHolds z R y) (relHolds x R y)) (ident z x)))) :=
      fun x y z =>
    have u : QThm S (imp (exists1 (R ʻ y)) (imp (QF.and (relHolds z R y) (relHolds x R y)) (ident z x))) :=
      qsyl (qsyl (qiffMp (q30_21 R y)) (QL.t3_27 _ _))
        (q11_1 (fun x z => imp (QF.and (relHolds x R y) (relHolds z R y)) (ident x z)) z x)
    qsyl (QL.t3_26 _ _) (qsyl (qiffMp (q37_104 R β)) (qsyl (q10_1 (fun y : V b => imp (y ∈ β) (exists1 (R ʻ y))) y)
      (QThm.mp u (QL.t2_05 _ _ _))))                                              -- (1)
  have h1' : ∀ x y z, QThm S (imp H (iff (K x y z) (QF.and (K x y z) (ident z x)))) := fun x y z =>
    qsyl (QThm.mp
        (qimpMpH (qsyl (QL.t3_27 _ _) (qcomp (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (QL.t3_27 _ _)))
        (qimpMpH (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qsyl (QL.t3_26 _ _) (h1 x y z))))
            (QL.t3_3 _ _ _))
      (qiffMp (QL.t4_71 _ _))
  qclsEqIH fun x => qimpIffSymm (
    show QThm S (imp H (iff (x ∈ R ʻʻ (R̆ ʻʻ α ∩ β)) (x ∈ α))) from
    calc (x ∈ R ʻʻ (R̆ ʻʻ α ∩ β))
        ≡ ex (fun y => QF.and (y ∈ R̆ ʻʻ α ∩ β) (relHolds x R y)) := q37_1 R _ x  -- [✱37·1]
      _ ≡ ex2 (fun y z => K x y z) := q10_11_281 fun y =>
          qiffTrans (qandCongrL _ (qiffTrans (q22_33 _ β y) (qandCongrL _ (q37_105 R α y))))
            (qiffTrans (qandCongrL _ (qiffSymm (qex_and_perm _ _))) (qiffSymm (qex_and_perm _ _)))  -- [✱37·105]
      _ ≡[H] ex2 (fun y z => QF.and (K x y z) (ident z x)) := Kind.qimpEx fun y => Kind.qimpEx fun z => h1' x y z
      _ ≡ ex2 (fun y z => QF.and (QF.and (QF.and (z ∈ α) (y ∈ β)) (relHolds x R y)) (ident z x)) :=
          q10_11_281 fun y => q10_11_281 fun z => qdropSame (fun x => relHolds x R y) (z ∈ α) (y ∈ β) x z
      _ ≡ ex (fun y => QF.and (QF.and (x ∈ α) (y ∈ β)) (relHolds x R y)) := q10_11_281 fun y =>
          qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _)
              (q13_195 (fun z => QF.and (QF.and (z ∈ α) (y ∈ β)) (relHolds x R y)) x)  -- [✱13·195]
      _ ≡ QF.and (x ∈ α) (x ∈ R ʻʻ β) := qiffTrans (q10_11_281 fun _ => QL.t4_32 _ _ _)
          (qiffTrans (q10_35 _ _) (qandCongrR _ (qiffSymm (q37_1 R β x))))        -- [✱10·35.✱37·1]
      _ ≡[H] (x ∈ α) := qimpIffSymm (qsyl (QL.t3_27 _ _) (qsyl (q10_1 (fun x => imp (x ∈ α) (x ∈ R ʻʻ β)) x)
          (qiffMp (QL.t4_71 _ _)))))                                              -- [✱4·71]

/-- ✱37·66 `⊢ :. E!!R''β . ⊃ : α ⊂ R''β . ≡ . (∃γ) . γ ⊂ β . α = R''γ`. PM's Dem., line by line. "✱13·195" is here the
    step from a class to (∃γ), for a class that need not be given by a predicative function (`qclsExOf`); R̆''α ∩ β ⊂
    β is ✱22·43 with ✱22·51, since ✱22·43 has the first factor; and "✱13·13" is ✱22·54. -/
theorem q37_66 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (β : V b → QF V) :
    QThm S (imp (E‼ R ʻʻ β) (iff (α ⊂ R ʻʻ β) (clsEx fun γ => QF.and (γ ⊂ β) (clsEq α (R ʻʻ γ))))) :=
  let G : (V b → QF V) → QF V := fun γ => QF.and (γ ⊂ β) (clsEq α (R ʻʻ γ))
  have hG : ClsExpr G := .and (.clsSubset_left β) (.clsEq_of α fun _ => by cls_expr)
  have s : QThm S (R̆ ʻʻ α ∩ β ⊂ β) := QThm.mp (q22_43 β (R̆ ʻʻ α)) (qiffMp (QThm.mp (q22_51 _ _) (q22_54 _ _ β)))
  have h1 : QThm S (imp (E‼ R ʻʻ β) (imp (α ⊂ R ʻʻ β) (clsEx G))) :=
    QThm.mp (qsyl (qsyl (q37_65 R α β) (QThm.mp s (QL.t3_2 _ _))) (qclsExOf hG (R̆ ʻʻ α ∩ β))) (QL.t3_3 _ _ _)  -- (1)
  have h2 : ∀ γ : V b → QF V, QThm S (imp (G γ) (α ⊂ R ʻʻ β)) := fun γ =>
    qimpMpH (qsyl (QL.t3_26 _ _) (q37_2 R γ β)) (qsyl (QL.t3_27 _ _) (qsyl (q22_54 α (R ʻʻ γ) (R ʻʻ β)) (QL.t3_27 _ _)))
  qcomp h1 (QThm.mp (QThm.mp (q10_11 fun θ => h2 (pf θ)) (qiffMp (q10_23 _ _))) (QL.t2_02 _ _))  -- (1).(2)

/-- `(ιx)(φx) = (ιx)(ψx) . ⊃ : a = (ιx)(φx) . ≡ . a = (ιx)(ψx)`: ✱14·142, with ✱14·131 for the converse. -/
theorem qdescEqAt [Reducibility S] (φ ψ : V a → QF V) (u : V a) :
    QThm S (imp (desc2 φ ψ fun b c => ident b c) (iff (desc φ fun z => ident u z) (desc ψ fun z => ident u z))) :=
  qcomp (QThm.mp (QThm.mp (q14_142 φ ψ u) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _))
    (qsyl (qiffMp (q14_131 φ ψ)) (QThm.mp (QThm.mp (q14_142 ψ φ u) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)))

/-- `z ∈ γ . ⊃_z . (ιx)φ(x, z) = (ιx)ψ(x, z) : ⊃ . x̂{(∃z) . z ∈ γ . x = (ιx)φ(x, z)} = x̂{(∃z) . z ∈ γ . x = (ιx)ψ(x,
    z)}`: the step "[(1)]" in ✱37·67 and "[(2)]" in ✱37·68. -/
theorem qclsOfDescEq [Reducibility S] (γ : V b → QF V) (φ ψ : V b → V a → QF V) :
    QThm S (imp (fimp (fun z => z ∈ γ) fun z => desc2 (φ z) (ψ z) fun u v => ident u v)
      (clsEq (fun x => ex fun z => QF.and (z ∈ γ) (desc (φ z) fun u => ident x u))
        fun x => ex fun z => QF.and (z ∈ γ) (desc (ψ z) fun u => ident x u))) :=
  qsyl (q10_11_21 fun x => Kind.qimpEx fun z =>
      qsyl (qsyl (q10_1 (fun z => imp (z ∈ γ) (desc2 (φ z) (ψ z) fun u v => ident u v)) z)
        (QThm.mp (qdescEqAt (φ z) (ψ z) x) (QL.t2_05 _ _ _))) (qiffMp (QL.t5_32 _ _ _)))
    (qiffMp (q20_15 _ _))

/-- ✱37·67 `⊢ :. z ∈ γ . ⊃_z . E!R'S'z : ⊃ . R''S''γ = x̂{(∃z) . z ∈ γ . x = R'S'z}`. PM's Dem., line by line. -/
theorem q37_67 [Reducibility S] (R : V a → V b → QF V) (S' : V b → V c → QF V) (γ : V c → QF V) :
    QThm S (imp (fimp (fun z => z ∈ γ) fun z => exists1 (R ʻ S' ʻ z))
      (clsEq (R ʻʻ S' ʻʻ γ) fun x => ex fun z => QF.and (z ∈ γ) (desc (R ʻ S' ʻ z) fun u => ident x u))) :=
  let H : QF V := fimp (fun z => z ∈ γ) fun z => exists1 (R ʻ S' ʻ z)
  have h1 : QThm S (imp H (fimp (fun z => z ∈ γ) fun z => desc2 ((R ❘ S') ʻ z) (R ʻ S' ʻ z) fun u v => ident u v)) :=
    q10_11_27 fun z => QThm.mp (qsyl (q34_41 R S' z) (qiffMp (q14_131 _ _))) (QL.t2_05 _ _ _)  -- ✱34·41 (1)
  have h2 : QThm S (imp H (E‼ (R ❘ S') ʻʻ γ)) :=
    qsyl h1 (qsyl (q10_11_27 fun z => QThm.mp (q14_21 ((R ❘ S') ʻ z) _) (QL.t2_05 _ _ _))
        (qiffMpr (q37_104 (R ❘ S') γ)))  -- (2)
  show R ʻʻ S' ʻʻ γ ≐[H] fun x => ex fun z => QF.and (z ∈ γ) (desc (R ʻ S' ʻ z) fun u => ident x u) from
  calc R ʻʻ S' ʻʻ γ
      ≐ (R ❘ S') ʻʻ γ := qclsEqSymm (q37_33 R S' γ)                               -- (4)
    _ ≐[H] (fun x => ex fun z => QF.and (z ∈ γ) (desc ((R ❘ S') ʻ z) fun u => ident x u)) := qsyl h2 (q37_6 (R ❘ S') γ)
    _ ≐[H] (fun x => ex fun z => QF.and (z ∈ γ) (desc (R ʻ S' ʻ z) fun u => ident x u)) :=
        qsyl h1 (qclsOfDescEq γ (fun z => (R ❘ S') ʻ z) fun z => R ʻ S' ʻ z)       -- (3)

/-- ✱37·68 `⊢ :. z ∈ γ . ⊃_z . P'Q'z = R'z : ⊃ . P''Q''γ = R''γ`. PM's Dem., line by line. -/
theorem q37_68 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) (R : V a → V c → QF V) (γ : V c → QF V) :
    QThm S (imp (fimp (fun z => z ∈ γ) fun z => desc2 (P ʻ Q ʻ z) (R ʻ z) fun u v => ident u v)
      (clsEq (P ʻʻ Q ʻʻ γ) (R ʻʻ γ))) :=
  let H : QF V := fimp (fun z => z ∈ γ) fun z => desc2 (P ʻ Q ʻ z) (R ʻ z) fun u v => ident u v
  have h1 : ∀ z : V c, QThm S (imp (desc2 (P ʻ Q ʻ z) (R ʻ z) fun u v => ident u v)
      (desc2 ((P ❘ Q) ʻ z) (P ʻ Q ʻ z) fun u v => ident u v)) := fun z =>
    qsyl (q14_21 _ _) (qsyl (q34_41 P Q z) (qiffMp (q14_131 _ _)))
  have h1' : QThm S (imp H (E‼ R ʻʻ γ)) :=
    qsyl (q10_11_27 fun z => QThm.mp (qsyl (qiffMp (q14_131 _ _)) (q14_21 (R ʻ z) _)) (QL.t2_05 _ _ _))
        (qiffMpr (q37_104 R γ))
  have h2 : QThm S (imp H (fimp (fun z => z ∈ γ) fun z => desc2 ((P ❘ Q) ʻ z) (R ʻ z) fun u v => ident u v)) :=
    q10_11_27 fun z => QThm.mp (qsyl (qcomp (h1 z) (QL.t2_08 _)) (q14_144 _ _ _)) (QL.t2_05 _ _ _)
  have h2' : QThm S (imp H (E‼ (P ❘ Q) ʻʻ γ)) :=
    qsyl h2 (qsyl (q10_11_27 fun z => QThm.mp (q14_21 ((P ❘ Q) ʻ z) _) (QL.t2_05 _ _ _)) (qiffMpr (q37_104 (P ❘ Q) γ)))
  show P ʻʻ Q ʻʻ γ ≐[H] R ʻʻ γ from
  calc P ʻʻ Q ʻʻ γ
      ≐ (P ❘ Q) ʻʻ γ := qclsEqSymm (q37_33 P Q γ)                                 -- (3)
    _ ≐[H] (fun x => ex fun z => QF.and (z ∈ γ) (desc ((P ❘ Q) ʻ z) fun u => ident x u)) := qsyl h2' (q37_6 (P ❘ Q) γ)
    _ ≐[H] (fun x => ex fun z => QF.and (z ∈ γ) (desc (R ʻ z) fun u => ident x u)) :=
        qsyl h2 (qclsOfDescEq γ (fun z => (P ❘ Q) ʻ z) fun z => R ʻ z)            -- [(2)]
    _ ≐[H] R ʻʻ γ := qsyl (qsyl h1' (q37_6 R γ)) (qiffMp (q20_21 _ _))            -- [✱37·6.(1)]

/-- ✱37·69 `⊢ :. y ∈ β . ⊃_y . R'y = S'y : ⊃ . R''β = S''β`. PM's Dem., line by line. -/
theorem q37_69 [Reducibility S] (R S' : V a → V b → QF V) (β : V b → QF V) :
    QThm S (imp (fimp (fun y => y ∈ β) fun y => desc2 (R ʻ y) (S' ʻ y) fun u v => ident u v)
        (clsEq (R ʻʻ β) (S' ʻʻ β))) :=
  let H : QF V := fimp (fun y => y ∈ β) fun y => desc2 (R ʻ y) (S' ʻ y) fun u v => ident u v
  have h1 : ∀ (x : V a) (y : V b), QThm S
      (imp (desc2 (R ʻ y) (S' ʻ y) fun u v => ident u v) (iff (relHolds x R y) (relHolds x S' y))) := fun x y =>
    let E : QF V := desc2 (R ʻ y) (S' ʻ y) fun u v => ident u v
    show QThm S (imp E (iff (relHolds x R y) (relHolds x S' y))) from
    calc relHolds x R y
        ≡[E] desc (R ʻ y) (fun z => ident x z) := qimpIffSymm (qsyl (q14_21 (R ʻ y) _) (q30_4 R x y))  -- [✱14·21.✱30·4]
      _ ≡[E] desc (S' ʻ y) (fun z => ident x z) := qdescEqAt (R ʻ y) (S' ʻ y) x
      _ ≡[E] relHolds x S' y := qsyl (qsyl (qiffMp (q14_131 _ _)) (q14_21 (S' ʻ y) _)) (q30_4 S' x y)  -- [✱14·21.✱30·4]
  have h2 : ∀ x y, QThm S (imp H (iff (QF.and (y ∈ β) (relHolds x R y)) (QF.and (y ∈ β) (relHolds x S' y)))) :=
      fun x y =>
    qsyl (qsyl (q10_1 (fun y => imp (y ∈ β) (desc2 (R ʻ y) (S' ʻ y) fun u v => ident u v)) y)
      (QThm.mp (h1 x y) (QL.t2_05 _ _ _))) (qiffMp (QL.t5_32 _ _ _))
  qclsEqIH fun x =>
    show QThm S (imp H (iff (x ∈ R ʻʻ β) (x ∈ S' ʻʻ β))) from
    calc (x ∈ R ʻʻ β)
        ≡ ex (fun y => QF.and (y ∈ β) (relHolds x R y)) := q37_1 R β x            -- [✱37·1]
      _ ≡[H] ex (fun y => QF.and (y ∈ β) (relHolds x S' y)) := Kind.qimpEx (h2 x)
      _ ≡ (x ∈ S' ʻʻ β) := qiffSymm (q37_1 S' β x)                                -- [✱37·1]

/-! ## ✱37·7 to ✱37·791: R⃗''β and R⃖''β -/

/-- `⊢ . E!!R⃗''β`: ✱32·12. -/
theorem qreferentsE [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (Kind.imgE pf cls (fun y : V b => y) (fun y f => f y) cls relCI R⃗ β) :=
  q10_11 fun y => QThm.mp (q32_12 R y) (QL.t2_02 _ _)

/-- `⊢ . E!!R⃖''α`: ✱32·121. -/
theorem qrelataE [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) :
    QThm S (Kind.imgE pf cls (fun x : V a => x) (fun x f => f x) cls relCI R⃖ α) :=
  q10_11 fun x => QThm.mp (q32_121 R x) (QL.t2_02 _ _)

/-- ✱37·7 `⊢ . R⃗''β = α̂{(∃y) . y ∈ β . α = R⃗'y}` [✱37·6 . ✱32·12]. ✱37·6 is for a relation between terms; its
    analogue `Kind.s37_6` is used for R⃗, whose hypothesis is ✱32·12. -/
theorem q37_7 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (clsClsEq (R⃗ ʻʻ β) fun α => ex fun y => QF.and (y ∈ β) (descCls (R⃗ ʻ y) fun γ => clsEq α γ)) :=
  QThm.mp (qreferentsE R β) (Kind.s37_6 Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCI R⃗ β)

/-- ✱37·701 `⊢ . R⃖''α = β̂{(∃x) . x ∈ α . β = R⃖'x}` [✱37·6 . ✱32·121], as ✱37·7. -/
theorem q37_701 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) :
    QThm S (clsClsEq (R⃖ ʻʻ α) fun β => ex fun x => QF.and (x ∈ α) (descCls (R⃖ ʻ x) fun γ => clsEq β γ)) :=
  QThm.mp (qrelataE R α) (Kind.s37_6 Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCI R⃖ α)

/-- ✱37·702 `⊢ :. R⃗''β ⊂ κ . ≡ : y ∈ β . ⊃_y . R⃗'y ∈ κ` [✱37·61]. The analogue used is that of ✱37·63,
    `Kind.s37_63`, at the expression α ∈ κ, which gives ✱37·61's; its hypothesis is ✱32·12. -/
theorem q37_702 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (κ : (V a → QF V) → QF V) :
    QThm S (iff (R⃗ ʻʻ β ⊂ κ) (fimp (fun y => y ∈ β) fun y => descCls (R⃗ ʻ y) fun γ => γ ∈ κ)) :=
  QThm.mp (qreferentsE R β) (Kind.s37_63 Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCI R⃗ β
    (Kind.isCls_clsCls.ext_mem Kind.kind_cls κ))

/-- ✱37·703 `⊢ :. R⃖''β ⊂ κ . ≡ : x ∈ β . ⊃_x . R⃖'x ∈ κ` [✱37·61], as ✱37·702, with ✱32·121. -/
theorem q37_703 [Reducibility S] (R : V a → V b → QF V) (β : V a → QF V) (κ : (V b → QF V) → QF V) :
    QThm S (iff (R⃖ ʻʻ β ⊂ κ) (fimp (fun x => x ∈ β) fun x => descCls (R⃖ ʻ x) fun γ => γ ∈ κ)) :=
  QThm.mp (qrelataE R β) (Kind.s37_63 Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCI R⃖ β
    (Kind.isCls_clsCls.ext_mem Kind.kind_cls κ))

/-- ✱37·704 `⊢ : y ∈ α . ⊃ . R⃗'y ∈ R⃗''α` [✱37·62 . ✱32·12], with the analogue `Kind.s37_62` of ✱37·62. -/
theorem q37_704 [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) (y : V b) :
    QThm S (imp (y ∈ α) (descCls (R⃗ ʻ y) fun γ => γ ∈ R⃗ ʻʻ α)) :=
  qsyl (QThm.mp (q32_12 R y) (QL.t3_2 _ _)) (Kind.s37_62 Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCI R⃗ α y)

/-- ✱37·705 `⊢ : x ∈ α . ⊃ . R⃖'x ∈ R⃖''α` [✱37·62 . ✱32·121], with the analogue `Kind.s37_62` of ✱37·62. -/
theorem q37_705 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (x : V a) :
    QThm S (imp (x ∈ α) (descCls (R⃖ ʻ x) fun γ => γ ∈ R⃖ ʻʻ α)) :=
  qsyl (QThm.mp (q32_121 R x) (QL.t3_2 _ _)) (Kind.s37_62 Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCI R⃖ α x)

/-- ✱37·706 `⊢ :. α ∈ R⃗''β . ⊃_α . ψα : ≡ : y ∈ β . ⊃_y . ψ(R⃗'y)` [✱37·63], with the analogue `Kind.s37_63` of
    ✱37·63 and ✱32·12. The premise that ψ is extensional is not in the print, and without it the statement is not a
    theorem for every Lean function ψ of a class (`not_qthm_star37_706_without_ext`). The premise is for the implication
    from right to left; the other holds for any ψ, by ✱37·704. -/
theorem q37_706 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (ψ : (V a → QF V) → QF V) (hψ : ClsExt S ψ) :
    QThm S (iff (clsAll fun α => imp (α ∈ R⃗ ʻʻ β) (ψ α)) (fimp (fun y => y ∈ β) fun y => descCls (R⃗ ʻ y) ψ)) :=
  QThm.mp (qreferentsE R β) (Kind.s37_63 Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCI R⃗ β (Kind.ext_cls hψ))

/-- ✱37·707 `⊢ :. β ∈ R⃖''α . ⊃_β . ψβ : ≡ : x ∈ α . ⊃_x . ψ(R⃖'x)` [✱37·63], with the analogue `Kind.s37_63` of
    ✱37·63 and ✱32·121. The premise that ψ is extensional is not in the print, and without it the statement is not a
    theorem for every Lean function ψ of a class (`not_qthm_star37_707_without_ext`). The premise is for the implication
    from right to left; the other holds for any ψ, by ✱37·705. -/
theorem q37_707 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) (ψ : (V b → QF V) → QF V) (hψ : ClsExt S ψ) :
    QThm S (iff (clsAll fun β => imp (β ∈ R⃖ ʻʻ α) (ψ β)) (fimp (fun x => x ∈ α) fun x => descCls (R⃖ ʻ x) ψ)) :=
  QThm.mp (qrelataE R α) (Kind.s37_63 Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCI R⃖ α (Kind.ext_cls hψ))

/-- ✱37·708 `⊢ :. (∃α) . α ∈ R⃗''β . ψα . ≡ . (∃y) . y ∈ β . ψ(R⃗'y)` [✱37·64], with the analogue `Kind.s37_64` of
    ✱37·64 and ✱32·12. ψ is any Lean function of a class: (∃α) and the description R⃗'y both range over classes given
    by predicative functions. -/
theorem q37_708 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (ψ : (V a → QF V) → QF V) :
    QThm S (iff (clsEx fun α => QF.and (α ∈ R⃗ ʻʻ β) (ψ α)) (ex fun y => QF.and (y ∈ β) (descCls (R⃗ ʻ y) ψ))) :=
  qiffSymm (QThm.mp (qreferentsE R β) (Kind.s37_64 Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCI R⃗ β ψ))

/-- ✱37·709 `⊢ :. (∃α) . α ∈ R⃖''β . ψα . ≡ . (∃x) . x ∈ β . ψ(R⃖'x)` [✱37·64], as ✱37·708, with ✱32·121. -/
theorem q37_709 [Reducibility S] (R : V a → V b → QF V) (β : V a → QF V) (ψ : (V b → QF V) → QF V) :
    QThm S (iff (clsEx fun α => QF.and (α ∈ R⃖ ʻʻ β) (ψ α)) (ex fun x => QF.and (x ∈ β) (descCls (R⃖ ʻ x) ψ))) :=
  qiffSymm (QThm.mp (qrelataE R β) (Kind.s37_64 Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCI R⃖ β ψ))

/-- f(Cnv'Q) . ≡ . f(ŷα̂(αQy)) for a relation Q of a class to a term, Q and f extensional: ✱31·12 for such a relation.
    -/
theorem qcnvCI [Reducibility S] {Q : (V a → QF V) → V b → QF V} (hQ : ∀ y, ClsExt S fun α => Q α y)
    {G : (V b → (V a → QF V) → QF V) → QF V} (hG : Kind.Ext S relIC G) :
    QThm S (iff (descIC (relDescFunCI Q) G) (G fun y α => relCIHolds α Q y)) :=
  let K : V b → (V a → QF V) → QF V := fun y α => relCIHolds α Q y
  have hK1 : ∀ α, Kind.Ext S (fun (x : V b) f => f x) fun y => K y α := fun _ => Kind.ext_ind _
  have hK2 : ∀ y, Kind.Ext S cls (K y) := fun y => Kind.isRel_relCI.ext_holdsL Kind.kind_cls Q y
  have hKr := isRel_relIC.redOf Kind.isKind_ind Kind.kind_cls hK1 hK2
  have hQr := Kind.isRel_relCI.redOf Kind.kind_cls Kind.isKind_ind (fun y => Kind.ext_cls (hQ y)) fun _ =>
      Kind.ext_ind _
  have e1 : ∀ Q' : (V a → QF V) → V b → QF V, Kind.Ext S relIC fun T => CnvCI T Q' := fun _ => Kind.ext_all fun y =>
    Kind.ext_all fun θ => Kind.ext_iff (isRel_relIC.ext_holds y (pf θ)) (Kind.ext_const _)
  have e2 : ∀ T : V b → (V a → QF V) → QF V, Kind.Ext S relCI (CnvCI T) := fun _ => Kind.ext_all fun y =>
    Kind.ext_all fun θ => Kind.ext_iff (Kind.ext_const _) (Kind.isRel_relCI.ext_holds (pf θ) y)
  Kind.IsKind.descAt (Φ := relDescFunCI Q) kind_relIC hKr (fun χ =>
    qiffTrans ((Kind.isRel_relOf _ _ _ _).holds_iff kind_relIC Kind.kind_relCI e1 e2 (kind_relIC.red_p χ) hQr)
      (qiffSymm (qiffTrans (isRel_relIC.s21_43 Kind.isKind_ind Kind.kind_cls
          (fun _ => Kind.ext_ind _) (fun _ => Kind.ext_el Kind.kind_cls _) hK1 hK2)
        (q10_11_271 fun y => q10_11_271 fun θ => qiffIffCongr (QL.t4_2 _)
          (isRel_relIC.holds_iff Kind.isKind_ind Kind.kind_cls hK1 hK2 (Kind.isKind_ind.red_p y)
              (Kind.kind_cls.red_p θ)))))) hG

/-- What ✱37·71 and ✱37·711 have in common: the analogue `Kind.s37_65` of ✱37·65 for a relation Q of a class to a term
    with E!!Q''β, and Cnv'Q put for the converse. -/
theorem qimgBack [Reducibility S] {Q : (V a → QF V) → V b → QF V} (hQ : ∀ y, ClsExt S fun α => Q α y) (β : V b → QF V)
    (hE : QThm S (Kind.imgE pf cls (fun y : V b => y) (fun y f => f y) cls relCI Q β)) {κ : (V a → QF V) → QF V}
        (hκ : ClsExt S κ) :
    QThm S (imp (κ ⊂ Q ʻʻ β) (descIC (relDescFunCI Q) fun T => clsClsEq κ (Q ʻʻ (T ʻʻ κ ∩ β)))) :=
  have hG : Kind.Ext S relIC fun T : V b → (V a → QF V) → QF V => clsClsEq κ (Q ʻʻ (T ʻʻ κ ∩ β)) := fun T U =>
    qsyl (Kind.s37_13 Kind.isKind_ind Kind.isCls_cls isRel_relIC T U κ)
      (qsyl (q22_481 _ _ β) (qsyl (Kind.imgCongr Kind.kind_cls Kind.isCls_clsCls Kind.isCls_cls Kind.isRel_relCI Q _ _)
        (Kind.kind_clsCls.congrR _ _ κ)))
  qsyl (qsyl (QThm.mp hE (QL.t3_2 _ _))
      (Kind.s37_65 Kind.kind_cls Kind.isCls_clsCls Kind.isKind_ind Kind.isCls_cls Kind.isRel_relCI
    isRel_relIC Q β (Kind.ext_cls hκ))) (qiffMpr (qcnvCI hQ hG))

/-- ✱37·71 `⊢ : κ ⊂ R⃗''β . ⊃ . κ = R⃗''{(Cnv'R⃗)''κ ∩ β}` [✱37·65], with the analogue `Kind.s37_65` of ✱37·65 and
    ✱32·12; Cnv'R⃗ has the identity as its scope. The premise that κ is extensional is not in the print, and without
    it the statement is not a theorem for every Lean function κ of a class (`not_qthm_star37_71_without_ext`);
    that some φ! gives κ is enough (`check_star37_71_given`, PM/WiderStatements.lean). -/
theorem q37_71 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (κ : (V a → QF V) → QF V) (hκ : ClsExt S κ) :
    QThm S (imp (κ ⊂ R⃗ ʻʻ β) (descIC (relDescFunCI R⃗) fun T => clsClsEq κ (R⃗ ʻʻ (T ʻʻ κ ∩ β)))) :=
  qimgBack (qreferentsExt R) β (qreferentsE R β) hκ

/-- ✱37·711 `⊢ : κ ⊂ R⃖''β . ⊃ . κ = R⃖''{(Cnv'R⃖)''κ ∩ β}` [✱37·65], as ✱37·71, with ✱32·121. The premise that κ is
    extensional is not in the print, and without it the statement is not a theorem for every Lean function κ of a
    class (`not_qthm_star37_711_without_ext`);
    that some φ! gives κ is enough (`check_star37_711_given`, PM/WiderStatements.lean). -/
theorem q37_711 [Reducibility S] (R : V a → V b → QF V) (β : V a → QF V) (κ : (V b → QF V) → QF V) (hκ : ClsExt S κ) :
    QThm S (imp (κ ⊂ R⃖ ʻʻ β) (descIC (relDescFunCI R⃖) fun T => clsClsEq κ (R⃖ ʻʻ (T ʻʻ κ ∩ β)))) :=
  qimgBack (qrelataExt R) β (qrelataE R β) hκ

/-- ✱37·712 `⊢ : κ ⊂ R⃗''β . ≡ . (∃γ) . γ ⊂ β . κ = R⃗''γ` [✱37·66], with the analogue `Kind.s37_66` of ✱37·66 and
    ✱32·12. The premise that κ is extensional is not in the print, and without it the statement is not a theorem for
    every Lean function κ of a class (`not_qthm_star37_712_without_ext`);
    that some φ! gives κ is enough (`check_star37_712_given`, PM/WiderStatements.lean). The premise is for the
    implication from left to right; the other holds for any κ, since κ = R⃗''γ asserts that some φ! agrees with κ
    (`qredOfEq`). -/
theorem q37_712 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (κ : (V a → QF V) → QF V) (hκ : ClsExt S κ) :
    QThm S (iff (κ ⊂ R⃗ ʻʻ β) (clsEx fun γ => QF.and (γ ⊂ β) (clsClsEq κ (R⃗ ʻʻ γ)))) :=
  QThm.mp (qreferentsE R β) (Kind.s37_66 Kind.kind_cls Kind.isCls_clsCls Kind.isKind_ind Kind.isCls_cls Kind.isRel_relCI
    isRel_relIC R⃗ β (Kind.ext_cls hκ))

/-- ✱37·713 `⊢ : κ ⊂ R⃖''β . ≡ . (∃γ) . γ ⊂ β . κ = R⃖''γ` [✱37·66], as ✱37·712, with ✱32·121. The premise that κ is
    extensional is not in the print, and without it the statement is not a theorem for every Lean function κ of a
    class (`not_qthm_star37_713_without_ext`);
    that some φ! gives κ is enough (`check_star37_713_given`, PM/WiderStatements.lean). The premise is for the
    implication from left to right, as in ✱37·712. -/
theorem q37_713 [Reducibility S] (R : V a → V b → QF V) (β : V a → QF V) (κ : (V b → QF V) → QF V) (hκ : ClsExt S κ) :
    QThm S (iff (κ ⊂ R⃖ ʻʻ β) (clsEx fun γ => QF.and (γ ⊂ β) (clsClsEq κ (R⃖ ʻʻ γ)))) :=
  QThm.mp (qrelataE R β) (Kind.s37_66 Kind.kind_cls Kind.isCls_clsCls Kind.isKind_ind Kind.isCls_cls Kind.isRel_relCI
    isRel_relIC R⃖ β (Kind.ext_cls hκ))

/-- ✱37·72 `⊢ : R = P | Q . ⊃ . R⃗''γ = P'''Q⃗''γ`. PM's Dem., line by line, with the analogue `Kind.s37_68` of
    ✱37·68, which is for relations between terms; ✱37·302 is used in its first conclusion (`qreferentsOfProd`), ✱37·11
    as ✱37·101 inside the condition of P_∈'Q⃗'z (`qepsFn2`), and the identity is turned. -/
theorem q37_72 [Reducibility S] (R : V a → V c → QF V) (P : V a → V b → QF V) (Q : V b → V c → QF V) (γ : V c → QF V) :
    QThm S (imp (relEq R (P ❘ Q)) (clsClsEq (R⃗ ʻʻ γ) (P ʻʻʻ (Q⃗ ʻʻ γ)))) :=
  have h1 : ∀ z : V c, QThm S
      (imp (relEq R (P ❘ Q)) (descCls (fun α => descCls (Q⃗ ʻ z) fun β => relCCHolds α P₍∈₎ β) fun ξ =>
      descCls (R⃗ ʻ z) fun η => clsEq ξ η)) := fun z =>
    qsyl (qsyl (qreferentsOfProd R P Q z)
        (qiffMp (qdescEqFAt (q32_13 R z) (q32_13 Q z) (fun δ => P ʻʻ δ) fun _ => by cls_expr)))
      (qsyl (qiffMp (q20_21 _ _)) (qiffMpr (qdescEq2 (qepsFn2 P (q32_13 Q z)) (q32_13 R z))))  -- ✱37·11·302
  qsyl (q10_11_21 fun z => qsyl (h1 z) (QL.t2_02 _ _)) (qsyl
    (Kind.s37_68 Kind.kind_cls Kind.isCls_clsCls Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCC Kind.isRel_relCI R⃗ P₍∈₎ Q⃗ γ)
    (Kind.kind_clsCls.symm _ _))

/-- ✱37·721 `⊢ : R = P | Q . ⊃ . R⃖''γ = Q̆'''P⃖''γ` [Proof as in ✱37·72], with the second conclusion of ✱37·302
    (`qrelataOfProd`). -/
theorem q37_721 [Reducibility S] (R : V a → V c → QF V) (P : V a → V b → QF V) (Q : V b → V c → QF V) (γ : V a → QF V) :
    QThm S (imp (relEq R (P ❘ Q)) (clsClsEq (R⃖ ʻʻ γ) (Q̆ ʻʻʻ (P⃖ ʻʻ γ)))) :=
  have h1 : ∀ x : V a, QThm S
      (imp (relEq R (P ❘ Q)) (descCls (fun α => descCls (P⃖ ʻ x) fun β => relCCHolds α Q̆₍∈₎ β) fun ξ =>
      descCls (R⃖ ʻ x) fun η => clsEq ξ η)) := fun x =>
    qsyl (qsyl (qrelataOfProd R P Q x)
        (qiffMp (qdescEqFAt (q32_131 R x) (q32_131 P x) (fun δ => Q̆ ʻʻ δ) fun _ => by cls_expr)))
      (qsyl (qiffMp (q20_21 _ _)) (qiffMpr (qdescEq2 (qepsFn2 Q̆ (q32_131 P x)) (q32_131 R x))))
  qsyl (q10_11_21 fun x => qsyl (h1 x) (QL.t2_02 _ _)) (qsyl
    (Kind.s37_68 Kind.kind_cls Kind.isCls_clsCls Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCC Kind.isRel_relCI R⃖ Q̆₍∈₎ P⃖ γ)
    (Kind.kind_clsCls.symm _ _))

/-- ✱37·73 `⊢ : ∃!β . ≡ . ∃!R⃗''β . ≡ . ∃!R⃖''β` [✱37·45 . ✱32·12·121], with the analogue `Kind.s37_45` of ✱37·45, for
    R⃗ and for R⃖. -/
theorem q37_73 [Reducibility S] (R : V a → V a → QF V) (β : V a → QF V) :
    QThm S (QF.and (iff (clsNonempty β) (clsClsNonempty (R⃗ ʻʻ β)))
        (iff (clsClsNonempty (R⃗ ʻʻ β)) (clsClsNonempty (R⃖ ʻʻ β)))) :=
  have h1 : QThm S (iff (clsClsNonempty (R⃗ ʻʻ β)) (clsNonempty β)) :=
    QThm.mp (q10_11 fun y => q32_12 R y) (Kind.s37_45 Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCI R⃗ β)
  have h2 : QThm S (iff (clsClsNonempty (R⃖ ʻʻ β)) (clsNonempty β)) :=
    QThm.mp (q10_11 fun y => q32_121 R y) (Kind.s37_45 Kind.kind_cls Kind.isCls_clsCls Kind.isRel_relCI R⃖ β)
  qandI (qiffSymm h1) (qiffTrans h1 (qiffSymm h2))

/-- ✱24·51 for a class of classes: `∼∃!κ . ≡ . κ = Λ`, κ extensional. -/
theorem qclsClsNull [Reducibility S] {κ : (V a → QF V) → QF V} (hκ : ClsExt S κ) :
    QThm S (iff (.neg (clsClsNonempty κ)) (clsClsEq κ clsClsEmpty)) :=
  have n : ∀ θ : V (Ty.pred1 a), QThm S (.neg (clsClsEmpty (pf θ))) := fun θ =>
    QThm.mp (Kind.mem_univ Kind.kind_cls Kind.isCls_clsCls θ) (QL.t2_12 _)
  have hr := Kind.red_clsCls hκ
  calc .neg (clsClsNonempty κ)
      ≡ clsAll (fun α => .neg (α ∈ κ)) := q10_252 _
    _ ≡ clsAll (fun α => iff (κ α) (clsClsEmpty α)) := q10_11_271 fun θ =>
        qiffTrans (qiffNeg (qcls20_3 κ hκ (pf θ))) (qiffI
          (qcomp (QL.t2_21 _ _) (QThm.mp (QThm.mp (n θ) (QL.t2_21 _ _)) (QL.t2_02 _ _)))
          (qsyl (QL.t3_26 _ _) (QThm.mp (QThm.mp (n θ) (QL.t2_02 (κ (pf θ)) _)) (QL.t2_08 _) |> fun _ =>
            qsyl (QL.t2_16 _ _) (QThm.mp (n θ) (QL.t2_27 _ _)))))
    _ ≡ clsClsEq κ clsClsEmpty := qiffI (Kind.isCls_clsCls.eqOf hr clsClsEmpty)
        (Kind.isCls_clsCls.eqGives κ clsClsEmpty)

/-- Q''β, Q a relation of a class to a term, is an extensional expression of a class. -/
theorem clsExt_relImgCI (Q : (V a → QF V) → V b → QF V) (β : V b → QF V) : ClsExt S (Q ʻʻ β) :=
  clsExpr_ext (.ex fun _ => .and (.const _) (.ex fun _ => .and (.const _) (.cls fun _ => .const _)))

/-- ✱37·731 `⊢ : β = Λ . ≡ . R⃗''β = Λ . ≡ . R⃖''β = Λ` [✱37·73 . Transp]. "The Λ's which occur in this proposition
    will not be all of the same type" (p. 310): the first is `Λ`, the class of no terms, and the second and third are
    `clsClsEmpty`. The denials of ∃! are ✱24·51 and its analogue for a class of classes (`qclsClsNull`). -/
theorem q37_731 [Reducibility S] (R : V a → V a → QF V) (β : V a → QF V) :
    QThm S (QF.and (iff (clsEq β Λ) (clsClsEq (R⃗ ʻʻ β) clsClsEmpty))
      (iff (clsClsEq (R⃗ ʻʻ β) clsClsEmpty) (clsClsEq (R⃖ ʻʻ β) clsClsEmpty))) :=
  have k := q37_73 R β
  have n1 := qclsClsNull (S := S) (clsExt_relImgCI R⃗ β)
  have n2 := qclsClsNull (S := S) (clsExt_relImgCI R⃖ β)
  qandI (qiffTrans (qiffSymm (q24_51 β)) (qiffTrans (qiffNeg (QThm.mp k (QL.t3_26 _ _))) n1))
    (qiffTrans (qiffSymm n1) (qiffTrans (qiffNeg (QThm.mp k (QL.t3_27 _ _))) n2))

/-- ✱37·74 `⊢ :. β ⊂ ᗡ'R . ≡ : α ∈ R⃗''β . ⊃_α . ∃!α`. PM's Dem., line by line, from its second member; ✱37·706's
    premise holds for ∃!α (`clsExpr_ext`). -/
theorem q37_74 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (iff (descCls (ᗡ ʻ R) fun γ => β ⊂ γ) (clsAll fun α => imp (α ∈ R⃗ ʻʻ β) (clsNonempty α))) :=
  qiffSymm (
    calc clsAll (fun α => imp (α ∈ R⃗ ʻʻ β) (clsNonempty α))
        ≡ fimp (fun y => y ∈ β) (fun y => descCls (R⃗ ʻ y) fun γ => clsNonempty γ) :=
          q37_706 R β (fun α => clsNonempty α) (clsExpr_ext (.ex fun _ => .clsMem _))  -- [✱37·706]
      _ ≡ descCls (ᗡ ʻ R) (fun γ => β ⊂ γ) := qiffSymm (q33_31 β R))              -- [✱33·31]

/-- ✱37·75 `⊢ :. α ⊂ D'R . ≡ : β ∈ R⃖''α . ⊃_β . ∃!β` [Proof as in ✱37·74], with ✱37·707 and ✱33·3 for ✱37·706 and
    ✱33·31. -/
theorem q37_75 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) :
    QThm S (iff (descCls (𝐃 ʻ R) fun γ => α ⊂ γ) (clsAll fun β => imp (β ∈ R⃖ ʻʻ α) (clsNonempty β))) :=
  qiffSymm (
    calc clsAll (fun β => imp (β ∈ R⃖ ʻʻ α) (clsNonempty β))
        ≡ fimp (fun x => x ∈ α) (fun x => descCls (R⃖ ʻ x) fun γ => clsNonempty γ) :=
          q37_707 R α (fun α => clsNonempty α) (clsExpr_ext (.ex fun _ => .clsMem _))
      _ ≡ descCls (𝐃 ʻ R) (fun γ => α ⊂ γ) := qiffSymm (q33_3 α R))

/-- `α = ẑ(ψz) . ⊃ . (∃φ) . α = ẑ(φ!z)`: ✱20·151 and ✱20·22. -/
theorem qeqPred [Reducibility S] (ω ψ : V a → QF V) :
    QThm S (imp (clsEq ω ψ) (ex (τ := Ty.pred1 a) fun φ => clsEq ω (pf φ))) :=
  QThm.mp (q20_151 ψ)
      (QThm.mp (qsyl (q10_11_21 fun φ => QThm.mp (q20_22 ω ψ (pf φ)) (QL.t3_3 _ _ _)) (q10_28 _ _)) (QL.t2_04 _ _ _))

/-- ✱37·76 `⊢ . R⃗''β ⊂ Cls`. PM's Dem., line by line; for "[✱20·16]" ✱20·151 is used (`qeqPred`), which has the
    identity of the two classes. -/
theorem q37_76 [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) : QThm S
    (relImgCI R⃗ β ⊂ (Cls : (V a → QF V) → QF V)) :=
  q10_11 fun θ =>
    calc clsClsMem (pf θ) (relImgCI R⃗ β)
        ⊃ ex (fun y => QF.and (y ∈ β) (descCls (clsDescFun R⃗ y) fun γ => clsEq (pf θ) γ)) :=
          qsyl (QThm.mp (QThm.mp (q37_7 R β) (Kind.isCls_clsCls.memEq (pf θ) _ _)) (QL.t3_26 _ _))
            (qiffMp (qcls20_3 _
                (clsExpr_ext (.ex fun _ => .and (.const _) (.ex fun _ => .and (.const _) (.cls fun _ => .const _))))
                    (pf θ)))                                                      -- [✱37·7]
      _ ⊃ ex (fun y => descCls (clsDescFun R⃗ y) fun γ => clsEq (pf θ) γ) := qsyl (q10_5 _ _) (QL.t3_27 _ _)  -- [✱10·5]
      _ ⊃ ex (fun y => clsEq (pf θ) fun x => relHolds x R y) := q10_11_28 fun y =>
          qiffMp (qdescClsAt (q32_13 R y) (fun γ => clsEq (pf θ) γ) (clsExpr_ext (.clsEq_right _)))  -- [✱32·13]
      _ ⊃ ex (τ := Ty.pred1 a) (fun φ => clsEq (pf θ) (pf φ)) := QThm.mp
          (q10_11 fun y => qeqPred (pf θ) fun x => relHolds x R y) (qiffMp (q10_23 _ _))
      _ ⊃ clsClsMem (pf θ) Cls := qiffMpr (q20_4 (pf θ))                          -- [✱20·4]

/-- ✱37·761 `⊢ . R⃖''α ⊂ Cls` [Proof as in ✱37·76], with ✱37·701 and ✱32·131 for ✱37·7 and ✱32·13. -/
theorem q37_761 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) : QThm S
    (relImgCI R⃖ α ⊂ (Cls : (V b → QF V) → QF V)) :=
  q10_11 fun θ =>
    calc clsClsMem (pf θ) (relImgCI R⃖ α)
        ⊃ ex (fun x => QF.and (x ∈ α) (descCls (clsDescFun R⃖ x) fun γ => clsEq (pf θ) γ)) :=
          qsyl (QThm.mp (QThm.mp (q37_701 R α) (Kind.isCls_clsCls.memEq (pf θ) _ _)) (QL.t3_26 _ _))
            (qiffMp (qcls20_3 _
                (clsExpr_ext (.ex fun _ => .and (.const _) (.ex fun _ => .and (.const _) (.cls fun _ => .const _))))
                    (pf θ)))
      _ ⊃ ex (fun x => descCls (clsDescFun R⃖ x) fun γ => clsEq (pf θ) γ) := qsyl (q10_5 _ _) (QL.t3_27 _ _)
      _ ⊃ ex (fun x => clsEq (pf θ) fun y => relHolds x R y) := q10_11_28 fun x =>
          qiffMp (qdescClsAt (q32_131 R x) (fun γ => clsEq (pf θ) γ) (clsExpr_ext (.clsEq_right _)))
      _ ⊃ ex (τ := Ty.pred1 b) (fun φ => clsEq (pf θ) (pf φ)) := QThm.mp
          (q10_11 fun x => qeqPred (pf θ) fun y => relHolds x R y) (qiffMp (q10_23 _ _))
      _ ⊃ clsClsMem (pf θ) Cls := qiffMpr (q20_4 (pf θ))

/-- α ∈ Q''β, as an expression of β, is extensional. -/
theorem clsExt_memImg (Q : (V a → QF V) → V b → QF V) (α : V a → QF V) : ClsExt S fun β : V b → QF V => clsClsMem α
    (relImgCI Q β) :=
  clsExpr_ext (.ex fun _ => .and (.all fun _ => .iff (.ex fun _ => .and (.clsMem _) (.const _)) (.const _)) (.const _))

/-- ✱37·77 `⊢ : α ∈ R⃗''ᗡ'R . ⊃_α . ∃!α` [✱37·74 . ✱22·42]. ᗡ'R has the scope α ∈ R⃗''ᗡ'R; with the whole proposition
    as its scope it is `check_star37_77_scope`. -/
theorem q37_77 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (clsAll fun α => imp (descCls (ᗡ ʻ R) fun δ => clsClsMem α (relImgCI R⃗ δ)) (clsNonempty α)) :=
  let D : V b → QF V := fun y => ex fun x => relHolds x R y
  have h : QThm S (clsAll fun α => imp (clsClsMem α (relImgCI R⃗ D)) (clsNonempty α)) :=
    QThm.mp (QThm.mp (q22_42 D) (qiffMpr (qdescClsAt (q33_111 R) (fun γ => D ⊂ γ) (clsExpr_ext (.clsSubset_right _)))))
        (qiffMp (q37_74 R D))
  QThm.mp h (q10_11_27 fun θ => QThm.mp (qiffMp (qdescClsAt (q33_111 R) _ (clsExt_memImg R⃗ (pf θ)))) (QL.t2_06 _ _ _))

/-- ✱37·771 `⊢ : β ∈ R⃖''D'R . ⊃_β . ∃!β` [Proof as in ✱37·77], with ✱37·75. -/
theorem q37_771 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (clsAll fun β => imp (descCls (𝐃 ʻ R) fun δ => clsClsMem β (relImgCI R⃖ δ)) (clsNonempty β)) :=
  let D : V a → QF V := fun x => ex fun y => relHolds x R y
  have h : QThm S (clsAll fun β => imp (clsClsMem β (relImgCI R⃖ D)) (clsNonempty β)) :=
    QThm.mp (QThm.mp (q22_42 D) (qiffMpr (qdescClsAt (q33_11 R) (fun γ => D ⊂ γ) (clsExpr_ext (.clsSubset_right _)))))
        (qiffMp (q37_75 R D))
  QThm.mp h (q10_11_27 fun θ => QThm.mp (qiffMp (qdescClsAt (q33_11 R) _ (clsExt_memImg R⃖ (pf θ)))) (QL.t2_06 _ _ _))

/-- ✱37·772 `⊢ . Λ ∼∈ R⃗''ᗡ'R` [✱37·77 . ✱24·63]. ᗡ'R has the whole proposition as its scope; with the scope Λ ∈
    R⃗''ᗡ'R it is `check_star37_772_scope`. -/
theorem q37_772 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descCls (ᗡ ʻ R) fun δ => .neg (clsClsMem Λ (relImgCI R⃗ δ))) :=
  let D : V b → QF V := fun y => ex fun x => relHolds x R y
  have h : QThm S (clsAll fun α => imp (clsClsMem α (relImgCI R⃗ D)) (clsNonempty α)) :=
    QThm.mp (q37_77 R)
        (q10_11_27 fun θ => QThm.mp (qiffMpr (qdescClsAt (q33_111 R) _ (clsExt_memImg R⃗ (pf θ)))) (QL.t2_06 _ _ _))
  QThm.mp (QThm.mp h (qiffMpr (q24_63 _)))
      (qiffMpr (qdescClsAt (q33_111 R) (fun δ => .neg (clsClsMem Λ (relImgCI R⃗ δ)))
    (clsExpr_ext
        (.neg (.ex fun _ => .and (.all fun _ => .iff (.ex fun _ => .and (.clsMem _) (.const _)) (.const _))
            (.const _))))))

/-- ✱37·773 `⊢ . Λ ∼∈ R⃖''D'R` [✱37·771 . ✱24·63] -/
theorem q37_773 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descCls (𝐃 ʻ R) fun δ => .neg (clsClsMem Λ (relImgCI R⃖ δ))) :=
  let D : V a → QF V := fun x => ex fun y => relHolds x R y
  have h : QThm S (clsAll fun β => imp (clsClsMem β (relImgCI R⃖ D)) (clsNonempty β)) :=
    QThm.mp (q37_771 R)
        (q10_11_27 fun θ => QThm.mp (qiffMpr (qdescClsAt (q33_11 R) _ (clsExt_memImg R⃖ (pf θ)))) (QL.t2_06 _ _ _))
  QThm.mp (QThm.mp h (qiffMpr (q24_63 _))) (qiffMpr (qdescClsAt (q33_11 R) (fun δ => .neg (clsClsMem Λ (relImgCI R⃖ δ)))
    (clsExpr_ext
        (.neg (.ex fun _ => .and (.all fun _ => .iff (.ex fun _ => .and (.clsMem _) (.const _)) (.const _))
            (.const _))))))

/-- ✱37·78 `⊢ . D'R⃗ = R⃗''V` [✱37·28], with the analogues of ✱37·28 and ✱33·11 for a relation of a class to a term
    (`Kind.s37_28`, `Kind.IsRel.domIs`). D'R⃗ has the identity as its scope. ✱37·28 has the image first. -/
theorem q37_78 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descClsCls (clsClsDescFunCI DomCI R⃗) fun κ => clsClsEq κ (relImgCI R⃗ 𝐕)) :=
  have h0 := Kind.isRel_relCI.domIs Kind.kind_cls Kind.isKind_ind Kind.isCls_clsCls
    (fun y => Kind.ext_cls (qreferentsExt R y)) (fun _ => Kind.ext_ind _)         -- ✱33·11
  QThm.mp (Kind.s37_28 Kind.kind_cls Kind.isCls_clsCls Kind.isKind_ind Kind.isCls_cls Kind.isRel_relCI R⃗)
    (qiffMpr (Kind.kind_clsCls.descPut h0 (Kind.ext_eqL Kind.kind_clsCls _)))

/-- ✱37·781 `⊢ . D'R⃖ = R⃖''V` [✱37·28], as ✱37·78. -/
theorem q37_781 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descClsCls (clsClsDescFunCI DomCI R⃖) fun κ => clsClsEq κ (relImgCI R⃖ 𝐕)) :=
  have h0 := Kind.isRel_relCI.domIs Kind.kind_cls Kind.isKind_ind Kind.isCls_clsCls
    (fun x => Kind.ext_cls (qrelataExt R x)) (fun _ => Kind.ext_ind _)            -- ✱33·11
  QThm.mp (Kind.s37_28 Kind.kind_cls Kind.isCls_clsCls Kind.isKind_ind Kind.isCls_cls Kind.isRel_relCI R⃖)
    (qiffMpr (Kind.kind_clsCls.descPut h0 (Kind.ext_eqL Kind.kind_clsCls _)))

/-- ✱37·79 `⊢ . R⃗''V = α̂{(∃y) . α = R⃗'y}` [✱37·601 . ✱32·12], with the analogue `Kind.s37_601` of ✱37·601. -/
theorem q37_79 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (clsClsEq (relImgCI R⃗ 𝐕) fun α => ex fun y => descCls (clsDescFun R⃗ y) fun γ => clsEq α γ) :=
  QThm.mp (q10_11 fun y => q32_12 R y)
    (Kind.s37_601 Kind.kind_cls Kind.isCls_clsCls Kind.isKind_ind Kind.isCls_cls Kind.isRel_relCI R⃗)

/-- ✱37·791 `⊢ . R⃖''V = β̂{(∃x) . β = R⃖'x}` [✱37·601 . ✱32·121], with the analogue `Kind.s37_601` of ✱37·601. -/
theorem q37_791 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (clsClsEq (relImgCI R⃖ 𝐕) fun β => ex fun x => descCls (clsDescFun R⃖ x) fun γ => clsEq β γ) :=
  QThm.mp (q10_11 fun x => q32_121 R x)
    (Kind.s37_601 Kind.kind_cls Kind.isCls_clsCls Kind.isKind_ind Kind.isCls_cls Kind.isRel_relCI R⃖)

/-! ## ✱37·8 to ✱37·82: relative products with α ↑ β -/

/-- ✱37·8 `⊢ . (α ↑ β) | S = α ↑ S̆''β`. PM's Dem., line by line. -/
theorem q37_8 [Reducibility S] (α : V a → QF V) (β : V b → QF V) (S' : V b → V c → QF V) :
    QThm S (relEq ((α ⇡ β) ❘ S') (α ⇡ (S'̆ ʻʻ β))) :=
  qrelEqI fun x z =>
    calc relHolds x ((α ⇡ β) ❘ S') z
        ≡ ex (fun y => QF.and (QF.and (x ∈ α) (y ∈ β)) (relHolds y S' z)) :=
          qiffTrans (q34_1 (α ⇡ β) S' x z) (q10_11_281 fun y => qandCongrL _ (q35_103 α β x y))  -- [✱34·1.✱35·103]
      _ ≡ QF.and (x ∈ α) (z ∈ S'̆ ʻʻ β) :=
          qiffTrans (q10_11_281 fun _ => QL.t4_32 _ _ _)
              (qiffTrans (q10_35 _ _) (qandCongrR _ (qiffSymm (q37_105 S' β z))))  -- [✱10·35.✱37·105]
      _ ≡ relHolds x (α ⇡ (S'̆ ʻʻ β)) z := qiffSymm (q35_103 α (S'̆ ʻʻ β) x z)    -- [✱35·103]

/-- ✱37·81 `⊢ . R | (α ↑ β) = (R''α) ↑ β` [Proof as in ✱37·8], with ✱37·1 for ✱37·105. -/
theorem q37_81 [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) (β : V c → QF V) :
    QThm S (relEq (R ❘ (α ⇡ β)) ((R ʻʻ α) ⇡ β)) :=
  qrelEqI fun x z =>
    calc relHolds x (R ❘ (α ⇡ β)) z
        ≡ ex (fun y => QF.and (relHolds x R y) (QF.and (y ∈ α) (z ∈ β))) :=
          qiffTrans (q34_1 R (α ⇡ β) x z) (q10_11_281 fun y => qandCongrR _ (q35_103 α β y z))  -- [✱34·1.✱35·103]
      _ ≡ QF.and (x ∈ R ʻʻ α) (z ∈ β) :=
          qiffTrans (q10_11_281 fun _ => qiffTrans (qiffSymm (QL.t4_32 _ _ _)) (qandCongrL _ (QL.t4_3 _ _)))
            (qiffTrans (qex_and_perm _ _) (qandCongrL _ (qiffSymm (q37_1 R α x))))  -- [✱37·1]
      _ ≡ relHolds x ((R ʻʻ α) ⇡ β) z := qiffSymm (q35_103 (R ʻʻ α) β x z)        -- [✱35·103]

/-- ✱37·82 `⊢ . R | (α ↑ β) | S = (R''α) ↑ (S̆''β)` [✱37·8·81] -/
theorem q37_82 [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) (β : V c → QF V) (S' : V c → V d → QF V) :
    QThm S (relEq (R ❘ (α ⇡ β) ❘ S') ((R ʻʻ α) ⇡ (S'̆ ʻʻ β))) :=
  show R ❘ (α ⇡ β) ❘ S' ≑ (R ʻʻ α) ⇡ (S'̆ ʻʻ β) from
  calc R ❘ (α ⇡ β) ❘ S'
      ≑ ((R ʻʻ α) ⇡ β) ❘ S' := QThm.mp (q37_81 R α β) (qrelEqCongr (fun X => X ❘ S') _ _ (fun _ _ => by rel_expr))
    _ ≑ (R ʻʻ α) ⇡ (S'̆ ʻʻ β) := q37_8 (R ʻʻ α) β S'                              -- [✱37·8]

/-! ## The definitions checked, the premises of ✱37·706 to ✱37·713, and other scopes -/

/-- The definitions are abbreviations: ✱37·01. -/
theorem check_star37_01 (R : V a → V b → QF V) (β : V b → QF V) :
    R ʻʻ β = fun x => ex fun y => QF.and (y ∈ β) (relHolds x R y) := rfl

/-- ✱37·02. -/
theorem check_star37_02 (R : V a → V b → QF V) : R₍∈₎ = fun α β => clsEq α (R ʻʻ β) := rfl

/-- ✱37·04. -/
theorem check_star37_04 (R : V a → V b → QF V) (κ : (V b → QF V) → QF V) : R ʻʻʻ κ = R₍∈₎ ʻʻ κ := rfl

/-- ✱37·05. -/
theorem check_star37_05 (R : V a → V b → QF V) (β : V b → QF V) :
    (E‼ R ʻʻ β) = fimp (fun y => y ∈ β) fun y => exists1 (R ʻ y) := rfl

/-- ✱37·03 `R̆_∈ = Cnv'(R_∈)` Df: the description `[Cnv'(R_∈)]` with the condition `relEpsConv R` is the relation of β
    to α when αR_∈β. -/
theorem check_star37_03 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descCC (relEpsConv R) fun T => relCCEq T fun β α => relCCHolds α R₍∈₎ β) :=
  let K : (V b → QF V) → (V a → QF V) → QF V := fun β α => relCCHolds α R₍∈₎ β
  have hK1 : ∀ α, Kind.Ext S cls fun β => K β α := fun α =>
      Kind.isRel_relCC.ext_holdsR Kind.kind_cls Kind.kind_cls R₍∈₎ α
  have hK2 : ∀ β, Kind.Ext S cls (K β) := fun β => Kind.isRel_relCC.ext_holdsL Kind.kind_cls R₍∈₎ β
  have hKr := Kind.isRel_relCC.redOf Kind.kind_cls Kind.kind_cls hK1 hK2
  have hQr := Kind.isRel_relCC.redOf Kind.kind_cls Kind.kind_cls (fun β => Kind.ext_cls (qepsExtL R β)) fun α =>
      Kind.ext_cls (qepsExtR R α)
  have e1 : ∀ Q' : (V a → QF V) → (V b → QF V) → QF V, Kind.Ext S relCC fun T => CnvCC T Q' := fun _ =>
      Kind.ext_all fun η =>
    Kind.ext_all fun θ => Kind.ext_iff (Kind.isRel_relCC.ext_holds (pf η) (pf θ)) (Kind.ext_const _)
  have e2 : ∀ T : (V b → QF V) → (V a → QF V) → QF V, Kind.Ext S relCC (CnvCC T) := fun _ => Kind.ext_all fun η =>
    Kind.ext_all fun θ => Kind.ext_iff (Kind.ext_const _) (Kind.isRel_relCC.ext_holds (pf θ) (pf η))
  Kind.IsKind.descIs (Φ := relEpsConv R) Kind.kind_relCC hKr fun χ =>
    qiffTrans ((Kind.isRel_relOf _ _ _ _).holds_iff Kind.kind_relCC Kind.kind_relCC e1 e2 (Kind.kind_relCC.red_p χ) hQr)
      (qiffSymm (qiffTrans (Kind.isRel_relCC.s21_43 Kind.kind_cls Kind.kind_cls
          (fun _ => Kind.ext_el Kind.kind_cls _) (fun _ => Kind.ext_rappR Kind.kind_cls Kind.kind_cls _ _) hK1 hK2)
        (q10_11_271 fun η => q10_11_271 fun θ => qiffIffCongr (QL.t4_2 _)
          (Kind.isRel_relCC.holds_iff Kind.kind_cls Kind.kind_cls hK1 hK2 (Kind.kind_cls.red_p η)
              (Kind.kind_cls.red_p θ)))))

/-- From extensionality with the antecedent α = β to that with formal equivalence (✱20·15). -/
theorem clsExt_of_ext [Reducibility S] {G : (V a → QF V) → QF V} (h : Kind.Ext S cls G) : ClsExt S G := fun ψ χ =>
  qsyl (qiffMp (q20_15 ψ χ)) (h ψ χ)

/-- PM on ✱37·03: "Without it, 'R̆_∈' would be ambiguous as between (R̆)_∈ and Cnv'(R_∈), which are not equal" (p.
    293). `(R̆)_∈ = Cnv'(R_∈)` is not a theorem for every R, in any system: with two terms and an R that holds of
    none, β = R̆''α and α = R''β are α̂β̂(β = Λ) and α̂β̂(α = Λ). -/
theorem not_qthm_star37_03_cnv_eps {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (R : V .ind → V .ind → QF V),
      QThm (S V) (relCCEq R̆₍∈₎ fun β α => relCCHolds α R₍∈₎ β) :=
  fun h =>
    haveI : Reducibility (⟨(S twoModel.den).compr, true, (S twoModel.den).style⟩ : Sys twoModel.den) := ⟨rfl⟩
    let R : twoModel.den .ind → twoModel.den .ind → QF twoModel.den := fun x _ => .neg (ident x x)
    not_qthm_of_countermodel twoModel
        (p := clsAll fun β => clsAll fun α => iff (clsEq β (R̆ ʻʻ α)) (clsEq α (R ʻʻ β))) rfl
      (QThm.mp (QThm.mp (qthm_withRed (h _ R)) (qiffMp (qrelCC21_43 (qepsExtL R̆) (qepsExtR R̆)
          (fun α => clsExt_of_ext (Kind.isRel_relCC.ext_holdsR Kind.kind_cls Kind.kind_cls R₍∈₎ α))
          (fun β => clsExt_of_ext (Kind.isRel_relCC.ext_holdsL Kind.kind_cls R₍∈₎ β)))))
        (qiffMp (q10_11_271 fun θ => q10_11_271 fun η => qiffIffCongr (q37_101 R̆ (pf θ) (pf η))
            (qiffTrans (Kind.isRel_relCC.holds_iff Kind.kind_cls Kind.kind_cls
          (fun α => Kind.isRel_relCC.ext_holdsR Kind.kind_cls Kind.kind_cls R₍∈₎ α)
              (fun β => Kind.isRel_relCC.ext_holdsL Kind.kind_cls R₍∈₎ β)
          (Kind.kind_cls.red_p θ) (Kind.kind_cls.red_p η)) (q37_101 R (pf η) (pf θ))))))

/-- ✱37·706 as printed is not a theorem for every Lean function ψ of a class, in any system: `tagExpr`
    (PM/Star35.lean) says of a class something about the predicative function by which it is given, and in `tagModel`
    the class R⃗'y is given by two such functions. -/
theorem not_qthm_star37_706_without_ext {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (R : V .ind → V .ind → QF V) (β : V .ind → QF V) (ψ : (V .ind → QF V) → QF V),
      QThm (S V) (iff (clsAll fun α => imp (α ∈ R⃗ ʻʻ β) (ψ α)) (fimp (fun y => y ∈ β) fun y => descCls (R⃗ ʻ y) ψ)) :=
  fun h => not_qthm_of_countermodel tagModel rfl (h _ (fun x y => ident x y) (fun x => ident x x) tagExpr)

/-- The same for ✱37·707. -/
theorem not_qthm_star37_707_without_ext {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (R : V .ind → V .ind → QF V) (α : V .ind → QF V) (ψ : (V .ind → QF V) → QF V),
      QThm (S V) (iff (clsAll fun β => imp (β ∈ R⃖ ʻʻ α) (ψ β)) (fimp (fun x => x ∈ α) fun x => descCls (R⃖ ʻ x) ψ)) :=
  fun h => not_qthm_of_countermodel tagModel rfl (h _ (fun x y => ident x y) (fun x => ident x x) tagExpr)

/-- ✱37·712 as printed is not a theorem for every Lean function κ of a class, in any system. No predicative φ! agrees
    with `tagExpr` in `tagModel`; so, by ✱20·08, no α is asserted to be a member of κ, and κ ⊂ R⃗''β holds, while κ =
    R⃗''γ asserts such a φ!. -/
theorem not_qthm_star37_712_without_ext {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (R : V .ind → V .ind → QF V) (β : V .ind → QF V) (κ : (V .ind → QF V) → QF V),
      QThm (S V) (iff (κ ⊂ R⃗ ʻʻ β) (clsEx fun γ => QF.and (γ ⊂ β) (clsClsEq κ (R⃗ ʻʻ γ)))) :=
  fun h => not_qthm_of_countermodel tagModel rfl (h _ (fun x y => ident x y) (fun x => ident x x) tagExpr)

/-- The same for ✱37·713. -/
theorem not_qthm_star37_713_without_ext {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (R : V .ind → V .ind → QF V) (β : V .ind → QF V) (κ : (V .ind → QF V) → QF V),
      QThm (S V) (iff (κ ⊂ R⃖ ʻʻ β) (clsEx fun γ => QF.and (γ ⊂ β) (clsClsEq κ (R⃖ ʻʻ γ)))) :=
  fun h => not_qthm_of_countermodel tagModel rfl (h _ (fun x y => ident x y) (fun x => ident x x) tagExpr)

/-- If κ ⊂ λ implies something that implies that some φ! agrees with κ, then some φ! does: α ∈ κ asserts it (✱20·08),
    so that without it κ has no members. -/
theorem qredOfIncl {κ l : (V a → QF V) → QF V} {C : QF V} (h : QThm S (imp (κ ⊂ l) C))
    (k : QThm S (imp C (ex (τ := Ty.pred1 (Ty.pred1 a)) fun φ => clsAll fun β => iff (κ β) (clsApp φ β)))) :
    QThm S (ex (τ := Ty.pred1 (Ty.pred1 a)) fun φ => clsAll fun β => iff (κ β) (clsApp φ β)) :=
  QThm.mp (qsyl
      (qsyl (q10_11_21 fun θ => qsyl (QThm.mp (qsyl (q10_5 _ _) (QL.t3_26 _ _)) (QL.t2_16 (clsClsMem (pf θ) κ) _))
    (QL.t2_21 _ _)) h) k) (QL.t2_18 _)

/-- κ = λ asserts that some φ! agrees with κ. -/
theorem qredOfEq (κ l : (V a → QF V) → QF V) :
    QThm S (imp (clsClsEq κ l) (ex (τ := Ty.pred1 (Ty.pred1 a)) fun φ => clsAll fun β => iff (κ β) (clsApp φ β))) :=
  qsyl (q10_5 _ _) (QL.t3_26 _ _)

/-- So does `κ = f(ιT)(ΦT)`. -/
theorem qredOfDescEq {κ : (V a → QF V) → QF V} (Φ : (V b → (V a → QF V) → QF V) → QF V)
    (m : (V b → (V a → QF V) → QF V) → (V a → QF V) → QF V) :
    QThm S (imp (descIC Φ fun T => clsClsEq κ (m T))
        (ex (τ := Ty.pred1 (Ty.pred1 a)) fun φ => clsAll fun β => iff (κ β) (clsApp φ β))) :=
  qsyl (qsyl (q10_5 _ _) (QL.t3_27 _ _)) (QThm.mp (q10_11 fun θ => qredOfEq κ (m (relICApp θ))) (qiffMp (q10_23 _ _)))

/-- No φ! agrees with `tagExpr` in `tagModel`. -/
theorem not_qthm_tagExpr_red (S : Sys tagModel.den) :
    ¬ QThm S (ex (τ := Ty.pred1 (Ty.pred1 .ind)) fun φ => clsAll fun β => iff (tagExpr β) (clsApp φ β)) :=
  not_qthm_of_countermodel tagModel rfl

/-- ✱37·71 as printed is not a theorem for every Lean function κ of a class, in any system, for the reason given at
    `not_qthm_star37_712_without_ext`. -/
theorem not_qthm_star37_71_without_ext {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (R : V .ind → V .ind → QF V) (β : V .ind → QF V) (κ : (V .ind → QF V) → QF V),
      QThm (S V) (imp (κ ⊂ R⃗ ʻʻ β) (descIC (relDescFunCI R⃗) fun T => clsClsEq κ (R⃗ ʻʻ (T ʻʻ κ ∩ β)))) :=
  fun h => not_qthm_tagExpr_red _ (qredOfIncl (h _ (fun x y => ident x y) (fun x => ident x x) tagExpr)
    (qredOfDescEq _ fun T => relImgCI _ (T ʻʻ tagExpr ∩ fun x => ident x x)))

/-- The same for ✱37·711. -/
theorem not_qthm_star37_711_without_ext {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (R : V .ind → V .ind → QF V) (β : V .ind → QF V) (κ : (V .ind → QF V) → QF V),
      QThm (S V) (imp (κ ⊂ R⃖ ʻʻ β) (descIC (relDescFunCI R⃖) fun T => clsClsEq κ (R⃖ ʻʻ (T ʻʻ κ ∩ β)))) :=
  fun h => not_qthm_tagExpr_red _ (qredOfIncl (h _ (fun x y => ident x y) (fun x => ident x x) tagExpr)
    (qredOfDescEq _ fun T => relImgCI _ (T ʻʻ tagExpr ∩ fun x => ident x x)))

/-- ✱37·706 for a predicative ψ!, where the premise is ✱20·11. -/
theorem check_star37_706_pred [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (ψ : V (Ty.pred1 (Ty.pred1 a))) :
    QThm S (iff (clsAll fun α => imp (α ∈ R⃗ ʻʻ β) (clsApp ψ α))
        (fimp (fun y => y ∈ β) fun y => descCls (R⃗ ʻ y) (clsApp ψ))) :=
  q37_706 R β (clsApp ψ) (clsExt_cls _)

/-- ✱37·712 with κ apparent: (κ) ranges over classes given by predicative functions, for which the premise is ✱20·11. -/
theorem check_star37_712_apparent [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (clsClsAll fun κ => iff (κ ⊂ R⃗ ʻʻ β) (clsEx fun γ => QF.and (γ ⊂ β) (clsClsEq κ (R⃗ ʻʻ γ)))) :=
  q10_11 fun φ => q37_712 R β (clsApp φ) (clsExt_cls _)

/-- ✱37·71 with κ apparent. -/
theorem check_star37_71_apparent [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) :
    QThm S (clsClsAll fun κ => imp (κ ⊂ R⃗ ʻʻ β) (descIC (relDescFunCI R⃗) fun T => clsClsEq κ (R⃗ ʻʻ (T ʻʻ κ ∩ β)))) :=
  q10_11 fun φ => q37_71 R β (clsApp φ) (clsExt_cls _)

/-- ✱37·77 with the whole proposition as the scope of ᗡ'R. -/
theorem check_star37_77_scope [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descCls (ᗡ ʻ R) fun δ => clsAll fun α => imp (clsClsMem α (relImgCI R⃗ δ)) (clsNonempty α)) :=
  QThm.mp (QThm.mp (q37_77 R) (q10_11_27 fun θ => QThm.mp (qiffMpr (qdescClsAt (q33_111 R) _ (clsExt_memImg R⃗ (pf θ))))
      (QL.t2_06 _ _ _)))
    (qiffMpr (qdescClsAt (q33_111 R) (fun δ => clsAll fun α => imp (clsClsMem α (relImgCI R⃗ δ)) (clsNonempty α))
      (clsExpr_ext
          (.all fun _ => .imp
              (.ex fun _ => .and (.all fun _ => .iff (.ex fun _ => .and (.clsMem _) (.const _)) (.const _))
        (.const _)) (.const _)))))

/-- ✱37·772 with Λ ∈ R⃗''ᗡ'R as the scope of ᗡ'R. -/
theorem check_star37_772_scope [Reducibility S] (R : V a → V b → QF V) :
    QThm S (.neg (descCls (ᗡ ʻ R) fun δ => clsClsMem Λ (relImgCI R⃗ δ))) :=
  QThm.mp (QThm.mp (q37_772 R) (qiffMp (qdescClsAt (q33_111 R) (fun δ => .neg (clsClsMem Λ (relImgCI R⃗ δ)))
    (clsExpr_ext
        (.neg (.ex fun _ => .and (.all fun _ => .iff (.ex fun _ => .and (.clsMem _) (.const _)) (.const _))
            (.const _)))))))
    (qiffMpr (qiffNeg (qdescClsAt (q33_111 R) _ (clsExt_memImg R⃗ Λ))))

/-- ✱37·371 `R_∈² = (R_∈)²` Df: α(R_∈²)γ is α = R''β and β = R''γ for some β. -/
theorem check_star37_371 [Reducibility S] (R : V a → V a → QF V) (α γ : V a → QF V) :
    QThm S (iff (relEpsSq R α γ) (clsEx fun β => QF.and (clsEq α (R ʻʻ β)) (clsEq β (R ʻʻ γ)))) :=
  q10_11_281 fun θ => QThm.mp (qandI (q37_101 R α (pf θ)) (q37_101 R (pf θ) γ)) (QL.t4_38 _ _ _ _)

end PM

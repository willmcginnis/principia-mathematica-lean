import PM.Types.TrueByShape
import PM.Types.KindConditions
/-!
  At which kinds the propositions of ✱63 to ✱65 can be read, and whether they are then true: one table, which Lean's
  kernel checks (docs/SIGNIFICANCE_63_65.md; claim B17 of docs/PM_CLAIMS.md).

  ✱63 to ✱65 have 115 propositions. Six have a general φ or f, and PM/Types/RangeOfSignificance.lean is about them. The
  other 109 are the rows of `table63`, `table64` and `table65`. Each is written once, as printed and without types.

  - `Print`: PM's letters, and its notations, each unfolding to PM's definition. A letter has a number. An apparent
    letter has the letter's own number, and so the same kind wherever it occurs in the formula.
  - `Row`: the number of the proposition and its page; the formula; the kinds of its real letters (`shown`), of its
    apparent letters (`hidden`) and those that belong to an ambiguous sign (`signs`, only for ι in ✱63·64); the kinds
    that each side asks for by itself; and why it is true.
  - `table_kinds`: every row is right about the kinds. For the whole: it can be read under an assignment just when the
    kinds of all its letters come from the patterns in the row (`Row.RightKinds`, first part). For the real letters
    alone: there are kinds for the rest at which it can be read, just when theirs come from the patterns (second
    part), and the kinds of the rest are then determined (third part). And the same for each side of an implication
    or equivalence. `table_readable`: every one can be read under some assignment.
  - `table_true`: every row is right about the truth. Three grounds are kept apart. `shape`: the proposition passes the
    test of PM/Types/TrueByShape.lean. `law`: it does not, and is proved here from propositions of the library. `thing`:
    it is true wherever it can be read if there is something of every type, and false of classes of individuals if there
    are no individuals. These are the three with ∃! before a type of which no member is named (✱63·18, ·181, ·382).
  - `exists63_18`, `exists63_181`, `exists63_382`: what these three ask for, exactly. The system proves each equivalent
    to ∃!V for the one type in question, which is ✱24·52. That is a theorem as soon as one thing of the type is given
    (`exists_univ`), and without any condition if the type is one of classes or of relations (`exists_univ_cls`,
    `exists_univ_rel`).

  What this is not. The conditions are read off the rules in `Reads` and `PReads`, the types that this library gives to
  the signs (docs/SIGNIFICANCE.md has them as a table). The proofs of the rows marked `shape` repeatedly use one fact,
  that t'x, t₀'α and the others stand for the class V of their kind. Nothing here counts as a proof of a proposition of
  ✱63 to ✱65: these chapters are not formalized.

  Every declaration here uses no axiom.
-/
namespace PM
open QF
open Arg (Sym)
namespace Signif

/-! ## PM's letters and notations -/
namespace Print
/-- PM's letters. Each has its own number. -/
abbrev x : Sign := .letter 0
@[inherit_doc x] abbrev y : Sign := .letter 1
@[inherit_doc x] abbrev z : Sign := .letter 2
@[inherit_doc x] abbrev α : Sign := .letter 3
@[inherit_doc x] abbrev β : Sign := .letter 4
@[inherit_doc x] abbrev γ : Sign := .letter 5
@[inherit_doc x] abbrev δ : Sign := .letter 6
@[inherit_doc x] abbrev κ : Sign := .letter 7
/-- PM's λ, a word of Lean's -/
abbrev lam : Sign := .letter 8
@[inherit_doc x] abbrev μ : Sign := .letter 9
@[inherit_doc x] abbrev P : Sign := .letter 10
@[inherit_doc x] abbrev Q : Sign := .letter 11
@[inherit_doc x] abbrev R : Sign := .letter 12
@[inherit_doc x] abbrev S : Sign := .letter 13
/-- The number of a letter (for other signs the value does not matter). -/
abbrev no : Sign → Nat
  | .letter n => n
  | .univ _ => 0
  | .null _ => 0
  | .one _ => 0
  | .two _ => 0
  | .compl _ => 0
  | .union _ _ => 0
  | .inter _ _ => 0
  | .unit _ => 0
  | .sum _ => 0
  | .dom _ => 0
  | .cdom _ => 0
  | .fld _ => 0
  | .ref _ => 0
  | .limDom _ _ => 0
  | .limCdom _ _ => 0
  | .limBoth _ _ _ => 0
  | .arrow _ _ => 0
  | .pair _ _ => 0
  | .img _ _ => 0
  | .rinter _ _ => 0
  | .rsum _ => 0
  | .cl _ => 0
  | .rl _ => 0
  | .iota _ => 0

/-- t₁'κ = t₀'s'κ (✱63·03) -/
abbrev t₁ (κ : Sign) : Sign := (Sign.sum κ).t0
/-- t₂'κ = t₁'t₁'κ (✱63·05) -/
abbrev t₂ (κ : Sign) : Sign := t₁ (t₁ κ)
/-- t'(α ↑ β), from which the double types of ✱64 are made -/
abbrev tArrow (α β : Sign) : Sign := (Sign.arrow α β).t
/-- a = b = c, that is a = b . b = c -/
abbrev eq3 (a b c : Sign) : Form := .and (.eq a b) (.eq b c)
/-- a = b = c = d -/
abbrev eq4 (a b c d : Sign) : Form := .and (.eq a b) (.and (.eq b c) (.eq c d))

@[inherit_doc Form.mem] scoped infix:50 " ∈ₛ " => Form.mem
@[inherit_doc Form.eq] scoped infix:50 " =ₛ " => Form.eq
@[inherit_doc eq3] scoped notation:50 a:51 " =ₛ " b:51 " =ₛ " c:51 => eq3 a b c
@[inherit_doc eq4] scoped notation:50 a:51 " =ₛ " b:51 " =ₛ " c:51 " =ₛ " d:51 => eq4 a b c d
@[inherit_doc Form.sub] scoped infix:50 " ⊂ₛ " => Form.sub
@[inherit_doc Form.rsub] scoped infix:50 " ⪽ₛ " => Form.rsub
@[inherit_doc Form.ex] scoped prefix:50 "∃!ₛ " => Form.ex
@[inherit_doc Form.rex] scoped prefix:50 "∃̇!ₛ " => Form.rex
@[inherit_doc Form.holds] scoped notation:50 x:51 " ⟪" R "⟫ " y:51 => Form.holds x R y
@[inherit_doc Form.and] scoped infixr:35 " ∧ₛ " => Form.and
/-- (x) . p -/
scoped notation:30 "∀ₛ " x:max ", " p:30 => Form.all (no x) p
@[inherit_doc Sign.union] scoped infixl:65 " ∪ₛ " => Sign.union
@[inherit_doc Sign.inter] scoped infixl:70 " ∩ₛ " => Sign.inter
@[inherit_doc Sign.rinter] scoped infixl:70 " ∩̇ₛ " => Sign.rinter
@[inherit_doc Sign.arrow] scoped infix:78 " ↑ₛ " => Sign.arrow
@[inherit_doc Sign.pair] scoped infix:78 " ↓ₛ " => Sign.pair
@[inherit_doc Sign.img] scoped infixr:80 " ʻʻₛ " => Sign.img
@[inherit_doc Sign.compl] scoped notation:max "−ₛ" α:max => Sign.compl α
@[inherit_doc Sign.unit] scoped notation:max "ιʻ" x:max => Sign.unit x
/-- ι''β, the class of the ι'x for x in β: the image of β by ι (✱37·01) -/
scoped notation:max "ιʻʻ" β:max => Sign.img (Sign.iota 0) β
@[inherit_doc Sign.sum] scoped notation:max "sₛʻ" κ:max => Sign.sum κ
@[inherit_doc Sign.rsum] scoped notation:max "ṡₛʻ" l:max => Sign.rsum l
@[inherit_doc Sign.cl] scoped notation:max "Clʻ" α:max => Sign.cl α
@[inherit_doc Sign.rl] scoped notation:max "Rlʻ" P:max => Sign.rl P
@[inherit_doc Sign.dom] scoped notation:max "Dʻ" R:max => Sign.dom R
@[inherit_doc Sign.cdom] scoped notation:max "ᗡʻ" R:max => Sign.cdom R
@[inherit_doc Sign.fld] scoped notation:max "Cʻ" R:max => Sign.fld R
/-- R⃗ (✱32·01) -/
scoped notation:max "refₛ " R:max => Sign.ref R
/-- sg'R, which is R⃗ (✱32·03·23) -/
scoped notation:max "sgʻ" R:max => Sign.ref R
/-- t'x = ι'x ∪ −ι'x (✱63·01) -/
scoped notation:max "tʻ" x:max => Sign.t x
/-- t₀'α = α ∪ −α (✱63·02) -/
scoped notation:max "t₀ʻ" α:max => Sign.t0 α
@[inherit_doc t₁] scoped notation:max "t₁ʻ" κ:max => t₁ κ
@[inherit_doc t₂] scoped notation:max "t₂ʻ" κ:max => t₂ κ
/-- t²'x = t't'x (✱63·04) -/
scoped notation:max "t²ʻ" x:max => Sign.t2 x
/-- t₀₀'α = t'(t₀'α ↑ t₀'α) (✱64·01) -/
scoped notation:max "t₀₀ʻ" α:max => tArrow (Sign.t0 α) (Sign.t0 α)
/-- t¹¹'x = t'(t'x ↑ t'x) (✱64·011) -/
scoped notation:max "t¹¹ʻ" x:max => tArrow (Sign.t x) (Sign.t x)
/-- t²²'x = t'(t²'x ↑ t²'x) (✱64·014) -/
scoped notation:max "t²²ʻ" x:max => tArrow (Sign.t2 x) (Sign.t2 x)
/-- t₁₁'α = t'(t₁'α ↑ t₁'α) (✱64·022) -/
scoped notation:max "t₁₁ʻ" α:max => tArrow (t₁ α) (t₁ α)
/-- t₂₂'α = t'(t₂'α ↑ t₂'α), after "etc." (p. 430) -/
scoped notation:max "t₂₂ʻ" α:max => tArrow (t₂ α) (t₂ α)
/-- αₓ = α ∩ t'x (✱65·01) -/
scoped notation:max α:max "₍" x "₎" => Sign.inter α (Sign.t x)
/-- α(x) = α ∩ t't'x (✱65·02) -/
scoped notation:max α:max "⸨" x "⸩" => Sign.inter α (Sign.t (Sign.t x))
/-- Rₓ = (t'x) ↿ R (✱65·03) -/
scoped notation:max R:max "₍" x "₎ᵣ" => Sign.limDom (Sign.t x) R
/-- R(x) = (t²'x) ↿ R (✱65·04) -/
scoped notation:max R:max "⸨" x "⸩ᵣ" => Sign.limDom (Sign.t2 x) R
/-- R₍ₓ,ᵧ₎ = (t'x) ↿ R ↾ (t'y) (✱65·1) -/
scoped notation:max R:max "₍" x ", " y "₎" => Sign.limBoth (Sign.t x) R (Sign.t y)
/-- R(xᵧ) = (t²'x) ↿ R ↾ (t'y) (✱65·11) -/
scoped notation:max R:max "⸨" x "⸤" y "⸩" => Sign.limBoth (Sign.t2 x) R (Sign.t y)
/-- R(x, y) = (t²'x) ↿ R ↾ (t²'y) (✱65·12) -/
scoped notation:max R:max "⸨" x ", " y "⸩" => Sign.limBoth (Sign.t2 x) R (Sign.t2 y)
/-- any kind; the same in both places in one row -/
abbrev τ : Pat Nat := .unk 0
/-- any other kind, or the same -/
abbrev σ : Pat Nat := .unk 1
/-- a third -/
abbrev υ : Pat Nat := .unk 2
/-- the letter x with the pattern p -/
scoped notation:20 x:21 " ∶ " p:21 => (no x, p)
end Print

/-! ## The rows -/

set_option genInjectivity false in
/-- The main form of a proposition: p, or p . ⊃ . q, or p . ≡ . q . ≡ . r …, which is the product of its links. -/
inductive Body where
  /-- p -/
  | one (p : Form)
  /-- p . ⊃ . q -/
  | imp (p q : Form)
  /-- p . ≡ . q . ≡ . r … -/
  | iffs (l : List Form)
/-- the product of the links of a chain of equivalences -/
def links : List Form → Form
  | [] => .all 0 (.eq (.letter 0) (.letter 0))
  | [p] => p
  | [p, q] => .iff p q
  | p :: q :: r :: l => .and (.iff p q) (links (q :: r :: l))
/-- the formula -/
def Body.form : Body → Form
  | .one p => p
  | .imp p q => .imp p q
  | .iffs l => links l
/-- its sides: the two of an implication, the members of a chain of equivalences -/
def Body.sides : Body → List Form
  | .one _ => []
  | .imp p q => [p, q]
  | .iffs l => l

/-- Why a proposition is true wherever it can be read. -/
inductive Ground where
  /-- It passes the test `Form.sure`. -/
  | shape
  /-- It does not, and it is proved here from propositions of the library (`laws`). -/
  | law
  /-- It is so if there is something of every type, and is not true wherever it can be read. -/
  | thing
set_option genInjectivity false in
/-- One proposition. -/
structure Row where
  /-- PM's number -/
  number : String
  /-- the page of the 1910 print -/
  page : Nat
  /-- the proposition as printed -/
  body : Body
  /-- the kinds of its real letters -/
  shown : Cond
  /-- the kinds of its apparent letters -/
  hidden : Cond := []
  /-- the kinds that belong to the numbers of V, Λ, 1, 2 and ι in it -/
  signs : Cond := []
  /-- the kinds that each side asks for by itself, for the letters in it; none, if each side has all the letters and
      asks for the same as the whole -/
  sides : Option (List Cond) := none
  /-- why it is true -/
  ground : Ground := .shape
/-- the formula -/
def Row.form (r : Row) : Form := r.body.form
/-- What each side asks for is what the list says. -/
def SidesAre : List Form → List Cond → Prop
  | [], [] => True
  | p :: l, c :: m => (∀ Γ : Kinds, Compat Γ p ↔ ∃ τ, Fits Γ.letter τ c) ∧ SidesAre l m
  | [], _ :: _ => False
  | _ :: _, [] => False
/-- The row is right about the kinds: of all the letters, of the real ones, that these determine the others, and of
    each side. -/
structure Row.RightKinds (r : Row) : Prop where
  /-- It can be read under Γ just when the kinds of all its letters and ambiguous signs come from the patterns. -/
  whole : ∀ Γ : Kinds, Compat Γ r.form ↔ ∃ τ, Fits Γ.letter τ (r.shown ++ r.hidden) ∧ Fits Γ.sign τ r.signs
  /-- There are kinds for the apparent letters and the ambiguous signs at which it can be read, just when the kinds of
      the real letters come from the patterns. -/
  real : ∀ Γ : Kinds, (∃ Γ' : Kinds, (∀ n, inList n r.shown.keys = true → Γ'.letter n = Γ.letter n)
      ∧ Compat Γ' r.form) ↔
    ∃ τ, Fits Γ.letter τ r.shown
  /-- And the kinds of the real letters determine those of the others. -/
  rest : ∀ (Γ Γ' : Kinds), (∀ n, inList n r.shown.keys = true → Γ.letter n = Γ'.letter n) → Compat Γ r.form →
    Compat Γ' r.form → (∀ n, inList n r.hidden.keys = true → Γ.letter n = Γ'.letter n) ∧
      ∀ n, inList n r.signs.keys = true → Γ.sign n = Γ'.sign n
  /-- What each side asks for by itself. -/
  sides : SidesAre r.body.sides (r.sides.getD (r.body.sides.map fun _ => r.shown))
/-- the check of the sides -/
def checkSides : List Form → List Cond → Bool
  | [], [] => true
  | p :: l, c :: m => condIs p c [] && checkSides l m
  | [], _ :: _ => false
  | _ :: _, [] => false
theorem sidesAre_of : (l : List Form) → (m : List Cond) → checkSides l m = true → SidesAre l m
  | [], [], _ => trivial
  | _ :: l, _ :: m, h => ⟨fun Γ => (condIs_iff (and_true' h).1 Γ).trans
      ⟨fun ⟨τ, a, _⟩ => ⟨τ, a⟩, fun ⟨τ, a⟩ => ⟨τ, a, trivial⟩⟩, sidesAre_of l m (and_true' h).2⟩
/-- the check of a row -/
def Row.checkKinds (r : Row) : Bool :=
  condIs r.form (r.shown ++ r.hidden) r.signs && ((r.shown.apart r.hidden && (r.hidden.once && r.signs.once)) &&
    ((r.shown.coversAll r.hidden && r.shown.coversAll r.signs) &&
      checkSides r.body.sides (r.sides.getD (r.body.sides.map fun _ => r.shown))))
theorem Row.kinds_of {r : Row} (h : r.checkKinds = true) : r.RightKinds :=
  have ⟨h1, h⟩ := and_true' h
  have ⟨h2, h⟩ := and_true' h
  have ⟨h3, h4⟩ := and_true' h
  ⟨condIs_iff h1, condIs_shown h1 ⟨(and_true' h2).1, and_true' (and_true' h2).2⟩,
    fun _ _ => condIs_settled h1 (and_true' h3), sidesAre_of _ _ h4⟩

section
open Print
/-- ✱63: 64 propositions -/
def table63 : List Row := [
  { number := "63·1", page := 422, body := .one (∀ₛ x, x ∈ₛ t₀ʻα), shown := [α ∶ .cls τ], hidden := [x ∶ τ] },
  { number := "63·101", page := 422, body := .one (tʻx =ₛ t₀ʻιʻx =ₛ ιʻx ∪ₛ −ₛιʻx), shown := [x ∶ τ] },
  { number := "63·102", page := 422, body := .one (∀ₛ y, y ∈ₛ tʻx), shown := [x ∶ τ], hidden := [y ∶ τ] },
  { number := "63·103", page := 422, body := .one (x ∈ₛ tʻx), shown := [x ∶ τ] },
  { number := "63·105", page := 422, body := .one (α ⊂ₛ t₀ʻα), shown := [α ∶ .cls τ] },
  { number := "63·106", page := 422, body := .one (t₀ʻα =ₛ t₀ʻ−ₛα), shown := [α ∶ .cls τ] },
  { number := "63·11", page := 422, body := .imp (x ∈ₛ t₀ʻα) (tʻx =ₛ α ∪ₛ −ₛα =ₛ t₀ʻα),
    shown := [x ∶ τ, α ∶ .cls τ] },
  { number := "63·14", page := 422, body := .imp (∀ₛ x, x ∈ₛ α) (t₀ʻα =ₛ α), shown := [α ∶ .cls τ],
    hidden := [x ∶ τ], sides := some [[x ∶ τ, α ∶ .cls τ], [α ∶ .cls τ]], ground := .law },
  { number := "63·15", page := 422, body := .one (t₀ʻtʻx =ₛ tʻx), shown := [x ∶ τ] },
  { number := "63·151", page := 422, body := .one (t₀ʻt₀ʻα =ₛ t₀ʻα), shown := [α ∶ .cls τ] },
  { number := "63·152", page := 422, body := .one (x ∈ₛ t₀ʻtʻx), shown := [x ∶ τ] },
  { number := "63·16", page := 423, body := .iffs [x ∈ₛ tʻy, y ∈ₛ tʻx, ∃!ₛ tʻx ∩ₛ tʻy, tʻx =ₛ tʻy],
    shown := [x ∶ τ, y ∶ τ] },
  { number := "63·17", page := 423, body := .imp (y ∈ₛ tʻx ∧ₛ z ∈ₛ tʻy) (z ∈ₛ tʻx), shown := [x ∶ τ, y ∶ τ, z ∶ τ],
    sides := some [[x ∶ τ, y ∶ τ, z ∶ τ], [x ∶ τ, z ∶ τ]] },
  { number := "63·18", page := 423, body := .one (∃!ₛ t₀ʻα), shown := [α ∶ .cls τ], ground := .thing },
  { number := "63·181", page := 423, body := .iffs [α ⊂ₛ t₀ʻβ, β ⊂ₛ t₀ʻα, ∃!ₛ t₀ʻα ∩ₛ t₀ʻβ, t₀ʻα =ₛ t₀ʻβ],
    shown := [α ∶ .cls τ, β ∶ .cls τ], ground := .thing },
  { number := "63·182", page := 423, body := .imp (α ⊂ₛ t₀ʻβ ∧ₛ β ⊂ₛ t₀ʻγ) (α ⊂ₛ t₀ʻγ),
    shown := [α ∶ .cls τ, β ∶ .cls τ, γ ∶ .cls τ],
    sides := some [[α ∶ .cls τ, β ∶ .cls τ, γ ∶ .cls τ], [α ∶ .cls τ, γ ∶ .cls τ]] },
  { number := "63·19", page := 423, body := .one (tʻt₀ʻα =ₛ tʻα), shown := [α ∶ .cls τ] },
  { number := "63·191", page := 424, body := .one (t₀ʻα ∈ₛ tʻα), shown := [α ∶ .cls τ] },
  { number := "63·2", page := 424, body := .imp (x ∈ₛ t₀ʻα ∧ₛ α ∈ₛ t₀ʻκ) (t²ʻx =ₛ tʻα =ₛ t₀ʻκ),
    shown := [x ∶ τ, α ∶ .cls τ, κ ∶ .cls (.cls τ)] },
  { number := "63·21", page := 424, body := .iffs [α ⊂ₛ tʻx, t₀ʻα =ₛ tʻx], shown := [x ∶ τ, α ∶ .cls τ] },
  { number := "63·22", page := 424, body := .iffs [α ⊂ₛ tʻx, x ∈ₛ t₀ʻα, tʻx =ₛ t₀ʻα], shown := [x ∶ τ, α ∶ .cls τ] },
  { number := "63·23", page := 424, body := .imp (α ⊂ₛ tʻx ∧ₛ κ ⊂ₛ tʻα) (t²ʻx =ₛ tʻα =ₛ t₀ʻκ),
    shown := [x ∶ τ, α ∶ .cls τ, κ ∶ .cls (.cls τ)] },
  { number := "63·3", page := 424, body := .imp (∀ₛ α, α ∈ₛ κ) (∀ₛ x, x ∈ₛ sₛʻκ), shown := [κ ∶ .cls (.cls τ)],
    hidden := [α ∶ .cls τ, x ∶ τ], sides := some [[α ∶ τ, κ ∶ .cls τ], [x ∶ τ, κ ∶ .cls (.cls τ)]], ground := .law },
  { number := "63·31", page := 424, body := .one (sₛʻ(κ ∪ₛ −ₛκ) =ₛ sₛʻκ ∪ₛ −ₛsₛʻκ), shown := [κ ∶ .cls (.cls τ)] },
  { number := "63·32", page := 424, body := .one (t₁ʻκ =ₛ sₛʻt₀ʻκ), shown := [κ ∶ .cls (.cls τ)] },
  { number := "63·321", page := 425, body := .one (t₁ʻκ =ₛ t₁ʻt₀ʻκ =ₛ t₀ʻt₁ʻκ), shown := [κ ∶ .cls (.cls τ)] },
  { number := "63·33", page := 425, body := .imp (t₀ʻκ =ₛ t₀ʻlam) (t₁ʻκ =ₛ t₁ʻlam),
    shown := [κ ∶ .cls (.cls τ), lam ∶ .cls (.cls τ)],
    sides := some [[κ ∶ .cls τ, lam ∶ .cls τ], [κ ∶ .cls (.cls τ), lam ∶ .cls (.cls τ)]] },
  { number := "63·34", page := 425, body := .one (t₁ʻtʻα =ₛ t₀ʻα =ₛ sₛʻtʻα), shown := [α ∶ .cls τ] },
  { number := "63·35", page := 425, body := .imp (tʻα =ₛ tʻβ) (t₀ʻα =ₛ t₀ʻβ), shown := [α ∶ .cls τ, β ∶ .cls τ],
    sides := some [[α ∶ τ, β ∶ τ], [α ∶ .cls τ, β ∶ .cls τ]] },
  { number := "63·36", page := 425, body := .imp (tʻκ =ₛ tʻlam) (t₁ʻκ =ₛ t₁ʻlam),
    shown := [κ ∶ .cls (.cls τ), lam ∶ .cls (.cls τ)],
    sides := some [[κ ∶ τ, lam ∶ τ], [κ ∶ .cls (.cls τ), lam ∶ .cls (.cls τ)]] },
  { number := "63·361", page := 425, body := .imp (t₀ʻα =ₛ t₀ʻβ) (tʻα =ₛ tʻβ), shown := [α ∶ .cls τ, β ∶ .cls τ],
    sides := some [[α ∶ .cls τ, β ∶ .cls τ], [α ∶ τ, β ∶ τ]] },
  { number := "63·37", page := 425, body := .iffs [t₀ʻα =ₛ t₀ʻβ, tʻα =ₛ tʻβ], shown := [α ∶ .cls τ, β ∶ .cls τ],
    sides := some [[α ∶ .cls τ, β ∶ .cls τ], [α ∶ τ, β ∶ τ]] },
  { number := "63·371", page := 425, body := .iffs [β ⊂ₛ t₀ʻα, β ∈ₛ tʻα], shown := [α ∶ .cls τ, β ∶ .cls τ],
    sides := some [[α ∶ .cls τ, β ∶ .cls τ], [α ∶ τ, β ∶ τ]] },
  { number := "63·38", page := 425, body := .imp (α ∈ₛ t₀ʻκ ∧ₛ x ∈ₛ t₀ʻα) (tʻx =ₛ t₀ʻα =ₛ t₁ʻκ),
    shown := [x ∶ τ, α ∶ .cls τ, κ ∶ .cls (.cls τ)] },
  { number := "63·381", page := 425, body := .imp (x ∈ₛ t₁ʻκ) (tʻx =ₛ t₁ʻκ), shown := [x ∶ τ, κ ∶ .cls (.cls τ)] },
  { number := "63·382", page := 426, body := .one (∃!ₛ t₁ʻκ), shown := [κ ∶ .cls (.cls τ)], ground := .thing },
  { number := "63·383", page := 426, body := .one (tʻt₁ʻκ =ₛ t₀ʻκ), shown := [κ ∶ .cls (.cls τ)] },
  { number := "63·384", page := 426, body := .imp (t₁ʻκ =ₛ t₁ʻlam) (t₀ʻκ =ₛ t₀ʻlam ∧ₛ tʻκ =ₛ tʻlam),
    shown := [κ ∶ .cls (.cls τ), lam ∶ .cls (.cls τ)],
    sides := some [[κ ∶ .cls (.cls τ), lam ∶ .cls (.cls τ)], [κ ∶ .cls τ, lam ∶ .cls τ]] },
  { number := "63·39", page := 426, body := .iffs [t₁ʻκ =ₛ t₁ʻlam, t₀ʻκ =ₛ t₀ʻlam, tʻκ =ₛ tʻlam],
    shown := [κ ∶ .cls (.cls τ), lam ∶ .cls (.cls τ)],
    sides := some [[κ ∶ .cls (.cls τ), lam ∶ .cls (.cls τ)], [κ ∶ .cls τ, lam ∶ .cls τ], [κ ∶ τ, lam ∶ τ]] },
  { number := "63·391", page := 426, body := .iffs [tʻx =ₛ tʻy, t²ʻx =ₛ t²ʻy], shown := [x ∶ τ, y ∶ τ] },
  { number := "63·392", page := 426, body := .iffs [t₂ʻκ =ₛ t₂ʻlam, t₁ʻκ =ₛ t₁ʻlam, t₀ʻκ =ₛ t₀ʻlam],
    shown := [κ ∶ .cls (.cls (.cls τ)), lam ∶ .cls (.cls (.cls τ))],
    sides := some [[κ ∶ .cls (.cls (.cls τ)), lam ∶ .cls (.cls (.cls τ))], [κ ∶ .cls (.cls τ), lam ∶ .cls (.cls τ)],
      [κ ∶ .cls τ, lam ∶ .cls τ]] },
  { number := "63·4", page := 426, body := .imp (α ∈ₛ t₀ʻκ ∧ₛ κ ∈ₛ t₀ʻlam) (t₀ʻα =ₛ t₁ʻκ =ₛ t₂ʻlam),
    shown := [α ∶ .cls τ, κ ∶ .cls (.cls τ), lam ∶ .cls (.cls (.cls τ))],
    sides := some [[α ∶ τ, κ ∶ .cls τ, lam ∶ .cls (.cls τ)], [α ∶ .cls τ, κ ∶ .cls (.cls τ),
      lam ∶ .cls (.cls (.cls τ))]] },
  { number := "63·41", page := 426, body := .one (tʻt₂ʻlam =ₛ t₁ʻlam), shown := [lam ∶ .cls (.cls (.cls τ))] },
  { number := "63·42", page := 426, body := .one (t²ʻt₂ʻlam =ₛ t₀ʻlam), shown := [lam ∶ .cls (.cls (.cls τ))] },
  { number := "63·43", page := 426, body := .one (t₁ʻt²ʻx =ₛ tʻx), shown := [x ∶ τ] },
  { number := "63·44", page := 426, body := .one (t₂ʻt²ʻα =ₛ t₀ʻα), shown := [α ∶ .cls τ] },
  { number := "63·5", page := 426, body := .iffs [x ∈ₛ t₀ʻα, α ∈ₛ t²ʻx, α ⊂ₛ tʻx, tʻx =ₛ t₀ʻα],
    shown := [x ∶ τ, α ∶ .cls τ] },
  { number := "63·51", page := 427, body := .iffs [α ∈ₛ t₀ʻκ, α ⊂ₛ t₁ʻκ, κ ⊂ₛ tʻα, tʻα =ₛ t₀ʻκ],
    shown := [α ∶ .cls τ, κ ∶ .cls (.cls τ)],
    sides := some [[α ∶ τ, κ ∶ .cls τ], [α ∶ .cls τ, κ ∶ .cls (.cls τ)], [α ∶ τ, κ ∶ .cls τ], [α ∶ τ, κ ∶ .cls τ]] },
  { number := "63·52", page := 427,
    body := .iffs [α ∈ₛ t₁ʻlam, α ⊂ₛ t₂ʻlam, lam ⊂ₛ t²ʻα, tʻα =ₛ t₁ʻlam, t²ʻα =ₛ t₀ʻlam],
    shown := [α ∶ .cls τ, lam ∶ .cls (.cls (.cls τ))],
    sides := some [[α ∶ τ, lam ∶ .cls (.cls τ)], [α ∶ .cls τ, lam ∶ .cls (.cls (.cls τ))], [α ∶ τ,
      lam ∶ .cls (.cls τ)], [α ∶ τ, lam ∶ .cls (.cls τ)], [α ∶ τ, lam ∶ .cls (.cls τ)]] },
  { number := "63·53", page := 427, body := .iffs [x ∈ₛ t₀ʻα, t²ʻx =ₛ tʻα, tʻx =ₛ t₀ʻα],
    shown := [x ∶ τ, α ∶ .cls τ] },
  { number := "63·54", page := 427, body := .iffs [α ∈ₛ t₀ʻκ, t₀ʻα =ₛ t₁ʻκ, tʻα =ₛ t₀ʻκ, t²ʻα =ₛ tʻκ],
    shown := [α ∶ .cls τ, κ ∶ .cls (.cls τ)],
    sides := some [[α ∶ τ, κ ∶ .cls τ], [α ∶ .cls τ, κ ∶ .cls (.cls τ)], [α ∶ τ, κ ∶ .cls τ], [α ∶ τ, κ ∶ .cls τ]] },
  { number := "63·55", page := 427,
    body := .iffs [κ ∈ₛ t₀ʻlam, t₁ʻκ =ₛ t₂ʻlam, t₀ʻκ =ₛ t₁ʻlam, tʻκ =ₛ t₀ʻlam, t²ʻκ =ₛ tʻlam],
    shown := [κ ∶ .cls (.cls τ), lam ∶ .cls (.cls (.cls τ))],
    sides := some [[κ ∶ τ, lam ∶ .cls τ], [κ ∶ .cls (.cls τ), lam ∶ .cls (.cls (.cls τ))], [κ ∶ .cls τ,
      lam ∶ .cls (.cls τ)], [κ ∶ τ, lam ∶ .cls τ], [κ ∶ τ, lam ∶ .cls τ]] },
  { number := "63·56", page := 428, body := .iffs [x ∈ₛ t₁ʻκ, tʻx =ₛ t₁ʻκ, t²ʻx =ₛ t₀ʻκ],
    shown := [x ∶ τ, κ ∶ .cls (.cls τ)] },
  { number := "63·57", page := 428, body := .iffs [α ∈ₛ t₁ʻlam, t₀ʻα =ₛ t₂ʻlam, tʻα =ₛ t₁ʻlam, t²ʻα =ₛ t₀ʻlam],
    shown := [α ∶ .cls τ, lam ∶ .cls (.cls (.cls τ))],
    sides := some [[α ∶ τ, lam ∶ .cls (.cls τ)], [α ∶ .cls τ, lam ∶ .cls (.cls (.cls τ))], [α ∶ τ,
      lam ∶ .cls (.cls τ)], [α ∶ τ, lam ∶ .cls (.cls τ)]] },
  { number := "63·61", page := 428, body := .one (t²ʻx =ₛ tʻιʻx), shown := [x ∶ τ] },
  { number := "63·62", page := 428, body := .imp (x ∈ₛ t₀ʻα) (ιʻx ∈ₛ tʻα ∧ₛ tʻιʻx =ₛ tʻα),
    shown := [x ∶ τ, α ∶ .cls τ] },
  { number := "63·621", page := 428, body := .imp (x ∈ₛ α) (ιʻx ∈ₛ tʻα ∧ₛ tʻιʻx =ₛ tʻα),
    shown := [x ∶ τ, α ∶ .cls τ] },
  { number := "63·63", page := 428, body := .imp (x ∈ₛ t₀ʻα) (ιʻιʻx ∈ₛ t²ʻα ∧ₛ tʻιʻιʻx =ₛ t²ʻα),
    shown := [x ∶ τ, α ∶ .cls τ] },
  { number := "63·64", page := 428, body := .one (tʻβ =ₛ t₀ʻιʻʻβ), shown := [β ∶ .cls τ], signs := [(0, τ)] },
  { number := "63·65", page := 428, body := .one (Clʻt₀ʻα =ₛ tʻα), shown := [α ∶ .cls τ] },
  { number := "63·66", page := 428, body := .one (Clʻtʻx =ₛ t²ʻx), shown := [x ∶ τ] },
  { number := "63·661", page := 428, body := .one (tʻClʻα =ₛ t²ʻα), shown := [α ∶ .cls τ] },
  { number := "63·67", page := 428, body := .one (Clʻt₁ʻκ =ₛ t₀ʻκ), shown := [κ ∶ .cls (.cls τ)] },
  { number := "63·68", page := 428, body := .one (Clʻt₂ʻκ =ₛ t₁ʻκ), shown := [κ ∶ .cls (.cls (.cls τ))] }]
/-- ✱64: 34 propositions -/
def table64 : List Row := [
  { number := "64·1", page := 430, body := .one (α ↑ₛ α ∈ₛ t₀₀ʻα), shown := [α ∶ .cls τ] },
  { number := "64·11", page := 430, body := .one (t₀₀ʻα =ₛ tʻ(α ↑ₛ α)), shown := [α ∶ .cls τ] },
  { number := "64·12", page := 430, body := .one (α ↑ₛ β ∈ₛ tʻ(t₀ʻα ↑ₛ t₀ʻβ)), shown := [α ∶ .cls τ, β ∶ .cls σ] },
  { number := "64·13", page := 431, body := .one (tʻ(t₀ʻα ↑ₛ t₀ʻβ) =ₛ tʻ(α ↑ₛ β)),
    shown := [α ∶ .cls τ, β ∶ .cls σ] },
  { number := "64·14", page := 431, body := .one (∀ₛ x, ∀ₛ y, x ⟪(t₀ʻα ↑ₛ t₀ʻβ)⟫ y),
    shown := [α ∶ .cls τ, β ∶ .cls σ], hidden := [x ∶ τ, y ∶ σ] },
  { number := "64·15", page := 431, body := .one (∀ₛ R, R ⪽ₛ t₀ʻα ↑ₛ t₀ʻβ), shown := [α ∶ .cls τ, β ∶ .cls σ],
    hidden := [R ∶ .rel τ σ] },
  { number := "64·16", page := 431, body := .iffs [R ⪽ₛ t₀ʻα ↑ₛ t₀ʻβ, R ∈ₛ tʻ(t₀ʻα ↑ₛ t₀ʻβ)],
    shown := [α ∶ .cls τ, β ∶ .cls σ, R ∶ .rel τ σ] },
  { number := "64·2", page := 431, body := .imp (∃̇!ₛ R ∩̇ₛ S) (S ∈ₛ tʻR ∧ₛ tʻR =ₛ tʻS),
    shown := [R ∶ .rel τ σ, S ∶ .rel τ σ], sides := some [[R ∶ .rel τ σ, S ∶ .rel τ σ], [R ∶ τ, S ∶ τ]] },
  { number := "64·201", page := 431, body := .imp (R ⪽ₛ S) (R ∈ₛ tʻS ∧ₛ tʻR =ₛ tʻS),
    shown := [R ∶ .rel τ σ, S ∶ .rel τ σ], sides := some [[R ∶ .rel τ σ, S ∶ .rel τ σ], [R ∶ τ, S ∶ τ]] },
  { number := "64·21", page := 431, body := .imp (x ⟪R⟫ y) (R ∈ₛ tʻ(tʻx ↑ₛ tʻy)),
    shown := [x ∶ τ, y ∶ σ, R ∶ .rel τ σ] },
  { number := "64·22", page := 431, body := .one (R ∈ₛ tʻ(t₀ʻDʻR ↑ₛ t₀ʻᗡʻR)), shown := [R ∶ .rel τ σ] },
  { number := "64·23", page := 431, body := .one (tʻR =ₛ tʻṡₛʻtʻR), shown := [R ∶ .rel τ σ] },
  { number := "64·231", page := 431, body := .imp (R ∈ₛ tʻQ) (DʻR ∈ₛ tʻDʻQ ∧ₛ ᗡʻR ∈ₛ tʻᗡʻQ ∧ₛ CʻR ∈ₛ tʻCʻQ),
    shown := [Q ∶ .rel τ τ, R ∶ .rel τ τ], sides := some [[Q ∶ τ, R ∶ τ], [Q ∶ .rel τ τ, R ∶ .rel τ τ]] },
  { number := "64·24", page := 432, body := .iffs [R ∈ₛ tʻQ, CʻR ∈ₛ tʻCʻQ, t₀ʻCʻR =ₛ t₀ʻCʻQ],
    shown := [Q ∶ .rel τ τ, R ∶ .rel τ τ],
    sides := some [[Q ∶ τ, R ∶ τ], [Q ∶ .rel τ τ, R ∶ .rel τ τ], [Q ∶ .rel τ τ, R ∶ .rel τ τ]] },
  { number := "64·3", page := 432, body := .iffs [t₀₀ʻα =ₛ t₀₀ʻβ, α ∈ₛ tʻβ, tʻα =ₛ tʻβ, t₀ʻα =ₛ t₀ʻβ],
    shown := [α ∶ .cls τ, β ∶ .cls τ],
    sides := some [[α ∶ .cls τ, β ∶ .cls τ], [α ∶ τ, β ∶ τ], [α ∶ τ, β ∶ τ], [α ∶ .cls τ, β ∶ .cls τ]] },
  { number := "64·31", page := 432, body := .one (t¹¹ʻx =ₛ t₀₀ʻtʻx), shown := [x ∶ τ] },
  { number := "64·311", page := 432, body := .one (t₁₁ʻα =ₛ t₀₀ʻt₁ʻα), shown := [α ∶ .cls (.cls τ)] },
  { number := "64·312", page := 432, body := .one (t²²ʻx =ₛ t¹¹ʻtʻx =ₛ t₀₀ʻt²ʻx), shown := [x ∶ τ] },
  { number := "64·313", page := 432, body := .one (t₂₂ʻα =ₛ t₁₁ʻt₁ʻα =ₛ t₀₀ʻt₂ʻα),
    shown := [α ∶ .cls (.cls (.cls τ))] },
  { number := "64·32", page := 432,
    body := .iffs [t₂₂ʻα =ₛ t₂₂ʻβ, t₁₁ʻα =ₛ t₁₁ʻβ, t₀₀ʻα =ₛ t₀₀ʻβ, t¹¹ʻα =ₛ t¹¹ʻβ, t²²ʻα =ₛ t²²ʻβ, α ∈ₛ tʻβ,
      tʻα =ₛ tʻβ], shown := [α ∶ .cls (.cls (.cls τ)), β ∶ .cls (.cls (.cls τ))],
    sides := some [[α ∶ .cls (.cls (.cls τ)), β ∶ .cls (.cls (.cls τ))], [α ∶ .cls (.cls τ), β ∶ .cls (.cls τ)],
      [α ∶ .cls τ, β ∶ .cls τ], [α ∶ τ, β ∶ τ], [α ∶ τ, β ∶ τ], [α ∶ τ, β ∶ τ], [α ∶ τ, β ∶ τ]] },
  { number := "64·33", page := 432,
    body := .iffs [α ∈ₛ t₀ʻμ, t₁₁ʻα =ₛ t₂₂ʻμ, t₀₀ʻα =ₛ t₁₁ʻμ, t¹¹ʻα =ₛ t₀₀ʻμ, t²²ʻα =ₛ t¹¹ʻμ, tʻα =ₛ t₀ʻμ],
    shown := [α ∶ .cls (.cls τ), μ ∶ .cls (.cls (.cls τ))],
    sides := some [[α ∶ τ, μ ∶ .cls τ], [α ∶ .cls (.cls τ), μ ∶ .cls (.cls (.cls τ))], [α ∶ .cls τ,
      μ ∶ .cls (.cls τ)], [α ∶ τ, μ ∶ .cls τ], [α ∶ τ, μ ∶ .cls τ], [α ∶ τ, μ ∶ .cls τ]] },
  { number := "64·34", page := 432,
    body := .iffs [α ∈ₛ t₁ʻμ, t₀₀ʻα =ₛ t₂₂ʻμ, t¹¹ʻα =ₛ t₁₁ʻμ, t²²ʻα =ₛ t₀₀ʻμ, t²ʻα =ₛ t₀ʻμ],
    shown := [α ∶ .cls τ, μ ∶ .cls (.cls (.cls τ))],
    sides := some [[α ∶ τ, μ ∶ .cls (.cls τ)], [α ∶ .cls τ, μ ∶ .cls (.cls (.cls τ))], [α ∶ τ, μ ∶ .cls (.cls τ)],
      [α ∶ τ, μ ∶ .cls (.cls τ)], [α ∶ τ, μ ∶ .cls (.cls τ)]] },
  { number := "64·5", page := 433, body := .one (Rlʻ(t₀ʻα ↑ₛ t₀ʻβ) =ₛ tʻ(t₀ʻα ↑ₛ t₀ʻβ) =ₛ tʻ(α ↑ₛ β)),
    shown := [α ∶ .cls τ, β ∶ .cls σ] },
  { number := "64·51", page := 433, body := .one (x ↓ₛ y ∈ₛ tʻ(tʻx ↑ₛ tʻy)), shown := [x ∶ τ, y ∶ σ] },
  { number := "64·52", page := 433, body := .imp (x ∈ₛ t₀ʻα ∧ₛ y ∈ₛ t₀ʻβ) (x ↓ₛ y ∈ₛ tʻ(t₀ʻα ↑ₛ t₀ʻβ)),
    shown := [x ∶ τ, y ∶ σ, α ∶ .cls τ, β ∶ .cls σ] },
  { number := "64·53", page := 433, body := .imp (x ∈ₛ t₀ʻα ∧ₛ δ ⊂ₛ t₀ʻβ) ((ιʻx) ↓ₛ δ ∈ₛ tʻ(tʻα ↑ₛ tʻβ)),
    shown := [x ∶ τ, α ∶ .cls τ, β ∶ .cls σ, δ ∶ .cls σ],
    sides := some [[x ∶ τ, α ∶ .cls τ, β ∶ .cls σ, δ ∶ .cls σ], [x ∶ τ, α ∶ .cls τ, β ∶ σ, δ ∶ σ]] },
  { number := "64·54", page := 433, body := .one (Rlʻ(t₀ʻα ↑ₛ t₀ʻα) =ₛ t₀₀ʻα =ₛ tʻ(α ↑ₛ α) =ₛ t₀ʻRlʻ(α ↑ₛ α)),
    shown := [α ∶ .cls τ] },
  { number := "64·55", page := 433, body := .iffs [CʻP ⊂ₛ t₀ʻα, P ∈ₛ t₀₀ʻα], shown := [α ∶ .cls τ, P ∶ .rel τ τ] },
  { number := "64·56", page := 433, body := .one (Rlʻ(tʻx ↑ₛ tʻx) =ₛ t¹¹ʻx), shown := [x ∶ τ] },
  { number := "64·57", page := 433, body := .iffs [CʻP ⊂ₛ tʻx, P ∈ₛ t¹¹ʻx], shown := [x ∶ τ, P ∶ .rel τ τ] },
  { number := "64·6", page := 433, body := .one (tʻP =ₛ Rlʻ(t₀ʻDʻP ↑ₛ t₀ʻᗡʻP)), shown := [P ∶ .rel τ σ] },
  { number := "64·61", page := 433, body := .imp (DʻP ∈ₛ tʻα ∧ₛ ᗡʻP ∈ₛ tʻβ) (tʻP =ₛ tʻ(α ↑ₛ β)),
    shown := [α ∶ .cls τ, β ∶ .cls σ, P ∶ .rel τ σ] },
  { number := "64·62", page := 433, body := .iffs [DʻP ∈ₛ tʻDʻQ ∧ₛ ᗡʻP ∈ₛ tʻᗡʻQ, P ∈ₛ tʻQ, tʻP =ₛ tʻQ],
    shown := [P ∶ .rel τ σ, Q ∶ .rel τ σ],
    sides := some [[P ∶ .rel τ σ, Q ∶ .rel τ σ], [P ∶ τ, Q ∶ τ], [P ∶ τ, Q ∶ τ]] },
  { number := "64·63", page := 433, body := .iffs [DʻP ∈ₛ tʻα ∧ₛ ᗡʻP ∈ₛ tʻβ, tʻP =ₛ tʻ(α ↑ₛ β), P ∈ₛ tʻ(α ↑ₛ β)],
    shown := [α ∶ .cls τ, β ∶ .cls σ, P ∶ .rel τ σ] }]
/-- ✱65: 11 propositions. PM's β, γ and R are here "typically ambiguous symbols" (p. 434). In this table one letter
    stands for all the occurrences of the symbol. `occurrences` (PM/Types/Star63To65Notes.lean) has a letter for each: in
    ✱65·15 the first two may then be of another kind than the last two. -/
def table65 : List Row := [
  { number := "65·13", page := 435, body := .iffs [α =ₛ β₍x₎, α =ₛ tʻx ∩ₛ β, α ⊂ₛ tʻx ∧ₛ α =ₛ β],
    shown := [x ∶ τ, α ∶ .cls τ, β ∶ .cls τ], ground := .law },
  { number := "65·14", page := 435, body := .imp (x ∈ₛ t₀ʻα) (γ⸨x⸩ =ₛ γ₍α₎),
    shown := [x ∶ τ, α ∶ .cls τ, γ ∶ .cls (.cls τ)],
    sides := some [[x ∶ τ, α ∶ .cls τ], [x ∶ τ, α ∶ .cls τ, γ ∶ .cls (.cls τ)]], ground := .law },
  { number := "65·15", page := 435, body := .imp (x ∈ₛ t₀ʻα) (R⸨x⸩ᵣ =ₛ R₍α₎ᵣ ∧ₛ R⸨x⸤y⸩ =ₛ R₍α, y₎),
    shown := [x ∶ τ, y ∶ σ, α ∶ .cls τ, R ∶ .rel (.cls τ) σ],
    sides := some [[x ∶ τ, α ∶ .cls τ], [x ∶ τ, y ∶ σ, α ∶ .cls τ, R ∶ .rel (.cls τ) σ]], ground := .law },
  { number := "65·16", page := 435, body := .imp (x ∈ₛ t₀ʻα ∧ₛ y ∈ₛ t₀ʻβ) (R⸨x, y⸩ =ₛ R⸨x⸤β⸩ =ₛ R₍α, β₎),
    shown := [x ∶ τ, y ∶ σ, α ∶ .cls τ, β ∶ .cls σ, R ∶ .rel (.cls τ) (.cls σ)],
    sides := some [[x ∶ τ, y ∶ σ, α ∶ .cls τ, β ∶ .cls σ], [x ∶ τ, y ∶ σ, α ∶ .cls τ, β ∶ .cls σ,
      R ∶ .rel (.cls τ) (.cls σ)]], ground := .law },
  { number := "65·2", page := 436, body := .one (sgʻ(R₍x, y₎) =ₛ (refₛ R)⸨x⸤y⸩),
    shown := [x ∶ τ, y ∶ σ, R ∶ .rel τ σ], ground := .law },
  { number := "65·21", page := 436, body := .one (R₍x, y₎ =ₛ (R₍x, y₎)₍x, y₎), shown := [x ∶ τ, y ∶ σ, R ∶ .rel τ σ],
    ground := .law },
  { number := "65·22", page := 436, body := .one (R⸨x, y⸩ =ₛ (R⸨x, y⸩)⸨x, y⸩),
    shown := [x ∶ τ, y ∶ σ, R ∶ .rel (.cls τ) (.cls σ)], ground := .law },
  { number := "65·23", page := 436, body := .one (R⸨x⸤y⸩ =ₛ (R⸨x⸤y⸩)⸨x⸤y⸩),
    shown := [x ∶ τ, y ∶ σ, R ∶ .rel (.cls τ) σ], ground := .law },
  { number := "65·24", page := 436, body := .one (R₍x₎ᵣ =ₛ (R₍x₎ᵣ)₍x₎ᵣ), shown := [x ∶ τ, R ∶ .rel τ σ],
    ground := .law },
  { number := "65·25", page := 436, body := .one (R⸨x⸩ᵣ =ₛ (R⸨x⸩ᵣ)⸨x⸩ᵣ), shown := [x ∶ τ, R ∶ .rel (.cls τ) σ],
    ground := .law },
  { number := "65·3", page := 436, body := .one (R₍β₎ᵣ ʻʻₛ μ =ₛ (R ʻʻₛ μ)₍β₎ =ₛ R ʻʻₛ μ ∩ₛ tʻβ),
    shown := [β ∶ τ, μ ∶ .cls σ, R ∶ .rel τ σ], ground := .law }]
end
/-- All 109. -/
def table : List Row := table63 ++ (table64 ++ table65)

/-! ## The kinds -/

theorem all_true {A : Type} {f : A → Bool} : {l : List A} → l.all f = true → ∀ a, a ∈ l → f a = true
  | _ :: _, h, _, .head _ => (and_true' h).1
  | _ :: _, h, _, .tail _ h' => all_true (and_true' h).2 _ h'
/-- What holds of the first n of a list, and of the rest, holds of all. So a long table can be checked in pieces. -/
theorem all_pieces {A : Type} {f : A → Bool} : (n : Nat) → {l : List A} → (l.take n).all f = true → (l.drop n).all f = true →
    l.all f = true
  | 0, _, _, h => h
  | _ + 1, [], _, _ => rfl
  | n + 1, _ :: _, h, h' => by
    rw [List.all_cons, (and_true' h).1]
    exact all_pieces n (and_true' h).2 h'
theorem check_table_kinds63 : table63.all Row.checkKinds = true := all_pieces 8 (by decide +kernel) (all_pieces 8
  (by decide +kernel) (all_pieces 8 (by decide +kernel) (all_pieces 8 (by decide +kernel) (all_pieces 8
  (by decide +kernel) (all_pieces 8 (by decide +kernel) (all_pieces 8 (by decide +kernel) (by decide +kernel)))))))
theorem check_table_kinds64 : table64.all Row.checkKinds = true := all_pieces 4 (by decide +kernel) (all_pieces 4
  (by decide +kernel) (all_pieces 4 (by decide +kernel) (all_pieces 4 (by decide +kernel) (all_pieces 4
  (by decide +kernel) (all_pieces 4 (by decide +kernel) (all_pieces 4 (by decide +kernel) (all_pieces 4
  (by decide +kernel) (by decide +kernel))))))))
theorem check_table_kinds65 : table65.all Row.checkKinds = true := by decide +kernel
theorem mem_append {A : Type} {a : A} : (l : List A) → {m : List A} → a ∈ l ++ m → a ∈ l ∨ a ∈ m
  | [], _, h => .inr h
  | _ :: _, _, .head _ => .inl (.head _)
  | _ :: l, _, .tail _ h => (mem_append l h).imp (.tail _) id
/-- What holds of the rows of the three tables holds of every row. -/
theorem table_cases {F : Row → Prop} (h3 : ∀ r, r ∈ table63 → F r) (h4 : ∀ r, r ∈ table64 → F r)
    (h5 : ∀ r, r ∈ table65 → F r) (r : Row) (h : r ∈ table) : F r :=
  (mem_append table63 h).elim (h3 r) fun h => (mem_append table64 h).elim (h4 r) (h5 r)
/-- **Every row of the table is right about the kinds.** -/
theorem table_kinds : ∀ r, r ∈ table → r.RightKinds := table_cases
  (fun r h => Row.kinds_of (all_true check_table_kinds63 r h)) (fun r h =>
      Row.kinds_of (all_true check_table_kinds64 r h))
  fun r h => Row.kinds_of (all_true check_table_kinds65 r h)
/-- Every one of them can be read under some assignment. -/
theorem table_readable : ∀ r, r ∈ table → ∃ Γ, Compat Γ r.form := fun r h =>
  have o := all_true (l := table) (f := fun r => r.shown.once) (by decide +kernel) r h
  (((table_kinds r h).real ⟨r.shown.kinds (fun _ => .ind .ind) fun _ => .ind .ind, fun _ => .ind .ind⟩).2
    ⟨fun _ => .ind .ind, Cond.fits_kinds r.shown o⟩).elim fun Γ h => ⟨Γ, h.2⟩
theorem check_table_length : table63.length = 64 ∧ table64.length = 34 ∧ table65.length = 11 ∧ table.length = 109 := by
  decide +kernel

/-! ## The truth -/
section Laws
variable {V : Ty → Type} {S : Sys V} [Reducibility S] {k l : Arg}
/-- t₀'α = t₀'β, for any two classes of things of one kind -/
theorem type_eq (α β : Sym V (.cls k)) : QThm S (α ∪ₖ −ₖα =ₖ β ∪ₖ −ₖβ) :=
  qsymEqI (qgivenUnion _ _) (qgivenUnion _ _) fun φ =>
    qiffOf2 (mem_type ((Arg.isKind k).red_p φ) α) (mem_type ((Arg.isKind k).red_p φ) β)
/-- A class of which everything of the kind is a member is given by a predicative function: a class of terms by ✱12·1,
    any other because ✱12·1 or ✱12·11 gives a thing of the kind. -/
theorem allGiven : (k : Arg) → (α : Sym V (.cls k)) → QThm S (imp (symAll fun x => x ∈ₖ α) (symGiven α))
  | .ind _, α => qput (Arg.given_cls α)
  | .cls j, α => QThm.mp (q12_1 (V := V) (a := j.ty) fun _ => symAll fun x => x ∈ₖ α) (QThm.mp (q10_11 fun φ => qput
      (qsyl (q10_1 (fun φ => Arg.app (.cls j) φ ∈ₖ α) φ) (qmemGivenR _ α))) (qiffMp (q10_23 _ _)))
  | .rel i j, α => QThm.mp (q12_11 (V := V) (a := i.ty) (b := j.ty) fun _ _ => symAll fun x => x ∈ₖ α)
      (QThm.mp (q10_11 fun φ => qput (qsyl (q10_1 (fun φ => Arg.app (.rel i j) φ ∈ₖ α) φ) (qmemGivenR _ α)))
        (qiffMp (q10_23 _ _)))
/-- ✱63·14 for a class: (x) . x ∈ α . ⊃ . α ∪ −α = α, by ✱24·14. PM's hint has ✱24·14·17·24. -/
theorem all_type (α : Sym V (.cls k)) : QThm S (imp (symAll fun x => x ∈ₖ α) (α ∪ₖ −ₖα =ₖ α)) :=
  have e : QThm S (imp (symGiven α) (imp (symAll fun x => x ∈ₖ α) (α ∪ₖ −ₖα =ₖ α))) :=
    qgivenImp (G := fun α => imp (symAll fun x => x ∈ₖ α) (α ∪ₖ −ₖα =ₖ α))
      (Kind.ext_imp (fun β γ => Kind.qimpAll fun _ => qextMemCls _ β γ) fun β γ => qimpIffTrans
        ((Arg.isKind _).congrR β γ (β ∪ₖ −ₖβ)) (qput (QThm.mp (type_eq β γ) ((Arg.isKind _).congrL _ _ γ))))
      (fun θ => qsyl (qiffMp (qsym24_14 ((Arg.isKind _).red_p θ))) (qsyl ((Arg.isKind _).symm _ _)
        (qsyl (qcomp (qput (qsymEqI (qgivenUnion _ _) qgivenUniv fun φ => qiffOf2
            (mem_type ((Arg.isKind k).red_p φ) _) (qsym24_104 ((Arg.isKind k).red_p φ)))) (QL.t2_08 _))
          ((Arg.isKind _).trans _ _ _)))) α
  qimpMpH (QL.t2_08 _) (qsyl (allGiven k α) e)
/-- ✱63·3 for a class of classes, by PM's Dem.: V ∈ κ by ✱10·1, then ✱40·221 and ✱24·14. -/
theorem all_sum (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (symAll fun α => α ∈ₖ κ) (symAll fun x => x ∈ₖ symSum κ)) :=
  qsyl (Kind.all_at (qextMem κ) qgivenUniv) (qsyl (q40_221 κ) (qiffMpr (qsym24_14 (Arg.given_of_ext (qextSum κ)))))
/-- The same, α being of a kind that is only equal to that of the members of κ. -/
theorem all_sum_at {j : Arg} (κ : Sym V (.cls (.cls k))) (h : j = .cls k) :
    QThm S (imp (symAll fun X : Sym V j => (h ▸ X : Sym V (.cls k)) ∈ₖ κ) (symAll fun x => x ∈ₖ symSum κ)) := by
  cases h; exact all_sum κ
/-- To limit the referents of a relation to a type is to leave it as it is. -/
theorem limDom_type (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (φ : V k.ty) (Y : Sym V l) :
    QThm S (iff (symHolds (Arg.app k φ) ((α ∪ₖ −ₖα) ↿ₖ R) Y) (symHolds (Arg.app k φ) R Y)) :=
  qiffTrans (qsym35_1 _ _ _ _) (qand_true_left (mem_type ((Arg.isKind k).red_p φ) α))
/-- R limited to two types is the same whichever classes name the types, and whether R was limited before or not. -/
theorem limBoth_eq {R R' : Sym V (.rel k l)} (α α' : Sym V (.cls k)) (β β' : Sym V (.cls l))
    (h : ∀ φ θ, QThm S (iff (symHolds (Arg.app k φ) R (Arg.app l θ)) (symHolds (Arg.app k φ) R' (Arg.app l θ)))) :
    QThm S (symLimBoth (α ∪ₖ −ₖα) R (β ∪ₖ −ₖβ) =ₖ symLimBoth (α' ∪ₖ −ₖα') R' (β' ∪ₖ −ₖβ')) :=
  qsymEqRI (qgivenLimBoth _ _ _) (qgivenLimBoth _ _ _) fun φ θ =>
    qiffTrans (limBoth_type _ _ _ φ θ) (qiffTrans (h φ θ) (qiffSymm (limBoth_type _ _ _ φ θ)))
theorem limDom_eq {R R' : Sym V (.rel k l)} (α α' : Sym V (.cls k))
    (h : ∀ φ θ, QThm S (iff (symHolds (Arg.app k φ) R (Arg.app l θ)) (symHolds (Arg.app k φ) R' (Arg.app l θ)))) :
    QThm S ((α ∪ₖ −ₖα) ↿ₖ R =ₖ (α' ∪ₖ −ₖα') ↿ₖ R') :=
  qsymEqRI (qgivenLimDom _ _) (qgivenLimDom _ _) fun φ θ =>
    qiffTrans (limDom_type _ _ φ _) (qiffTrans (h φ θ) (qiffSymm (limDom_type _ _ φ _)))
/-- ✱65·13 for classes: α = β ∩ t . ≡ . α = t ∩ β . ≡ . α ⊂ t . α = β, t being a type. -/
theorem law65_13 (α τ : Sym V (.cls k)) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) :
    QThm S (QF.and (iff (α =ₖ β ∩ₖ (τ ∪ₖ −ₖτ)) (α =ₖ (τ ∪ₖ −ₖτ) ∩ₖ β))
      (iff (α =ₖ (τ ∪ₖ −ₖτ) ∩ₖ β) (QF.and (α ⊂ₖ τ ∪ₖ −ₖτ) (α =ₖ β)))) :=
  qandI (QThm.mp (interComm _ _) ((Arg.isKind _).congrR _ _ _))
    (qiffTrans (QThm.mp (inter_type _ hβ) ((Arg.isKind _).congrR _ _ _))
      (qiffSymm (qand_true_left (q10_11 fun φ => qput (mem_type ((Arg.isKind _).red_p φ) _)))))
/-- ✱65·3 for classes and relations, by ✱37·1 as in PM's Dem.: (t ↿ R)''μ = R''μ ∩ t', t and t' being types. -/
theorem law65_3 (α β : Sym V (.cls k)) (R : Sym V (.rel k l)) (μ : Sym V (.cls l)) :
    QThm S (((α ∪ₖ −ₖα) ↿ₖ R) ʻʻₖ μ =ₖ (R ʻʻₖ μ) ∩ₖ (β ∪ₖ −ₖβ)) :=
  qsymEqI (qsymGivenImg _ _) (qgivenInter _ _) fun φ => qiffTrans (qsym37_1 _ _ _) (qiffTrans
    (q10_11_281 fun _ => qandCongrR _ (limDom_type _ _ φ _)) (qiffTrans (qiffSymm (qsym37_1 _ _ _)) (qiffSymm
      (qiffTrans (qsym22_33 _ _ _) (qiffTrans (QL.t4_3 _ _) (qand_true_left (mem_type ((Arg.isKind k).red_p φ) β)))))))
end Laws

section
open Print
/-! The thirteen propositions that do not pass the test of shape. Those of ✱65 are proved for any signs in the place of
    the letters. -/
/-- ✱63·14 -/
theorem everywhere63_14 : Everywhere (Form.imp (∀ₛ x, x ∈ₛ α) (t₀ʻα =ₛ α)) := fun _ S _ _ r ρ _ => match r with
  | .or (.neg (.all _ (.mem (.letter _ hx) a))) (.eq (.union b (.compl b')) c) => by
    cases hx; cases congrArg mem1 (a.unique b); cases a.eq_of b; cases a.eq_of b'; cases a.eq_of c
    cases a with | letter _ h => exact all_type (S := S) (h ▸ ρ 3)
/-- ✱63·3 -/
theorem everywhere63_3 : Everywhere (Form.imp (∀ₛ α, α ∈ₛ κ) (∀ₛ x, x ∈ₛ sₛʻκ)) := fun _ S _ _ r ρ _ => match r with
  | .or (.neg (.all _ (.mem (.letter _ hα) a))) (.all _ (.mem (.letter _ hx) (.sum b))) => by
    cases hx; cases congrArg mem1 (a.unique b); cases a.eq_of b
    cases b with | letter _ h => exact all_sum_at (S := S) (h ▸ ρ 7) hα
/-- ✱65·13 -/
theorem everywhere65_13 (x α β : Sign) : Everywhere (links [α =ₛ β₍x₎, α =ₛ tʻx ∩ₛ β, α ⊂ₛ tʻx ∧ₛ α =ₛ β]) :=
  fun _ S _ Γ r ρ hρ =>
  have ⟨_, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ : ∃ k, Nonempty (Reads Γ x k) ∧ Nonempty (Reads Γ α (.cls k))
      ∧ Nonempty (Reads Γ β (.cls k)) :=
    match compat_iff.1 (compat_and.1 ⟨r⟩).1 with
    | ⟨⟨.eq a (.inter b (.union (.unit c) _))⟩, _⟩ => ⟨_, ⟨c⟩, ⟨a⟩, ⟨b⟩⟩
  by
    cases r.eq_of (((PReads.eq b (.inter c a.t)).iff (.eq b (.inter a.t c))).and
      ((PReads.eq b (.inter a.t c)).iff ((PReads.sub b a.t).and (.eq b c))))
    exact law65_13 (S := S) (b.den ρ) (Reads.unit a |>.den ρ) (c.given hρ)
/-- ✱65·14 -/
theorem everywhere65_14 (x α γ : Sign) : Everywhere (Form.imp (x ∈ₛ t₀ʻα) (γ⸨x⸩ =ₛ γ₍α₎)) := Everywhere.imp
  fun _ _ _ Γ r _ _ => match r with
  | .eq (.inter a (.union b (.compl b'))) (.inter c (.union d (.compl d'))) => by
    cases b.eq_of b'; cases d.eq_of d'; cases a.eq_of c
    exact qsymEqI (qgivenInter _ _) (qgivenInter _ _) fun φ => qiffTrans (qsym22_33 _ _ _) (qiffTrans (qandCongrR _
      (qiffOf2 (mem_type ((Arg.isKind _).red_p φ) _) (mem_type ((Arg.isKind _).red_p φ) _)))
          (qiffSymm (qsym22_33 _ _ _)))
/-- t ↿ R = u ↿ R, t and u being types -/
theorem everywhere_limDom (t u R : Sign) : Everywhere (.eq (.limDom t.t0 R) (.limDom u.t0 R)) := fun _ _ _ _ r _ _ =>
  match r with
  | .eq (.limDom (.union a (.compl a')) c) (.limDom (.union b (.compl b')) c') => by
    cases a.eq_of a'; cases b.eq_of b'; cases c.eq_of c'; exact limDom_eq _ _ fun _ _ => QL.t4_2 _
/-- t ↿ R = t ↿ (t ↿ R) -/
theorem everywhere_limDom2 (t R : Sign) : Everywhere (.eq (.limDom t.t0 R) (.limDom t.t0 (.limDom t.t0 R))) :=
  fun _ _ _ _ r _ _ => match r with
  | .eq (.limDom (.union a (.compl a')) c) (.limDom (.union b (.compl b')) (.limDom (.union d (.compl d')) c')) => by
    cases a.eq_of a'; cases b.eq_of b'; cases d.eq_of d'; cases c.eq_of c'
    exact limDom_eq _ _ fun φ _ => qiffSymm (limDom_type _ _ φ _)
/-- t ↿ R ↾ v = u ↿ R ↾ w, these being types -/
theorem everywhere_limBoth (t u v w R : Sign) : Everywhere (.eq (.limBoth t.t0 R v.t0) (.limBoth u.t0 R w.t0)) :=
  fun _ _ _ _ r _ _ => match r with
  | .eq (.limBoth (.union a (.compl a')) c (.union b (.compl b')))
      (.limBoth (.union d (.compl d')) c' (.union e (.compl e'))) => by
    cases a.eq_of a'; cases b.eq_of b'; cases d.eq_of d'; cases e.eq_of e'; cases c.eq_of c'
    exact limBoth_eq _ _ _ _ fun _ _ => QL.t4_2 _
/-- t ↿ R ↾ v = t ↿ (t ↿ R ↾ v) ↾ v -/
theorem everywhere_limBoth2 (t v R : Sign) :
    Everywhere (.eq (.limBoth t.t0 R v.t0) (.limBoth t.t0 (.limBoth t.t0 R v.t0) v.t0)) :=
  fun _ _ _ _ r _ _ => match r with
  | .eq (.limBoth (.union a (.compl a')) c (.union b (.compl b')))
      (.limBoth (.union d (.compl d')) (.limBoth (.union f (.compl f')) c' (.union g (.compl g')))
        (.union e (.compl e'))) => by
    cases a.eq_of a'; cases b.eq_of b'; cases d.eq_of d'; cases e.eq_of e'; cases f.eq_of f'; cases g.eq_of g'
    cases c.eq_of c'
    exact limBoth_eq _ _ _ _ fun φ θ => qiffSymm (limBoth_type _ _ _ φ θ)
/-- ✱65·15, with a relation R for the first identity and a relation R' for the second. In the table R' is R. PM's R is a
    typically ambiguous symbol, and may have two meanings here (`occurrences_true`, PM/Types/Star63To65Notes.lean). -/
theorem everywhere65_15 (x y α R R' : Sign) : Everywhere (Form.imp (x ∈ₛ t₀ʻα)
    (R⸨x⸩ᵣ =ₛ R₍α₎ᵣ ∧ₛ R'⸨x⸤y⸩ =ₛ R'₍α, y₎)) :=
  .imp (.and (everywhere_limDom _ _ R) (everywhere_limBoth _ _ _ _ R'))
/-- ✱65·16 -/
theorem everywhere65_16 (x y α β R : Sign) : Everywhere (Form.imp (x ∈ₛ t₀ʻα ∧ₛ y ∈ₛ t₀ʻβ)
    (R⸨x, y⸩ =ₛ R⸨x⸤β⸩ =ₛ R₍α, β₎)) :=
  .imp (.and (everywhere_limBoth _ _ _ _ R) (everywhere_limBoth _ _ _ _ R))
/-- ✱65·3 -/
theorem everywhere65_3 (β R μ : Sign) : Everywhere (R₍β₎ᵣ ʻʻₛ μ =ₛ (R ʻʻₛ μ)₍β₎ =ₛ R ʻʻₛ μ ∩ₛ tʻβ) :=
  .and (fun _ _ _ _ r _ _ => match r with
    | .eq (.img (.limDom (.union a (.compl a')) c) d) (.inter (.img c' d') (.union b (.compl b'))) => by
      cases a.eq_of a'; cases b.eq_of b'; cases congrArg mem1 (d.unique d'); cases c.eq_of c'; cases d.eq_of d'
      exact law65_3 _ _ _ _)
    fun _ _ _ _ r _ hρ => match r with
    | .eq a b => by cases a.eq_of b; exact (Arg.isKind _).reflX (a.given hρ)
/-- the formulas of the rows marked `law`, in the order of the table -/
def lawForms : List Form := [Form.imp (∀ₛ x, x ∈ₛ α) (t₀ʻα =ₛ α), Form.imp (∀ₛ α, α ∈ₛ κ) (∀ₛ x, x ∈ₛ sₛʻκ),
  links [α =ₛ β₍x₎, α =ₛ tʻx ∩ₛ β, α ⊂ₛ tʻx ∧ₛ α =ₛ β], Form.imp (x ∈ₛ t₀ʻα) (γ⸨x⸩ =ₛ γ₍α₎),
  Form.imp (x ∈ₛ t₀ʻα) (R⸨x⸩ᵣ =ₛ R₍α₎ᵣ ∧ₛ R⸨x⸤y⸩ =ₛ R₍α, y₎),
  Form.imp (x ∈ₛ t₀ʻα ∧ₛ y ∈ₛ t₀ʻβ) (R⸨x, y⸩ =ₛ R⸨x⸤β⸩ =ₛ R₍α, β₎),
  sgʻ(R₍x, y₎) =ₛ (refₛ R)⸨x⸤y⸩, R₍x, y₎ =ₛ (R₍x, y₎)₍x, y₎, R⸨x, y⸩ =ₛ (R⸨x, y⸩)⸨x, y⸩,
  R⸨x⸤y⸩ =ₛ (R⸨x⸤y⸩)⸨x⸤y⸩, R₍x₎ᵣ =ₛ (R₍x₎ᵣ)₍x₎ᵣ, R⸨x⸩ᵣ =ₛ (R⸨x⸩ᵣ)⸨x⸩ᵣ,
  R₍β₎ᵣ ʻʻₛ μ =ₛ (R ʻʻₛ μ)₍β₎ =ₛ R ʻʻₛ μ ∩ₛ tʻβ]
/-- Each is true wherever it can be read. -/
theorem laws : ∀ p, p ∈ lawForms → Everywhere p := by
  intro p h
  cases h with | head => exact everywhere63_14 | tail _ h => ?_
  cases h with | head => exact everywhere63_3 | tail _ h => ?_
  cases h with | head => exact everywhere65_13 _ _ _ | tail _ h => ?_
  cases h with | head => exact everywhere65_14 _ _ _ | tail _ h => ?_
  cases h with | head => exact everywhere65_15 _ _ _ _ _ | tail _ h => ?_
  cases h with | head => exact everywhere65_16 _ _ _ _ _ | tail _ h => ?_
  cases h with | head => exact everywhere65_2 _ _ _ | tail _ h => ?_
  cases h with | head => exact everywhere_limBoth2 _ _ _ | tail _ h => ?_
  cases h with | head => exact everywhere_limBoth2 _ _ _ | tail _ h => ?_
  cases h with | head => exact everywhere_limBoth2 _ _ _ | tail _ h => ?_
  cases h with | head => exact everywhere_limDom2 _ _ | tail _ h => ?_
  cases h with | head => exact everywhere_limDom2 _ _ | tail _ h => ?_
  cases h with | head => exact everywhere65_3 _ _ _ | tail _ h => cases h

/-! ✱63·18, ✱63·181 and ✱63·382, and what they ask for. -/
section Exists
variable {V : Ty → Type} {S : Sys V} [Reducibility S] {Γ : Kinds} {ρ : Env V Γ} {k l : Arg}
/-- ∃!V for things of the kind k, ✱24·52: it is a theorem if one of them is given. "The assumption that there is
    something, which is equivalent to this proposition, is implicit in the proposition ✱10·1" (p. 239). -/
theorem exists_univ {X : Sym V k} (hX : QThm S (symGiven X)) : QThm S (∃!ₖ (symUniv : Sym V (.cls k))) :=
  QThm.mp (qsym24_104 hX) (Kind.ex_at (qextMem _) hX)
/-- It is one without a condition for classes, since there is always a class, -/
theorem exists_univ_cls : QThm S (∃!ₖ (symUniv : Sym V (.cls (.cls k)))) := exists_univ (X := symUniv) qgivenUniv
/-- and for relations. -/
theorem exists_univ_rel : QThm S (∃!ₖ (symUniv : Sym V (.cls (.rel k l)))) := exists_univ (X := symRUniv) qgivenRUniv
/-- A class of which everything of its kind is a member exists just when V does. -/
theorem full_exists (hρ : ∀ n, QThm S (symGiven (ρ n))) {t : Sign} (a : Reads Γ t (.cls k)) (h : t.full = true) :
    QThm S (iff (∃!ₖ a.den ρ) (∃!ₖ (symUniv : Sym V (.cls k)))) :=
  QThm.mp (total_eq (a.given hρ) qgivenUniv (full_total a h) fun _ hX => qsym24_104 hX) (qextNonempty _ _)
omit [Reducibility S] in
/-- p ≡ q . q ≡ r . r ≡ s is equivalent to r, and so to what r is equivalent to, if p, q and s are theorems. -/
theorem chain_iff {p q r s e : QF V} (hp : QThm S p) (hq : QThm S q) (hs : QThm S s) (hr : QThm S (iff r e)) :
    QThm S (iff (QF.and (iff p q) (QF.and (iff q r) (iff r s))) e) :=
  qiffTrans (qand_true_left (qiffOf2 hp hq)) (qiffTrans (qiffI
    (qimpMpH (qput hq) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
    (qcomp (qcomp (QL.t2_02 _ _) (qput (qput hq))) (qcomp (qput (qput hs)) (QL.t2_02 _ _)))) hr)
/-- **What ✱63·18 asks for.** If α is a class of things of the kind k, ∃!t₀'α is equivalent to ∃!V for things of the
    kind k. -/
theorem exists63_18 (r : PReads Γ (∃!ₛ t₀ʻα)) (h : Γ.letter 3 = .cls k) (hρ : ∀ n, QThm S (symGiven (ρ n))) :
    QThm S (iff (r.den ρ) (∃!ₖ (symUniv : Sym V (.cls k)))) := match r with
  | .ex a => by cases a.unique (Reads.letter 3 h).t0; exact full_exists hρ a rfl
/-- **What ✱63·382 asks for**: the same, κ being a class of classes of things of the kind k. -/
theorem exists63_382 (r : PReads Γ (∃!ₛ t₁ʻκ)) (h : Γ.letter 7 = .cls (.cls k))
    (hρ : ∀ n, QThm S (symGiven (ρ n))) : QThm S (iff (r.den ρ) (∃!ₖ (symUniv : Sym V (.cls k)))) := match r with
  | .ex a => by cases a.unique (Reads.sum (Reads.letter 7 h)).t0; exact full_exists hρ a rfl
/-- **What ✱63·181 asks for**: the same, α and β being classes of things of the kind k. -/
theorem exists63_181 (r : PReads Γ (links [α ⊂ₛ t₀ʻβ, β ⊂ₛ t₀ʻα, ∃!ₛ t₀ʻα ∩ₛ t₀ʻβ, t₀ʻα =ₛ t₀ʻβ]))
    (h : Γ.letter 3 = .cls k) (hρ : ∀ n, QThm S (symGiven (ρ n))) :
    QThm S (iff (r.den ρ) (∃!ₖ (symUniv : Sym V (.cls k)))) := by
  have a : Reads Γ α (.cls k) := .letter 3 h
  have ⟨b⟩ : Nonempty (Reads Γ β (.cls k)) := match compat_iff.1 (compat_and.1 ⟨r⟩).1 with
    | ⟨⟨.sub c (.union e _)⟩, _⟩ => ⟨e.cast (c.unique a)⟩
  let p : PReads Γ (α ⊂ₛ t₀ʻβ) := .sub a b.t0
  let q : PReads Γ (β ⊂ₛ t₀ʻα) := .sub b a.t0
  let e : PReads Γ (∃!ₛ t₀ʻα ∩ₛ t₀ʻβ) := .ex (.inter a.t0 b.t0)
  let s : PReads Γ (t₀ʻα =ₛ t₀ʻβ) := .eq a.t0 b.t0
  cases r.eq_of ((p.iff q).and ((q.iff e).and (e.iff s)))
  exact chain_iff (everywhere_sub _ _ S Γ p ρ hρ) (everywhere_sub _ _ S Γ q ρ hρ) (everywhere_eq _ _ S Γ s ρ hρ)
    (full_exists hρ (.inter a.t0 b.t0) rfl)
end Exists
/-- the formulas of the rows marked `thing`: ✱63·18, ·181 and ·382 -/
def thingForms : List Form := [∃!ₛ t₀ʻα, links [α ⊂ₛ t₀ʻβ, β ⊂ₛ t₀ʻα, ∃!ₛ t₀ʻα ∩ₛ t₀ʻβ, t₀ʻα =ₛ t₀ʻβ], ∃!ₛ t₁ʻκ]
/-- Without individuals ✱63·18 can be read of a class of individuals and is not true, and so with ✱63·181, of two such
    classes, and with ✱63·382, of a class of such classes. PM has ✱63·18 by ✱10·25, "(x) . φx . ⊃ . (∃x) . φx", and
    says where the assumption comes from: "The assumption that there is something is involved in the use of the real
    variable, which would otherwise be meaningless" (p. 239, on ✱24·52). -/
theorem not_everywhere_thing : ∀ p, p ∈ thingForms → ¬ Everywhere p := by
  have g : ∀ n : Nat, QThm (redOnly emptyModel.den) (symGiven (symNull : Sym emptyModel.den (.cls (.ind .ind)))) :=
    fun _ => qgivenNull
  have g' : ∀ n : Nat, QThm (redOnly emptyModel.den)
    (symGiven (symNull : Sym emptyModel.den (.cls (.cls (.ind .ind))))) := fun _ => qgivenNull
  let Γ : Kinds := ⟨fun _ => .cls (.ind .ind), fun _ => .ind .ind⟩
  let Γ' : Kinds := ⟨fun _ => .cls (.cls (.ind .ind)), fun _ => .ind .ind⟩
  let a (n : Nat) : Reads Γ (.letter n) (.cls (.ind .ind)) := .letter n rfl
  let s : PReads Γ (.sub (.letter 3) (Sign.letter 4).t0) := .sub (a 3) (a 4).t0
  let s' : PReads Γ (.sub (.letter 4) (Sign.letter 3).t0) := .sub (a 4) (a 3).t0
  let e : PReads Γ (.ex (.inter (Sign.letter 3).t0 (Sign.letter 4).t0)) := .ex (.inter (a 3).t0 (a 4).t0)
  let q : PReads Γ (.eq (Sign.letter 3).t0 (Sign.letter 4).t0) := .eq (a 3).t0 (a 4).t0
  intro p h he
  cases h with
  | head => exact not_qthm_of_countermodel emptyModel rfl (he (redOnly emptyModel.den) Γ (.ex (a 3).t0) (fun _ =>
      symNull) g)
  | tail _ h => cases h with
    | head => exact not_qthm_of_countermodel emptyModel rfl (he (redOnly emptyModel.den) Γ
        ((s.iff s').and ((s'.iff e).and (e.iff q))) (fun _ => symNull) g)
    | tail _ h => cases h with
      | head => exact not_qthm_of_countermodel emptyModel rfl (he (redOnly emptyModel.den) Γ'
          (.ex (Reads.sum (.letter 7 rfl)).t0) (fun _ => symNull) g')
      | tail _ h => cases h
end

deriving instance DecidableEq for Form
/-- The row is right about the truth. -/
def Row.Truth (r : Row) : Prop := match r.ground with
  | .shape => r.form.sure false true = true ∧ Everywhere r.form
  | .law => r.form.sure true true = false ∧ Everywhere r.form
  | .thing => EverywhereIfSomething r.form ∧ ¬ Everywhere r.form
/-- the check -/
def Row.checkTruth (r : Row) : Bool := match r.ground with
  | .shape => r.form.sure false true
  | .law => !(r.form.sure true true) && lawForms.any fun p => decide (p = r.form)
  | .thing => r.form.sure true true && thingForms.any fun p => decide (p = r.form)
theorem any_mem {p : Form} : {l : List Form} → (l.any fun q => decide (q = p)) = true → p ∈ l
  | q :: l, h => (or_true' h).elim (fun h => by have e : q = p := of_decide_eq_true h; subst e; exact .head _)
      fun h => .tail _ (any_mem h)
theorem Row.truth_of {r : Row} (h : r.checkTruth = true) : r.Truth := by
  unfold Row.checkTruth at h; unfold Row.Truth
  cases e : r.ground with
  | shape => rw [e] at h; exact ⟨h, everywhere_of_sure h⟩
  | law => rw [e] at h; exact ⟨not_true (and_true' h).1, laws _ (any_mem (and_true' h).2)⟩
  | thing => rw [e] at h; exact ⟨ifSomething_of_sure (and_true' h).1, not_everywhere_thing _ (any_mem (and_true' h).2)⟩
theorem check_table_truth63 : table63.all Row.checkTruth = true := by decide +kernel
theorem check_table_truth64 : table64.all Row.checkTruth = true := by decide +kernel
theorem check_table_truth65 : table65.all Row.checkTruth = true := by decide +kernel
/-- **Every row of the table is right about the truth**: 93 propositions are true wherever they can be read, by their
    shape, 13 by a law, and three if there is something of every type (`check_table_grounds`; what the three ask for,
    exactly: `exists63_18`, `exists63_181`, `exists63_382`). -/
theorem table_true : ∀ r, r ∈ table → r.Truth := table_cases
  (fun r h => Row.truth_of (all_true check_table_truth63 r h)) (fun r h =>
      Row.truth_of (all_true check_table_truth64 r h))
  fun r h => Row.truth_of (all_true check_table_truth65 r h)
/-- how many rows have each ground -/
theorem check_table_grounds :
    (table.filter fun r => match r.ground with | .shape => true | .law => false | .thing => false).length = 93 ∧
    (table.filter fun r => match r.ground with | .shape => false | .law => true | .thing => false).length = 13 ∧
    (table.filter fun r => match r.ground with | .shape => false | .law => false | .thing => true).length = 3 := by
  decide +kernel
end Signif
end PM

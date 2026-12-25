import PM.Star32
/-!
  ✱33: domains, converse domains, and fields of relations (1910 print, pp. 260–268; summary pp. 260–262,
  numbered items pp. 262–268). The print has 73 numbered items: the definitions ✱33·01 to ✱33·04 (p. 262) and
  69 propositions, ✱33·1 to ✱33·62. All 69 are proved here.

  D'R is "the class of terms which have the relation R to something or other", ᗡ'R "the class of terms to
  which something or other has the relation R", and C'R "the sum of the domain and the converse domain"
  (p. 260). D, ᗡ and C are "the relations, to a relation, of its domain, converse domain, and field", and F is
  "the relation of x to R when x is a member of the field of R" (p. 260):
    ✱33·01  D = α̂R̂[α = x̂{(∃y) . xRy}]            Df   (`QF.Dom`, `𝐃`)
    ✱33·02  ᗡ = β̂R̂[β = ŷ{(∃x) . xRy}]            Df   (`QF.ConvDom`, `ᗡ`)
    ✱33·03  C = γ̂R̂[γ = x̂{(∃y) : xRy . ∨ . yRx}]   Df   (`QF.Field`, `𝐂`)
    ✱33·04  F = x̂R̂{(∃y) : xRy . ∨ . yRx}          Df   (`QF.FieldOf`, `𝐅`)
  PM's letters D, C and F are written in bold, since single letters are names of variables in Lean (as 𝐕 is PM's
  V, PM/Star24.lean). PM notes "that the field is only significant when R is a homogeneous relation" (p. 260):
  in C'R and xFR both terms of R have the same type, here as in PM, so ✱33·16, ✱33·24 and the others about C'R
  are about such an R.

  D, ᗡ and C relate a class to a relation and F a term to a relation, and PM/MixedRelations.lean has ✱21·08
  and ✱21·081 for these: αDR is `relCRHolds α 𝐃 R`, and xFR is `relIRHolds x 𝐅 R`. D'R is ✱30·01, written by
  the condition αDR of the class α, `𝐃 ʻ R` (`QF.clsDescFunR`), so [D'R] . f(D'R) is `descCls (𝐃 ʻ R) f` and
  E!D'R is `exists1Cls (𝐃 ʻ R)`. Four numbers go a step further, by the same definitions:
  - ✱33·5, C = F⃗. F⃗ is ✱32·01 for F, the relation of a class to a relation α̂R̂{α = x̂(xFR)}, and the identity is
    ✱13·01 at the type of such relations (`QF.relCREq`).
  - ✱33·6, ✱33·61, ✱33·62. D⃖ is ✱32·02 for D, and D⃖'α is "the class of relations having α for their domain"
    (p. 260); ᗡ⃖ and C⃖ are the same for ᗡ and for C. D⃖ relates a class of relations to a class,
    κ̂α̂{κ = R̂(αDR)}. ✱21·08 for these arguments is `QF.relKC`, the identity of classes of relations is
    `QF.relClsEq`, and D⃖'α is a description of a class of relations (`QF.descRelCls`).

  Types. In ✱33·28 and ✱33·29 the relations V̇ and Λ̇ of the first two members need only have the type of the class V
  or Λ at one end; the print says nothing of the other. ✱33·29 is stated so. ✱33·28 is stated for one type, for which
  nothing need be given, and `check_star33_28_three_types` has it for three, given a term of each of the other two.

  Scopes are those of PM/Star32.lean's header: an unmarked descriptive function has the smallest printed
  proposition it occurs in as its scope, and of several the one written first has the larger scope. So D'(R ∩̇
  S) ⊂ D'R ∩ D'S is one scope for all three, and in x ∈ D'R . y ∈ ᗡ'R each has its own factor. A chain of
  identities "α = β = γ = δ" (✱33·272, ✱33·28, ✱33·29) is the product α = β . β = γ . γ = δ, and each identity
  is the scope of the descriptions in it; a chain of equivalences "A ≡ B ≡ C ≡ D" (✱33·24, ✱33·241) is A ≡ B .
  B ≡ C . C ≡ D, as in ✱14·202. PM recalls the convention at ✱33·45: "by our conventions as to
  denoting expressions, the scope of both R'y and S'y in the above is 'R'y = S'y,' and R'y is to have the
  larger scope" (p. 267).

  Statements were read from the page images of a scan of the 1910 print (pp. 260–268) and compared with the
  Gutenberg #78050 transcription. The transcription has a circumflex over the second β of ✱33·02 (p. 262), and
  it leaves out "α =" in the second members of ✱33·61 and ✱33·62 (p. 268), which are α = ᗡ'R and α = C'R in
  the print; the print is followed. In the print itself:
  - ✱33·28 has D'V and C'V, ✱33·29 D'Λ and ᗡ'Λ, and ✱33·32 (with the last line of its Dem.) R ∩̇ S = Λ, without
    the dot over V or Λ that the relations V̇ and Λ̇ have (✱25·01, ✱25·02). V and Λ are classes (✱24·01,
    ✱24·02), and D' takes a relation; the statements here have V̇ and Λ̇, as the Dem. of ✱33·28 has V̇ throughout,
    and as ✱33·33 and ✱33·34 have R ∩̇ S = Λ̇. The Errata page bound into Vol I corrects Λ to Λ̇ on p. 218 and says
    that "owing to brittleness of the type, the same error is liable to occur elsewhere"; it has no entry for
    these places, and neither has the list in Vol II named next.
  - Citations. Whitehead and Russell's "Additional Errata to Volume I" (Vol II, 1912, p. [viii]) correct
    ✱20·34 in the Dem. of ✱33·16 to ✱22·34 and ✱21·34 in that of ✱33·26 to ✱23·34; both corrections are
    followed here (the transcription has them). Neither that list nor the Errata page of Vol I has an entry
    for: ✱21·33 twice in the Dem. of ✱33·25, where the steps here are ✱23·33 and ✱22·33; ✱23·1 on the last line of
    the Dem. of ✱33·263, where the step here is ✱22·1; ✱11·2 in the Dem. of ✱33·24, where it is ✱11·23; and
    ✱32·123 in the hint of ✱33·125, which is no number of ✱32 (✱33·122 is used).

  Each proof follows PM's Dem. line by line, with the differences its docstring names (✱33·3, for example, takes
  the lines from the last to the first), or, where PM gives only a bracketed hint, is built from the hint, not
  always in its order; the comment on a Lean line gives PM's line or hint. "The proofs of propositions
  concerning ᗡ and C are usually similar to those for D, and are therefore often omitted" (p. 262): where PM
  prints nothing, "Similar proof" or "Proof as in" an earlier number, the proof followed is that of the
  proposition named in the docstring. A step on D'R that PM takes as on a class is made by putting the class
  x̂{(∃y) . xRy} for D'R (`qdescClsAt` and the lemmas after it, PM/Star32.lean), as p. 257 says of ✱20·57.
  `data/star33_ledger.json` records, per proposition, which cited propositions are used, which are not and what
  stands in their place, and which further ones the proof uses.

  Names: `q33_1` is ✱33·1, and so on. PM's relation S is written `S'`, `S` being the system of rules.
-/
namespace PM
open QF

namespace QF
variable {V : Ty → Type}
/-- The class x̂{(∃y) . xRy}, which D'R is (✱33·11). It and the two classes below are used in proofs and in
    lemmas without a number of PM's, not in the numbered statements. -/
@[reducible] def domCls {a b : Ty} (R : V a → V b → QF V) : V a → QF V := fun x => ex fun y => relHolds x R y
/-- The class ŷ{(∃x) . xRy}, which ᗡ'R is (✱33·111). -/
@[reducible] def cdomCls {a b : Ty} (R : V a → V b → QF V) : V b → QF V := fun y => ex fun x => relHolds x R y
/-- The class x̂{(∃y) : xRy . ∨ . yRx}, which C'R is (✱33·112). -/
@[reducible] def fldCls {a : Ty} (R : V a → V a → QF V) : V a → QF V :=
  fun x => ex fun y => .or (relHolds x R y) (relHolds y R x)

/-- ✱33·01 `D = α̂R̂[α = x̂{(∃y) . xRy}]` Df: the defining expression of a relation of a class to a relation. -/
@[reducible] def Dom {a b : Ty} : (V a → QF V) → (V a → V b → QF V) → QF V :=
  fun α R => clsEq α fun x => ex fun y => relHolds x R y
/-- ✱33·02 `ᗡ = β̂R̂[β = ŷ{(∃x) . xRy}]` Df -/
@[reducible] def ConvDom {a b : Ty} : (V b → QF V) → (V a → V b → QF V) → QF V :=
  fun β R => clsEq β fun y => ex fun x => relHolds x R y
/-- ✱33·03 `C = γ̂R̂[γ = x̂{(∃y) : xRy . ∨ . yRx}]` Df -/
@[reducible] def Field {a : Ty} : (V a → QF V) → (V a → V a → QF V) → QF V :=
  fun γ R => clsEq γ fun x => ex fun y => .or (relHolds x R y) (relHolds y R x)
/-- ✱33·04 `F = x̂R̂{(∃y) : xRy . ∨ . yRx}` Df: the defining expression of a relation of a term to a relation. -/
@[reducible] def FieldOf {a : Ty} : V a → (V a → V a → QF V) → QF V :=
  fun x R => ex fun y => .or (relHolds x R y) (relHolds y R x)
/-- ✱30·01 for a relation Ψ of a class to a relation: Ψ'R = (ια)(αΨR), the condition αΨR as an expression of α. -/
@[reducible] def clsDescFunR {a b c : Ty} (Ψ : (V c → QF V) → (V a → V b → QF V) → QF V) (R : V a → V b → QF V) :
    (V c → QF V) → QF V :=
  fun α => relCRHolds α Ψ R

/-- ✱32·01 for a relation Ψ of a term to a relation: Ψ⃗ = α̂R̂{α = x̂(xΨR)}. -/
@[reducible] def relReferentsIR {a b c : Ty} (Ψ : V c → (V a → V b → QF V) → QF V) :
    (V c → QF V) → (V a → V b → QF V) → QF V :=
  fun α R => clsEq α fun x => relIRHolds x Ψ R
/-- Identity of relations of a class to a relation: ✱13·01, with ✱21·08 for each, as `relCIEq`. -/
@[reducible] def relCREq {a b c : Ty} (Ψ Χ : (V c → QF V) → (V a → V b → QF V) → QF V) : QF V :=
  relCR Ψ fun φ => relCR Χ fun θ => ident φ θ

/-- Identity of classes of relations: ✱13·01, with ✱21·082 for each, as `clsEq`. -/
@[reducible] def relClsEq {a b : Ty} (κ l : (V a → V b → QF V) → QF V) : QF V :=
  relCls κ fun φ => relCls l fun θ => ident φ θ
/-- `[(ικ)(Φκ)] . f(ικ)(Φκ)`, κ a class of relations: ✱20·072 with κ for α. -/
@[reducible] def descRelCls {a b : Ty} (Φ G : ((V a → V b → QF V) → QF V) → QF V) : QF V :=
  ex (τ := Ty.pred1 (Ty.pred2 a b)) fun θ =>
    QF.and (.all (τ := Ty.pred1 (Ty.pred2 a b)) fun χ => iff (Φ (relClsApp χ)) (relClsEq (relClsApp χ) (relClsApp θ)))
      (G (relClsApp θ))
/-- φ!(κ, α), a predicative function φ of a class of relations and a class: ✱21·082 for κ, then ✱20·01 for α. -/
@[reducible] def relKCApp {a b c : Ty} (φ : V (Ty.pred2 (Ty.pred1 (Ty.pred2 a b)) (Ty.pred1 c)))
    (κ : (V a → V b → QF V) → QF V) (α : V c → QF V) : QF V :=
  relCls κ fun χ => cls α fun θ => .app2 φ χ θ
/-- ✱21·08 for a class of relations and a class; (κ), κ apparent, ranges over the classes of relations R̂(φ!R). -/
@[reducible] def relKC {a b c : Ty} (Ψ : ((V a → V b → QF V) → QF V) → (V c → QF V) → QF V)
    (f : V (Ty.pred2 (Ty.pred1 (Ty.pred2 a b)) (Ty.pred1 c)) → QF V) : QF V :=
  ex (τ := Ty.pred2 (Ty.pred1 (Ty.pred2 a b)) (Ty.pred1 c)) fun φ =>
    QF.and (.all (τ := Ty.pred1 (Ty.pred2 a b)) fun χ => clsAll fun α =>
      iff (Ψ (relClsApp χ) α) (relKCApp φ (relClsApp χ) α)) (f φ)
/-- `κ{κ̂α̂ψ(κ, α)}α`: ✱21·081 with ✱21·08, the relation with the smallest scope. -/
@[reducible] def relKCHolds {a b c : Ty} (κ : (V a → V b → QF V) → QF V)
    (Ψ : ((V a → V b → QF V) → QF V) → (V c → QF V) → QF V) (α : V c → QF V) : QF V :=
  relKC Ψ fun φ => relKCApp φ κ α
/-- ✱32·02 for a relation Ψ of a class to a relation: Ψ⃖ = κ̂α̂{κ = R̂(αΨR)}. -/
@[reducible] def relRelataCR {a b c : Ty} (Ψ : (V c → QF V) → (V a → V b → QF V) → QF V) :
    ((V a → V b → QF V) → QF V) → (V c → QF V) → QF V :=
  fun κ α => relClsEq κ fun R => relCRHolds α Ψ R
/-- ✱30·01 for a relation Ψ of a class of relations to a class: Ψ'α = (ικ)(κΨα). -/
@[reducible] def relClsDescFun {a b c : Ty} (Ψ : ((V a → V b → QF V) → QF V) → (V c → QF V) → QF V)
    (α : V c → QF V) : ((V a → V b → QF V) → QF V) → QF V :=
  fun κ => relKCHolds κ Ψ α
end QF

/-! The notations (scoped to `PM`). Each unfolds to the definition it names; the arrows and `ʻ` are those of
    PM/Star32.lean at the further kinds of relation. -/
/-- `𝐃` is PM's D, the relation of its domain to a relation (✱33·01). -/
scoped notation "𝐃" => QF.Dom
/-- `ᗡ`, PM's sign, is the relation of its converse domain to a relation (✱33·02). -/
scoped notation "ᗡ" => QF.ConvDom
/-- `𝐂` is PM's C, the relation of its field to a relation (✱33·03). -/
scoped notation "𝐂" => QF.Field
/-- `𝐅` is PM's F, the relation of a member of its field to a relation (✱33·04). -/
scoped notation "𝐅" => QF.FieldOf
/-- `Ψ ʻ R`, Ψ a relation of a class to a relation: `clsDescFunR Ψ R` (✱30·01). -/
scoped infixr:80 " ʻ " => QF.clsDescFunR
/-- `Ψ⃗`, Ψ a relation of a term to a relation: `relReferentsIR Ψ` (✱32·01). -/
scoped postfix:max "⃗" => QF.relReferentsIR
/-- `Ψ⃖`, Ψ a relation of a class to a relation: `relRelataCR Ψ` (✱32·02). -/
scoped postfix:max "⃖" => QF.relRelataCR
/-- `Ψ ʻ α`, Ψ a relation of a class of relations to a class: `relClsDescFun Ψ α` (✱30·01). -/
scoped infixr:80 " ʻ " => QF.relClsDescFun

variable {V : Ty → Type} {S : Sys V} {a b c : Ty}

/-! Checks of the notation: each statement is the definition it names. -/
theorem check_notation_domain (R : V a → V b → QF V) : (𝐃 ʻ R) = fun α : V a → QF V => relCRHolds α 𝐃 R := rfl
theorem check_notation_converse_domain (R : V a → V b → QF V) :
    (ᗡ ʻ R) = fun β : V b → QF V => relCRHolds β ᗡ R := rfl
theorem check_notation_field (R : V a → V a → QF V) : (𝐂 ʻ R) = fun γ => relCRHolds γ 𝐂 R := rfl
theorem check_notation_field_referents (α : V a → QF V) (R : V a → V a → QF V) :
    𝐅⃗ α R = clsEq α fun x => relIRHolds x 𝐅 R := rfl
theorem check_notation_domain_relata (κ : (V a → V b → QF V) → QF V) (α : V a → QF V) :
    𝐃⃖ κ α = relClsEq κ fun R => relCRHolds α 𝐃 R := rfl

/-! ## Descriptions of classes: the further steps, each listed in the ledger where used

  Φ, Φ', Φ'' are conditions of descriptions of classes, and φ, φ', φ'' the classes they are shown to be, as
  x̂{(∃y) . xRy} is D'R (✱33·11). F is an operation on classes, as ∩ and ∪ are, whose defining function, as an
  expression of either argument, is one that `ClsExpr` builds (`h1`, `h2`). Each lemma puts the classes for the
  descriptions (`qdescClsAt` and the lemmas after it). -/

section Desc
variable {Φ Φ' Φ'' : (V a → QF V) → QF V} {φ φ' φ'' : V a → QF V}

/-- `(ιγ)(Φγ) = (ιδ)(Φ'δ) . ≡ . φ = φ'`, the first with the larger scope. -/
theorem qdescEq2 [Reducibility S] (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (h' : QThm S (descCls Φ' fun γ => clsEq γ φ')) :
    QThm S (iff (descCls Φ fun γ => descCls Φ' fun δ => clsEq γ δ) (clsEq φ φ')) :=
  qdescClsAt2 h h' (fun γ δ => clsEq γ δ) (fun _ => clsExt_cls _) (fun γ => clsExpr_ext (.clsEq_right γ))

/-- "(1) . ✱10·11 . ✱20·43" for descriptions: from `⊢ : x ∈ (ιγ)(Φγ) . ≡ . x ∈ (ιδ)(Φ'δ)`, `⊢ . (ιγ)(Φγ) =
    (ιδ)(Φ'δ)`. -/
theorem qdescEqI2 [Reducibility S] (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (h' : QThm S (descCls Φ' fun γ => clsEq γ φ'))
    (k : ∀ x, QThm S (iff (descCls Φ fun γ => x ∈ γ) (descCls Φ' fun δ => x ∈ δ))) :
    QThm S (descCls Φ fun γ => descCls Φ' fun δ => clsEq γ δ) :=
  QThm.mp (QThm.mp (q10_11 fun x => qiffTrans (qiffSymm (qdescClsAtCls h fun ψ => mem x ψ))
    (qiffTrans (k x) (qdescClsAtCls h' fun ψ => mem x ψ))) (qiffMpr (q20_43 φ φ'))) (qiffMpr (qdescEq2 h h'))

/-- x ∈ F((ια)(Φ'α), (ιβ)(Φ''β)), F an operation on classes, both descriptions with that scope, is x ∈ F(φ', φ''). -/
theorem qdescOpMem [Reducibility S] (F : (V a → QF V) → (V a → QF V) → V a → QF V)
    (h1 : ∀ β z, ClsExpr fun α => F α β z) (h2 : ∀ α z, ClsExpr fun β => F α β z)
    (h' : QThm S (descCls Φ' fun γ => clsEq γ φ')) (h'' : QThm S (descCls Φ'' fun γ => clsEq γ φ'')) (x : V a) :
    QThm S (iff (descCls Φ' fun α => descCls Φ'' fun β => x ∈ F α β) (x ∈ F φ' φ'')) :=
  qdescClsAt2 h' h'' (fun α β => x ∈ F α β) (fun β => clsExpr_ext (.clsOf (h1 β) fun _ => .const _))
    (fun α => clsExpr_ext (.clsOf (h2 α) fun _ => .const _))

/-- "(1) . ✱10·11 . ✱20·43" for (ιγ)(Φγ) = F((ια)(Φ'α), (ιβ)(Φ''β)). -/
theorem qdescEqOpI [Reducibility S] (F : (V a → QF V) → (V a → QF V) → V a → QF V)
    (h1 : ∀ β z, ClsExpr fun α => F α β z) (h2 : ∀ α z, ClsExpr fun β => F α β z)
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (h' : QThm S (descCls Φ' fun γ => clsEq γ φ'))
    (h'' : QThm S (descCls Φ'' fun γ => clsEq γ φ''))
    (k : ∀ x, QThm S (iff (descCls Φ fun γ => x ∈ γ) (descCls Φ' fun α => descCls Φ'' fun β => x ∈ F α β))) :
    QThm S (descCls Φ fun γ => descCls Φ' fun α => descCls Φ'' fun β => clsEq γ (F α β)) :=
  QThm.mp (QThm.mp (q10_11 fun x => qiffTrans (qiffSymm (qdescClsAtCls h fun ψ => mem x ψ))
    (qiffTrans (k x) (qdescOpMem F h1 h2 h' h'' x))) (qiffMpr (q20_43 φ (F φ' φ''))))
    (qiffMpr (qdescClsEqOp F h1 h2 h h' h''))

/-- ✱22·34 for descriptions: `x ∈ (ια)(Φ'α) ∪ (ιβ)(Φ''β) . ≡ : x ∈ (ια)(Φ'α) . ∨ . x ∈ (ιβ)(Φ''β)`, on the left with
    the union's proposition as the scope, on the right each with its own member. -/
theorem qdescUnion [Reducibility S] (h' : QThm S (descCls Φ' fun γ => clsEq γ φ'))
    (h'' : QThm S (descCls Φ'' fun γ => clsEq γ φ'')) (x : V a) :
    QThm S (iff (descCls Φ' fun α => descCls Φ'' fun β => x ∈ α ∪ β)
      (.or (descCls Φ' fun α => x ∈ α) (descCls Φ'' fun β => x ∈ β))) :=
  qiffTrans (qdescOpMem (· ∪ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr) h' h'' x)
    (qiffTrans (q22_34 φ' φ'' x) (qorIffCongr (qiffSymm (qdescClsAtCls h' fun ψ => mem x ψ))
      (qiffSymm (qdescClsAtCls h'' fun ψ => mem x ψ))))

/-- ✱22·33 for descriptions, as `qdescUnion`. -/
theorem qdescInter [Reducibility S] (h' : QThm S (descCls Φ' fun γ => clsEq γ φ'))
    (h'' : QThm S (descCls Φ'' fun γ => clsEq γ φ'')) (x : V a) :
    QThm S (iff (descCls Φ' fun α => descCls Φ'' fun β => x ∈ α ∩ β)
      (QF.and (descCls Φ' fun α => x ∈ α) (descCls Φ'' fun β => x ∈ β))) :=
  qiffTrans (qdescOpMem (· ∩ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr) h' h'' x)
    (qiffTrans (q22_33 φ' φ'' x) (qandIffCongr (qiffSymm (qdescClsAtCls h' fun ψ => mem x ψ))
      (qiffSymm (qdescClsAtCls h'' fun ψ => mem x ψ))))

/-- ✱22·1 for (ιγ)(Φγ) ⊂ F((ια)(Φ'α), (ιβ)(Φ''β)), as `qdescSubset`: from `x ∈ (ιγ)(Φγ) . ⊃ . x ∈ F(…)` for
    every x. -/
theorem qdescSubsetOpI [Reducibility S] (F : (V a → QF V) → (V a → QF V) → V a → QF V)
    (h1 : ∀ β z, ClsExpr fun α => F α β z) (h2 : ∀ α z, ClsExpr fun β => F α β z)
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (h' : QThm S (descCls Φ' fun γ => clsEq γ φ'))
    (h'' : QThm S (descCls Φ'' fun γ => clsEq γ φ''))
    (k : ∀ x, QThm S (imp (descCls Φ fun γ => x ∈ γ) (descCls Φ' fun α => descCls Φ'' fun β => x ∈ F α β))) :
    QThm S (descCls Φ fun γ => descCls Φ' fun α => descCls Φ'' fun β => γ ⊂ F α β) :=
  QThm.mp (QThm.mp (q10_11 fun x => qsyl (qiffMpr (qdescClsAtCls h fun ψ => mem x ψ))
      (qsyl (k x) (qiffMp (qdescOpMem F h1 h2 h' h'' x)))) (qiffMpr (q22_1 φ (F φ' φ''))))
    (qiffMpr (qdescClsAt3 h h' h'' (fun γ α β => γ ⊂ F α β) (fun _ _ => clsExpr_ext (.clsSubset_left _))
      (fun _ β => clsExpr_ext (.all fun _ => .imp (.const _) (.clsOf (h1 β) fun _ => .const _)))
      (fun _ α => clsExpr_ext (.all fun _ => .imp (.const _) (.clsOf (h2 α) fun _ => .const _)))))

/-- The same with the two descriptions of the operation on the left: from `x ∈ F(…) . ⊃ . x ∈ (ιγ)(Φγ)`. -/
theorem qdescOpSubsetI [Reducibility S] (F : (V a → QF V) → (V a → QF V) → V a → QF V)
    (h1 : ∀ β z, ClsExpr fun α => F α β z) (h2 : ∀ α z, ClsExpr fun β => F α β z)
    (h' : QThm S (descCls Φ' fun γ => clsEq γ φ')) (h'' : QThm S (descCls Φ'' fun γ => clsEq γ φ''))
    (h : QThm S (descCls Φ fun γ => clsEq γ φ))
    (k : ∀ x, QThm S (imp (descCls Φ' fun α => descCls Φ'' fun β => x ∈ F α β) (descCls Φ fun γ => x ∈ γ))) :
    QThm S (descCls Φ' fun α => descCls Φ'' fun β => descCls Φ fun γ => F α β ⊂ γ) :=
  QThm.mp (QThm.mp (q10_11 fun x => qsyl (qiffMpr (qdescOpMem F h1 h2 h' h'' x))
      (qsyl (k x) (qiffMp (qdescClsAtCls h fun ψ => mem x ψ)))) (qiffMpr (q22_1 (F φ' φ'') φ)))
    (qiffMpr (qdescClsAt3 h' h'' h (fun α β γ => F α β ⊂ γ)
      (fun β _ => clsExpr_ext (.all fun _ => .imp (.clsOf (h1 β) fun _ => .const _) (.const _)))
      (fun α _ => clsExpr_ext (.all fun _ => .imp (.clsOf (h2 α) fun _ => .const _) (.const _)))
      (fun _ _ => clsExpr_ext (.clsSubset_right _))))

/-- (ιγ)(Φγ) ⊂ β, β a class: ✱22·1 with the description in x ∈ (ιγ)(Φγ), as `qdescSubset`. -/
theorem qdescSubsetL [Reducibility S] (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (β : V a → QF V) :
    QThm S (iff (descCls Φ fun γ => γ ⊂ β) (fimp (fun x => descCls Φ fun γ => x ∈ γ) fun x => x ∈ β)) :=
  qiffTrans (qdescClsAt h (fun γ => γ ⊂ β) (clsExpr_ext (.clsSubset_left β)))
    (qiffTrans (q22_1 φ β) (q10_11_271 fun x => QThm.mp (qiffSymm (qdescClsAtCls h fun ψ => mem x ψ))
      (QL.t4_84 _ _ _)))

/-- β ⊂ (ιγ)(Φγ), β a class, as `qdescSubsetL`. -/
theorem qdescSubsetR [Reducibility S] (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (β : V a → QF V) :
    QThm S (iff (descCls Φ fun γ => β ⊂ γ) (fimp (fun x => x ∈ β) fun x => descCls Φ fun γ => x ∈ γ)) :=
  qiffTrans (qdescClsAt h (fun γ => β ⊂ γ) (clsExpr_ext (.clsSubset_right β)))
    (qiffTrans (q22_1 β φ) (q10_11_271 fun x => QThm.mp (qiffSymm (qdescClsAtCls h fun ψ => mem x ψ))
      (QL.t4_85 _ _ _)))

/-- (ιγ)(Φγ) = β, β a class: `⊢ : (ιγ)(Φγ) = β . ≡ . φ = β`. -/
theorem qdescEqL [Reducibility S] (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (β : V a → QF V) :
    QThm S (iff (descCls Φ fun γ => clsEq γ β) (clsEq φ β)) :=
  qdescClsAtCls h _

/-- ✱24·14 for a description: `(x) . x ∈ (ιγ)(Φγ) . ≡ . (ιγ)(Φγ) = V`. -/
theorem qdescUniv [Reducibility S] (h : QThm S (descCls Φ fun γ => clsEq γ φ)) :
    QThm S (iff (.all fun x => descCls Φ fun γ => x ∈ γ) (descCls Φ fun γ => clsEq γ 𝐕)) :=
  qiffTrans (q10_11_271 fun x => qdescClsAtCls h fun ψ => mem x ψ)
    (qiffTrans (q24_14 φ) (qiffSymm (qdescEqL h 𝐕)))

/-- ✱24·51 for a description: `∼∃!(ιγ)(Φγ) . ≡ . (ιγ)(Φγ) = Λ`, ∃!(ιγ)(Φγ) being the scope on the left. -/
theorem qdescNull [Reducibility S] (h : QThm S (descCls Φ fun γ => clsEq γ φ)) :
    QThm S (iff (.neg (descCls Φ fun γ => clsNonempty γ)) (descCls Φ fun γ => clsEq γ Λ)) :=
  qiffTrans (qiffNeg (qdescClsAt h (fun γ => clsNonempty γ) (clsExpr_ext (.ex fun x => .clsMem x))))
    (qiffTrans (q24_51 φ) (qiffSymm (qdescEqL h Λ)))
end Desc

/-- (α ∪ β) ∪ (γ ∪ δ) = (α ∪ γ) ∪ (β ∪ δ), by ✱22·7 and ✱22·57 (inside a class: `qclsEqCongr`). -/
theorem qclsUnionSwap [Reducibility S] (α β γ δ : V a → QF V) :
    QThm S (clsEq ((α ∪ β) ∪ (γ ∪ δ)) ((α ∪ γ) ∪ (β ∪ δ))) :=
  show (α ∪ β) ∪ (γ ∪ δ) ≐ (α ∪ γ) ∪ (β ∪ δ) from
  calc (α ∪ β) ∪ (γ ∪ δ)
      ≐ α ∪ (β ∪ (γ ∪ δ)) := q22_7 _ _ _
    _ ≐ α ∪ ((β ∪ γ) ∪ δ) := QThm.mp (qclsEqSymm (q22_7 β γ δ)) (qclsEqCongr (fun X => α ∪ X) _ _ (by cls_expr))
    _ ≐ α ∪ ((γ ∪ β) ∪ δ) := QThm.mp (q22_57 β γ) (qclsEqCongr (fun X => α ∪ (X ∪ δ)) _ _ (by cls_expr))
    _ ≐ α ∪ (γ ∪ (β ∪ δ)) := QThm.mp (q22_7 γ β δ) (qclsEqCongr (fun X => α ∪ X) _ _ (by cls_expr))
    _ ≐ (α ∪ γ) ∪ (β ∪ δ) := qclsEqSymm (q22_7 _ _ _)

/-- "Equals put for equals" in both members of a union: from `⊢ . α = α'` and `⊢ . β = β'`, `⊢ . α ∪ β = α' ∪ β'`. -/
theorem qclsUnionCongr [Reducibility S] {α α' β β' : V a → QF V} (h : QThm S (clsEq α α')) (h' : QThm S (clsEq β β')) :
    QThm S (clsEq (α ∪ β) (α' ∪ β')) :=
  show α ∪ β ≐ α' ∪ β' from
  calc α ∪ β
      ≐ α' ∪ β := QThm.mp h (qclsEqCongr (fun X => X ∪ β) _ _ (by cls_expr))
    _ ≐ α' ∪ β' := QThm.mp h' (qclsEqCongr (fun X => α' ∪ X) _ _ (by cls_expr))

/-! ## ✱33·1–✱33·132 -/

/-- α = x̂{(∃y) . xRy} is extensional in R (`RelExpr`), and so for the classes of ✱33·02 and ✱33·03. -/
theorem relExt_clsEq_ex {d : Ty} (α : V c → QF V) (F : V c → V d → (V a → V b → QF V) → QF V)
    (h : ∀ x y, RelExpr (F x y)) : RelExt S fun R => clsEq α fun x => ex fun y => F x y R :=
  relExpr_ext (.ex fun _ => .and (.const _) (.ex fun _ => .and
    (.all fun x => .iff (.const _) (.ex fun y => h x y)) (.const _)))

/-- ✱33·1 `⊢ : αDR . ≡ . α = x̂{(∃y) . xRy}` [✱21·3 . (✱33·01)], α real. ✱21·3 is its analogue for relations of a
    class to a relation, `qrelCR21_3`, at the defining expression of D. -/
theorem q33_1 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) :
    QThm S (iff (relCRHolds α 𝐃 R) (clsEq α fun x => ex fun y => relHolds x R y)) :=
  qrelCR21_3 𝐃 (fun _ => clsExt_cls _) (fun α => relExt_clsEq_ex α _ fun _ _ => .relHolds _ _) α R  -- ✱21·3 . (✱33·01)

/-- ✱33·101 `⊢ : βᗡR . ≡ . β = ŷ{(∃x) . xRy}`: as ✱33·1, with ✱33·02. -/
theorem q33_101 [Reducibility S] (β : V b → QF V) (R : V a → V b → QF V) :
    QThm S (iff (relCRHolds β ᗡ R) (clsEq β fun y => ex fun x => relHolds x R y)) :=
  qrelCR21_3 ᗡ (fun _ => clsExt_cls _) (fun β => relExt_clsEq_ex β _ fun _ _ => .relHolds _ _) β R  -- ✱21·3 . (✱33·02)

/-- ✱33·102 `⊢ : γCR . ≡ . γ = x̂{(∃y) : xRy . ∨ . yRx}`: as ✱33·1, with ✱33·03. -/
theorem q33_102 [Reducibility S] (γ : V a → QF V) (R : V a → V a → QF V) :
    QThm S (iff (relCRHolds γ 𝐂 R) (clsEq γ fun x => ex fun y => .or (relHolds x R y) (relHolds y R x))) :=
  qrelCR21_3 𝐂 (fun _ => clsExt_cls _)
    (fun γ => relExt_clsEq_ex γ _ fun _ _ => .or (.relHolds _ _) (.relHolds _ _)) γ R  -- ✱21·3 . (✱33·03)

/-- ✱33·103 `⊢ :. xFR . ≡ : (∃y) : xRy . ∨ . yRx`: as ✱33·1, with ✱33·04, and ✱21·3 for an individual and a relation
    (`qrelIR21_3`). -/
theorem q33_103 [Reducibility S] (x : V a) (R : V a → V a → QF V) :
    QThm S (iff (relIRHolds x 𝐅 R) (ex fun y => .or (relHolds x R y) (relHolds y R x))) :=
  qrelIR21_3 𝐅 (fun _ => relExpr_ext (.ex fun _ => .or (.relHolds _ _) (.relHolds _ _))) x R  -- ✱21·3 . (✱33·04)

/-- ✱33·11 `⊢ . D'R = x̂{(∃y) . xRy}` [✱33·1 . ✱30·3 . ✱20·59]. ✱30·3 is its analogue for descriptions of classes
    (`qcls30_3`), as in ✱32·11, and ✱33·1 is generalized over α (✱10·11). -/
theorem q33_11 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descCls (𝐃 ʻ R) fun γ => clsEq γ fun x => ex fun y => relHolds x R y) :=
  QThm.mp (QThm.mp (q10_11 fun θ => q33_1 (pf θ) R) (qiffMpr (qcls30_3 (𝐃 ʻ R) _)))  -- ✱33·1 . ✱30·3
    (qiffMp (q20_59 _ _))                                                         -- ✱20·59

/-- ✱33·111 `⊢ . ᗡ'R = ŷ{(∃x) . xRy}`: as ✱33·11, with ✱33·101. -/
theorem q33_111 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descCls (ᗡ ʻ R) fun γ => clsEq γ fun y => ex fun x => relHolds x R y) :=
  QThm.mp (QThm.mp (q10_11 fun θ => q33_101 (pf θ) R) (qiffMpr (qcls30_3 (ᗡ ʻ R) _)))  -- ✱33·101 . ✱30·3
    (qiffMp (q20_59 _ _))                                                         -- ✱20·59

/-- ✱33·112 `⊢ . C'R = x̂{(∃y) : xRy . ∨ . yRx}`: as ✱33·11, with ✱33·102. -/
theorem q33_112 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (descCls (𝐂 ʻ R) fun γ => clsEq γ fun x => ex fun y => .or (relHolds x R y) (relHolds y R x)) :=
  QThm.mp (QThm.mp (q10_11 fun θ => q33_102 (pf θ) R) (qiffMpr (qcls30_3 (𝐂 ʻ R) _)))  -- ✱33·102 . ✱30·3
    (qiffMp (q20_59 _ _))                                                         -- ✱20·59

/-- ✱33·12 `⊢ . E!D'R` [✱33·11 . ✱14·21]. ✱14·21 is its analogue for descriptions of classes (`qdescClsE`). -/
theorem q33_12 [Reducibility S] (R : V a → V b → QF V) : QThm S (exists1Cls (𝐃 ʻ R)) :=
  QThm.mp (q33_11 R) (qdescClsE _ _)                                              -- ✱33·11 . ✱14·21

/-- ✱33·121 `⊢ . E!ᗡ'R`: as ✱33·12, with ✱33·111. -/
theorem q33_121 [Reducibility S] (R : V a → V b → QF V) : QThm S (exists1Cls (ᗡ ʻ R)) :=
  QThm.mp (q33_111 R) (qdescClsE _ _)                                             -- ✱33·111 . ✱14·21

/-- ✱33·122 `⊢ . E!C'R`: as ✱33·12, with ✱33·112. -/
theorem q33_122 [Reducibility S] (R : V a → V a → QF V) : QThm S (exists1Cls (𝐂 ʻ R)) :=
  QThm.mp (q33_112 R) (qdescClsE _ _)                                             -- ✱33·112 . ✱14·21

/-- αΨR is an extensional expression of the class α, Ψ a relation of a class to a relation. -/
theorem clsExt_relCRHolds (Ψ : (V c → QF V) → (V a → V b → QF V) → QF V) (R : V a → V b → QF V) :
    ClsExt S fun α => relCRHolds α Ψ R :=
  clsExpr_ext (.ex fun _ => .and (.const _) (.cls fun _ => .const _))

/-- ✱33·123 `⊢ : αDR . ≡ . α = D'R` [✱30·4 . ✱33·12]. ✱30·4 is its analogue for descriptions of classes
    (`qcls30_4`), read from right to left. -/
theorem q33_123 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) :
    QThm S (iff (relCRHolds α 𝐃 R) (descCls (𝐃 ʻ R) fun γ => clsEq α γ)) :=
  qiffSymm (QThm.mp (q33_12 R) (qcls30_4 (𝐃 ʻ R) (clsExt_relCRHolds 𝐃 R) α))       -- ✱30·4 . ✱33·12

/-- ✱33·124 `⊢ : βᗡR . ≡ . β = ᗡ'R` [✱30·4 . ✱33·121] -/
theorem q33_124 [Reducibility S] (β : V b → QF V) (R : V a → V b → QF V) :
    QThm S (iff (relCRHolds β ᗡ R) (descCls (ᗡ ʻ R) fun γ => clsEq β γ)) :=
  qiffSymm (QThm.mp (q33_121 R) (qcls30_4 (ᗡ ʻ R) (clsExt_relCRHolds ᗡ R) β))      -- ✱30·4 . ✱33·121

/-- ✱33·125 `⊢ : γCR . ≡ . γ = C'R`. The print's hint is [✱30·4 . ✱32·123]; ✱32 has no such number, and the
    proof uses ✱33·122, as the two hints before it cite ✱33·12 and ✱33·121. -/
theorem q33_125 [Reducibility S] (γ : V a → QF V) (R : V a → V a → QF V) :
    QThm S (iff (relCRHolds γ 𝐂 R) (descCls (𝐂 ʻ R) fun δ => clsEq γ δ)) :=
  qiffSymm (QThm.mp (q33_122 R) (qcls30_4 (𝐂 ʻ R) (clsExt_relCRHolds 𝐂 R) γ))      -- ✱30·4 . ✱33·122

/-- ✱33·13 `⊢ : x ∈ D'R . ≡ . (∃y) . xRy` [✱33·11 . ✱20·3·57] (`qdescClsAtCls`: ✱20·59, ✱20·57). -/
theorem q33_13 [Reducibility S] (R : V a → V b → QF V) (x : V a) :
    QThm S (iff (descCls (𝐃 ʻ R) fun γ => x ∈ γ) (ex fun y => relHolds x R y)) :=
  qiffTrans (qdescClsAtCls (q33_11 R) fun φ => mem x φ) (q20_3 _ x)                -- ✱33·11 . ✱20·57·3

/-- ✱33·131 `⊢ : y ∈ ᗡ'R . ≡ . (∃x) . xRy`: as ✱33·13, with ✱33·111. -/
theorem q33_131 [Reducibility S] (R : V a → V b → QF V) (y : V b) :
    QThm S (iff (descCls (ᗡ ʻ R) fun γ => y ∈ γ) (ex fun x => relHolds x R y)) :=
  qiffTrans (qdescClsAtCls (q33_111 R) fun φ => mem y φ) (q20_3 _ y)               -- ✱33·111 . ✱20·57·3

/-- ✱33·132 `⊢ :. x ∈ C'R . ≡ : (∃y) : xRy . ∨ . yRx`: as ✱33·13, with ✱33·112. -/
theorem q33_132 [Reducibility S] (R : V a → V a → QF V) (x : V a) :
    QThm S (iff (descCls (𝐂 ʻ R) fun γ => x ∈ γ) (ex fun y => .or (relHolds x R y) (relHolds y R x))) :=
  qiffTrans (qdescClsAtCls (q33_112 R) fun φ => mem x φ) (q20_3 _ x)               -- ✱33·112 . ✱20·57·3

/-! ## ✱33·14–✱33·182 -/

/-- ✱33·14 `⊢ : xRy . ⊃ . x ∈ D'R . y ∈ ᗡ'R`. PM's Dem.: `⊢ . ✱10·24 . ⊃ ⊢ :. Hp . ⊃ : (∃y) . xRy : (∃x) . xRy :
    [✱33·13·131] ⊃ : x ∈ D'R . y ∈ ᗡ'R`; ✱33·13 and ✱33·131 are used on the two factors by ✱4·38. -/
theorem q33_14 [Reducibility S] (R : V a → V b → QF V) (x : V a) (y : V b) :
    QThm S (imp (relHolds x R y) (QF.and (descCls (𝐃 ʻ R) fun γ => x ∈ γ) (descCls (ᗡ ʻ R) fun γ => y ∈ γ))) :=
  calc relHolds x R y
      ⊃ QF.and (ex fun y => relHolds x R y) (ex fun x => relHolds x R y) :=
        qcomp (q10_24 (fun y => relHolds x R y) y) (q10_24 (fun x => relHolds x R y) x)  -- ✱10·24
    _ ⊃ QF.and (descCls (𝐃 ʻ R) fun γ => x ∈ γ) (descCls (ᗡ ʻ R) fun γ => y ∈ γ) :=
        qiffMpr (qandIffCongr (q33_13 R x) (q33_131 R y))                         -- [✱33·13·131]

/-- ✱33·15 `⊢ . R⃗'y ⊂ D'R`. PM's Dem., one line per line at x, generalized once at the end (✱10·11) where the
    Dem. has ⊃ₓ on each line; ✱22·1 for the two descriptions is `qdescSubset`. -/
theorem q33_15 [Reducibility S] (R : V a → V b → QF V) (y : V b) :
    QThm S (descCls (R⃗ ʻ y) fun γ => descCls (𝐃 ʻ R) fun δ => γ ⊂ δ) :=
  have h1 : ∀ x, QThm S (imp (descCls (R⃗ ʻ y) fun γ => x ∈ γ) (descCls (𝐃 ʻ R) fun δ => x ∈ δ)) := fun x =>
    calc descCls (R⃗ ʻ y) (fun γ => x ∈ γ)
        ⊃ relHolds x R y := qiffMp (q32_18 R x y)                                  -- ✱32·18
      _ ⊃ ex (fun y => relHolds x R y) := q10_24 (fun y => relHolds x R y) y       -- [✱10·24]
      _ ⊃ descCls (𝐃 ʻ R) (fun δ => x ∈ δ) := qiffMpr (q33_13 R x)                -- [✱33·13]
  QThm.mp (q10_11 h1) (qiffMpr (qdescSubset (q32_13 R y) (q33_11 R)))

/-- ✱33·151 `⊢ . R⃖'x ⊂ ᗡ'R`: as ✱33·15, with ✱32·181 and ✱33·131. -/
theorem q33_151 [Reducibility S] (R : V a → V b → QF V) (x : V a) :
    QThm S (descCls (R⃖ ʻ x) fun γ => descCls (ᗡ ʻ R) fun δ => γ ⊂ δ) :=
  have h1 : ∀ y, QThm S (imp (descCls (R⃖ ʻ x) fun γ => y ∈ γ) (descCls (ᗡ ʻ R) fun δ => y ∈ δ)) := fun y =>
    calc descCls (R⃖ ʻ x) (fun γ => y ∈ γ)
        ⊃ relHolds x R y := qiffMp (q32_181 R x y)                                 -- ✱32·181
      _ ⊃ ex (fun x => relHolds x R y) := q10_24 (fun x => relHolds x R y) x       -- [✱10·24]
      _ ⊃ descCls (ᗡ ʻ R) (fun δ => y ∈ δ) := qiffMpr (q33_131 R y)               -- [✱33·131]
  QThm.mp (q10_11 h1) (qiffMpr (qdescSubset (q32_131 R x) (q33_111 R)))

/-- ✱33·152 `⊢ . R⃗'x ∪ R⃖'x ⊂ C'R`: as ✱33·15, with ✱33·132; z ∈ R⃗'x ∪ R⃖'x is zRx . ∨ . xRz by ✱22·34
    (`qdescUnion`) and ✱32·18·181. The three descriptions have the inclusion as their scope. -/
theorem q33_152 [Reducibility S] (R : V a → V a → QF V) (x : V a) :
    QThm S (descCls (R⃗ ʻ x) fun α => descCls (R⃖ ʻ x) fun β => descCls (𝐂 ʻ R) fun γ => α ∪ β ⊂ γ) :=
  qdescOpSubsetI (· ∪ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr) (q32_13 R x) (q32_131 R x) (q33_112 R)
    fun z =>
    calc descCls (R⃗ ʻ x) (fun α => descCls (R⃖ ʻ x) fun β => z ∈ α ∪ β)
        ⊃ .or (descCls (R⃗ ʻ x) fun α => z ∈ α) (descCls (R⃖ ʻ x) fun β => z ∈ β) :=
          qiffMp (qdescUnion (q32_13 R x) (q32_131 R x) z)                        -- ✱22·34
      _ ⊃ .or (relHolds z R x) (relHolds x R z) := qiffMp (qorIffCongr (q32_18 R z x) (q32_181 R x z))  -- ✱32·18·181
      _ ⊃ ex (fun y => .or (relHolds z R y) (relHolds y R z)) :=
          q10_24 (fun y => .or (relHolds z R y) (relHolds y R z)) x                -- ✱10·24
      _ ⊃ descCls (𝐂 ʻ R) (fun γ => z ∈ γ) := qiffMpr (q33_132 R z)               -- ✱33·132

/-- ✱33·16 `⊢ . C'R = D'R ∪ ᗡ'R`. PM's Dem., one line per line: ✱10·42 is read from right to left, and
    "[✱22·34]" (PM's own correction of the printed ✱20·34: the file header) is used for descriptions
    (`qdescUnion`), as is "✱10·11 . ✱20·43" (`qdescEqOpI`). -/
theorem q33_16 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (descCls (𝐂 ʻ R) fun γ => descCls (𝐃 ʻ R) fun α => descCls (ᗡ ʻ R) fun β => clsEq γ (α ∪ β)) :=
  qdescEqOpI (· ∪ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr)
    (q33_112 R) (q33_11 R) (q33_111 R) fun x =>                                    -- (1).✱10·11.✱20·43
    calc descCls (𝐂 ʻ R) (fun γ => x ∈ γ)
        ≡ .or (ex fun y => relHolds x R y) (ex fun y => relHolds y R x) :=
          qiffTrans (q33_132 R x)
            (qiffSymm (q10_42 (fun y => relHolds x R y) fun y => relHolds y R x)) -- ✱33·132.✱10·42
      _ ≡ .or (descCls (𝐃 ʻ R) fun α => x ∈ α) (descCls (ᗡ ʻ R) fun β => x ∈ β) :=
          qorIffCongr (qiffSymm (q33_13 R x)) (qiffSymm (q33_131 R x))            -- [✱33·13·131]
      _ ≡ descCls (𝐃 ʻ R) (fun α => descCls (ᗡ ʻ R) fun β => x ∈ α ∪ β) :=
          qiffSymm (qdescUnion (q33_11 R) (q33_111 R) x)                          -- [✱22·34] (1)

/-- ✱33·16 with the classes put for the three descriptions, in which form later proofs use it. -/
theorem qfldUnion [Reducibility S] (R : V a → V a → QF V) : QThm S (clsEq (fldCls R) (domCls R ∪ cdomCls R)) :=
  QThm.mp (q33_16 R) (qiffMp (qdescClsEqOp (· ∪ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr)
    (q33_112 R) (q33_11 R) (q33_111 R)))

/-- ✱33·161 `⊢ . D'R ⊂ C'R . ᗡ'R ⊂ C'R` [✱33·16 . ✱22·58]. C'R is put for D'R ∪ ᗡ'R in both factors of ✱22·58 by
    ✱22·55. -/
theorem q33_161 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (QF.and (descCls (𝐃 ʻ R) fun α => descCls (𝐂 ʻ R) fun γ => α ⊂ γ)
      (descCls (ᗡ ʻ R) fun β => descCls (𝐂 ʻ R) fun γ => β ⊂ γ)) :=
  have e : ∀ δ, QThm S (iff (δ ⊂ fldCls R) (δ ⊂ domCls R ∪ cdomCls R)) := fun δ =>
    QThm.mp (qfldUnion R) (q22_55 _ _ δ)                                          -- ✱33·16
  have p : ∀ {Φ Φ' : (V a → QF V) → QF V} {φ φ' : V a → QF V}, QThm S (descCls Φ fun γ => clsEq γ φ) →
      QThm S (descCls Φ' fun γ => clsEq γ φ') →
      QThm S (iff (descCls Φ fun α => descCls Φ' fun γ => α ⊂ γ) (φ ⊂ φ')) := fun h h' =>
    qdescClsAt2 h h' (fun α γ => α ⊂ γ) (fun γ => clsExpr_ext (.clsSubset_left γ))
      (fun α => clsExpr_ext (.clsSubset_right α))
  QThm.mp (q22_58 (domCls R) (cdomCls R)) (qiffMpr (qandIffCongr                  -- ✱22·58
    (qiffTrans (p (q33_11 R) (q33_112 R)) (e _)) (qiffTrans (p (q33_111 R) (q33_112 R)) (e _))))

/-- ✱33·17 `⊢ : xRy . ⊃ . x, y ∈ C'R` [✱33·14·161]. Each factor of ✱33·161 is taken (✱3·26, ✱3·27) and used at
    x, or at y (✱22·1 for descriptions, `qdescSubset`, with ✱10·1), on the factors of ✱33·14 (✱3·47); x, y ∈ C'R
    has one scope for C'R (`qdescMem2`). -/
theorem q33_17 [Reducibility S] (R : V a → V a → QF V) (x y : V a) :
    QThm S (imp (relHolds x R y) (descCls (𝐂 ʻ R) fun γ => mem2 x y γ)) :=
  have k1 : QThm S (imp (descCls (𝐃 ʻ R) fun α => x ∈ α) (descCls (𝐂 ʻ R) fun γ => x ∈ γ)) :=
    QThm.mp (QThm.mp (QThm.mp (q33_161 R) (QL.t3_26 _ _)) (qiffMp (qdescSubset (q33_11 R) (q33_112 R))))
      (q10_1 (fun x => imp (descCls (𝐃 ʻ R) fun α => x ∈ α) (descCls (𝐂 ʻ R) fun γ => x ∈ γ)) x)
  have k2 : QThm S (imp (descCls (ᗡ ʻ R) fun β => y ∈ β) (descCls (𝐂 ʻ R) fun γ => y ∈ γ)) :=
    QThm.mp (QThm.mp (QThm.mp (q33_161 R) (QL.t3_27 _ _)) (qiffMp (qdescSubset (q33_111 R) (q33_112 R))))
      (q10_1 (fun y => imp (descCls (ᗡ ʻ R) fun β => y ∈ β) (descCls (𝐂 ʻ R) fun γ => y ∈ γ)) y)
  qsyl (q33_14 R x y)                                                             -- ✱33·14
    (qsyl (QThm.mp (qandI k1 k2) (QL.t3_47 _ _ _ _))                              -- ✱33·161
      (qiffMpr (qdescMem2 (q33_112 R) x y)))

/-- ✱33·18 `⊢ : D'R = ᗡ'R . ⊃ . D'R = C'R`. PM's Dem.: `⊢ . ✱22·56 . ⊃ ⊢ : D'R = ᗡ'R . ⊃ . D'R = D'R ∪ ᗡ'R`
    `[✱33·16] = C'R`: D'R is D'R ∪ D'R by ✱22·56, and by Hp ᗡ'R is put for the second D'R (`qclsEqCongr`). The
    classes are put for the descriptions in Hp and in the conclusion (`qdescEq2`). -/
theorem q33_18 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (imp (descCls (𝐃 ʻ R) fun α => descCls (ᗡ ʻ R) fun β => clsEq α β)
      (descCls (𝐃 ʻ R) fun α => descCls (𝐂 ʻ R) fun γ => clsEq α γ)) :=
  let H : QF V := clsEq (domCls R) (cdomCls R)
  have h : domCls R ≐[H] fldCls R :=
    calc domCls R
        ≐ domCls R ∪ domCls R := qclsEqSymm (q22_56 _)                             -- ✱22·56
      _ ≐[H] domCls R ∪ cdomCls R := qclsEqCongr (fun X => domCls R ∪ X) _ _ (by cls_expr)
      _ ≐ fldCls R := qclsEqSymm (qfldUnion R)                                    -- [✱33·16]
  qsyl (qiffMp (qdescEq2 (q33_11 R) (q33_111 R))) (qsyl h (qiffMpr (qdescEq2 (q33_11 R) (q33_112 R))))

/-- ✱33·181 `⊢ : ᗡ'R ⊂ D'R . ≡ . D'R = C'R`. PM's Dem.: `⊢ . ✱22·62 . ⊃ ⊢ : ᗡ'R ⊂ D'R . ≡ . D'R = D'R ∪ ᗡ'R`
    `[✱33·16] = C'R`. ✱22·62 gives ᗡ'R ∪ D'R = D'R, which is turned (✱20·21) and its union commuted (✱22·57,
    `qclsEqR`). -/
theorem q33_181 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (iff (descCls (ᗡ ʻ R) fun β => descCls (𝐃 ʻ R) fun α => β ⊂ α)
      (descCls (𝐃 ʻ R) fun α => descCls (𝐂 ʻ R) fun γ => clsEq α γ)) :=
  calc descCls (ᗡ ʻ R) (fun β => descCls (𝐃 ʻ R) fun α => β ⊂ α)
      ≡ (cdomCls R ⊂ domCls R) := qdescClsAt2 (q33_111 R) (q33_11 R) (fun β α => β ⊂ α)
          (fun γ => clsExpr_ext (.clsSubset_left γ)) (fun α => clsExpr_ext (.clsSubset_right α))
    _ ≡ clsEq (domCls R) (domCls R ∪ cdomCls R) :=
        qiffTrans (q22_62 _ _) (qiffTrans (q20_21 _ _)
          (QThm.mp (q22_57 (cdomCls R) (domCls R)) (qclsEqR _ _ (domCls R))))      -- ✱22·62
    _ ≡ clsEq (domCls R) (fldCls R) := QThm.mp (qclsEqSymm (qfldUnion R)) (qclsEqR _ _ (domCls R))  -- [✱33·16]
    _ ≡ descCls (𝐃 ʻ R) (fun α => descCls (𝐂 ʻ R) fun γ => clsEq α γ) := qiffSymm (qdescEq2 (q33_11 R) (q33_112 R))

/-- ✱33·182 `⊢ : D'R ⊂ ᗡ'R . ≡ . ᗡ'R = C'R` [Similar proof]: ✱33·181's, in which the union needs no commuting. -/
theorem q33_182 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (iff (descCls (𝐃 ʻ R) fun α => descCls (ᗡ ʻ R) fun β => α ⊂ β)
      (descCls (ᗡ ʻ R) fun β => descCls (𝐂 ʻ R) fun γ => clsEq β γ)) :=
  calc descCls (𝐃 ʻ R) (fun α => descCls (ᗡ ʻ R) fun β => α ⊂ β)
      ≡ (domCls R ⊂ cdomCls R) := qdescClsAt2 (q33_11 R) (q33_111 R) (fun α β => α ⊂ β)
          (fun γ => clsExpr_ext (.clsSubset_left γ)) (fun α => clsExpr_ext (.clsSubset_right α))
    _ ≡ clsEq (cdomCls R) (domCls R ∪ cdomCls R) := qiffTrans (q22_62 _ _) (q20_21 _ _)  -- ✱22·62
    _ ≡ clsEq (cdomCls R) (fldCls R) := QThm.mp (qclsEqSymm (qfldUnion R)) (qclsEqR _ _ (cdomCls R))  -- [✱33·16]
    _ ≡ descCls (ᗡ ʻ R) (fun β => descCls (𝐂 ʻ R) fun γ => clsEq β γ) :=
        qiffSymm (qdescEq2 (q33_111 R) (q33_112 R))

/-! ## ✱33·2–✱33·29 -/

/-- ✱33·2 `⊢ . ᗡ'R = D'R̆`. PM's Dem. taken as one chain from y ∈ ᗡ'R: ✱33·131, then ✱31·11 under (∃x)
    (✱10·11·281), then ✱33·13, where the Dem. starts from ✱31·11 and cites ✱33·13·131 together after ✱10·281;
    "(1) . ✱10·11 . ✱20·43" is used for descriptions (`qdescEqI2`). -/
theorem q33_2 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descCls (ᗡ ʻ R) fun β => descCls (𝐃 ʻ R̆) fun α => clsEq β α) :=
  qdescEqI2 (q33_111 R) (q33_11 R̆) fun y =>                                      -- (1).✱10·11.✱20·43
    calc descCls (ᗡ ʻ R) (fun β => y ∈ β)
        ≡ ex (fun x => relHolds x R y) := q33_131 R y                             -- [✱33·131]
      _ ≡ ex (fun x => relHolds y R̆ x) := q10_11_281 fun x => qiffSymm (q31_11 R y x)  -- ✱31·11.✱10·11 [✱10·281]
      _ ≡ descCls (𝐃 ʻ R̆) (fun α => y ∈ α) := qiffSymm (q33_13 R̆ y)               -- [✱33·13] (1)

/-- ✱33·21 `⊢ . D'R = ᗡ'R̆` [Similar proof]: ✱33·2's lines, with ✱33·13 first and ✱33·131, for R̆, last. -/
theorem q33_21 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descCls (𝐃 ʻ R) fun α => descCls (ᗡ ʻ R̆) fun β => clsEq α β) :=
  qdescEqI2 (q33_11 R) (q33_111 R̆) fun x =>                                      -- (1).✱10·11.✱20·43
    calc descCls (𝐃 ʻ R) (fun α => x ∈ α)
        ≡ ex (fun y => relHolds x R y) := q33_13 R x                              -- [✱33·13]
      _ ≡ ex (fun y => relHolds y R̆ x) := q10_11_281 fun y => qiffSymm (q31_11 R y x)  -- ✱31·11.✱10·11 [✱10·281]
      _ ≡ descCls (ᗡ ʻ R̆) (fun β => x ∈ β) := qiffSymm (q33_131 R̆ x)              -- [✱33·131] (1)

/-- ✱33·2 with the classes put for the descriptions. -/
theorem qcdomConv [Reducibility S] (R : V a → V b → QF V) : QThm S (clsEq (cdomCls R) (domCls R̆)) :=
  QThm.mp (q33_2 R) (qiffMp (qdescEq2 (q33_111 R) (q33_11 R̆)))
/-- ✱33·21 with the classes put for the descriptions. -/
theorem qdomConv [Reducibility S] (R : V a → V b → QF V) : QThm S (clsEq (domCls R) (cdomCls R̆)) :=
  QThm.mp (q33_21 R) (qiffMp (qdescEq2 (q33_11 R) (q33_111 R̆)))

/-- ✱33·22 `⊢ . C'R = C'R̆`. PM's Dem.: `⊢ . ✱33·16·2·21 . ⊃ ⊢ . C'R = ᗡ'R̆ ∪ D'R̆` `[✱33·16] = C'R̆`; ✱33·16 has
    the union in the other order (✱22·57). -/
theorem q33_22 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (descCls (𝐂 ʻ R) fun γ => descCls (𝐂 ʻ R̆) fun δ => clsEq γ δ) :=
  have h : fldCls R ≐ fldCls R̆ :=
    calc fldCls R
        ≐ domCls R ∪ cdomCls R := qfldUnion R                                     -- ✱33·16
      _ ≐ cdomCls R̆ ∪ domCls R̆ := qclsUnionCongr (qdomConv R) (qcdomConv R)        -- ✱33·21·2
      _ ≐ domCls R̆ ∪ cdomCls R̆ := q22_57 _ _
      _ ≐ fldCls R̆ := qclsEqSymm (qfldUnion R̆)                                    -- [✱33·16]
  QThm.mp h (qiffMpr (qdescEq2 (q33_112 R) (q33_112 R̆)))

/-- ✱33·24 `⊢ : ∃!D'R . ≡ . ∃!ᗡ'R . ≡ . ∃!C'R . ≡ . ∃̇!R`, stated as `A ≡ B . B ≡ C . C ≡ D` (the file header).
    PM's Dem., one line per line. In ∃!D'R the description D'R has ∃!D'R as its scope, and likewise ᗡ'R in ∃!ᗡ'R and
    C'R in ∃!C'R; ✱33·13 is used at x ∈ D'R (`qdescNonempty`: ✱24·03). From (∃y, x) to (∃x, y), where the Dem. cites
    ✱11·2, the step here is ✱11·23; ✱11·2 is about (x, y). -/
theorem q33_24 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (QF.and (iff (descCls (𝐃 ʻ R) fun α => clsNonempty α) (descCls (ᗡ ʻ R) fun β => clsNonempty β))
      (QF.and (iff (descCls (ᗡ ʻ R) fun β => clsNonempty β) (descCls (𝐂 ʻ R) fun γ => clsNonempty γ))
        (iff (descCls (𝐂 ʻ R) fun γ => clsNonempty γ) (relNonempty R)))) :=
  have h1 : QThm S (iff (descCls (𝐃 ʻ R) fun α => clsNonempty α) (relNonempty R)) :=
    calc descCls (𝐃 ʻ R) (fun α => clsNonempty α)
        ≡ ex2 (fun x y => relHolds x R y) :=
          qiffTrans (qdescNonempty (q33_11 R)) (q10_11_281 fun x => q33_13 R x)    -- ✱33·13
      _ ≡ relNonempty R := qiffSymm (q25_5 R)                                     -- [✱25·5.(✱11·03)] (1)
  have h2 : QThm S (iff (descCls (ᗡ ʻ R) fun β => clsNonempty β) (relNonempty R)) :=
    calc descCls (ᗡ ʻ R) (fun β => clsNonempty β)
        ≡ ex2 (fun y x => relHolds x R y) :=
          qiffTrans (qdescNonempty (q33_111 R)) (q10_11_281 fun y => q33_131 R y)  -- ✱33·131
      _ ≡ ex2 (fun x y => relHolds x R y) := q11_23 _                              -- [✱11·2]
      _ ≡ relNonempty R := qiffSymm (q25_5 R)                                     -- [✱25·5] (2)
  have h3 : QThm S (iff (descCls (𝐂 ʻ R) fun γ => clsNonempty γ) (relNonempty R)) :=
    calc descCls (𝐂 ʻ R) (fun γ => clsNonempty γ)
        ≡ ex2 (fun x y => .or (relHolds x R y) (relHolds y R x)) :=
          qiffTrans (qdescNonempty (q33_112 R)) (q10_11_281 fun x => q33_132 R x)  -- ✱33·132
      _ ≡ ex2 (fun x y => relHolds x R y) := q11_7 fun x y => relHolds x R y       -- [✱11·7]
      _ ≡ relNonempty R := qiffSymm (q25_5 R)                                     -- [✱25·5] (3)
  qandI (qiffTrans h1 (qiffSymm h2)) (qandI (qiffTrans h2 (qiffSymm h3)) h3)       -- (1).(2).(3)

/-- ✱33·241 `⊢ : D'R = Λ . ≡ . ᗡ'R = Λ . ≡ . C'R = Λ . ≡ . R = Λ̇` [✱33·24 . Transp . ✱24·51 . ✱25·51], stated as
    ✱33·24 is. Each link of ✱33·24 is taken by ✱3·26 and ✱3·27; Transp is ✱4·11; ✱24·51 is used for descriptions
    (`qdescNull`). -/
theorem q33_241 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (QF.and (iff (descCls (𝐃 ʻ R) fun α => clsEq α Λ) (descCls (ᗡ ʻ R) fun β => clsEq β Λ))
      (QF.and (iff (descCls (ᗡ ʻ R) fun β => clsEq β Λ) (descCls (𝐂 ʻ R) fun γ => clsEq γ Λ))
        (iff (descCls (𝐂 ʻ R) fun γ => clsEq γ Λ) (relEq R Λ̇)))) :=
  have h := q33_24 R                                                              -- ✱33·24
  have r := QThm.mp h (QL.t3_27 _ _)
  have d := qdescNull (S := S) (q33_11 R)                                         -- ✱24·51
  have e := qdescNull (S := S) (q33_111 R)
  have f := qdescNull (S := S) (q33_112 R)
  qandI (qiffTrans (qiffSymm d) (qiffTrans (qiffNeg (QThm.mp h (QL.t3_26 _ _))) e))  -- Transp
    (qandI (qiffTrans (qiffSymm e) (qiffTrans (qiffNeg (QThm.mp r (QL.t3_26 _ _))) f))
      (qiffTrans (qiffSymm f) (qiffTrans (qiffNeg (QThm.mp r (QL.t3_27 _ _))) (q25_51 R))))  -- ✱25·51

/-- ✱33·25 `⊢ . D'(R ∩̇ S) ⊂ D'R ∩ D'S`, the three descriptions with the inclusion as their scope. PM's Dem.,
    one line per line. The print cites ✱21·33 on the second line and on the last but one, where the steps here
    are ✱23·33 and ✱22·33 (the file header). -/
theorem q33_25 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (descCls (𝐃 ʻ (R ∩̇ S')) fun γ => descCls (𝐃 ʻ R) fun α => descCls (𝐃 ʻ S') fun β => γ ⊂ α ∩ β) :=
  qdescSubsetOpI (· ∩ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr)
    (q33_11 (R ∩̇ S')) (q33_11 R) (q33_11 S') fun x =>                              -- (1).✱10·11
    calc descCls (𝐃 ʻ (R ∩̇ S')) (fun γ => x ∈ γ)
        ≡ ex (fun y => relHolds x (R ∩̇ S') y) := q33_13 (R ∩̇ S') x                -- ✱33·13
      _ ≡ ex (fun y => QF.and (relHolds x R y) (relHolds x S' y)) :=
          q10_11_281 fun y => q23_33 R S' x y                                     -- [✱23·33.✱10·281]
      _ ⊃ QF.and (ex fun y => relHolds x R y) (ex fun y => relHolds x S' y) := q10_5 _ _  -- [✱10·5]
      _ ⊃ QF.and (descCls (𝐃 ʻ R) fun α => x ∈ α) (descCls (𝐃 ʻ S') fun β => x ∈ β) :=
          qiffMpr (qandIffCongr (q33_13 R x) (q33_13 S' x))                       -- [✱33·13]
      _ ⊃ descCls (𝐃 ʻ R) (fun α => descCls (𝐃 ʻ S') fun β => x ∈ α ∩ β) :=
          qiffMpr (qdescInter (q33_11 R) (q33_11 S') x)                           -- [✱22·33] (1)

/-- ✱33·251 `⊢ . ᗡ'(R ∩̇ S) ⊂ ᗡ'R ∩ ᗡ'S` [Similar proof]: ✱33·25's lines, with ✱33·131. -/
theorem q33_251 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (descCls (ᗡ ʻ (R ∩̇ S')) fun γ => descCls (ᗡ ʻ R) fun α => descCls (ᗡ ʻ S') fun β => γ ⊂ α ∩ β) :=
  qdescSubsetOpI (· ∩ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr)
    (q33_111 (R ∩̇ S')) (q33_111 R) (q33_111 S') fun y =>                           -- (1).✱10·11
    calc descCls (ᗡ ʻ (R ∩̇ S')) (fun γ => y ∈ γ)
        ≡ ex (fun x => relHolds x (R ∩̇ S') y) := q33_131 (R ∩̇ S') y               -- ✱33·131
      _ ≡ ex (fun x => QF.and (relHolds x R y) (relHolds x S' y)) :=
          q10_11_281 fun x => q23_33 R S' x y                                     -- [✱23·33.✱10·281]
      _ ⊃ QF.and (ex fun x => relHolds x R y) (ex fun x => relHolds x S' y) := q10_5 _ _  -- [✱10·5]
      _ ⊃ QF.and (descCls (ᗡ ʻ R) fun α => y ∈ α) (descCls (ᗡ ʻ S') fun β => y ∈ β) :=
          qiffMpr (qandIffCongr (q33_131 R y) (q33_131 S' y))                     -- [✱33·131]
      _ ⊃ descCls (ᗡ ʻ R) (fun α => descCls (ᗡ ʻ S') fun β => y ∈ α ∩ β) :=
          qiffMpr (qdescInter (q33_111 R) (q33_111 S') y)                         -- [✱22·33] (1)

/-- ✱33·252 `⊢ . C'(R ∩̇ S) ⊂ C'R ∩ C'S` [Similar proof]: ✱33·25's lines, with ✱33·132. ✱23·33 replaces both
    members of the sum (✱4·39), and `xRy . xSy . ∨ . yRx . ySx : ⊃ : xRy . ∨ . yRx : xSy . ∨ . ySx` (✱3·48 with
    ✱3·26 and with ✱3·27, joined by Comp) comes before ✱10·5, under (∃y) by ✱10·11·28. -/
theorem q33_252 [Reducibility S] (R S' : V a → V a → QF V) :
    QThm S (descCls (𝐂 ʻ (R ∩̇ S')) fun γ => descCls (𝐂 ʻ R) fun α => descCls (𝐂 ʻ S') fun β => γ ⊂ α ∩ β) :=
  qdescSubsetOpI (· ∩ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr)
    (q33_112 (R ∩̇ S')) (q33_112 R) (q33_112 S') fun x =>                           -- (1).✱10·11
    calc descCls (𝐂 ʻ (R ∩̇ S')) (fun γ => x ∈ γ)
        ≡ ex (fun y => .or (relHolds x (R ∩̇ S') y) (relHolds y (R ∩̇ S') x)) := q33_132 (R ∩̇ S') x  -- ✱33·132
      _ ≡ ex (fun y => .or (QF.and (relHolds x R y) (relHolds x S' y)) (QF.and (relHolds y R x) (relHolds y S' x))) :=
          q10_11_281 fun y => qorIffCongr (q23_33 R S' x y) (q23_33 R S' y x)      -- [✱23·33.✱10·281]
      _ ⊃ ex (fun y => QF.and (.or (relHolds x R y) (relHolds y R x)) (.or (relHolds x S' y) (relHolds y S' x))) :=
          q10_11_28 fun y => qcomp (QThm.mp (qandI (QL.t3_26 _ _) (QL.t3_26 _ _)) (QL.t3_48 _ _ _ _))
            (QThm.mp (qandI (QL.t3_27 _ _) (QL.t3_27 _ _)) (QL.t3_48 _ _ _ _))
      _ ⊃ QF.and (ex fun y => .or (relHolds x R y) (relHolds y R x))
            (ex fun y => .or (relHolds x S' y) (relHolds y S' x)) := q10_5 _ _     -- [✱10·5]
      _ ⊃ QF.and (descCls (𝐂 ʻ R) fun α => x ∈ α) (descCls (𝐂 ʻ S') fun β => x ∈ β) :=
          qiffMpr (qandIffCongr (q33_132 R x) (q33_132 S' x))                     -- [✱33·132]
      _ ⊃ descCls (𝐂 ʻ R) (fun α => descCls (𝐂 ʻ S') fun β => x ∈ α ∩ β) :=
          qiffMpr (qdescInter (q33_112 R) (q33_112 S') x)                         -- [✱22·33] (1)

/-- ✱33·26 `⊢ . D'(R ⊍ S) = D'R ∪ D'S`. PM's Dem., one line per line; ✱23·34 on the second line is PM's own
    correction of the printed ✱21·34 (the file header). -/
theorem q33_26 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (descCls (𝐃 ʻ (R ⊍ S')) fun γ => descCls (𝐃 ʻ R) fun α => descCls (𝐃 ʻ S') fun β => clsEq γ (α ∪ β)) :=
  qdescEqOpI (· ∪ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr)
    (q33_11 (R ⊍ S')) (q33_11 R) (q33_11 S') fun x =>                              -- (1).✱10·11.✱20·43
    calc descCls (𝐃 ʻ (R ⊍ S')) (fun γ => x ∈ γ)
        ≡ ex (fun y => relHolds x (R ⊍ S') y) := q33_13 (R ⊍ S') x                -- ✱33·13
      _ ≡ ex (fun y => .or (relHolds x R y) (relHolds x S' y)) :=
          q10_11_281 fun y => q23_34 R S' x y                                     -- [✱23·34.✱10·281]
      _ ≡ .or (ex fun y => relHolds x R y) (ex fun y => relHolds x S' y) := qiffSymm (q10_42 _ _)  -- [✱10·42]
      _ ≡ .or (descCls (𝐃 ʻ R) fun α => x ∈ α) (descCls (𝐃 ʻ S') fun β => x ∈ β) :=
          qorIffCongr (qiffSymm (q33_13 R x)) (qiffSymm (q33_13 S' x))            -- [✱33·13]
      _ ≡ descCls (𝐃 ʻ R) (fun α => descCls (𝐃 ʻ S') fun β => x ∈ α ∪ β) :=
          qiffSymm (qdescUnion (q33_11 R) (q33_11 S') x)                          -- [✱22·34] (1)

/-- ✱33·261 `⊢ . ᗡ'(R ⊍ S) = ᗡ'R ∪ ᗡ'S` [Similar proof]: ✱33·26's lines, with ✱33·131. -/
theorem q33_261 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (descCls (ᗡ ʻ (R ⊍ S')) fun γ => descCls (ᗡ ʻ R) fun α => descCls (ᗡ ʻ S') fun β => clsEq γ (α ∪ β)) :=
  qdescEqOpI (· ∪ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr)
    (q33_111 (R ⊍ S')) (q33_111 R) (q33_111 S') fun y =>                           -- (1).✱10·11.✱20·43
    calc descCls (ᗡ ʻ (R ⊍ S')) (fun γ => y ∈ γ)
        ≡ ex (fun x => relHolds x (R ⊍ S') y) := q33_131 (R ⊍ S') y               -- ✱33·131
      _ ≡ ex (fun x => .or (relHolds x R y) (relHolds x S' y)) :=
          q10_11_281 fun x => q23_34 R S' x y                                     -- [✱23·34.✱10·281]
      _ ≡ .or (ex fun x => relHolds x R y) (ex fun x => relHolds x S' y) := qiffSymm (q10_42 _ _)  -- [✱10·42]
      _ ≡ .or (descCls (ᗡ ʻ R) fun α => y ∈ α) (descCls (ᗡ ʻ S') fun β => y ∈ β) :=
          qorIffCongr (qiffSymm (q33_131 R y)) (qiffSymm (q33_131 S' y))          -- [✱33·131]
      _ ≡ descCls (ᗡ ʻ R) (fun α => descCls (ᗡ ʻ S') fun β => y ∈ α ∪ β) :=
          qiffSymm (qdescUnion (q33_111 R) (q33_111 S') y)                        -- [✱22·34] (1)

/-- ✱33·26 with the classes put for the descriptions. -/
theorem qdomUnion [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (clsEq (domCls (R ⊍ S')) (domCls R ∪ domCls S')) :=
  QThm.mp (q33_26 R S') (qiffMp (qdescClsEqOp (· ∪ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr)
    (q33_11 (R ⊍ S')) (q33_11 R) (q33_11 S')))
/-- ✱33·261 with the classes put for the descriptions. -/
theorem qcdomUnion [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (clsEq (cdomCls (R ⊍ S')) (cdomCls R ∪ cdomCls S')) :=
  QThm.mp (q33_261 R S') (qiffMp (qdescClsEqOp (· ∪ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr)
    (q33_111 (R ⊍ S')) (q33_111 R) (q33_111 S')))

/-- ✱33·262 `⊢ . C'(R ⊍ S) = C'R ∪ C'S` [✱33·26·261·16]. ✱33·16 is used for R ⊍ S, for R and for S, and the
    union of the four classes is regrouped by ✱22·7 and ✱22·57 (`qclsUnionSwap`). -/
theorem q33_262 [Reducibility S] (R S' : V a → V a → QF V) :
    QThm S (descCls (𝐂 ʻ (R ⊍ S')) fun γ => descCls (𝐂 ʻ R) fun α => descCls (𝐂 ʻ S') fun β => clsEq γ (α ∪ β)) :=
  have h : fldCls (R ⊍ S') ≐ fldCls R ∪ fldCls S' :=
    calc fldCls (R ⊍ S')
        ≐ domCls (R ⊍ S') ∪ cdomCls (R ⊍ S') := qfldUnion (R ⊍ S')                 -- ✱33·16
      _ ≐ (domCls R ∪ domCls S') ∪ (cdomCls R ∪ cdomCls S') :=
          qclsUnionCongr (qdomUnion R S') (qcdomUnion R S')                       -- ✱33·26·261
      _ ≐ (domCls R ∪ cdomCls R) ∪ (domCls S' ∪ cdomCls S') := qclsUnionSwap _ _ _ _
      _ ≐ fldCls R ∪ fldCls S' := qclsUnionCongr (qclsEqSymm (qfldUnion R)) (qclsEqSymm (qfldUnion S'))  -- ✱33·16
  QThm.mp h (qiffMpr (qdescClsEqOp (· ∪ ·) (fun _ _ => by cls_expr) (fun _ _ => by cls_expr)
    (q33_112 (R ⊍ S')) (q33_112 R) (q33_112 S')))

/-- ✱33·263 `⊢ : R ⪽ S . ⊃ . D'R ⊂ D'S`. PM's Dem., one line per line; on the last line the print cites ✱23·1,
    and the step here is ✱22·1 (`qdescSubset`; the file header). -/
theorem q33_263 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (imp (R ⪽ S') (descCls (𝐃 ʻ R) fun α => descCls (𝐃 ʻ S') fun β => α ⊂ β)) :=
  calc (R ⪽ S')
      ⊃ fimp2 (fun x y => relHolds x R y) (fun x y => relHolds x S' y) := qiffMp (q23_1 R S')  -- ✱23·1
    _ ⊃ fimp (fun x => ex fun y => relHolds x R y) (fun x => ex fun y => relHolds x S' y) :=
        q10_11_27 fun x => q10_28 (fun y => relHolds x R y) fun y => relHolds x S' y  -- [✱10·28·27]
    _ ⊃ fimp (fun x => descCls (𝐃 ʻ R) fun α => x ∈ α) (fun x => descCls (𝐃 ʻ S') fun β => x ∈ β) :=
        q10_11_27 fun x => qiffMpr (qimpIffCongr (q33_13 R x) (q33_13 S' x))       -- [✱33·13]
    _ ⊃ descCls (𝐃 ʻ R) (fun α => descCls (𝐃 ʻ S') fun β => α ⊂ β) :=
        qiffMpr (qdescSubset (q33_11 R) (q33_11 S'))                              -- [✱22·1]

/-- ✱33·264 `⊢ : R ⪽ S . ⊃ . ᗡ'R ⊂ ᗡ'S` [Similar proof]: ✱33·263's lines, with ✱33·131, and with the variables of
    xRy . ⊃_{x,y} . xSy put in the order (y, x) by ✱11·2. -/
theorem q33_264 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (imp (R ⪽ S') (descCls (ᗡ ʻ R) fun α => descCls (ᗡ ʻ S') fun β => α ⊂ β)) :=
  calc (R ⪽ S')
      ⊃ fimp2 (fun x y => relHolds x R y) (fun x y => relHolds x S' y) := qiffMp (q23_1 R S')  -- ✱23·1
    _ ⊃ fimp2 (fun y x => relHolds x R y) (fun y x => relHolds x S' y) := qiffMp (q11_2 _)
    _ ⊃ fimp (fun y => ex fun x => relHolds x R y) (fun y => ex fun x => relHolds x S' y) :=
        q10_11_27 fun y => q10_28 (fun x => relHolds x R y) fun x => relHolds x S' y  -- [✱10·28·27]
    _ ⊃ fimp (fun y => descCls (ᗡ ʻ R) fun α => y ∈ α) (fun y => descCls (ᗡ ʻ S') fun β => y ∈ β) :=
        q10_11_27 fun y => qiffMpr (qimpIffCongr (q33_131 R y) (q33_131 S' y))     -- [✱33·131]
    _ ⊃ descCls (ᗡ ʻ R) (fun α => descCls (ᗡ ʻ S') fun β => α ⊂ β) :=
        qiffMpr (qdescSubset (q33_111 R) (q33_111 S'))                            -- [✱22·1]

/-- `(ια)(Φα) ⊂ (ιβ)(Φ'β) . ≡ . φ ⊂ φ'`, φ and φ' the classes the descriptions are shown to be. -/
theorem qdescSubsetAt [Reducibility S] {Φ Φ' : (V a → QF V) → QF V} {φ φ' : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (h' : QThm S (descCls Φ' fun γ => clsEq γ φ')) :
    QThm S (iff (descCls Φ fun γ => descCls Φ' fun δ => γ ⊂ δ) (φ ⊂ φ')) :=
  qdescClsAt2 h h' (fun γ δ => γ ⊂ δ) (fun δ => clsExpr_ext (.clsSubset_left δ))
    (fun γ => clsExpr_ext (.clsSubset_right γ))

/-- ✱33·265 `⊢ : R ⪽ S . ⊃ . C'R ⊂ C'S` [✱33·263·264·16 . ✱22·72]. C'R and C'S are put for D'R ∪ ᗡ'R and D'S ∪
    ᗡ'S by ✱22·54 and ✱22·55. -/
theorem q33_265 [Reducibility S] (R S' : V a → V a → QF V) :
    QThm S (imp (R ⪽ S') (descCls (𝐂 ʻ R) fun α => descCls (𝐂 ʻ S') fun β => α ⊂ β)) :=
  calc (R ⪽ S')
      ⊃ QF.and (domCls R ⊂ domCls S') (cdomCls R ⊂ cdomCls S') :=
        qcomp (qsyl (q33_263 R S') (qiffMp (qdescSubsetAt (q33_11 R) (q33_11 S'))))  -- ✱33·263
          (qsyl (q33_264 R S') (qiffMp (qdescSubsetAt (q33_111 R) (q33_111 S'))))  -- ✱33·264
    _ ⊃ (domCls R ∪ cdomCls R ⊂ domCls S' ∪ cdomCls S') := q22_72 _ _ _ _          -- ✱22·72
    _ ≡ (fldCls R ⊂ domCls S' ∪ cdomCls S') := qiffSymm (QThm.mp (qfldUnion R) (q22_54 _ _ _))  -- ✱33·16
    _ ≡ (fldCls R ⊂ fldCls S') := qiffSymm (QThm.mp (qfldUnion S') (q22_55 _ _ _))  -- ✱33·16
    _ ≡ descCls (𝐂 ʻ R) (fun α => descCls (𝐂 ʻ S') fun β => α ⊂ β) :=
        qiffSymm (qdescSubsetAt (q33_112 R) (q33_112 S'))

/-- ✱33·27 `⊢ . C'R = D'(R ⊍ R̆)`. PM's Dem.: `⊢ . ✱33·16·2 . ⊃ ⊢ . C'R = D'R ∪ D'R̆` `[✱33·26] = D'(R ⊍ R̆)`, with
    the classes put for the descriptions. -/
theorem q33_27 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (descCls (𝐂 ʻ R) fun γ => descCls (𝐃 ʻ (R ⊍ R̆)) fun α => clsEq γ α) :=
  have h : fldCls R ≐ domCls (R ⊍ R̆) :=
    calc fldCls R
        ≐ domCls R ∪ cdomCls R := qfldUnion R                                     -- ✱33·16
      _ ≐ domCls R ∪ domCls R̆ := qclsUnionCongr (q20_2 _) (qcdomConv R)            -- ✱33·2
      _ ≐ domCls (R ⊍ R̆) := qclsEqSymm (qdomUnion R R̆)                            -- [✱33·26]
  QThm.mp h (qiffMpr (qdescEq2 (q33_112 R) (q33_11 (R ⊍ R̆))))

/-- ✱33·271 `⊢ . C'R = ᗡ'(R ⊍ R̆)` [Similar proof]: ✱33·27's lines with ✱33·21 and ✱33·261, the union commuted by
    ✱22·57. -/
theorem q33_271 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (descCls (𝐂 ʻ R) fun γ => descCls (ᗡ ʻ (R ⊍ R̆)) fun β => clsEq γ β) :=
  have h : fldCls R ≐ cdomCls (R ⊍ R̆) :=
    calc fldCls R
        ≐ domCls R ∪ cdomCls R := qfldUnion R                                     -- ✱33·16
      _ ≐ cdomCls R ∪ domCls R := q22_57 _ _
      _ ≐ cdomCls R ∪ cdomCls R̆ := qclsUnionCongr (q20_2 _) (qdomConv R)           -- ✱33·21
      _ ≐ cdomCls (R ⊍ R̆) := qclsEqSymm (qcdomUnion R R̆)                          -- [✱33·261]
  QThm.mp h (qiffMpr (qdescEq2 (q33_112 R) (q33_111 (R ⊍ R̆))))

/-- ✱33·272 `⊢ . D'(R ⊍ R̆) = ᗡ'(R ⊍ R̆) = C'(R ⊍ R̆) = C'R` [✱33·27·271·16], stated as `α = β . β = γ . γ = δ`
    (the file header). By ✱33·27 and ✱33·271 the first two are C'R (✱20·24), and by ✱33·16 C'(R ⊍ R̆) is C'R ∪
    C'R, which is C'R by ✱22·56. -/
theorem q33_272 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (QF.and (descCls (𝐃 ʻ (R ⊍ R̆)) fun α => descCls (ᗡ ʻ (R ⊍ R̆)) fun β => clsEq α β)
      (QF.and (descCls (ᗡ ʻ (R ⊍ R̆)) fun β => descCls (𝐂 ʻ (R ⊍ R̆)) fun γ => clsEq β γ)
        (descCls (𝐂 ʻ (R ⊍ R̆)) fun γ => descCls (𝐂 ʻ R) fun δ => clsEq γ δ))) :=
  have d : domCls (R ⊍ R̆) ≐ fldCls R :=
    qclsEqSymm (QThm.mp (q33_27 R) (qiffMp (qdescEq2 (q33_112 R) (q33_11 (R ⊍ R̆)))))  -- ✱33·27
  have e : cdomCls (R ⊍ R̆) ≐ fldCls R :=
    qclsEqSymm (QThm.mp (q33_271 R) (qiffMp (qdescEq2 (q33_112 R) (q33_111 (R ⊍ R̆)))))  -- ✱33·271
  have f : fldCls (R ⊍ R̆) ≐ fldCls R :=
    calc fldCls (R ⊍ R̆)
        ≐ domCls (R ⊍ R̆) ∪ cdomCls (R ⊍ R̆) := qfldUnion (R ⊍ R̆)                    -- ✱33·16
      _ ≐ fldCls R ∪ fldCls R := qclsUnionCongr d e
      _ ≐ fldCls R := q22_56 _
  have t : ∀ {α β : V a → QF V}, QThm S (clsEq α (fldCls R)) → QThm S (clsEq β (fldCls R)) → QThm S (clsEq α β) :=
    fun h k => QThm.mp (qandI h k) (q20_24 _ _ _)
  qandI (QThm.mp (t d e) (qiffMpr (qdescEq2 (q33_11 (R ⊍ R̆)) (q33_111 (R ⊍ R̆)))))
    (qandI (QThm.mp (t e f) (qiffMpr (qdescEq2 (q33_111 (R ⊍ R̆)) (q33_112 (R ⊍ R̆)))))
      (QThm.mp f (qiffMpr (qdescEq2 (q33_112 (R ⊍ R̆)) (q33_112 R)))))

/-- ✱33·28 `⊢ . D'V̇ = ᗡ'V̇ = C'V̇ = V`, stated as ✱33·272 is; the print has D'V and C'V, without the dots (the
    file header). PM's Dem., each line about D'V̇ and ᗡ'V̇ taken as two, ✱25·104 for the second with its
    variables exchanged (✱11·2), and the identities of (1) and (2) joined by ✱20·24: (∃y) . xV̇y is got from (y)
    . xV̇y by ✱10·25, for which there is a term, x itself, since V̇ is homogeneous here; for a V̇ between two
    types see `check_star33_28_three_types`; "[✱24·14]" is used for
    descriptions (`qdescUniv`), and ✱33·16 puts V ∪ V for C'V̇. -/
theorem q33_28 [Reducibility S] :
    QThm S (QF.and
      (descCls (𝐃 ʻ (𝐕̇ : V a → V a → QF V)) fun α => descCls (ᗡ ʻ (𝐕̇ : V a → V a → QF V)) fun β => clsEq α β)
      (QF.and
        (descCls (ᗡ ʻ (𝐕̇ : V a → V a → QF V)) fun β => descCls (𝐂 ʻ (𝐕̇ : V a → V a → QF V)) fun γ => clsEq β γ)
        (descCls (𝐂 ʻ (𝐕̇ : V a → V a → QF V)) fun γ => clsEq γ 𝐕))) :=
  let U : V a → V a → QF V := 𝐕̇
  have h1 : QThm S (.all fun x : V a => ex fun y : V a => relHolds x 𝐕̇ y) :=
    QThm.mp q25_104 (q10_11_27 fun x => q10_25 (fun y => relHolds x 𝐕̇ y) x)       -- ✱10·25.✱25·104
  have h2 : QThm S (.all fun x : V a => ex fun y : V a => relHolds y 𝐕̇ x) :=
    QThm.mp (QThm.mp q25_104 (qiffMp (q11_2 _))) (q10_11_27 fun x => q10_25 (fun y => relHolds y 𝐕̇ x) x)
  have d' : QThm S (.all fun x : V a => descCls (𝐃 ʻ U) fun α => x ∈ α) :=
    QThm.mp h1 (q10_11_27 fun x => qiffMpr (q33_13 U x))                          -- [✱33·13]
  have e' : QThm S (.all fun x : V a => descCls (ᗡ ʻ U) fun β => x ∈ β) :=
    QThm.mp h2 (q10_11_27 fun x => qiffMpr (q33_131 U x))                         -- [✱33·131]
  have d : domCls U ≐ 𝐕 :=
    QThm.mp (QThm.mp d' (qiffMp (qdescUniv (q33_11 U)))) (qiffMp (qdescEqL (q33_11 U) 𝐕))  -- [✱24·14] (1)
  have e : cdomCls U ≐ 𝐕 :=
    QThm.mp (QThm.mp e' (qiffMp (qdescUniv (q33_111 U)))) (qiffMp (qdescEqL (q33_111 U) 𝐕))  -- [✱24·14] (1)
  have f : fldCls U ≐ 𝐕 :=
    calc fldCls U
        ≐ domCls U ∪ cdomCls U := qfldUnion U
      _ ≐ 𝐕 ∪ 𝐕 := qclsUnionCongr d e                                             -- [✱33·16]
      _ ≐ 𝐕 := q22_56 _                                                           -- [✱22·56] (2)
  have t : ∀ {α β : V a → QF V}, QThm S (clsEq α 𝐕) → QThm S (clsEq β 𝐕) → QThm S (clsEq α β) := fun h k =>
    QThm.mp (qandI h k) (q20_24 _ _ _)
  qandI (QThm.mp (t d e) (qiffMpr (qdescEq2 (q33_11 U) (q33_111 U))))              -- (1).(2)
    (qandI (QThm.mp (t e f) (qiffMpr (qdescEq2 (q33_111 U) (q33_112 U))))
      (QThm.mp f (qiffMpr (qdescEqL (q33_112 U) 𝐕))))

/-- ✱33·28 where the other terms of the first V̇ are of a type b and those of the second of a type c, given a term of
    each (as ✱24·52 is given one): D'V̇ and ᗡ'V̇ have members of the type of V, and the print does not say of what type
    the other terms are. If there were nothing of type b, D'V̇ would be empty. `q33_28` is the case b = c = a, for
    which no term is wanted. Lines (1) of the Dem. with the term given for x. -/
theorem check_star33_28_three_types [Reducibility S] (y : V b) (z : V c) :
    QThm S (QF.and
      (descCls (𝐃 ʻ (𝐕̇ : V a → V b → QF V)) fun α => descCls (ᗡ ʻ (𝐕̇ : V c → V a → QF V)) fun β => clsEq α β)
      (QF.and
        (descCls (ᗡ ʻ (𝐕̇ : V c → V a → QF V)) fun β => descCls (𝐂 ʻ (𝐕̇ : V a → V a → QF V)) fun γ => clsEq β γ)
        (descCls (𝐂 ʻ (𝐕̇ : V a → V a → QF V)) fun γ => clsEq γ 𝐕))) :=
  let U : V a → V b → QF V := 𝐕̇
  let W : V c → V a → QF V := 𝐕̇
  let X : V a → V a → QF V := 𝐕̇
  have d' : QThm S (.all fun x : V a => descCls (𝐃 ʻ U) fun α => x ∈ α) :=
    QThm.mp (QThm.mp q25_104 (q10_11_27 fun x => q10_25 (fun y => relHolds x 𝐕̇ y) y))
      (q10_11_27 fun x => qiffMpr (q33_13 U x))
  have e' : QThm S (.all fun x : V a => descCls (ᗡ ʻ W) fun β => x ∈ β) :=
    QThm.mp (QThm.mp (QThm.mp q25_104 (qiffMp (q11_2 _))) (q10_11_27 fun x => q10_25 (fun z => relHolds z 𝐕̇ x) z))
      (q10_11_27 fun x => qiffMpr (q33_131 W x))
  have d : QThm S (clsEq (domCls U) 𝐕) := QThm.mp (QThm.mp d' (qiffMp (qdescUniv (q33_11 U))))
    (qiffMp (qdescEqL (q33_11 U) 𝐕))
  have e : QThm S (clsEq (cdomCls W) 𝐕) := QThm.mp (QThm.mp e' (qiffMp (qdescUniv (q33_111 W))))
    (qiffMp (qdescEqL (q33_111 W) 𝐕))
  have f' : QThm S (descCls (𝐂 ʻ X) fun γ => clsEq γ 𝐕) := QThm.mp (QThm.mp q33_28 (QL.t3_27 _ _)) (QL.t3_27 _ _)
  have f := QThm.mp f' (qiffMp (qdescEqL (q33_112 X) 𝐕))
  have t : ∀ {α β : V a → QF V}, QThm S (clsEq α 𝐕) → QThm S (clsEq β 𝐕) → QThm S (clsEq α β) := fun h k =>
    QThm.mp (qandI h k) (q20_24 _ _ _)
  qandI (QThm.mp (t d e) (qiffMpr (qdescEq2 (q33_11 U) (q33_111 W))))
    (qandI (QThm.mp (t e f) (qiffMpr (qdescEq2 (q33_111 W) (q33_112 X)))) f')

/-- Line (1) of ✱33·24's Dem., `⊢ : ∃!D'R . ≡ . ∃̇!R`, for a relation R whose terms may be of two types: ✱33·24
    contains C'R, and so is stated for one type. The steps are that line's: ✱33·13, ✱25·5. -/
theorem qdomNonempty [Reducibility S] (R : V a → V b → QF V) :
    QThm S (iff (descCls (𝐃 ʻ R) fun α => clsNonempty α) (relNonempty R)) :=
  qiffTrans (qdescNonempty (q33_11 R)) (qiffTrans (q10_11_281 fun x => q33_13 R x) (qiffSymm (q25_5 R)))
/-- Line (2), `⊢ : ∃!ᗡ'R . ≡ . ∃̇!R`, in the same way: ✱33·131, ✱11·23, ✱25·5. -/
theorem qcdomNonempty [Reducibility S] (R : V a → V b → QF V) :
    QThm S (iff (descCls (ᗡ ʻ R) fun β => clsNonempty β) (relNonempty R)) :=
  qiffTrans (qdescNonempty (q33_111 R))
    (qiffTrans (q10_11_281 fun y => q33_131 R y) (qiffTrans (q11_23 _) (qiffSymm (q25_5 R))))
/-- `⊢ : D'R = Λ . ≡ . R = Λ̇` for a relation R whose terms may be of two types: ✱33·241 contains C'R, and so is stated
    for one type. It is ✱33·241's own hint, Transp on ∃!D'R . ≡ . ∃̇!R (`qdomNonempty`, line (1) of
    ✱33·24's Dem.), with ✱24·51 and ✱25·51. -/
theorem qdomNull [Reducibility S] (R : V a → V b → QF V) :
    QThm S (iff (descCls (𝐃 ʻ R) fun α => clsEq α Λ) (relEq R Λ̇)) :=
  qiffTrans (qiffSymm (qdescNull (q33_11 R))) (qiffTrans (qiffNeg (qdomNonempty R)) (q25_51 R))
/-- `⊢ : ᗡ'R = Λ . ≡ . R = Λ̇`, as `qdomNull`, from `qcdomNonempty`. -/
theorem qcdomNull [Reducibility S] (R : V a → V b → QF V) :
    QThm S (iff (descCls (ᗡ ʻ R) fun β => clsEq β Λ) (relEq R Λ̇)) :=
  qiffTrans (qiffSymm (qdescNull (q33_111 R))) (qiffTrans (qiffNeg (qcdomNonempty R)) (q25_51 R))

/-- ✱33·29 `⊢ . D'Λ̇ = ᗡ'Λ̇ = C'Λ̇ = Λ` [✱33·241 . ✱21·2], stated as ✱33·272 is; the print has D'Λ and ᗡ'Λ, without
    the dots (the file header). The other terms of the first Λ̇ and of the second may be of any types b and c, which the
    print leaves open. ✱21·2, Λ̇ = Λ̇, is the last member of ✱33·241 for Λ̇, whose links then give the three
    identities with Λ: for C'Λ̇ (✱3·27), and for D'Λ̇ and ᗡ'Λ̇ by the two steps of ✱33·241 that are about them alone
    (`qdomNull`, `qcdomNull`). The first two of the statement come from them by ✱20·24. -/
theorem q33_29 [Reducibility S] :
    QThm S (QF.and
      (descCls (𝐃 ʻ (Λ̇ : V a → V b → QF V)) fun α => descCls (ᗡ ʻ (Λ̇ : V c → V a → QF V)) fun β => clsEq α β)
      (QF.and
        (descCls (ᗡ ʻ (Λ̇ : V c → V a → QF V)) fun β => descCls (𝐂 ʻ (Λ̇ : V a → V a → QF V)) fun γ => clsEq β γ)
        (descCls (𝐂 ʻ (Λ̇ : V a → V a → QF V)) fun γ => clsEq γ Λ))) :=
  let U : V a → V b → QF V := Λ̇
  let W : V c → V a → QF V := Λ̇
  let X : V a → V a → QF V := Λ̇
  have f := QThm.mp (q21_2 X) (qiffMpr (QThm.mp (QThm.mp (q33_241 X) (QL.t3_27 _ _)) (QL.t3_27 _ _)))
                                                                                  -- ✱33·241.✱21·2
  have t : ∀ {α β : V a → QF V}, QThm S (clsEq α Λ) → QThm S (clsEq β Λ) → QThm S (clsEq α β) := fun h k =>
    QThm.mp (qandI h k) (q20_24 _ _ _)
  have d' := QThm.mp (QThm.mp (q21_2 U) (qiffMpr (qdomNull U))) (qiffMp (qdescEqL (q33_11 U) Λ))
  have e' := QThm.mp (QThm.mp (q21_2 W) (qiffMpr (qcdomNull W))) (qiffMp (qdescEqL (q33_111 W) Λ))
  have f' := QThm.mp f (qiffMp (qdescEqL (q33_112 X) Λ))
  qandI (QThm.mp (t d' e') (qiffMpr (qdescEq2 (q33_11 U) (q33_111 W))))
    (qandI (QThm.mp (t e' f') (qiffMpr (qdescEq2 (q33_111 W) (q33_112 X)))) f)

/-! ## ✱33·3–✱33·352 -/

/-- ✱33·3 `⊢ :. α ⊂ D'R . ≡ : x ∈ α . ⊃ₓ . ∃!R⃖'x`, α real. PM's Dem., read from the last line to the first:
    ✱22·1 for the description is `qdescSubsetR`, ✱33·13 and ✱32·181 replace the second member of ⊃ₓ (✱4·85), and
    ∃!R⃖'x is (∃y) . y ∈ R⃖'x (`qdescNonempty`: ✱24·03). -/
theorem q33_3 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) :
    QThm S (iff (descCls (𝐃 ʻ R) fun γ => α ⊂ γ)
      (fimp (fun x => x ∈ α) fun x => descCls (R⃖ ʻ x) fun β => clsNonempty β)) :=
  calc descCls (𝐃 ʻ R) (fun γ => α ⊂ γ)
      ≡ fimp (fun x => x ∈ α) (fun x => descCls (𝐃 ʻ R) fun γ => x ∈ γ) := qdescSubsetR (q33_11 R) α
    _ ≡ fimp (fun x => x ∈ α) (fun x => ex fun y => relHolds x R y) :=
        q10_11_271 fun x => QThm.mp (q33_13 R x) (QL.t4_85 _ _ _)                  -- [✱33·13]
    _ ≡ fimp (fun x => x ∈ α) (fun x => descCls (R⃖ ʻ x) fun β => clsNonempty β) :=
        q10_11_271 fun x => QThm.mp (qiffTrans (q10_11_281 fun y => qiffSymm (q32_181 R x y))
          (qiffSymm (qdescNonempty (q32_131 R x)))) (QL.t4_85 _ _ _)               -- ✱32·181

/-- ✱33·31 `⊢ :. β ⊂ ᗡ'R . ≡ : y ∈ β . ⊃_y . ∃!R⃗'y` [Proof as in ✱33·3], with ✱33·131 and ✱32·18. -/
theorem q33_31 [Reducibility S] (β : V b → QF V) (R : V a → V b → QF V) :
    QThm S (iff (descCls (ᗡ ʻ R) fun γ => β ⊂ γ)
      (fimp (fun y => y ∈ β) fun y => descCls (R⃗ ʻ y) fun α => clsNonempty α)) :=
  calc descCls (ᗡ ʻ R) (fun γ => β ⊂ γ)
      ≡ fimp (fun y => y ∈ β) (fun y => descCls (ᗡ ʻ R) fun γ => y ∈ γ) := qdescSubsetR (q33_111 R) β
    _ ≡ fimp (fun y => y ∈ β) (fun y => ex fun x => relHolds x R y) :=
        q10_11_271 fun y => QThm.mp (q33_131 R y) (QL.t4_85 _ _ _)                 -- [✱33·131]
    _ ≡ fimp (fun y => y ∈ β) (fun y => descCls (R⃗ ʻ y) fun α => clsNonempty α) :=
        q10_11_271 fun y => QThm.mp (qiffTrans (q10_11_281 fun x => qiffSymm (q32_18 R x y))
          (qiffSymm (qdescNonempty (q32_13 R y)))) (QL.t4_85 _ _ _)                -- ✱32·18

/-- (ια)(Φ'α) ∩ (ιβ)(Φ''β) = Λ, both descriptions with the identity as their scope, is φ' ∩ φ'' = Λ, φ' and φ'' the
    classes the descriptions are shown to be (`h'`, `h''`). -/
theorem qdescInterNull [Reducibility S] {Φ' Φ'' : (V a → QF V) → QF V} {φ' φ'' : V a → QF V}
    (h' : QThm S (descCls Φ' fun γ => clsEq γ φ')) (h'' : QThm S (descCls Φ'' fun γ => clsEq γ φ'')) :
    QThm S (iff (descCls Φ' fun α => descCls Φ'' fun β => clsEq (α ∩ β) Λ) (clsEq (φ' ∩ φ'') Λ)) :=
  qdescClsAt2 h' h'' (fun α β => clsEq (α ∩ β) Λ)
    (fun _ => clsExpr_ext (.clsOf (fun _ => by cls_expr) fun _ => .const _))
    (fun _ => clsExpr_ext (.clsOf (fun _ => by cls_expr) fun _ => .const _))

/-- ✱33·32 `⊢ : D'R ∩ D'S = Λ . ⊃ . R ∩̇ S = Λ̇`; the print has Λ for Λ̇ (the file header). "The converse of this
    proposition is not true" (p. 266). PM's Dem., one line per line. "[✱33·14 . ✱22·33]" takes x ∈ D'R from
    ✱33·14 (✱3·26) for each factor (✱3·47); Transp is ✱2·16, and D'R ∩ D'S = Λ is ∼∃!(D'R ∩ D'S) by ✱24·51. The
    classes are put for the descriptions (`qdescInterNull`, `qdescClsAtCls`). -/
theorem q33_32 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (imp (descCls (𝐃 ʻ R) fun α => descCls (𝐃 ʻ S') fun β => clsEq (α ∩ β) Λ) (relEq (R ∩̇ S') Λ̇)) :=
  have k : ∀ (T : V a → V b → QF V) (x : V a) (y : V b), QThm S (imp (relHolds x T y) (x ∈ domCls T)) := fun T x y =>
    qsyl (qsyl (q33_14 T x y) (QL.t3_26 _ _)) (qiffMp (qdescClsAtCls (q33_11 T) fun ψ => mem x ψ))
  have h1 : ∀ x y, QThm S (imp (relHolds x (R ∩̇ S') y) (clsNonempty (domCls R ∩ domCls S'))) := fun x y =>
    calc relHolds x (R ∩̇ S') y
        ⊃ QF.and (relHolds x R y) (relHolds x S' y) := qiffMp (q23_33 R S' x y)    -- ✱23·33
      _ ⊃ (x ∈ domCls R ∩ domCls S') :=
          qsyl (QThm.mp (qandI (k R x y) (k S' x y)) (QL.t3_47 _ _ _ _)) (qiffMpr (q22_33 _ _ x))  -- [✱33·14.✱22·33]
      _ ⊃ clsNonempty (domCls R ∩ domCls S') := q10_24 (fun x => x ∈ domCls R ∩ domCls S') x  -- [✱10·24] (1)
  have h2 : ∀ x y, QThm S (imp (clsEq (domCls R ∩ domCls S') Λ) (.neg (relHolds x (R ∩̇ S') y))) := fun x y =>
    qsyl (qiffMpr (q24_51 _)) (QThm.mp (h1 x y) (QL.t2_16 _ _))                    -- (1).Transp (2)
  qsyl (qiffMp (qdescInterNull (q33_11 R) (q33_11 S')))
    (qsyl (QThm.mp (q11_11 h2) (qiffMpr (q11_3 _ _))) (qiffMp (q25_15 _)))         -- (2).✱11·11·3 [✱25·15]

/-- ✱33·33 `⊢ : ᗡ'R ∩ ᗡ'S = Λ . ⊃ . R ∩̇ S = Λ̇` [Proof as in ✱33·32], with the second factor of ✱33·14 (✱3·27). -/
theorem q33_33 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (imp (descCls (ᗡ ʻ R) fun α => descCls (ᗡ ʻ S') fun β => clsEq (α ∩ β) Λ) (relEq (R ∩̇ S') Λ̇)) :=
  have k : ∀ (T : V a → V b → QF V) (x : V a) (y : V b), QThm S (imp (relHolds x T y) (y ∈ cdomCls T)) := fun T x y =>
    qsyl (qsyl (q33_14 T x y) (QL.t3_27 _ _)) (qiffMp (qdescClsAtCls (q33_111 T) fun ψ => mem y ψ))
  have h1 : ∀ x y, QThm S (imp (relHolds x (R ∩̇ S') y) (clsNonempty (cdomCls R ∩ cdomCls S'))) := fun x y =>
    calc relHolds x (R ∩̇ S') y
        ⊃ QF.and (relHolds x R y) (relHolds x S' y) := qiffMp (q23_33 R S' x y)    -- ✱23·33
      _ ⊃ (y ∈ cdomCls R ∩ cdomCls S') :=
          qsyl (QThm.mp (qandI (k R x y) (k S' x y)) (QL.t3_47 _ _ _ _)) (qiffMpr (q22_33 _ _ y))  -- [✱33·14.✱22·33]
      _ ⊃ clsNonempty (cdomCls R ∩ cdomCls S') := q10_24 (fun y => y ∈ cdomCls R ∩ cdomCls S') y  -- [✱10·24] (1)
  have h2 : ∀ x y, QThm S (imp (clsEq (cdomCls R ∩ cdomCls S') Λ) (.neg (relHolds x (R ∩̇ S') y))) := fun x y =>
    qsyl (qiffMpr (q24_51 _)) (QThm.mp (h1 x y) (QL.t2_16 _ _))                    -- (1).Transp (2)
  qsyl (qiffMp (qdescInterNull (q33_111 R) (q33_111 S')))
    (qsyl (QThm.mp (q11_11 h2) (qiffMpr (q11_3 _ _))) (qiffMp (q25_15 _)))         -- (2).✱11·11·3 [✱25·15]

/-- ✱33·34 `⊢ : C'R ∩ C'S = Λ . ⊃ . R ∩̇ S = Λ̇`. PM's Dem., one line per line: ✱22·49 on the first factors of
    ✱33·161 for R and for S (✱3·26); "[✱24·13]" puts Λ for C'R ∩ C'S in the inclusion (✱22·55) and reads D'R ∩
    D'S ⊂ Λ as an identity. -/
theorem q33_34 [Reducibility S] (R S' : V a → V a → QF V) :
    QThm S (imp (descCls (𝐂 ʻ R) fun α => descCls (𝐂 ʻ S') fun β => clsEq (α ∩ β) Λ) (relEq (R ∩̇ S') Λ̇)) :=
  have k : ∀ T : V a → V a → QF V, QThm S (domCls T ⊂ fldCls T) := fun T =>
    QThm.mp (QThm.mp (q33_161 T) (QL.t3_26 _ _)) (qiffMp (qdescSubsetAt (q33_11 T) (q33_112 T)))  -- ✱33·161
  have h1 : QThm S (domCls R ∩ domCls S' ⊂ fldCls R ∩ fldCls S') :=
    QThm.mp (qandI (k R) (k S')) (q22_49 _ _ _ _)                                 -- ✱33·161.✱22·49
  calc descCls (𝐂 ʻ R) (fun α => descCls (𝐂 ʻ S') fun β => clsEq (α ∩ β) Λ)
      ⊃ clsEq (fldCls R ∩ fldCls S') Λ := qiffMp (qdescInterNull (q33_112 R) (q33_112 S'))
    _ ⊃ clsEq (domCls R ∩ domCls S') Λ :=
        qsyl (qsyl (q22_55 _ _ (domCls R ∩ domCls S')) (QL.t3_26 _ _))
          (qsyl (QThm.mp h1 (QL.t2_27 _ _)) (qiffMpr (q24_13 _)))                 -- [✱24·13]
    _ ⊃ relEq (R ∩̇ S') Λ̇ := qsyl (qiffMpr (qdescInterNull (q33_11 R) (q33_11 S'))) (q33_32 R S')  -- [✱33·32]

/-- ✱33·35 `⊢ :. D'R ⊂ α . ≡ : xRy . ⊃_{x,y} . x ∈ α`, α real. PM's Dem., one line per line: ✱22·1 for the description
    (`qdescSubsetL`) with ✱33·13 in the first member (✱4·84), and ✱10·23 under (x), read from right to left. -/
theorem q33_35 [Reducibility S] (R : V a → V b → QF V) (α : V a → QF V) :
    QThm S (iff (descCls (𝐃 ʻ R) fun γ => γ ⊂ α) (fimp2 (fun x y => relHolds x R y) fun x _ => x ∈ α)) :=
  calc descCls (𝐃 ʻ R) (fun γ => γ ⊂ α)
      ≡ fimp (fun x => ex fun y => relHolds x R y) (fun x => x ∈ α) :=
        qiffTrans (qdescSubsetL (q33_11 R) α)
          (q10_11_271 fun x => QThm.mp (q33_13 R x) (QL.t4_84 _ _ _))              -- ✱33·13
    _ ≡ fimp2 (fun x y => relHolds x R y) (fun x _ => x ∈ α) :=
        q10_11_271 fun x => qiffSymm (q10_23 (fun y => relHolds x R y) (x ∈ α))    -- [✱10·23]

/-- ✱33·351 `⊢ :. ᗡ'R ⊂ α . ≡ : xRy . ⊃_{x,y} . y ∈ α` [Proof as in ✱33·35], with ✱33·131; the order of the
    variables is changed by ✱11·2. -/
theorem q33_351 [Reducibility S] (R : V a → V b → QF V) (α : V b → QF V) :
    QThm S (iff (descCls (ᗡ ʻ R) fun γ => γ ⊂ α) (fimp2 (fun x y => relHolds x R y) fun _ y => y ∈ α)) :=
  calc descCls (ᗡ ʻ R) (fun γ => γ ⊂ α)
      ≡ fimp (fun y => ex fun x => relHolds x R y) (fun y => y ∈ α) :=
        qiffTrans (qdescSubsetL (q33_111 R) α)
          (q10_11_271 fun y => QThm.mp (q33_131 R y) (QL.t4_84 _ _ _))             -- ✱33·131
    _ ≡ fimp2 (fun y x => relHolds x R y) (fun y _ => y ∈ α) :=
        q10_11_271 fun y => qiffSymm (q10_23 (fun x => relHolds x R y) (y ∈ α))    -- [✱10·23]
    _ ≡ fimp2 (fun x y => relHolds x R y) (fun _ y => y ∈ α) := q11_2 _

/-- ✱33·352 `⊢ :. C'R ⊂ α . ≡ : xRy . ⊃_{x,y} . x, y ∈ α`. PM's Dem., one line per line: ✱22·59 is read from
    right to left, and C'R put for D'R ∪ ᗡ'R by ✱22·54. x, y ∈ α is x ∈ α . y ∈ α (✱20·04). -/
theorem q33_352 [Reducibility S] (R : V a → V a → QF V) (α : V a → QF V) :
    QThm S (iff (descCls (𝐂 ʻ R) fun γ => γ ⊂ α) (fimp2 (fun x y => relHolds x R y) fun x y => mem2 x y α)) :=
  have l : ∀ {Φ : (V a → QF V) → QF V} {φ : V a → QF V}, QThm S (descCls Φ fun γ => clsEq γ φ) →
      QThm S (iff (descCls Φ fun γ => γ ⊂ α) (φ ⊂ α)) := fun h =>
    qdescClsAt h (fun γ => γ ⊂ α) (clsExpr_ext (.clsSubset_left α))
  calc descCls (𝐂 ʻ R) (fun γ => γ ⊂ α)
      ≡ QF.and (descCls (𝐃 ʻ R) fun γ => γ ⊂ α) (descCls (ᗡ ʻ R) fun γ => γ ⊂ α) :=
        qiffTrans (l (q33_112 R)) (qiffTrans (QThm.mp (qfldUnion R) (q22_54 _ _ α))
          (qiffTrans (qiffSymm (q22_59 _ _ α))                                    -- ✱33·16.✱22·59
            (qandIffCongr (qiffSymm (l (q33_11 R))) (qiffSymm (l (q33_111 R))))))
    _ ≡ QF.and (fimp2 (fun x y => relHolds x R y) fun x _ => x ∈ α)
          (fimp2 (fun x y => relHolds x R y) fun _ y => y ∈ α) :=
        qandIffCongr (q33_35 R α) (q33_351 R α)                                   -- [✱33·35·351]
    _ ≡ fimp2 (fun x y => relHolds x R y) (fun x y => mem2 x y α) := q11_391 _ _ _  -- [✱11·391]

/-! ## ✱33·4–✱33·48 -/

/-- (ιγ)(Φγ) = x̂(ψx), "✱10·11 . ✱20·33" for a description shown to be a class (`h`): from `⊢ : x ∈ (ιγ)(Φγ) . ≡ .
    ψx`, `⊢ . (ιγ)(Φγ) = x̂(ψx)`. -/
theorem qdescEqClsI [Reducibility S] {Φ : (V a → QF V) → QF V} {φ ψ : V a → QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (k : ∀ x, QThm S (iff (descCls Φ fun γ => x ∈ γ) (ψ x))) :
    QThm S (descCls Φ fun γ => clsEq γ ψ) :=
  QThm.mp (QThm.mp (q10_11 fun x => qiffTrans (qiffSymm (qdescClsAtCls h fun χ => mem x χ)) (k x))
    (qiffMpr (q20_33 φ ψ))) (qiffMpr (qdescEqL h ψ))

/-- ✱33·4 `⊢ . D'R = x̂{∃!R⃖'x}`, R⃖'x having ∃!R⃖'x as its scope. PM's Dem., one line per line; for "[✱24·5]"
    the definition ✱24·03 is used, for a description (`qdescNonempty`), and "✱10·11 . ✱20·33" is used for one
    (`qdescEqClsI`). -/
theorem q33_4 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descCls (𝐃 ʻ R) fun γ => clsEq γ fun x => descCls (R⃖ ʻ x) fun β => clsNonempty β) :=
  qdescEqClsI (q33_11 R) fun x =>                                                 -- (1).✱10·11.✱20·33
    calc descCls (𝐃 ʻ R) (fun γ => x ∈ γ)
        ≡ ex (fun y => relHolds x R y) := q33_13 R x                              -- ✱33·13
      _ ≡ ex (fun y => descCls (R⃖ ʻ x) fun β => y ∈ β) := q10_11_281 fun y => qiffSymm (q32_181 R x y)  -- [✱32·181]
      _ ≡ descCls (R⃖ ʻ x) (fun β => clsNonempty β) := qiffSymm (qdescNonempty (q32_131 R x))  -- [✱24·5] (1)

/-- ✱33·41 `⊢ . ᗡ'R = ŷ{∃!R⃗'y}` [Similar proof]: ✱33·4's lines, with ✱33·131 and ✱32·18. -/
theorem q33_41 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (descCls (ᗡ ʻ R) fun γ => clsEq γ fun y => descCls (R⃗ ʻ y) fun α => clsNonempty α) :=
  qdescEqClsI (q33_111 R) fun y =>                                                -- (1).✱10·11.✱20·33
    calc descCls (ᗡ ʻ R) (fun γ => y ∈ γ)
        ≡ ex (fun x => relHolds x R y) := q33_131 R y                             -- ✱33·131
      _ ≡ ex (fun x => descCls (R⃗ ʻ y) fun α => x ∈ α) := q10_11_281 fun x => qiffSymm (q32_18 R x y)  -- [✱32·18]
      _ ≡ descCls (R⃗ ʻ y) (fun α => clsNonempty α) := qiffSymm (qdescNonempty (q32_13 R y))  -- [✱24·5] (1)

/-- ✱33·42 `⊢ . C'R = x̂{∃!(R⃗'x ∪ R⃖'x)}`, both descriptions with ∃!(R⃗'x ∪ R⃖'x) as their scope. PM's Dem.;
    its first line, ✱33·4·41·16, takes three steps here, since ✱33·16 has D'R first and the union is commuted
    (✱22·57), and "[✱24·56 . ✱20·15]" is used with the classes put for the descriptions. -/
theorem q33_42 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (descCls (𝐂 ʻ R) fun γ => clsEq γ fun x =>
      descCls (R⃗ ʻ x) fun α => descCls (R⃖ ʻ x) fun β => clsNonempty (α ∪ β)) :=
  let A : V a → QF V := fun x => descCls (R⃗ ʻ x) fun α => clsNonempty α             -- ∃!R⃗'x
  let B : V a → QF V := fun x => descCls (R⃖ ʻ x) fun β => clsNonempty β             -- ∃!R⃖'x
  have n : ∀ {α : V a → QF V}, ClsExt S fun β => clsNonempty (α ∪ β) := fun {α} =>
    clsExpr_ext (.ex fun x => .clsOf (fun _ => by cls_expr) fun _ => .const _)
  have h : fldCls R ≐ (fun x => descCls (R⃗ ʻ x) fun α => descCls (R⃖ ʻ x) fun β => clsNonempty (α ∪ β)) :=
    calc fldCls R
        ≐ domCls R ∪ cdomCls R := qfldUnion R
      _ ≐ cdomCls R ∪ domCls R := q22_57 _ _
      _ ≐ A ∪ B := qclsUnionCongr (QThm.mp (q33_41 R) (qiffMp (qdescEqL (q33_111 R) A)))
          (QThm.mp (q33_4 R) (qiffMp (qdescEqL (q33_11 R) B)))                     -- ✱33·4·41·16
      _ ≐ (fun x => .or (A x) (B x)) := q22_391 A B                               -- [✱22·391]
      _ ≐ (fun x => descCls (R⃗ ʻ x) fun α => descCls (R⃖ ʻ x) fun β => clsNonempty (α ∪ β)) :=
          qclsEqOf fun x => qiffTrans (qorIffCongr
              (qdescClsAt (q32_13 R x) (fun α => clsNonempty α) (clsExpr_ext (.ex fun y => .clsMem y)))
              (qdescClsAt (q32_131 R x) (fun β => clsNonempty β) (clsExpr_ext (.ex fun y => .clsMem y))))
            (qiffTrans (qiffSymm (q24_56 _ _)) (qiffSymm (qdescClsAt2 (q32_13 R x) (q32_131 R x)
              (fun α β => clsNonempty (α ∪ β))
              (fun _ => clsExpr_ext (.ex fun _ => .clsOf (fun _ => by cls_expr) fun _ => .const _))
              fun _ => n)))                                                       -- [✱24·56.✱20·15]
  QThm.mp h (qiffMpr (qdescEqL (q33_112 R) _))

/-- ✱33·43 `⊢ : E!R'y . ⊃ . y ∈ ᗡ'R . R'y ∈ D'R`. PM's Dem.: `⊢ . ✱30·32 . ⊃ ⊢ : E!R'y . ⊃ . (R'y)Ry . [✱33·14]
    ⊃ . y ∈ ᗡ'R . R'y ∈ D'R`. R'y, written before D'R in R'y ∈ D'R, has the larger scope. ✱33·14 is used for the
    term b that R'y is, under (∃b) (✱10·11·28) on the second factor (✱3·47 with Id); y ∈ ᗡ'R does not contain b
    and is taken out by ✱10·11·23. -/
theorem q33_43 [Reducibility S] (R : V a → V b → QF V) (y : V b) :
    QThm S (imp (exists1 (R ʻ y)) (QF.and (descCls (ᗡ ʻ R) fun β => y ∈ β)
      (desc (R ʻ y) fun x => descCls (𝐃 ʻ R) fun α => x ∈ α))) :=
  calc exists1 (R ʻ y)
      ⊃ desc (R ʻ y) (fun x => relHolds x R y) := qiffMp (q30_32 R y)             -- ✱30·32
    _ ⊃ QF.and (descCls (ᗡ ʻ R) fun β => y ∈ β) (desc (R ʻ y) fun x => descCls (𝐃 ʻ R) fun α => x ∈ α) :=
        qcomp (QThm.mp (q10_11 fun x => qsyl (QL.t3_27 _ _) (qsyl (q33_14 R x y) (QL.t3_27 _ _)))
            (qiffMp (q10_23 _ _)))
          (q10_11_28 fun x => qandR (qsyl (q33_14 R x y) (QL.t3_26 _ _)))          -- [✱33·14]

/-- ✱33·431 `⊢ : (y) . E!R'y . ⊃ . (β) . β ⊂ ᗡ'R`, β apparent (✱20·07). PM's Dem., one line per line: Hp is used
    at y by ✱10·1; Simp is ✱2·02; ✱22·1 for the description is `qdescSubsetR`. -/
theorem q33_431 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (imp (.all fun y => exists1 (R ʻ y)) (clsAll fun β => descCls (ᗡ ʻ R) fun γ => β ⊂ γ)) :=
  let H : QF V := .all fun y => exists1 (R ʻ y)
  have h1 : ∀ (β : V b → QF V) (y : V b), QThm S (imp H (imp (y ∈ β) (descCls (ᗡ ʻ R) fun γ => y ∈ γ))) := fun β y =>
    calc H
        ⊃ descCls (ᗡ ʻ R) (fun γ => y ∈ γ) :=
          qsyl (q10_1 (fun y => exists1 (R ʻ y)) y) (qsyl (q33_43 R y) (QL.t3_26 _ _))  -- ✱33·43
      _ ⊃ imp (y ∈ β) (descCls (ᗡ ʻ R) fun γ => y ∈ γ) := QL.t2_02 _ _              -- [Simp] (1)
  have h2 : ∀ β : V b → QF V, QThm S (imp H (descCls (ᗡ ʻ R) fun γ => β ⊂ γ)) := fun β =>
    qsyl (q10_11_21 (h1 β)) (qiffMpr (qdescSubsetR (q33_111 R) β))                -- (1).✱10·11·21 (2)
  q10_11_21 fun θ => h2 (pf θ)                                                    -- (2).✱10·11·21

/-- ✱33·432 `⊢ : (y) . E!R'y . ⊃ . ᗡ'R = V`. PM's Dem.: `⊢ . ✱33·43 . ✱10·11·27 . ⊃ ⊢ : Hp . ⊃ . (y) . y ∈ ᗡ'R .
    [✱24·14] ⊃ . ᗡ'R = V` (`qdescUniv`). -/
theorem q33_432 [Reducibility S] (R : V a → V b → QF V) :
    QThm S (imp (.all fun y => exists1 (R ʻ y)) (descCls (ᗡ ʻ R) fun γ => clsEq γ 𝐕)) :=
  calc .all (fun y => exists1 (R ʻ y))
      ⊃ .all (fun y => descCls (ᗡ ʻ R) fun γ => y ∈ γ) :=
        q10_11_27 fun y => qsyl (q33_43 R y) (QL.t3_26 _ _)                       -- ✱33·43.✱10·11·27
    _ ⊃ descCls (ᗡ ʻ R) (fun γ => clsEq γ 𝐕) := qiffMp (qdescUniv (q33_111 R))     -- [✱24·14]

/-- ✱33·44 `⊢ : E!R̆'x . ⊃ . x ∈ D'R . R̆'x ∈ ᗡ'R`. PM's Dem.: ✱33·43 for R̆, then "[✱33·2·21]" puts D'R for ᗡ'R̆
    and ᗡ'R for D'R̆ in the two factors, by ✱20·43 for the classes (✱10·1), the second under (∃b) (✱10·11·281).
    -/
theorem q33_44 [Reducibility S] (R : V a → V b → QF V) (x : V a) :
    QThm S (imp (exists1 (R̆ ʻ x)) (QF.and (descCls (𝐃 ʻ R) fun α => x ∈ α)
      (desc (R̆ ʻ x) fun y => descCls (ᗡ ʻ R) fun β => y ∈ β))) :=
  have m : ∀ {e : Ty} {Φ Φ' : (V e → QF V) → QF V} {φ φ' : V e → QF V}, QThm S (descCls Φ fun γ => clsEq γ φ) →
      QThm S (descCls Φ' fun γ => clsEq γ φ') → QThm S (clsEq φ φ') →
      ∀ z, QThm S (iff (descCls Φ' fun γ => z ∈ γ) (descCls Φ fun γ => z ∈ γ)) := fun h h' k z =>
    qiffTrans (qdescClsAtCls h' fun ψ => mem z ψ) (qiffTrans
      (qiffSymm (QThm.mp (QThm.mp k (qiffMp (q20_43 _ _))) (q10_1 _ z)))
      (qiffSymm (qdescClsAtCls h fun ψ => mem z ψ)))
  calc exists1 (R̆ ʻ x)
      ⊃ QF.and (descCls (ᗡ ʻ R̆) fun β => x ∈ β) (desc (R̆ ʻ x) fun y => descCls (𝐃 ʻ R̆) fun α => y ∈ α) :=
        q33_43 R̆ x                                                               -- ✱33·43
    _ ≡ QF.and (descCls (𝐃 ʻ R) fun α => x ∈ α) (desc (R̆ ʻ x) fun y => descCls (ᗡ ʻ R) fun β => y ∈ β) :=
        qandIffCongr (m (q33_11 R) (q33_111 R̆) (qdomConv R) x)
          (q10_11_281 fun y => qandCongrR _ (m (q33_111 R) (q33_11 R̆) (qcdomConv R) y))  -- [✱33·2·21]

/-- The steps of ✱33·45's Dem. from "(1)" to the end, for any A(y) for which A(y) . ⊃ : xRy . ≡ . xSy, and any M(y)
    that follows from xRy and from xSy (in ✱33·45, y ∈ ᗡ'R ∪ ᗡ'S): from M(y) . ⊃_y . A(y), R = S. "[✱5·32]" gives
    `M(y) . xRy . ≡ . M(y) . xSy`, and "[✱33·14 . ✱4·71]" drops M(y) from both members. -/
theorem qrelEqOfOn [Reducibility S] {R S' : V a → V b → QF V} {A : V b → QF V} {M : V b → QF V}
    (h : ∀ x y, QThm S (imp (A y) (iff (relHolds x R y) (relHolds x S' y))))
    (hR : ∀ x y, QThm S (imp (relHolds x R y) (M y))) (hS : ∀ x y, QThm S (imp (relHolds x S' y) (M y))) :
    QThm S (imp (fimp M A) (relEq R S')) :=
  have h2 : ∀ x y, QThm S (imp (fimp M A) (iff (relHolds x R y) (relHolds x S' y))) := fun x y =>
    have k : ∀ {p : QF V}, QThm S (imp p (M y)) → QThm S (iff p (QF.and (M y) p)) := fun w =>
      qiffTrans (QThm.mp w (qiffMp (QL.t4_71 _ _))) (QL.t4_3 _ _)                  -- ✱33·14.✱4·71
    calc relHolds x R y
        ≡ QF.and (M y) (relHolds x R y) := k (hR x y)
      _ ≡[fimp M A] QF.and (M y) (relHolds x S' y) :=
          qsyl (q10_1 (fun y => imp (M y) (A y)) y) (qsyl (QThm.mp (h x y) (QL.t2_05 _ _ _))
            (qiffMp (QL.t5_32 _ _ _)))                                            -- (1) [✱5·32]
      _ ≡ relHolds x S' y := qiffSymm (k (hS x y))                                -- [✱33·14.✱4·71] (2)
  qsyl (QThm.mp (q11_11 h2) (qiffMpr (q11_3 _ _))) (qiffMpr (q21_43 R S'))         -- (2).✱11·11·3 [✱21·43]

/-- (1) of ✱33·45's Dem., `R'y = S'y . ⊃ : xRy . ≡ₓ . xSy`, for descriptions (ιx)(φx) and (ιx)(ψx): "✱30·11"
    twice is the definition (✱14·01), "[✱13·195]" removes (∃c) (the factors commuted by ✱4·3, b = c turned by
    ✱13·16, ✱4·36), and "[✱10·322]" gives the formal equivalence, (∃b) being removed by ✱10·11·23. -/
theorem qdescEqFiff [Reducibility S] (φ ψ : V a → QF V) :
    QThm S (imp (desc2 φ ψ fun b c => ident b c) (fiff φ ψ)) :=
  calc desc2 φ ψ (fun b c => ident b c)
      ≡ ex (fun u => QF.and (fiff φ fun x => ident x u) (fiff ψ fun x => ident x u)) :=
        q10_11_281 fun u => qandCongrR _ (qiffTrans
          (q10_11_281 fun w => qiffTrans (QL.t4_3 _ (ident u w)) (qandCongrL _ (q13_16 u w)))
          (q13_195 (fun w => fiff ψ fun x => ident x w) u))                       -- ✱30·11 [✱30·11] [✱13·195]
    _ ⊃ fiff φ ψ := QThm.mp (q10_11 fun u => q10_322 (fun x => ident x u) φ ψ) (qiffMp (q10_23 _ _))  -- [✱10·322] (1)

/-- ✱33·45 `⊢ :. y ∈ ᗡ'R ∪ ᗡ'S . ⊃_y . R'y = S'y : ⊃ . R = S`. "The scope of both R'y and S'y in the above is
    'R'y = S'y,' and R'y is to have the larger scope" (p. 267). PM's Dem.: `qdescEqFiff` gives its first four
    lines in two steps, used at x (✱10·1), and `qrelEqOfOn` the rest, in one chain under Hp with ✱4·71 before
    and after ✱5·32. In y ∈ ᗡ'R ∪ ᗡ'S the descriptions have that proposition as their scope (✱22·34 with
    `qdescUnion`); xRy gives it by ✱33·14 (✱3·27) and ✱2·2, and xSy by ✱1·3. -/
theorem q33_45 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (imp (fimp (fun y => descCls (ᗡ ʻ R) fun α => descCls (ᗡ ʻ S') fun β => y ∈ α ∪ β)
      fun y => desc2 (R ʻ y) (S' ʻ y) fun b c => ident b c) (relEq R S')) :=
  qrelEqOfOn (fun x y => qsyl (qdescEqFiff (R ʻ y) (S' ʻ y))
      (q10_1 (fun x => iff (relHolds x R y) (relHolds x S' y)) x))
    (fun x y => qsyl (qsyl (q33_14 R x y) (QL.t3_27 _ _))
      (qsyl (QL.t2_2 _ _) (qiffMpr (qdescUnion (q33_111 R) (q33_111 S') y))))
    (fun x y => qsyl (qsyl (q33_14 S' x y) (QL.t3_27 _ _))
      (qsyl (QThm.add _ _) (qiffMpr (qdescUnion (q33_111 R) (q33_111 S') y))))

/-- ✱33·46 `⊢ :. x ∈ D'R ∪ D'S . ⊃ₓ . R̆'x = S̆'x : ⊃ . R = S` [Proof as in ✱33·45]: its lines with x and y
    exchanged, for the converses, give R̆ = S̆ (xRy is yR̆x by ✱31·11), which is R = S by ✱31·32. -/
theorem q33_46 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (imp (fimp (fun x => descCls (𝐃 ʻ R) fun α => descCls (𝐃 ʻ S') fun β => x ∈ α ∪ β)
      fun x => desc2 (R̆ ʻ x) (S'̆ ʻ x) fun b c => ident b c) (relEq R S')) :=
  qsyl (qrelEqOfOn (fun y x => qsyl (qdescEqFiff (R̆ ʻ x) (S'̆ ʻ x))
        (q10_1 (fun y => iff (relHolds y R̆ x) (relHolds y S'̆ x)) y))
      (fun y x => qsyl (qiffMp (q31_11 R y x)) (qsyl (qsyl (q33_14 R x y) (QL.t3_26 _ _))
        (qsyl (QL.t2_2 _ _) (qiffMpr (qdescUnion (q33_11 R) (q33_11 S') x)))))
      (fun y x => qsyl (qiffMp (q31_11 S' y x)) (qsyl (qsyl (q33_14 S' x y) (QL.t3_26 _ _))
        (qsyl (QThm.add _ _) (qiffMpr (qdescUnion (q33_11 R) (q33_11 S') x))))))
    (qiffMpr (q31_32 R S'))

/-- `R⃗'y = Λ` when `∼∃!R⃗'y`, and `∃!R⃗'y . ≡ . y ∈ ᗡ'R` by ✱33·41, in the form "✱33·41 . Transp" of ✱33·47's Dem.: from
    `y ∈ ᗡ'R . ⊃ . p`, `⊢ : ∼p . ⊃ . R⃗'y = Λ`. -/
theorem qreferentsNull [Reducibility S] (R : V a → V b → QF V) (y : V b) {p : QF V}
    (h : QThm S (imp (descCls (ᗡ ʻ R) fun β => y ∈ β) p)) :
    QThm S (imp (.neg p) (descCls (R⃗ ʻ y) fun γ => clsEq γ Λ)) :=
  have e : QThm S (iff (descCls (ᗡ ʻ R) fun β => y ∈ β) (descCls (R⃗ ʻ y) fun α => clsNonempty α)) :=
    qiffTrans (qdescClsAtCls (q33_41 R) fun ψ => mem y ψ) (q20_3 _ y)              -- ✱33·41
  qsyl (QThm.mp (qsyl (qiffMpr e) h) (QL.t2_16 _ _)) (qiffMp (qdescNull (q32_13 R y)))  -- Transp

/-- As `qreferentsNull` for R⃖ and D, by ✱33·4. -/
theorem qrelataNull [Reducibility S] (R : V a → V b → QF V) (x : V a) {p : QF V}
    (h : QThm S (imp (descCls (𝐃 ʻ R) fun α => x ∈ α) p)) :
    QThm S (imp (.neg p) (descCls (R⃖ ʻ x) fun γ => clsEq γ Λ)) :=
  have e : QThm S (iff (descCls (𝐃 ʻ R) fun α => x ∈ α) (descCls (R⃖ ʻ x) fun β => clsNonempty β)) :=
    qiffTrans (qdescClsAtCls (q33_4 R) fun ψ => mem x ψ) (q20_3 _ x)               -- ✱33·4
  qsyl (QThm.mp (qsyl (qiffMpr e) h) (QL.t2_16 _ _)) (qiffMp (qdescNull (q32_131 R x)))  -- Transp

/-- "(1) . ✱13·172 . ✱4·83" of ✱33·47's Dem.: from `(ιγ)(Φγ) = φ`, `(ιγ)(Φ'γ) = φ'`, `∼p . ⊃ . (ιγ)(Φγ) = Λ` and
    `∼p . ⊃ . (ιγ)(Φ'γ) = Λ`, all asserted, `⊢ :. p . ⊃ . (ιγ)(Φγ) = (ιγ)(Φ'γ) : ⊃ . φ = φ'`. ✱13·172 is ✱20·24 for
    classes. -/
theorem qdescEqOfNull [Reducibility S] {Φ Φ' : (V a → QF V) → QF V} {φ φ' : V a → QF V} {p : QF V}
    (h : QThm S (descCls Φ fun γ => clsEq γ φ)) (h' : QThm S (descCls Φ' fun γ => clsEq γ φ'))
    (k : QThm S (imp (.neg p) (descCls Φ fun γ => clsEq γ Λ)))
    (k' : QThm S (imp (.neg p) (descCls Φ' fun γ => clsEq γ Λ))) :
    QThm S (imp (imp p (descCls Φ fun γ => descCls Φ' fun δ => clsEq γ δ)) (clsEq φ φ')) :=
  have h1 : QThm S (imp (.neg p) (descCls Φ fun γ => descCls Φ' fun δ => clsEq γ δ)) :=
    qsyl (qcomp (qsyl k (qiffMp (qdescEqL h Λ))) (qsyl k' (qiffMp (qdescEqL h' Λ))))
      (qsyl (q20_24 _ _ _) (qiffMpr (qdescEq2 h h')))                             -- ✱13·172
  qsyl (qcomp (QL.t2_08 _) (QThm.mp h1 (QL.t2_02 _ _)))
    (qsyl (qiffMp (QL.t4_83 _ _)) (qiffMp (qdescEq2 h h')))                       -- ✱4·83

/-- "[✱30·41]" of ✱33·47's Dem., `(y) . R⃗'y = S⃗'y . ⊃ . R⃗ = S⃗`, with classes put for the descriptions: ✱30·41's
    lines (PM/Star30.lean) for relations of a class to an individual. α = R⃗'y . ≡ . α = S⃗'y comes from R⃗'y = S⃗'y
    (`qclsEqR`, for ✱14·142); ✱32·1 is what "✱30·4" gives there; then ✱11·11·3 and ✱21·43 (`qrelCI21_43`). -/
theorem qrelCIEqOf [Reducibility S] {A B : (V a → QF V) → V b → QF V} {φ ψ : V b → V a → QF V}
    (hA : ∀ y, ClsExt S fun α => A α y) (hB : ∀ y, ClsExt S fun α => B α y)
    (eA : ∀ α y, QThm S (iff (relCIHolds α A y) (clsEq α (φ y))))
    (eB : ∀ α y, QThm S (iff (relCIHolds α B y) (clsEq α (ψ y)))) :
    QThm S (imp (.all fun y => clsEq (φ y) (ψ y)) (relCIEq A B)) :=
  qsyl (QThm.mp (q11_11 fun θ y => qsyl (q10_1 (fun y => clsEq (φ y) (ψ y)) y)
      (qimpIffTransL (eA (pf θ) y) (qimpIffTransR (qclsEqR (φ y) (ψ y) (pf θ)) (qiffSymm (eB (pf θ) y)))))
    (qiffMpr (q11_3 _ _))) (qiffMpr (qrelCI21_43 hA hB))

/-- ✱33·47 `⊢ :. y ∈ ᗡ'R ∪ ᗡ'S . ⊃_y . R⃗'y = S⃗'y : ⊃ . R = S`. PM's Dem., line by line: (1) `qreferentsNull`
    for R and for S; "(1) . ✱13·172 . ✱4·83" `qdescEqOfNull`, under (y) (✱10·11·27), whose conclusion has the
    classes x̂(xRy) and x̂(xSy) put for R⃗'y and S⃗'y; "[✱30·41]" `qrelCIEqOf`; "[✱32·14]". -/
theorem q33_47 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (imp (fimp (fun y => descCls (ᗡ ʻ R) fun α => descCls (ᗡ ʻ S') fun β => y ∈ α ∪ β)
      fun y => descCls (R⃗ ʻ y) fun γ => descCls (S'⃗ ʻ y) fun δ => clsEq γ δ) (relEq R S')) :=
  calc fimp (fun y => descCls (ᗡ ʻ R) fun α => descCls (ᗡ ʻ S') fun β => y ∈ α ∪ β)
        (fun y => descCls (R⃗ ʻ y) fun γ => descCls (S'⃗ ʻ y) fun δ => clsEq γ δ)
      ⊃ .all (fun y => clsEq (fun x => relHolds x R y) fun x => relHolds x S' y) :=
        q10_11_27 fun y => qdescEqOfNull (q32_13 R y) (q32_13 S' y)
          (qreferentsNull R y (qsyl (QL.t2_2 _ _) (qiffMpr (qdescUnion (q33_111 R) (q33_111 S') y))))
          (qreferentsNull S' y (qsyl (QThm.add _ _)                               -- (1).✱13·172.✱4·83
            (qiffMpr (qdescUnion (q33_111 R) (q33_111 S') y))))
    _ ⊃ relCIEq R⃗ S'⃗ := qrelCIEqOf (qreferentsExt R) (qreferentsExt S') (q32_1 R) (q32_1 S')  -- [✱30·41]
    _ ⊃ relEq R S' := qiffMp (q32_14 R S')                                         -- [✱32·14]

/-- ✱33·48 `⊢ :. x ∈ D'R ∪ D'S . ⊃ₓ . R⃖'x = S⃖'x : ⊃ . R = S` [Proof as in ✱33·47], with ✱33·4, ✱32·101 and
    ✱32·15 for ✱33·41, ✱32·1 and ✱32·14. -/
theorem q33_48 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (imp (fimp (fun x => descCls (𝐃 ʻ R) fun α => descCls (𝐃 ʻ S') fun β => x ∈ α ∪ β)
      fun x => descCls (R⃖ ʻ x) fun γ => descCls (S'⃖ ʻ x) fun δ => clsEq γ δ) (relEq R S')) :=
  calc fimp (fun x => descCls (𝐃 ʻ R) fun α => descCls (𝐃 ʻ S') fun β => x ∈ α ∪ β)
        (fun x => descCls (R⃖ ʻ x) fun γ => descCls (S'⃖ ʻ x) fun δ => clsEq γ δ)
      ⊃ .all (fun x => clsEq (fun y => relHolds x R y) fun y => relHolds x S' y) :=
        q10_11_27 fun x => qdescEqOfNull (q32_131 R x) (q32_131 S' x)
          (qrelataNull R x (qsyl (QL.t2_2 _ _) (qiffMpr (qdescUnion (q33_11 R) (q33_11 S') x))))
          (qrelataNull S' x (qsyl (QThm.add _ _)                                  -- (1).✱13·172.✱4·83
            (qiffMpr (qdescUnion (q33_11 R) (q33_11 S') x))))
    _ ⊃ relCIEq R⃖ S'⃖ := qrelCIEqOf (qrelataExt R) (qrelataExt S') (q32_101 R) (q32_101 S')  -- [✱30·41]
    _ ⊃ relEq R S' := qiffMp (q32_15 R S')                                         -- [✱32·15]

/-! ## ✱33·5, ✱33·51: C and F -/

/-- X ≍ Y for relations of a class to a relation (PM/MixedRelations.lean, `Sym`): `Ψ(α, R) . ≡_{α,R} . Χ(α, R)`. -/
@[reducible] def QF.relCREquiv (Ψ Χ : (V c → QF V) → (V a → V b → QF V) → QF V) : QF V :=
  clsAll fun α => relAll fun R => iff (Ψ α R) (Χ α R)
/-- Its reflexivity, symmetry and transitivity (`Sym.equiv_fiff2`). -/
theorem relCREquiv_equiv : Sym.Equiv S (QF.relCREquiv (V := V) (a := a) (b := b) (c := c)) :=
  Sym.equiv_fiff2 fun (Ψ : (V c → QF V) → (V a → V b → QF V) → QF V) χ θ => Ψ (pf χ) (pf2 θ)
/-! A check: the identity of relations of a class to a relation is that of `Sym` at `relCRApp`. -/
theorem check_relCREq (Ψ Χ : (V c → QF V) → (V a → V b → QF V) → QF V) :
    relCREq Ψ Χ = Sym.eq relCRApp relCREquiv Ψ Χ := rfl

/-- ✱21·43 for relations of a class to a relation: `⊢ :. A = B . ≡ : αAR . ≡_{α,R} . αBR` [✱21·15·3], A and B each
    extensional in α and in R; proved as `qrelCI21_43`. -/
theorem qrelCR21_43 [Reducibility S] {A B : (V c → QF V) → (V a → V b → QF V) → QF V}
    (hA : ∀ R, ClsExt S fun α => A α R) (hA' : ∀ α, RelExt S fun R => A α R)
    (hB : ∀ R, ClsExt S fun α => B α R) (hB' : ∀ α, RelExt S fun R => B α R) :
    QThm S (iff (relCREq A B) (clsAll fun α => relAll fun R => iff (relCRHolds α A R) (relCRHolds α B R))) :=
  qiffTrans (qiffSymm (Sym.s21_15 relCREquiv_equiv (p := relCRApp)
      (qmixedRed (q21_705 fun χ θ => A (pf χ) (pf2 θ)) fun χ θ =>
        qiffTrans (qclsGen (fun α => A α (pf2 θ)) (hA _) χ)
          (q10_11_281 fun χ' => qandCongrR _ (qrelGen (fun R => A (pf χ') R) (hA' _) θ))) B))  -- ✱21·15
    (q10_11_271 fun χ => q10_11_271 fun θ => qiffIffCongr (qiffSymm (qrelCR21_3 A hA hA' (pf χ) (pf2 θ)))
      (qiffSymm (qrelCR21_3 B hB hB' (pf χ) (pf2 θ))))                            -- ✱21·3

/-- α = x̂(xFR) is extensional in R. -/
theorem relExt_fieldReferents (α : V a → QF V) : RelExt S fun R : V a → V a → QF V => 𝐅⃗ α R :=
  relExpr_ext (.ex fun _ => .and (.const _) (.ex fun _ => .and
    (.all fun _ => .iff (.const _) (.ex fun _ => .and (.const _) (.rel fun _ => .const _))) (.const _)))

/-- ✱33·5 `⊢ . C = F⃗`. PM's Dem., one line per line: `⊢ . ✱32·1 . ⊃ ⊢ :. αF⃗R . ≡ . α = x̂(xFR)`, ✱32·1 being its
    analogue for F, a relation of a term to a relation (✱21·3 at F⃗'s defining expression, `qrelCR21_3`);
    `[✱33·103] = x̂{(∃y) : xRy . ∨ . yRx}` (✱20·15, `qclsEqR`); `[✱33·102] ≡ . αCR` (1); and "(1) . ✱11·11 .
    ✱21·43" (`qrelCR21_43`). -/
theorem q33_5 [Reducibility S] : QThm S (relCREq (𝐂 : (V a → QF V) → (V a → V a → QF V) → QF V) 𝐅⃗) :=
  have hC : ∀ α : V a → QF V, RelExt S fun R => 𝐂 α R := fun α =>
    relExt_clsEq_ex α _ fun _ _ => .or (.relHolds _ _) (.relHolds _ _)
  have h1 : ∀ (α : V a → QF V) (R : V a → V a → QF V), QThm S (iff (relCRHolds α 𝐅⃗ R) (relCRHolds α 𝐂 R)) := fun α R =>
    calc relCRHolds α 𝐅⃗ R
        ≡ clsEq α (fun x => relIRHolds x 𝐅 R) :=
          qrelCR21_3 𝐅⃗ (fun _ => clsExt_cls _) relExt_fieldReferents α R          -- ✱32·1
      _ ≡ clsEq α (fun x => ex fun y => .or (relHolds x R y) (relHolds y R x)) :=
          QThm.mp (qclsEqOf fun x => q33_103 x R) (qclsEqR _ _ α)                 -- [✱33·103]
      _ ≡ relCRHolds α 𝐂 R := qiffSymm (q33_102 α R)                              -- [✱33·102] (1)
  QThm.mp (q11_11 fun χ θ => qiffSymm (h1 (pf χ) (pf2 θ)))
    (qiffMpr (qrelCR21_43 (fun _ => clsExt_cls _) hC (fun _ => clsExt_cls _)       -- (1).✱11·11.✱21·43
      relExt_fieldReferents))

/-- ✱33·51 `⊢ : x ∈ C'R . ≡ . xFR` [✱33·132·103] -/
theorem q33_51 [Reducibility S] (x : V a) (R : V a → V a → QF V) :
    QThm S (iff (descCls (𝐂 ʻ R) fun γ => x ∈ γ) (relIRHolds x 𝐅 R)) :=
  qiffTrans (q33_132 R x) (qiffSymm (q33_103 x R))                                -- ✱33·132·103

/-! ## ✱33·6–✱33·62: the class of relations with a given domain -/

/-- X ≍ Y for classes of relations: `κR . ≡_R . lR` (✱21·082). -/
@[reducible] def QF.relClsEquiv (κ l : (V a → V b → QF V) → QF V) : QF V := relAll fun R => iff (κ R) (l R)
/-- Its reflexivity, symmetry and transitivity (`Sym.equiv_fiff`). -/
theorem relClsEquiv_equiv : Sym.Equiv S (QF.relClsEquiv (V := V) (a := a) (b := b)) :=
  Sym.equiv_fiff fun (κ : (V a → V b → QF V) → QF V) θ => κ (pf2 θ)
/-! Checks: the identity of classes of relations and the description of one are those of `Sym` at `relClsApp`. -/
theorem check_relClsEq (κ l : (V a → V b → QF V) → QF V) : relClsEq κ l = Sym.eq relClsApp relClsEquiv κ l := rfl
theorem check_descRelCls (Φ G : ((V a → V b → QF V) → QF V) → QF V) :
    descRelCls Φ G = Sym.desc relClsApp relClsEquiv Φ G := rfl

section Relata
variable (Ψ : (V c → QF V) → (V a → V b → QF V) → QF V)

/-- κ = R̂(αΨR) is extensional in α. -/
theorem clsExt_relRelataCR (κ : (V a → V b → QF V) → QF V) : ClsExt S fun α => Ψ⃖ κ α :=
  clsExpr_ext (.ex fun _ => .and (.const _) (.ex fun _ => .and
    (.all fun _ => .iff (.ex fun _ => .and (.const _) (.cls fun _ => .const _)) (.const _)) (.const _)))

/-- ✱32·101 for Ψ, a relation of a class to a relation: `⊢ : κΨ⃖α . ≡ . κ = R̂(αΨR)`, κ an apparent class of
    relations. It is ✱21·3 for a class of relations and a class (`qmixed21_3`, with ✱12·11 and `qelim2` as in
    `qrelAR21_3`). -/
theorem qrelataCR_holds [Reducibility S] (θ : V (Ty.pred1 (Ty.pred2 a b))) (α : V c → QF V) :
    QThm S (iff (relKCHolds (relClsApp θ) Ψ⃖ α) (relClsEq (relClsApp θ) fun R => relCRHolds α Ψ R)) :=
  qmixed21_3 relClsApp pf (fun f κ α => relCls κ fun χ => cls α fun θ => f χ θ) Ψ⃖ (relClsApp θ) α
    (fun φ => qsyl (q10_1 (fun χ => clsAll fun α => iff (Ψ⃖ (relClsApp χ) α) (relKCApp φ (relClsApp χ) α)) θ)
      (qclsAllAtExt (fun α => iff (Ψ⃖ (relClsApp θ) α) (relKCApp φ (relClsApp θ) α))
        (clsExt_iff (clsExt_relRelataCR Ψ _) (clsExpr_ext (.ex fun _ => .and (.const _) (.cls fun _ => .const _)))) α))
    (qmixedRed (QThm.mp (q12_11 fun χ θ => Ψ⃖ (relClsApp χ) (pf θ)) (q10_11_28 fun g =>
        qelim2 (fun χ φ => relClsEquiv (relClsApp φ) (relClsApp χ)) (fun θ ψ => fiff (pf θ) (pf ψ))
          (fun χ θ => Ψ⃖ (relClsApp χ) (pf θ)) fun χ θ => .app2 g χ θ)) fun χ θ =>
      qiffTrans (Sym.gen relClsEquiv_equiv (p := relClsApp) (G := fun κ => Ψ⃖ κ (pf θ))
          (Sym.ext_eqL relClsEquiv_equiv _) χ)
        (q10_11_281 fun χ' => qandCongrR _ (qclsGen (fun α => Ψ⃖ (relClsApp χ') α) (clsExt_relRelataCR Ψ _) θ)))

/-- ✱32·181 for Ψ, a relation of a class to a relation: `⊢ : R ∈ Ψ⃖'α . ≡ . αΨR`, the lines being those of
    ✱32·101, ✱32·111 and ✱32·181: `qrelataCR_holds` with ✱30·3 (`Sym.descEq`) gives R̂(αΨR) = Ψ⃖'α; ✱20·57
    (`Sym.s21_57`) puts R̂(αΨR) for Ψ⃖'α in R ∈ Ψ⃖'α; and ✱20·3 is `qrelCls20_3`. -/
theorem qrelataCR_mem [Reducibility S] (α : V c → QF V) (R : V a → V b → QF V) :
    QThm S (iff (descRelCls (Ψ⃖ ʻ α) fun κ => R ∈ κ) (relCRHolds α Ψ R)) :=
  have hE : RelExt S fun R => relCRHolds α Ψ R :=
    relExpr_ext (.ex fun _ => .and (.const _) (.ex fun _ => .and (.const _) (.rel fun _ => .const _)))
  have hX := qrelRed (S := S) (fun R => relCRHolds α Ψ R) hE
  have h1 : QThm S (descRelCls (Ψ⃖ ʻ α) fun κ => relClsEq (fun R => relCRHolds α Ψ R) κ) :=
    QThm.mp (q10_11 fun θ => qrelataCR_holds Ψ θ α)
      (qiffMpr (Sym.descEq relClsEquiv_equiv (p := relClsApp) (Ψ⃖ ʻ α) hX))
  qiffTrans (qiffSymm (QThm.mp h1 (Sym.s21_57 relClsEquiv_equiv (p := relClsApp) (Ψ⃖ ʻ α)
      (G := fun κ => R ∈ κ) (Sym.ext_el relClsEquiv_equiv _) hX)))
    (qrelCls20_3 (fun R => relCRHolds α Ψ R) hE R)
end Relata

/-- ✱33·6 `⊢ : R ∈ D⃖'α . ≡ . α = D'R`: "D⃖'α will be the class of relations having α for their domain" (p. 260).
    PM's Dem.: `⊢ . ✱32·181 . ⊃ ⊢ : R ∈ D⃖'α . ≡ . αDR . [✱33·123] ≡ . α = D'R`, ✱32·181 being its analogue for D
    (`qrelataCR_mem`). -/
theorem q33_6 [Reducibility S] (α : V a → QF V) (R : V a → V b → QF V) :
    QThm S (iff (descRelCls (𝐃⃖ ʻ α) fun κ => R ∈ κ) (descCls (𝐃 ʻ R) fun γ => clsEq α γ)) :=
  qiffTrans (qrelataCR_mem 𝐃 α R)                                                -- ✱32·181
    (q33_123 α R)                                                                 -- [✱33·123]

/-- ✱33·61 `⊢ : R ∈ ᗡ⃖'α . ≡ . α = ᗡ'R`: as ✱33·6, with ✱33·124. The transcription leaves out "α =". -/
theorem q33_61 [Reducibility S] (α : V b → QF V) (R : V a → V b → QF V) :
    QThm S (iff (descRelCls (ᗡ⃖ ʻ α) fun κ => R ∈ κ) (descCls (ᗡ ʻ R) fun γ => clsEq α γ)) :=
  qiffTrans (qrelataCR_mem ᗡ α R) (q33_124 α R)                                    -- ✱32·181 [✱33·124]

/-- ✱33·62 `⊢ : R ∈ C⃖'α . ≡ . α = C'R`: as ✱33·6, with ✱33·125. The transcription leaves out "α =". -/
theorem q33_62 [Reducibility S] (α : V a → QF V) (R : V a → V a → QF V) :
    QThm S (iff (descRelCls (𝐂⃖ ʻ α) fun κ => R ∈ κ) (descCls (𝐂 ʻ R) fun γ => clsEq α γ)) :=
  qiffTrans (qrelataCR_mem 𝐂 α R) (q33_125 α R)                                    -- ✱32·181 [✱33·125]

end PM

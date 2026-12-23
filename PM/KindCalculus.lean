import PM.Star38
/-!
  The calculus of classes and the calculus of relations for things of any kind: selected definitions of ✱22 to ✱25
  and those of their propositions that ✱40 to ✱43 use.

  ✱40·01 and ✱40·02 take a class of classes, and later uses want more: ✱42·1 is about a class of classes of classes,
  ✱42·2 about a relation between relations, ✱43·49 about the relation Q| between relations and a class of relations.
  PM's propositions of ✱22 to ✱25 are proved for classes of terms and relations between terms and then used at all
  these types. In Lean each type is a proposition of its own. This file states what is needed once, for the kinds of
  argument that `Arg` (PM/Star38.lean) lists: the terms of a type, the classes of things of any kind, the relations of
  things of any two kinds. For terms the definitions are those of PM/Star22.lean to PM/Star25.lean, and for classes
  of terms ⊂, V, Λ and ∃! are those of PM/Star37.lean (`check_kind_calculus`).

  Which propositions. The Dem.s and hints of ✱40 to ✱43 (pp. 319–342) name of ✱22 ✱22·1, ·32, ·33, ·34, ·35, ·42, ·44
  and ·46, of ✱24 ✱24·13, ·14, ·141, ·15, ·311, ·39, ·5, ·51 and ·561, and of ✱23 ✱23·34 (✱41·6). For ✱41·1 to ✱41·27
  PM gives no proofs, since they are "exactly analogous to those of propositions with the same decimal part in ✱40"
  (p. 331): they need for relations what ✱40·1 to ✱40·27 name for classes, the analogues in ✱23 and ✱25. Both lists
  are here, with the forms of ✱20·3, ✱20·43, ✱21·3, ✱21·43, ✱24·104 and ✱24·105 on which they rest, and nothing else
  of the four chapters. ✱22·1 and ✱24·5, and ✱23·1 and ✱25·5, are the definitions themselves. The propositions of ✱23
  and ✱25 are for ✱41 to ✱43, and are not used in ✱40.

  Real letters. A Lean variable for a class may be any Lean function. X ∈ α asserts that X and α are given by
  predicative functions (`qmemGiven`, `qmemGivenR`). So, for a G extensional in X, X ∈ κ . ⊃ . GX holds for every
  real X if it holds for each X that a predicative function gives (`qofMem`), and likewise XRY . ⊃ . G(X, Y) for a G
  extensional in each argument (`qofHolds`). Where that is enough a proposition has no premise on its letters. An
  identity α = β asserts as much of α and β, so where an identity is had from memberships, or X ∈ −α and X ∈ V from
  what they say of X, the letter has the premise `symGiven`. For a term, a class of terms and a relation between terms
  that premise is a theorem (`Arg.given_ind`, `Arg.given_cls`, `Arg.given_rel`), and for a class with an extensional
  defining function likewise (`Arg.given_of_ext`).

  Signs. ∈ₖ, ⊂ₖ, =ₖ and the others are PM's signs with a k for "of any kind". They are not PM's; they keep these macros
  apart from those of the earlier files, which have the sign without the k.

  Names: `qsym22_33` is the analogue of ✱22·33. None is a numbered proposition of PM.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k l : Arg}
/-- (X) . FX, X being an apparent letter of the kind k (✱20·07, ✱21·07). -/
@[reducible] def symAll (F : Sym V k → QF V) : QF V := .all fun φ => F (Arg.app k φ)
/-- X ∼∈ α. -/
@[reducible] def symNmem (X : Sym V k) (α : Sym V (.cls k)) : QF V := .neg (symMem X α)
/-- ✱22·01 for any kind: α ⊂ β. -/
@[reducible] def symSub (α β : Sym V (.cls k)) : QF V := symAll fun X => imp (symMem X α) (symMem X β)
/-- ✱22·02: α ∩ β. -/
@[reducible] def symInter (α β : Sym V (.cls k)) : Sym V (.cls k) := fun X => QF.and (symMem X α) (symMem X β)
/-- ✱22·03: α ∪ β. -/
@[reducible] def symUnion (α β : Sym V (.cls k)) : Sym V (.cls k) := fun X => .or (symMem X α) (symMem X β)
/-- ✱22·04: −α. -/
@[reducible] def symCompl (α : Sym V (.cls k)) : Sym V (.cls k) := fun X => symNmem X α
/-- ✱22·05: α − β = α ∩ −β. -/
@[reducible] def symDiff (α β : Sym V (.cls k)) : Sym V (.cls k) := symInter α (symCompl β)
/-- ✱24·01: V = X̂(X = X). -/
@[reducible] def symUniv : Sym V (.cls k) := fun X => symEq X X
/-- ✱24·02: Λ = −V. -/
@[reducible] def symNull : Sym V (.cls k) := symCompl symUniv
/-- ✱23·01: R ⪽ S. -/
@[reducible] def symRSub (R T : Sym V (.rel k l)) : QF V :=
  symAll fun X => symAll fun Y => imp (symHolds X R Y) (symHolds X T Y)
/-- ✱23·02: R ∩̇ S. -/
@[reducible] def symRInter (R T : Sym V (.rel k l)) : Sym V (.rel k l) := fun X Y =>
  QF.and (symHolds X R Y) (symHolds X T Y)
/-- ✱23·03: R ⊍ S. -/
@[reducible] def symRUnion (R T : Sym V (.rel k l)) : Sym V (.rel k l) := fun X Y =>
  .or (symHolds X R Y) (symHolds X T Y)
/-- ✱23·04: ∸R. -/
@[reducible] def symRCompl (R : Sym V (.rel k l)) : Sym V (.rel k l) := fun X Y => .neg (symHolds X R Y)
/-- ✱25·01: V̇ = X̂Ŷ(X = X . Y = Y). -/
@[reducible] def symRUniv : Sym V (.rel k l) := fun X Y => QF.and (symEq X X) (symEq Y Y)
/-- ✱25·02: Λ̇ = ∸V̇. -/
@[reducible] def symRNull : Sym V (.rel k l) := symRCompl symRUniv
/-- ✱25·03: ∃̇!R. -/
@[reducible] def symRNonempty (R : Sym V (.rel k l)) : QF V := symEx fun X => symEx fun Y => symHolds X R Y
end QF

/-! The signs for things of any kind (scoped to `PM`). Each unfolds to the macro it names. -/
/-- `X ∈ₖ α` -/
scoped infix:50 " ∈ₖ " => QF.symMem
/-- `X ∼∈ₖ α` -/
scoped infix:50 " ∼∈ₖ " => QF.symNmem
/-- `X =ₖ Y` -/
scoped infix:50 " =ₖ " => QF.symEq
/-- `α ⊂ₖ β` -/
scoped infix:50 " ⊂ₖ " => QF.symSub
/-- `α ∩ₖ β` -/
scoped infixl:70 " ∩ₖ " => QF.symInter
/-- `α ∪ₖ β` -/
scoped infixl:65 " ∪ₖ " => QF.symUnion
/-- `−ₖα` -/
scoped prefix:max "−ₖ" => QF.symCompl
/-- `α −ₖ β` -/
scoped infixl:65 " −ₖ " => QF.symDiff
/-- V, the class of all things of a kind -/
scoped notation "𝐕ₖ" => QF.symUniv
/-- Λ, the class of none -/
scoped notation "Λₖ" => QF.symNull
/-- `∃!ₖ α` -/
scoped prefix:55 "∃!ₖ " => QF.symNonempty
/-- `R ⪽ₖ T` -/
scoped infix:50 " ⪽ₖ " => QF.symRSub
/-- `R ∩̇ₖ T` -/
scoped infixl:70 " ∩̇ₖ " => QF.symRInter
/-- `R ⊍ₖ T` -/
scoped infixl:65 " ⊍ₖ " => QF.symRUnion
/-- `∸ₖR` -/
scoped prefix:max "∸ₖ" => QF.symRCompl
/-- V̇ -/
scoped notation "𝐕̇ₖ" => QF.symRUniv
/-- Λ̇ -/
scoped notation "Λ̇ₖ" => QF.symRNull
/-- `∃̇!ₖ R` -/
scoped prefix:55 "∃̇!ₖ " => QF.symRNonempty

variable {V : Ty → Type} {S : Sys V} {k l : Arg}

/-- For terms the operations named here are the macros of ✱22 to ✱25, and for classes of terms ⊂, V, Λ and ∃! are those
    of ✱37. -/
theorem check_kind_calculus (a b : Ty) :
    (@symSub V (.ind a) = clsSubset ∧ @symInter V (.ind a) = clsInter ∧ @symUnion V (.ind a) = clsUnion ∧
      @symCompl V (.ind a) = clsCompl ∧ @symDiff V (.ind a) = clsDiff ∧ @symUniv V (.ind a) = clsUniv ∧
      @symNull V (.ind a) = clsEmpty ∧ @symNonempty V (.ind a) = clsNonempty) ∧
    (@symRSub V (.ind a) (.ind b) = relSubset ∧ @symRInter V (.ind a) (.ind b) = QF.relInter ∧
      @symRUnion V (.ind a) (.ind b) = QF.relUnion ∧ @symRCompl V (.ind a) (.ind b) = relCompl ∧
      @symRUniv V (.ind a) (.ind b) = relUniv ∧ @symRNull V (.ind a) (.ind b) = relEmpty ∧
      @symRNonempty V (.ind a) (.ind b) = relNonempty) ∧
    @symSub V (.cls (.ind a)) = clsClsSubset ∧ @symUniv V (.cls (.ind a)) = clsClsUniv ∧
      @symNull V (.cls (.ind a)) = clsClsEmpty ∧ @symNonempty V (.cls (.ind a)) = clsClsNonempty :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-! ## Classes -/

/-- X ∈ α asserts that X is given by a predicative function, -/
theorem qmemGiven [Reducibility S] (X : Sym V k) (α : Sym V (.cls k)) : QThm S (imp (X ∈ₖ α) (symGiven X)) :=
  QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) ((Arg.isKind k).el_red X _)) (qiffMp (qiffTrans (q10_23 _ _)
    (QThm.mp (qiffSymm ((Arg.isCls k) α _)) (QL.t4_84 _ _ _))))
/-- and that α is. -/
theorem qmemGivenR [Reducibility S] (X : Sym V k) (α : Sym V (.cls k)) : QThm S (imp (X ∈ₖ α) (symGiven α)) :=
  (Arg.isKind (.cls k)).el_red α _

/-- X ∈ α is extensional in X, -/
theorem qextMem [Reducibility S] (α : Sym V (.cls k)) : Kind.Ext S (Arg.el k) fun X => X ∈ₖ α :=
  (Arg.isCls k).ext_mem (Arg.isKind k) α
/-- and in α. -/
theorem qextMemCls [Reducibility S] (X : Sym V k) : Kind.Ext S (Arg.el (.cls k)) fun α => X ∈ₖ α :=
  (Arg.isCls k).memEq X
/-- α ⊂ β is extensional in α, -/
theorem qextSubL [Reducibility S] (β : Sym V (.cls k)) : Kind.Ext S (Arg.el (.cls k)) fun α => α ⊂ₖ β :=
  Kind.ext_all fun φ => Kind.ext_imp (qextMemCls (Arg.app k φ)) (Kind.ext_const _)
/-- and in β. -/
theorem qextSubR [Reducibility S] (α : Sym V (.cls k)) : Kind.Ext S (Arg.el (.cls k)) fun β => α ⊂ₖ β :=
  Kind.ext_all fun φ => Kind.ext_imp (Kind.ext_const _) (qextMemCls (Arg.app k φ))

/-- `X ∈ κ . ⊃ . GX` for any X, from the same for every value of the apparent variable X, if G is extensional. -/
theorem qofMem [Reducibility S] {G : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G) (κ : Sym V (.cls k))
    (h : ∀ φ, QThm S (imp (Arg.app k φ ∈ₖ κ) (G (Arg.app k φ)))) (X : Sym V k) : QThm S (imp (X ∈ₖ κ) (G X)) :=
  qimpMpH (QL.t2_08 _) (qsyl (qmemGiven X κ)
    (qgivenImp (G := fun X => imp (X ∈ₖ κ) (G X)) (Kind.ext_imp (qextMem κ) hG) h X))

/-- ✱20·3 at an X that a predicative function gives, for an extensional ψ. -/
theorem qsym20_3 [Reducibility S] {ψ : Sym V (.cls k)} (hψ : Kind.Ext S (Arg.el k) ψ) {X : Sym V k}
    (hX : QThm S (symGiven X)) : QThm S (iff (X ∈ₖ ψ) (ψ X)) := (Arg.isCls k).mem_iff (Arg.isKind k) hψ hX

/-- X ∈ α . ≡ . αX, at an X that a predicative function gives and under the hypothesis that one gives α. -/
theorem qmemRed [Reducibility S] (α : Sym V (.cls k)) (φ : V k.ty) :
    QThm S (imp (symGiven α) (iff (Arg.app k φ ∈ₖ α) (α (Arg.app k φ)))) :=
  QThm.mp (q10_11 fun θ => qimpIffTrans (qextMemCls (Arg.app k φ) α (Arg.app (.cls k) θ))
    (qimpIffTransL (qsym20_3 (Kind.ext_app (Arg.isKind k) θ) ((Arg.isKind k).red_p φ))
      (qimpIffSymm (qsyl ((Arg.isCls k).eqGives α (Arg.app (.cls k) θ)) (q10_1 _ φ))))) (qiffMp (q10_23 _ _))

/-- ✱20·43: `α = β . ≡ : X ∈ α . ≡_X . X ∈ β`, for α and β that predicative functions give. -/
theorem qsym20_43 [Reducibility S] {α β : Sym V (.cls k)} (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β)) :
    QThm S (iff (α =ₖ β) (symAll fun X => iff (X ∈ₖ α) (X ∈ₖ β))) :=
  qiffI (q10_11_21 fun φ => qextMemCls (Arg.app k φ) α β)
    (qsyl (qiffMp (q10_11_271 fun φ => qiffIffCongr (QThm.mp hα (qmemRed α φ)) (QThm.mp hβ (qmemRed β φ))))
      ((Arg.isCls k).eqOf hα β))

/-- α ∩ β is extensional, -/
theorem qextInter [Reducibility S] (α β : Sym V (.cls k)) : Kind.Ext S (Arg.el k) (α ∩ₖ β) :=
  Kind.ext_and (qextMem α) (qextMem β)
/-- and α ∪ β, -/
theorem qextUnion [Reducibility S] (α β : Sym V (.cls k)) : Kind.Ext S (Arg.el k) (α ∪ₖ β) :=
  qextOr (qextMem α) (qextMem β)
/-- and −α, -/
theorem qextCompl [Reducibility S] (α : Sym V (.cls k)) : Kind.Ext S (Arg.el k) (−ₖα) := fun X Y =>
  qsyl (qextMem α X Y) (qiffMp (QL.t4_11 _ _))
/-- and V. -/
theorem qextUniv [Reducibility S] : Kind.Ext S (Arg.el k) (𝐕ₖ : Sym V (.cls k)) := Kind.ext_univ (Arg.isKind k)
/-- So predicative functions give them. -/
theorem qgivenInter [Reducibility S] (α β : Sym V (.cls k)) : QThm S (symGiven (α ∩ₖ β)) :=
  Arg.given_of_ext (qextInter α β)
/-- α ∪ β -/
theorem qgivenUnion [Reducibility S] (α β : Sym V (.cls k)) : QThm S (symGiven (α ∪ₖ β)) :=
  Arg.given_of_ext (qextUnion α β)
/-- V -/
theorem qgivenUniv [Reducibility S] : QThm S (symGiven (𝐕ₖ : Sym V (.cls k))) := Arg.given_of_ext qextUniv
/-- Λ -/
theorem qgivenNull [Reducibility S] : QThm S (symGiven (Λₖ : Sym V (.cls k))) := Arg.given_of_ext (qextCompl _)

/-- ✱22·33: `X ∈ α ∩ β . ≡ . X ∈ α . X ∈ β` -/
theorem qsym22_33 [Reducibility S] (α β : Sym V (.cls k)) (X : Sym V k) :
    QThm S (iff (X ∈ₖ α ∩ₖ β) (QF.and (X ∈ₖ α) (X ∈ₖ β))) :=
  qsymMem (qextInter α β) (qsyl (QL.t3_26 _ _) (qmemGiven X α))
/-- ✱22·34: `X ∈ α ∪ β . ≡ : X ∈ α . ∨ . X ∈ β` -/
theorem qsym22_34 [Reducibility S] (α β : Sym V (.cls k)) (X : Sym V k) :
    QThm S (iff (X ∈ₖ α ∪ₖ β) (.or (X ∈ₖ α) (X ∈ₖ β))) :=
  qsymMem (qextUnion α β) (QThm.mp (qandI (qmemGiven X α) (qmemGiven X β)) (qiffMp (QL.t4_77 _ _ _)))
/-- ✱22·35: `X ∈ −α . ≡ . X ∼∈ α`, at an X that a predicative function gives. -/
theorem qsym22_35 [Reducibility S] (α : Sym V (.cls k)) {X : Sym V k} (hX : QThm S (symGiven X)) :
    QThm S (iff (X ∈ₖ −ₖα) (X ∼∈ₖ α)) := qsym20_3 (qextCompl α) hX
/-- ✱22·32: `X ∈ α − β . ≡ . X ∈ α . X ∼∈ β`, as ✱40·63 uses it. X may be any Lean function, since X ∈ α gives it. -/
theorem qsym22_32 [Reducibility S] (α β : Sym V (.cls k)) (X : Sym V k) :
    QThm S (iff (X ∈ₖ α −ₖ β) (QF.and (X ∈ₖ α) (X ∼∈ₖ β))) :=
  qiffTrans (qsym22_33 α (−ₖβ) X) (QThm.mp (qsyl (qmemGiven X α)
    (qgivenImp (G := fun X => iff (X ∈ₖ −ₖβ) (X ∼∈ₖ β)) (Kind.ext_iff (qextMem _) (qextCompl β))
      (fun φ => qsym22_35 β ((Arg.isKind k).red_p φ)) X)) (qiffMp (QL.t5_32 _ _ _)))
/-- ✱22·42: `α ⊂ α` -/
theorem qsym22_42 (α : Sym V (.cls k)) : QThm S (α ⊂ₖ α) := q10_11 fun _ => QL.t2_08 _
/-- ✱22·44: `α ⊂ β . β ⊂ γ . ⊃ . α ⊂ γ` -/
theorem qsym22_44 (α β γ : Sym V (.cls k)) : QThm S (imp (QF.and (α ⊂ₖ β) (β ⊂ₖ γ)) (α ⊂ₖ γ)) := q10_3 _ _ _
/-- ✱22·46: `X ∈ α . α ⊂ β . ⊃ . X ∈ β` -/
theorem qsym22_46 [Reducibility S] (α β : Sym V (.cls k)) (X : Sym V k) :
    QThm S (imp (QF.and (X ∈ₖ α) (α ⊂ₖ β)) (X ∈ₖ β)) :=
  QThm.mp (qofMem (G := fun X => imp (α ⊂ₖ β) (X ∈ₖ β)) (Kind.ext_imp (Kind.ext_const _) (qextMem β)) α
    (fun φ => QThm.mp (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ α) (Arg.app k φ ∈ₖ β)) φ) (QL.t2_04 _ _ _)) X)
        (QL.t3_31 _ _ _)

/-- ✱24·104: X ∈ V, for an X that a predicative function gives. -/
theorem qsym24_104 [Reducibility S] {X : Sym V k} (hX : QThm S (symGiven X)) : QThm S (X ∈ₖ (𝐕ₖ : Sym V (.cls k))) :=
  QThm.mp ((Arg.isKind k).reflX hX) (qiffMpr (qsym20_3 qextUniv hX))
/-- ✱24·105: X ∼∈ Λ, for any X. -/
theorem qsym24_105 [Reducibility S] (X : Sym V k) : QThm S (X ∼∈ₖ (Λₖ : Sym V (.cls k))) :=
  have h : QThm S (imp (X ∈ₖ (Λₖ : Sym V (.cls k))) (X ∼∈ₖ (Λₖ : Sym V (.cls k)))) :=
    qofMem (G := fun X => X ∼∈ₖ (Λₖ : Sym V (.cls k))) (qextCompl _) _ (fun φ => QThm.mp (QThm.mp
      (QThm.mp (qsym24_104 ((Arg.isKind k).red_p φ)) (QL.t2_12 _))
      (qiffMpr (qiffNeg (qsym22_35 𝐕ₖ ((Arg.isKind k).red_p φ))))) (QL.t2_02 _ _)) X
  QThm.mp h (QL.t2_01 _)

/-- ✱24·14: `(X) . X ∈ α . ≡ . α = V`, for an α that a predicative function gives. -/
theorem qsym24_14 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (iff (symAll fun X => X ∈ₖ α) (α =ₖ 𝐕ₖ)) :=
  qiffSymm (qiffTrans (qsym20_43 hα qgivenUniv) (q10_11_271 fun φ =>
    qiffI (qiffElimOf (qsym24_104 ((Arg.isKind k).red_p φ))) (QThm.mp (qsym24_104 ((Arg.isKind k).red_p φ))
      (QThm.mp (QL.t5_1 _ _) (qsyl (QL.t3_3 _ _ _) (QL.t2_04 _ _ _))))))
/-- ✱24·15: `(X) . X ∼∈ α . ≡ . α = Λ`, likewise. -/
theorem qsym24_15 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (iff (symAll fun X => X ∼∈ₖ α) (α =ₖ Λₖ)) :=
  qiffSymm (qiffTrans (qsym20_43 hα qgivenNull) (q10_11_271 fun φ =>
    qiffTrans (QL.t4_11 _ _) (qiffI (qiffElimOf (qsym24_105 _)) (QThm.mp (qsym24_105 (Arg.app k φ))
      (QThm.mp (QL.t5_1 _ _) (qsyl (QL.t3_3 _ _ _) (QL.t2_04 _ _ _)))))))
/-- ✱24·13: `α = Λ . ≡ . α ⊂ Λ`, likewise. -/
theorem qsym24_13 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (iff (α =ₖ Λₖ) (α ⊂ₖ Λₖ)) :=
  qiffTrans (qiffSymm (qsym24_15 hα)) (q10_11_271 fun φ => qiffI (QL.t2_21 _ _)
    (qsyl (QL.t2_16 _ _) (QThm.mp (qsym24_105 (Arg.app k φ)) (QL.t2_27 _ _))))
/-- ✱24·141: `V ⊂ α . ≡ . V = α`, likewise. -/
theorem qsym24_141 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (iff (𝐕ₖ ⊂ₖ α) (𝐕ₖ =ₖ α)) :=
  have hK := Arg.isKind (S := S) (.cls k)
  qiffTrans (q10_11_271 fun φ => qiffI (QThm.mp (qsym24_104 ((Arg.isKind k).red_p φ)) (QL.t2_27 _ _)) (QL.t2_02 _ _))
    (qiffTrans (qsym24_14 hα) (qiffI (hK.symm _ _) (hK.symm _ _)))
/-- ✱24·311: `α ⊂ −β . ≡ . α ∩ β = Λ` -/
theorem qsym24_311 [Reducibility S] (α β : Sym V (.cls k)) : QThm S (iff (α ⊂ₖ −ₖβ) (α ∩ₖ β =ₖ Λₖ)) :=
  qiffTrans (q10_11_271 fun φ => qiffTrans (QThm.mp (qsym22_35 β ((Arg.isKind k).red_p φ)) (QL.t4_85 _ _ _))
    (qiffTrans (qiffTrans (QL.t4_62 _ _) (qiffSymm (QL.t4_51 _ _))) (qiffNeg (qiffSymm (qsym22_33 α β _)))))
    (qsym24_15 (qgivenInter α β))
/-- ✱24·39: `α ∩ β = Λ . ≡ : X ∈ α . ⊃_X . X ∼∈ β` -/
theorem qsym24_39 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (iff (α ∩ₖ β =ₖ Λₖ) (symAll fun X => imp (X ∈ₖ α) (X ∼∈ₖ β))) :=
  qiffTrans (qiffSymm (qsym24_311 α β))
    (q10_11_271 fun φ => QThm.mp (qsym22_35 β ((Arg.isKind k).red_p φ)) (QL.t4_85 _ _ _))
/-- ✱24·51 from right to left: `α = Λ . ⊃ . ∼∃!α`, for any α. -/
theorem qsym24_51 [Reducibility S] (α : Sym V (.cls k)) : QThm S (imp (α =ₖ Λₖ) (.neg (∃!ₖ α))) :=
  qsyl (q10_11_21 fun φ => qsyl (qextMemCls (Arg.app k φ) α Λₖ) (qsyl (QL.t3_26 _ _)
    (qsyl (QL.t2_16 _ _) (QThm.mp (qsym24_105 (Arg.app k φ)) (QL.t2_27 _ _))))) (qiffMpr (q10_252 _))
/-- ✱24·561: `∃!(α ∩ β) . ⊃ . ∃!α . ∃!β` -/
theorem qsym24_561 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (∃!ₖ α ∩ₖ β) (QF.and (∃!ₖ α) (∃!ₖ β))) :=
  qsyl (qiffMp (q10_11_281 fun φ => qsym22_33 α β (Arg.app k φ))) (q10_5 _ _)

/-- "✱10·11 . ✱20·43", for an identity of two classes that predicative functions give. -/
theorem qsymEqI [Reducibility S] {α β : Sym V (.cls k)} (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β))
    (h : ∀ φ, QThm S (iff (Arg.app k φ ∈ₖ α) (Arg.app k φ ∈ₖ β))) : QThm S (α =ₖ β) :=
  QThm.mp (q10_11 h) (qiffMpr (qsym20_43 hα hβ))
/-- The same under a hypothesis. -/
theorem qsymEqH [Reducibility S] {H : QF V} {α β : Sym V (.cls k)} (hα : QThm S (symGiven α))
    (hβ : QThm S (symGiven β)) (h : ∀ φ, QThm S (imp H (iff (Arg.app k φ ∈ₖ α) (Arg.app k φ ∈ₖ β)))) :
    QThm S (imp H (α =ₖ β)) := qsyl (q10_11_21 h) (qiffMpr (qsym20_43 hα hβ))

/-! ## Relations -/

/-- XRY asserts that R is given by a predicative function; that X and Y are is `qholdsGiven`. -/
theorem qholdsGivenM [Reducibility S] (X : Sym V k) (R : Sym V (.rel k l)) (Y : Sym V l) :
    QThm S (imp (symHolds X R Y) (symGiven R)) := (Arg.isKind (.rel k l)).el_red R _
/-- XRY is extensional in X, -/
theorem qextHoldsL [Reducibility S] (R : Sym V (.rel k l)) (Y : Sym V l) :
    Kind.Ext S (Arg.el k) fun X => symHolds X R Y := (Arg.isRel k l).ext_holdsL (Arg.isKind k) R Y
/-- in Y -/
theorem qextHoldsR [Reducibility S] (R : Sym V (.rel k l)) (X : Sym V k) :
    Kind.Ext S (Arg.el l) fun Y => symHolds X R Y := (Arg.isRel k l).ext_holdsR (Arg.isKind k) (Arg.isKind l) R X
/-- and in R. -/
theorem qextHoldsAny [Reducibility S] (X : Sym V k) (Y : Sym V l) :
    Kind.Ext S (Arg.el (.rel k l)) fun R => symHolds X R Y := (Arg.isRel k l).ext_holds X Y

/-- `XRY . ⊃ . G(X, Y)` for any X and Y, from the same for all values of the apparent variables X and Y, if G is
    extensional in each argument. -/
theorem qofHolds [Reducibility S] {G : Sym V k → Sym V l → QF V} (h1 : ∀ Y, Kind.Ext S (Arg.el k) fun X => G X Y)
    (h2 : ∀ X, Kind.Ext S (Arg.el l) (G X)) (R : Sym V (.rel k l))
    (h : ∀ φ θ, QThm S (imp (symHolds (Arg.app k φ) R (Arg.app l θ)) (G (Arg.app k φ) (Arg.app l θ))))
    (X : Sym V k) (Y : Sym V l) : QThm S (imp (symHolds X R Y) (G X Y)) :=
  have a : ∀ θ, QThm S (imp (symGiven X) (imp (symHolds X R (Arg.app l θ)) (G X (Arg.app l θ)))) := fun θ =>
    qgivenImp (G := fun X => imp (symHolds X R (Arg.app l θ)) (G X (Arg.app l θ)))
      (Kind.ext_imp (qextHoldsL R _) (h1 _)) (fun φ => h φ θ) X
  have b : QThm S (imp (symGiven Y) (imp (symGiven X) (imp (symHolds X R Y) (G X Y)))) :=
    qgivenImp (G := fun Y => imp (symGiven X) (imp (symHolds X R Y) (G X Y)))
      (Kind.ext_imp (Kind.ext_const _) (Kind.ext_imp (qextHoldsR R X) (h2 X))) a Y
  qimpMpH (QL.t2_08 _) (qimpMpH (qsyl (qholdsGiven X R Y) (QL.t3_26 _ _))
    (qsyl (qsyl (qholdsGiven X R Y) (QL.t3_27 _ _)) b))

/-- ✱21·3 at X and Y that predicative functions give, for a ψ extensional in both. -/
theorem qsym21_3 [Reducibility S] {ψ : Sym V (.rel k l)} (h1 : ∀ Y, Kind.Ext S (Arg.el k) fun X => ψ X Y)
    (h2 : ∀ X, Kind.Ext S (Arg.el l) (ψ X)) {X : Sym V k} {Y : Sym V l} (hX : QThm S (symGiven X))
    (hY : QThm S (symGiven Y)) : QThm S (iff (symHolds X ψ Y) (ψ X Y)) :=
  (Arg.isRel k l).holds_iff (Arg.isKind k) (Arg.isKind l) h1 h2 hX hY
/-- A relation that an extensional ψ determines is given by a predicative function: ✱12·11's analogue. -/
theorem qgivenRel [Reducibility S] {ψ : Sym V (.rel k l)} (h1 : ∀ Y, Kind.Ext S (Arg.el k) fun X => ψ X Y)
    (h2 : ∀ X, Kind.Ext S (Arg.el l) (ψ X)) : QThm S (symGiven ψ) :=
  (Arg.isRel k l).redOf (Arg.isKind k) (Arg.isKind l) h1 h2
/-- ✱21·43: `R = T . ≡ : XRY . ≡_{X,Y} . XTY`, for R and T that predicative functions give. -/
theorem qsym21_43 [Reducibility S] {R T : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (hT : QThm S (symGiven T)) :
    QThm S (iff (R =ₖ T) (symAll fun X => symAll fun Y => iff (symHolds X R Y) (symHolds X T Y))) :=
  have hI := Arg.isRel (S := S) k l
  have r := fun φ θ => QThm.mp hR (hI.holdsRed (Arg.isKind k) (Arg.isKind l) R φ θ)
  have t := fun φ θ => QThm.mp hT (hI.holdsRed (Arg.isKind k) (Arg.isKind l) T φ θ)
  qiffI (q10_11_21 fun φ => q10_11_21 fun θ => qextHoldsAny (Arg.app k φ) (Arg.app l θ) R T)
    (qsyl (qiffMp (q10_11_271 fun φ => q10_11_271 fun θ => qiffIffCongr (r φ θ) (t φ θ))) (hI.eqOf hR T))

/-- R ∩̇ T is extensional in both its terms, -/
theorem qextRInter [Reducibility S] (R T : Sym V (.rel k l)) :
    (∀ Y, Kind.Ext S (Arg.el k) fun X => (R ∩̇ₖ T) X Y) ∧ ∀ X, Kind.Ext S (Arg.el l) ((R ∩̇ₖ T) X) :=
  ⟨fun Y => Kind.ext_and (qextHoldsL R Y) (qextHoldsL T Y), fun X => Kind.ext_and (qextHoldsR R X) (qextHoldsR T X)⟩
/-- and R ⊍ T, -/
theorem qextRUnion [Reducibility S] (R T : Sym V (.rel k l)) :
    (∀ Y, Kind.Ext S (Arg.el k) fun X => (R ⊍ₖ T) X Y) ∧ ∀ X, Kind.Ext S (Arg.el l) ((R ⊍ₖ T) X) :=
  ⟨fun Y => qextOr (qextHoldsL R Y) (qextHoldsL T Y), fun X => qextOr (qextHoldsR R X) (qextHoldsR T X)⟩
/-- and ∸R, -/
theorem qextRCompl [Reducibility S] (R : Sym V (.rel k l)) :
    (∀ Y, Kind.Ext S (Arg.el k) fun X => (∸ₖR) X Y) ∧ ∀ X, Kind.Ext S (Arg.el l) ((∸ₖR) X) :=
  ⟨fun Y X X' => qsyl (qextHoldsL R Y X X') (qiffMp (QL.t4_11 _ _)),
    fun X Y Y' => qsyl (qextHoldsR R X Y Y') (qiffMp (QL.t4_11 _ _))⟩
/-- and V̇. -/
theorem qextRUniv [Reducibility S] : (∀ Y, Kind.Ext S (Arg.el k) fun X => (𝐕̇ₖ : Sym V (.rel k l)) X Y) ∧
    ∀ X, Kind.Ext S (Arg.el l) ((𝐕̇ₖ : Sym V (.rel k l)) X) :=
  ⟨fun _ => Kind.ext_and qextUniv (Kind.ext_const _), fun _ => Kind.ext_and (Kind.ext_const _) qextUniv⟩
/-- So predicative functions give them. -/
theorem qgivenRInter [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (symGiven (R ∩̇ₖ T)) :=
  qgivenRel (qextRInter R T).1 (qextRInter R T).2
/-- R ⊍ T -/
theorem qgivenRUnion [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (symGiven (R ⊍ₖ T)) :=
  qgivenRel (qextRUnion R T).1 (qextRUnion R T).2
/-- V̇ -/
theorem qgivenRUniv [Reducibility S] : QThm S (symGiven (𝐕̇ₖ : Sym V (.rel k l))) :=
  qgivenRel qextRUniv.1 qextRUniv.2
/-- Λ̇ -/
theorem qgivenRNull [Reducibility S] : QThm S (symGiven (Λ̇ₖ : Sym V (.rel k l))) :=
  qgivenRel (qextRCompl _).1 (qextRCompl _).2

/-- ✱21·3 at any X and Y, for a ψ extensional in both terms if ψ(X, Y) implies that predicative functions give X and Y:
    what `qsymMem` is for classes. -/
theorem qsymHoldsAny [Reducibility S] {ψ : Sym V (.rel k l)} (h1 : ∀ Y, Kind.Ext S (Arg.el k) fun X => ψ X Y)
    (h2 : ∀ X, Kind.Ext S (Arg.el l) (ψ X)) {X : Sym V k} {Y : Sym V l}
    (h : QThm S (imp (ψ X Y) (QF.and (symGiven X) (symGiven Y)))) : QThm S (iff (symHolds X ψ Y) (ψ X Y)) :=
  have a : ∀ θ, QThm S (imp (symGiven X) (iff (symHolds X ψ (Arg.app l θ)) (ψ X (Arg.app l θ)))) := fun θ =>
    qgivenImp (G := fun X => iff (symHolds X ψ (Arg.app l θ)) (ψ X (Arg.app l θ)))
      (Kind.ext_iff (qextHoldsL ψ _) (h1 _))
      (fun φ => qsym21_3 h1 h2 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)) X
  have b : QThm S (imp (symGiven Y) (imp (symGiven X) (iff (symHolds X ψ Y) (ψ X Y)))) :=
    qgivenImp (G := fun Y => imp (symGiven X) (iff (symHolds X ψ Y) (ψ X Y)))
      (Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff (qextHoldsR ψ X) (h2 X))) a Y
  qiffOfBoth (qholdsGiven X ψ Y) h (qimpMpH (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) b))

/-- ✱23·33: `X(R ∩̇ T)Y . ≡ . XRY . XTY` -/
theorem qsym23_33 [Reducibility S] (R T : Sym V (.rel k l)) (X : Sym V k) (Y : Sym V l) :
    QThm S (iff (symHolds X (R ∩̇ₖ T) Y) (QF.and (symHolds X R Y) (symHolds X T Y))) :=
  qsymHoldsAny (qextRInter R T).1 (qextRInter R T).2 (qsyl (QL.t3_26 _ _) (qholdsGiven X R Y))
/-- ✱23·34: `X(R ⊍ T)Y . ≡ : XRY . ∨ . XTY` -/
theorem qsym23_34 [Reducibility S] (R T : Sym V (.rel k l)) (X : Sym V k) (Y : Sym V l) :
    QThm S (iff (symHolds X (R ⊍ₖ T) Y) (.or (symHolds X R Y) (symHolds X T Y))) :=
  qsymHoldsAny (qextRUnion R T).1 (qextRUnion R T).2
    (QThm.mp (qandI (qholdsGiven X R Y) (qholdsGiven X T Y)) (qiffMp (QL.t4_77 _ _ _)))
/-- ✱23·35: `X(∸R)Y . ≡ . ∼(XRY)`, at X and Y that predicative functions give. -/
theorem qsym23_35 [Reducibility S] (R : Sym V (.rel k l)) {X : Sym V k} {Y : Sym V l} (hX : QThm S (symGiven X))
    (hY : QThm S (symGiven Y)) : QThm S (iff (symHolds X (∸ₖR) Y) (.neg (symHolds X R Y))) :=
  qsym21_3 (qextRCompl R).1 (qextRCompl R).2 hX hY
/-- ✱23·42: `R ⪽ R` -/
theorem qsym23_42 (R : Sym V (.rel k l)) : QThm S (R ⪽ₖ R) := q10_11 fun _ => q10_11 fun _ => QL.t2_08 _
/-- ✱23·44: `R ⪽ T . T ⪽ U . ⊃ . R ⪽ U` -/
theorem qsym23_44 (R T U : Sym V (.rel k l)) : QThm S (imp (QF.and (R ⪽ₖ T) (T ⪽ₖ U)) (R ⪽ₖ U)) := q11_37 _ _ _
/-- ✱23·46: `XRY . R ⪽ T . ⊃ . XTY` -/
theorem qsym23_46 [Reducibility S] (R T : Sym V (.rel k l)) (X : Sym V k) (Y : Sym V l) :
    QThm S (imp (QF.and (symHolds X R Y) (R ⪽ₖ T)) (symHolds X T Y)) :=
  QThm.mp (qofHolds (G := fun X Y => imp (R ⪽ₖ T) (symHolds X T Y))
    (fun Y => Kind.ext_imp (Kind.ext_const _) (qextHoldsL T Y))
        (fun X => Kind.ext_imp (Kind.ext_const _) (qextHoldsR T X))
    R (fun φ θ => QThm.mp (q11_1 (fun φ θ => imp (symHolds (Arg.app k φ) R (Arg.app l θ))
      (symHolds (Arg.app k φ) T (Arg.app l θ))) φ θ) (QL.t2_04 _ _ _)) X Y) (QL.t3_31 _ _ _)

/-- ✱25·104: XV̇Y, for X and Y that predicative functions give. -/
theorem qsym25_104 [Reducibility S] {X : Sym V k} {Y : Sym V l} (hX : QThm S (symGiven X)) (hY : QThm S (symGiven Y)) :
    QThm S (symHolds X (𝐕̇ₖ : Sym V (.rel k l)) Y) :=
  QThm.mp (qandI ((Arg.isKind k).reflX hX) ((Arg.isKind l).reflX hY)) (qiffMpr (qsym21_3 qextRUniv.1 qextRUniv.2 hX hY))
/-- ✱25·105: ∼(XΛ̇Y), for X and Y that predicative functions give. -/
theorem qsym25_105 [Reducibility S] {X : Sym V k} {Y : Sym V l} (hX : QThm S (symGiven X)) (hY : QThm S (symGiven Y)) :
    QThm S (.neg (symHolds X (Λ̇ₖ : Sym V (.rel k l)) Y)) :=
  QThm.mp (QThm.mp (qsym25_104 hX hY) (QL.t2_12 _)) (qiffMpr (qiffNeg (qsym23_35 𝐕̇ₖ hX hY)))
/-- ✱25·14: `(X, Y) . XRY . ≡ . R = V̇`, for an R that a predicative function gives. -/
theorem qsym25_14 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symAll fun X => symAll fun Y => symHolds X R Y) (R =ₖ 𝐕̇ₖ)) :=
  qiffSymm (qiffTrans (qsym21_43 hR qgivenRUniv) (q10_11_271 fun φ => q10_11_271 fun θ =>
    have v := qsym25_104 (S := S) ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)
    qiffI (qiffElimOf v) (QThm.mp v (QThm.mp (QL.t5_1 _ _) (qsyl (QL.t3_3 _ _ _) (QL.t2_04 _ _ _))))))
/-- ✱25·15: `(X, Y) . ∼(XRY) . ≡ . R = Λ̇`, likewise. -/
theorem qsym25_15 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symAll fun X => symAll fun Y => .neg (symHolds X R Y)) (R =ₖ Λ̇ₖ)) :=
  qiffSymm (qiffTrans (qsym21_43 hR qgivenRNull) (q10_11_271 fun φ => q10_11_271 fun θ =>
    have v := qsym25_105 (S := S) ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)
    qiffTrans (QL.t4_11 _ _) (qiffI (qiffElimOf v)
      (QThm.mp v (QThm.mp (QL.t5_1 _ _) (qsyl (QL.t3_3 _ _ _) (QL.t2_04 _ _ _)))))))
/-- ✱25·13: `R = Λ̇ . ≡ . R ⪽ Λ̇`, likewise. -/
theorem qsym25_13 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (iff (R =ₖ Λ̇ₖ) (R ⪽ₖ Λ̇ₖ)) :=
  qiffTrans (qiffSymm (qsym25_15 hR)) (q10_11_271 fun φ => q10_11_271 fun θ => qiffI (QL.t2_21 _ _)
    (qsyl (QL.t2_16 _ _) (QThm.mp (qsym25_105 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)) (QL.t2_27 _ _))))
/-- ✱25·141: `V̇ ⪽ R . ≡ . V̇ = R`, likewise. -/
theorem qsym25_141 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (iff (𝐕̇ₖ ⪽ₖ R) (𝐕̇ₖ =ₖ R)) :=
  have hK := Arg.isKind (S := S) (.rel k l)
  qiffTrans (q10_11_271 fun φ => q10_11_271 fun θ => qiffI
      (QThm.mp (qsym25_104 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)) (QL.t2_27 _ _)) (QL.t2_02 _ _))
    (qiffTrans (qsym25_14 hR) (qiffI (hK.symm _ _) (hK.symm _ _)))
/-- ✱25·311: `R ⪽ ∸T . ≡ . R ∩̇ T = Λ̇` -/
theorem qsym25_311 [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (iff (R ⪽ₖ ∸ₖT) (R ∩̇ₖ T =ₖ Λ̇ₖ)) :=
  qiffTrans (q10_11_271 fun φ => q10_11_271 fun θ =>
    qiffTrans (QThm.mp (qsym23_35 T ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)) (QL.t4_85 _ _ _))
      (qiffTrans (qiffTrans (QL.t4_62 _ _) (qiffSymm (QL.t4_51 _ _))) (qiffNeg (qiffSymm (qsym23_33 R T _ _)))))
    (qsym25_15 (qgivenRInter R T))
/-- ✱25·39: `R ∩̇ T = Λ̇ . ≡ : XRY . ⊃_{X,Y} . ∼(XTY)` -/
theorem qsym25_39 [Reducibility S] (R T : Sym V (.rel k l)) :
    QThm S (iff (R ∩̇ₖ T =ₖ Λ̇ₖ) (symAll fun X => symAll fun Y => imp (symHolds X R Y) (.neg (symHolds X T Y)))) :=
  qiffTrans (qiffSymm (qsym25_311 R T)) (q10_11_271 fun φ => q10_11_271 fun θ =>
    QThm.mp (qsym23_35 T ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)) (QL.t4_85 _ _ _))

end PM

import PM.Star43
/-!
  What ✱50 to ✱52 use of the earlier chapters for things of any kind: the signs ≠, α ↿ R ↾ β, α ↑ β, Cls and Rel, the
  further forms of earlier propositions that the proofs of the three chapters use, and steps under a hypothesis.

  What was missing. PM/KindCalculus.lean, PM/KindRelations.lean and PM/KindProducts.lean have what ✱40 to ✱43 use of
  ✱20 to ✱37. The Dem.s and hints of ✱50 to ✱52, or our proofs, need besides ✱13·16, ·191, ·195, ·196 and, for classes
  of any kind, ✱20·4, ·15, ✱22·41, ·48, ·51, ·57, ·58, ·62, ·621, ·81, ·811, ·91 and ✱24·1, ·11, ·12, ·17, ·26, ·27,
  ·313, ·37, ·411, ·47, ·49, ·51, ·54, ·55, ·63; for relations ✱21·4, ✱23·8, ·83, ✱25·1, ·51, ·55, ✱31·14, ·16, ·24,
  ·4, ✱33·14, ·18, ✱34·203, ·54, ✱35·102, ·103, ·11, ·16, ·17, ·21, ·23, ·26, ·32, ·354, ·451, ·51, ·61, ·64 and
  ✱37·28, ·412, ·66, ·69; and for descriptions ✱14·122, ·202, ·203, ·204, ·205 and ✱30·41. They are here, once for the
  kinds that `Arg` lists (PM/Star38.lean), with the forms they rest on and nothing else of these chapters. As in the
  earlier files a proof here need not go PM's way for the original.

  Under a hypothesis. ✱51 has equivalences between a proposition about x and one about ι'x, and in many each member
  asserts that a predicative function gives x (`symGiven x`). It is then enough to prove the equivalence under that
  hypothesis (`qiffOfBoth`), and no premise is left. So the lemmas named `…Under`, and some others, have a condition
  on a letter, where they need one, in the form `H . ⊃ . (∃φ) . X = φ!`, for any proposition H, and their conclusion
  under the same H. With a letter for which the condition is a theorem, `qput` gives it for any H.

  Signs: those of the earlier files with a k. ↑ is ⇡ₖ, as in PM/Star35.lean. α ↿ R ↾ β is written `symLimBoth α R β`.
  Names: `qsym24_54Under` is the analogue of ✱24·54 under H, and so on. None is a numbered proposition of PM.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k l : Arg}
/-- ✱35·03 for any kinds: α ↿ R ↾ β = X̂Ŷ(X ∈ α . XRY . Y ∈ β). For β = α it is P ⥏ α (`symLimFld`). -/
@[reducible] def symLimBoth (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (β : Sym V (.cls l)) : Sym V (.rel k l) :=
  fun X Y => QF.and (QF.and (symMem X α) (symHolds X R Y)) (symMem Y β)
/-- ✱35·04 for any kinds: α ↑ β = X̂Ŷ(X ∈ α . Y ∈ β). -/
@[reducible] def symArrow (α : Sym V (.cls k)) (β : Sym V (.cls l)) : Sym V (.rel k l) :=
  fun X Y => QF.and (symMem X α) (symMem Y β)
/-- ✱20·03 for classes of things of any kind: Cls = α̂{(∃φ) . α = X̂(φ!X)}. -/
@[reducible] def symCls : Sym V (.cls (.cls k)) := fun α => symGiven α
/-- ✱21·03 for relations of things of any kinds: Rel = R̂{(∃φ) . R = X̂Ŷφ!(X, Y)}. -/
@[reducible] def symRel : Sym V (.cls (.rel k l)) := fun R => symGiven R
/-- ✱13·02 for any kind: X ≠ Y. -/
@[reducible] def symNe (X Y : Sym V k) : QF V := .neg (symEq X Y)
end QF

/-! The signs for things of any kind (scoped to `PM`). -/
/-- `X ≠ₖ Y` -/
scoped infix:50 " ≠ₖ " => QF.symNe
/-- `α ⇡ₖ β`, PM's α ↑ β (✱35·04) -/
scoped infix:78 " ⇡ₖ " => QF.symArrow
/-- Cls -/
scoped notation "𝐂𝐥𝐬ₖ" => QF.symCls
/-- Rel -/
scoped notation "𝐑𝐞𝐥ₖ" => QF.symRel

variable {V : Ty → Type} {S : Sys V} {k l m n : Arg}

/-- For terms these are the macros of ✱13, ✱20, ✱21 and ✱35. -/
theorem check_kind_units (a b : Ty) (α : V a → QF V) (R : V a → V b → QF V) (β : V b → QF V) (x y : V a) :
    @symLimBoth V (.ind a) (.ind b) α R β = α ↿ R ↾ β ∧ @symArrow V (.ind a) (.ind b) α β = α ⇡ β ∧
    @symCls V (.ind a) = Cls ∧ @symRel V (.ind a) (.ind b) = Rel ∧ @symNe V (.ind a) x y = nident x y :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Steps under a hypothesis H -/
section Under
variable {H : QF V}
/-- An asserted proposition, under H (Simp). -/
theorem qput {A : QF V} (h : QThm S A) : QThm S (imp H A) := QThm.mp h (QL.t2_02 _ _)
/-- A ⊃ B from A ⊃ r and r ⊃ (A ≡ B). -/
theorem qimpOfUnder {A B r : QF V} (h1 : QThm S (imp A r)) (h : QThm S (imp r (iff A B))) : QThm S (imp A B) :=
  qimpMpH (QL.t2_08 _) (qsyl h1 (qsyl h (QL.t3_26 _ _)))
/-- B from A and A ≡ B, all under H. -/
theorem qmpIff {A B : QF V} (h1 : QThm S (imp H A)) (h : QThm S (imp H (iff A B))) : QThm S (imp H B) :=
  qimpMpH h1 (qsyl h (QL.t3_26 _ _))
/-- A from B and A ≡ B, all under H. -/
theorem qmprIff {A B : QF V} (h1 : QThm S (imp H B)) (h : QThm S (imp H (iff A B))) : QThm S (imp H A) :=
  qimpMpH h1 (qsyl h (QL.t3_27 _ _))
/-- An equivalence is negated under H. -/
theorem qnegUnder {A B : QF V} (h : QThm S (imp H (iff A B))) : QThm S (imp H (iff (.neg A) (.neg B))) :=
  qsyl h (qiffMp (QL.t4_11 _ _))
/-- An equivalence from its two halves, under H. -/
theorem qiffUnder {A B : QF V} (h1 : QThm S (imp H (imp A B))) (h2 : QThm S (imp H (imp B A))) :
    QThm S (imp H (iff A B)) := qcomp h1 h2
/-- The terms of a sum are replaced by equivalents, under H. -/
theorem qorUnder {A A' B B' : QF V} (h1 : QThm S (imp H (iff A A'))) (h2 : QThm S (imp H (iff B B'))) :
    QThm S (imp H (iff (.or A B) (.or A' B'))) := qsyl (qcomp h1 h2) (QL.t4_39 _ _ _ _)

/-- X = Y asserts that X is given by a predicative function; that Y is, is `qeqGivenR`. -/
theorem qeqGivenL [Reducibility S] (X Y : Sym V k) : QThm S (imp (X =ₖ Y) (symGiven X)) :=
  (Arg.isKind k).el_red X _
/-- ✱13·16: `X = Y . ≡ . Y = X` -/
theorem qsym13_16 [Reducibility S] (X Y : Sym V k) : QThm S (iff (X =ₖ Y) (Y =ₖ X)) :=
  qiffI ((Arg.isKind k).symm X Y) ((Arg.isKind k).symm Y X)
/-- ✱13·15: X = X, if H implies that a predicative function gives X. -/
theorem qreflUnder [Reducibility S] {X : Sym V k} (h : QThm S (imp H (symGiven X))) : QThm S (imp H (X =ₖ X)) :=
  qsyl h (qgivenImp (G := fun X => X =ₖ X) qextUniv (fun φ => (Arg.isKind k).refl φ) X)
/-- `(X) . GX . ⊃ . GY`, for an extensional G, likewise (✱10·1). -/
theorem qallUnder {G : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G) {Y : Sym V k}
    (h : QThm S (imp H (symGiven Y))) : QThm S (imp H (imp (symAll G) (G Y))) :=
  qsyl h (qgivenImp (G := fun Y => imp (symAll G) (G Y)) (Kind.ext_imp (Kind.ext_const _) hG)
    (fun φ => q10_1 (fun φ => G (Arg.app k φ)) φ) Y)
/-- `GY . ⊃ . (∃X) . GX`, for an extensional G, likewise (✱10·24). -/
theorem qexUnder {G : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G) {Y : Sym V k}
    (h : QThm S (imp H (symGiven Y))) : QThm S (imp H (imp (G Y) (symEx G))) :=
  qsyl h (qgivenImp (G := fun Y => imp (G Y) (symEx G)) (Kind.ext_imp hG (Kind.ext_const _))
    (fun φ => q10_24 (fun φ => G (Arg.app k φ)) φ) Y)
/-- ✱13·191: `Y = X . ⊃_Y . ψY : ≡ . ψX`, for an extensional ψ, likewise. -/
theorem qsym13_191Under [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) {X : Sym V k}
    (h : QThm S (imp H (symGiven X))) :
    QThm S (imp H (iff (symAll fun Y => imp (Y =ₖ X) (ψ Y)) (ψ X))) :=
  qsyl h (qgivenImp (G := fun X => iff (symAll fun Y => imp (Y =ₖ X) (ψ Y)) (ψ X))
    (Kind.ext_iff (Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_eqR (Arg.isKind k) _) (Kind.ext_const _)) hψ)
    (fun φ => (Arg.isKind k).s191 hψ ((Arg.isKind k).red_p φ)) X)
/-- ✱13·195: `(∃Y) . Y = X . ψY . ≡ . ψX`, for an extensional ψ, likewise. -/
theorem qsym13_195Under [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) {X : Sym V k}
    (h : QThm S (imp H (symGiven X))) :
    QThm S (imp H (iff (symEx fun Y => QF.and (Y =ₖ X) (ψ Y)) (ψ X))) :=
  qsyl h (qgivenImp (G := fun X => iff (symEx fun Y => QF.and (Y =ₖ X) (ψ Y)) (ψ X))
    (Kind.ext_iff (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_eqR (Arg.isKind k) _) (Kind.ext_const _)) hψ)
    (fun φ => qexAt hψ ((Arg.isKind k).red_p φ)) X)
/-- ✱20·43: `α = β . ≡ : X ∈ α . ≡_X . X ∈ β`, if H implies that predicative functions give α and β. -/
theorem qmembersUnder [Reducibility S] {α β : Sym V (.cls k)} (hα : QThm S (imp H (symGiven α)))
    (hβ : QThm S (imp H (symGiven β))) :
    QThm S (imp H (iff (α =ₖ β) (symAll fun X => iff (X ∈ₖ α) (X ∈ₖ β)))) :=
  have hK := Arg.isKind (S := S) (.cls k)
  have a : ∀ φ, QThm S (imp (symGiven β) (iff (Arg.app (.cls k) φ =ₖ β)
      (symAll fun X => iff (X ∈ₖ Arg.app (.cls k) φ) (X ∈ₖ β)))) := fun φ =>
    qgivenImp (G := fun β => iff (Arg.app (.cls k) φ =ₖ β) (symAll fun X => iff (X ∈ₖ Arg.app (.cls k) φ) (X ∈ₖ β)))
      (Kind.ext_iff (Kind.ext_eqR hK _) (Kind.ext_all fun _ => Kind.ext_iff (Kind.ext_const _) (qextMemCls _)))
      (fun θ => qsym20_43 (hK.red_p φ) (hK.red_p θ)) β
  qimpMpH hβ (qsyl hα (qgivenImp
    (G := fun α => imp (symGiven β) (iff (α =ₖ β) (symAll fun X => iff (X ∈ₖ α) (X ∈ₖ β))))
    (Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff (Kind.ext_eqL hK _)
      (Kind.ext_all fun _ => Kind.ext_iff (qextMemCls _) (Kind.ext_const _)))) a α))
/-- An identity of classes from their members, under H. -/
theorem qclsEqUnder [Reducibility S] {α β : Sym V (.cls k)} (hα : QThm S (imp H (symGiven α)))
    (hβ : QThm S (imp H (symGiven β))) (h : ∀ φ, QThm S (imp H (iff (Arg.app k φ ∈ₖ α) (Arg.app k φ ∈ₖ β)))) :
    QThm S (imp H (α =ₖ β)) := qmprIff (q10_11_21 h) (qmembersUnder hα hβ)
end Under

/-! ## ✱20, ✱21, ✱22 and ✱24 -/

/-- α ∈ Cls is that some predicative function gives α, which is extensional in α. -/
theorem qextGiven [Reducibility S] : Kind.Ext S (Arg.el k) (symGiven : Sym V k → QF V) :=
  Kind.ext_ex fun φ => Kind.ext_eqL (Arg.isKind k) (Arg.app k φ)
/-- ✱20·4: `α ∈ Cls . ≡ . (∃φ) . α = X̂(φ!X)` -/
theorem qsym20_4 [Reducibility S] (α : Sym V (.cls k)) : QThm S (iff (α ∈ₖ 𝐂𝐥𝐬ₖ) (symGiven α)) :=
  qsymMem (ψ := 𝐂𝐥𝐬ₖ) (qextGiven (k := .cls k)) (QL.t2_08 _)
/-- ✱21·4, likewise for Rel. -/
theorem qsym21_4 [Reducibility S] (R : Sym V (.rel k l)) : QThm S (iff (R ∈ₖ 𝐑𝐞𝐥ₖ) (symGiven R)) :=
  qsymMem (ψ := 𝐑𝐞𝐥ₖ) (qextGiven (k := .rel k l)) (QL.t2_08 _)
/-- ✱20·15: `ψX . ≡_X . χX : ≡ . X̂(ψX) = X̂(χX)`, for any ψ and a χ whose class a predicative function gives. -/
theorem qsym20_15 [Reducibility S] (ψ : Sym V (.cls k)) {χ : Sym V (.cls k)} (hχ : QThm S (symGiven χ)) :
    QThm S (iff (symAll fun X => iff (ψ X) (χ X)) (ψ =ₖ χ)) :=
  qiffI (qsyl (qsyl (qiffMp (q10_32 _ _)) ((Arg.isCls k).eqOf hχ ψ)) ((Arg.isKind (.cls k)).symm _ _))
    ((Arg.isCls k).eqGives ψ χ)

/-- ✱22·41: `α ⊂ β . β ⊂ α . ≡ . α = β`, if H implies that predicative functions give α and β. -/
theorem qsym22_41 [Reducibility S] {H : QF V} {α β : Sym V (.cls k)} (hα : QThm S (imp H (symGiven α)))
    (hβ : QThm S (imp H (symGiven β))) : QThm S (imp H (iff (QF.and (α ⊂ₖ β) (β ⊂ₖ α)) (α =ₖ β))) :=
  qimpIffTransL (qiffSymm (q10_22 _ _)) (qimpIffSymm (qmembersUnder hα hβ))
/-- ✱22·48: `α ⊂ β . ⊃ . α ∩ γ ⊂ β ∩ γ` -/
theorem qsym22_48 [Reducibility S] (α β γ : Sym V (.cls k)) : QThm S (imp (α ⊂ₖ β) (α ∩ₖ γ ⊂ₖ β ∩ₖ γ)) :=
  q10_11_21 fun φ => qsyl (qsyl (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ α) (Arg.app k φ ∈ₖ β)) φ) (QL.t3_45 _ _ _))
    (qiffMpr (qimpIffCongr (qsym22_33 α γ _) (qsym22_33 β γ _)))
/-- ✱22·58: `α ⊂ α ∪ β . β ⊂ α ∪ β` -/
theorem qsym22_58 [Reducibility S] (α β : Sym V (.cls k)) : QThm S (QF.and (α ⊂ₖ α ∪ₖ β) (β ⊂ₖ α ∪ₖ β)) :=
  qandI (q10_11 fun _ => qsyl (QL.t2_2 _ _) (qiffMpr (qsym22_34 α β _)))
    (q10_11 fun _ => qsyl (QThm.add _ _) (qiffMpr (qsym22_34 α β _)))
/-- α ∪ β = β ∪ α (✱22·57) -/
theorem qsym22_57 [Reducibility S] (α β : Sym V (.cls k)) : QThm S (α ∪ₖ β =ₖ β ∪ₖ α) :=
  qsymEqI (qgivenUnion _ _) (qgivenUnion _ _) fun _ =>
    qiffTrans (qsym22_34 α β _) (qiffTrans (QL.t4_31 _ _) (qiffSymm (qsym22_34 β α _)))
/-- α ∩ β = β ∩ α (✱22·51) -/
theorem qsym22_51 [Reducibility S] (α β : Sym V (.cls k)) : QThm S (α ∩ₖ β =ₖ β ∩ₖ α) :=
  qsymEqI (qgivenInter _ _) (qgivenInter _ _) fun _ =>
    qiffTrans (qsym22_33 α β _) (qiffTrans (QL.t4_3 _ _) (qiffSymm (qsym22_33 β α _)))
/-- ✱22·62: `α ⊂ β . ≡ . α ∪ β = β`, if H implies that a predicative function gives β. -/
theorem qsym22_62 [Reducibility S] {H : QF V} (α : Sym V (.cls k)) {β : Sym V (.cls k)}
    (hβ : QThm S (imp H (symGiven β))) : QThm S (imp H (iff (α ⊂ₖ β) (α ∪ₖ β =ₖ β))) :=
  qimpIffTrans (qput (q10_11_271 fun _ => qiffTrans (QL.t4_72 _ _) (qiffTrans (QL.t4_21 _ _)
      (qiffIffCongr (qiffSymm (qsym22_34 α β _)) (QL.t4_2 _)))))
    (qimpIffSymm (qmembersUnder (qput (qgivenUnion α β)) hβ))
/-- ✱22·621: `α ⊂ β . ≡ . α ∩ β = α`, if H implies that a predicative function gives α. -/
theorem qsym22_621 [Reducibility S] {H : QF V} {α : Sym V (.cls k)} (β : Sym V (.cls k))
    (hα : QThm S (imp H (symGiven α))) : QThm S (imp H (iff (α ⊂ₖ β) (α ∩ₖ β =ₖ α))) :=
  qimpIffTrans (qput (q10_11_271 fun _ => qiffTrans (QL.t4_71 _ _) (qiffTrans (QL.t4_21 _ _)
      (qiffIffCongr (qiffSymm (qsym22_33 α β _)) (QL.t4_2 _)))))
    (qimpIffSymm (qmembersUnder (qput (qgivenInter α β)) hα))
/-- ✱22·81: `α ⊂ β . ≡ . −β ⊂ −α` -/
theorem qsym22_81 [Reducibility S] (α β : Sym V (.cls k)) : QThm S (iff (α ⊂ₖ β) (−ₖβ ⊂ₖ −ₖα)) :=
  q10_11_271 fun φ =>
    have g := (Arg.isKind (S := S) k).red_p φ
    qiffTrans (QL.t4_1 _ _) (qiffSymm (qimpIffCongr (qsym22_35 β g) (qsym22_35 α g)))
/-- ✱22·811: `α ⊂ −β . ≡ . β ⊂ −α` -/
theorem qsym22_811 [Reducibility S] (α β : Sym V (.cls k)) : QThm S (iff (α ⊂ₖ −ₖβ) (β ⊂ₖ −ₖα)) :=
  q10_11_271 fun φ =>
    have g := (Arg.isKind (S := S) k).red_p φ
    qiffTrans (QThm.mp (qsym22_35 β g) (QL.t4_85 _ _ _)) (qiffTrans (qiffI (QL.t2_03 _ _) (QL.t2_03 _ _))
      (qiffSymm (QThm.mp (qsym22_35 α g) (QL.t4_85 _ _ _))))
/-- ✱22·91: `α ∪ β = α ∪ (β − α)` -/
theorem qsym22_91 [Reducibility S] (α β : Sym V (.cls k)) : QThm S (α ∪ₖ β =ₖ α ∪ₖ (β −ₖ α)) :=
  qsymEqI (qgivenUnion _ _) (qgivenUnion _ _) fun _ => qiffTrans (qsym22_34 α β _) (qiffTrans (QL.t5_63 _ _)
    (qiffSymm (qiffTrans (qsym22_34 α (β −ₖ α) _) (qorIffCongr (QL.t4_2 _)
      (qiffTrans (qsym22_32 β α _) (QL.t4_3 _ _))))))

/-- ✱24·1: Λ ≠ V, given something of the kind in question. -/
theorem qsym24_1 [Reducibility S] (y : V k.ty) : QThm S ((Λₖ : Sym V (.cls k)) ≠ₖ 𝐕ₖ) :=
  have g : QThm S (Arg.app k y ∈ₖ (𝐕ₖ : Sym V (.cls k))) := qsym24_104 ((Arg.isKind k).red_p y)
  QThm.mp (qsym24_105 (Arg.app k y)) (QThm.mp (qsyl (qextMemCls (Arg.app k y) Λₖ 𝐕ₖ)
    (qsyl (QL.t3_27 _ _) (QThm.mp g (QL.t2_27 _ _)))) (QL.t2_16 _ _))
/-- ✱24·11: α ⊂ V -/
theorem qsym24_11 [Reducibility S] (α : Sym V (.cls k)) : QThm S (α ⊂ₖ 𝐕ₖ) :=
  q10_11 fun φ => qput (qsym24_104 ((Arg.isKind k).red_p φ))
/-- ✱24·12: Λ ⊂ α -/
theorem qsym24_12 [Reducibility S] (α : Sym V (.cls k)) : QThm S (Λₖ ⊂ₖ α) :=
  q10_11 fun φ => QThm.mp (qsym24_105 (Arg.app k φ)) (QL.t2_21 _ _)
/-- ✱24·17: `α = V . ≡ . −α = Λ`, for an α that a predicative function gives. -/
theorem qsym24_17 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (iff (α =ₖ 𝐕ₖ) (−ₖα =ₖ Λₖ)) :=
  qiffTrans (qiffSymm (qsym24_14 hα)) (qiffTrans (q10_11_271 fun φ => qiffTrans (QL.t4_13 _)
    (qiffNeg (qiffSymm (qsym22_35 α ((Arg.isKind k).red_p φ))))) (qsym24_15 (Arg.given_of_ext (qextCompl α))))
/-- ✱24·26: `α ∩ V = α`, for an α that a predicative function gives. -/
theorem qsym24_26 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S (α ∩ₖ 𝐕ₖ =ₖ α) :=
  qsymEqI (qgivenInter _ _) hα fun φ => qiffTrans (qsym22_33 α 𝐕ₖ _)
    (qiffSymm (QThm.mp (qsym24_104 ((Arg.isKind k).red_p φ)) (QL.t4_73 _ _)))
/-- ✱24·27: `α ∪ V = V` -/
theorem qsym24_27 [Reducibility S] (α : Sym V (.cls k)) : QThm S (α ∪ₖ 𝐕ₖ =ₖ 𝐕ₖ) :=
  qsymEqI (qgivenUnion _ _) qgivenUniv fun φ =>
    have v := qsym24_104 (S := S) ((Arg.isKind k).red_p φ)
    qiffTrans (qsym22_34 α 𝐕ₖ _) (QThm.mp (qandI (QThm.mp v (QThm.add _ _)) v) (QL.t5_1 _ _))
/-- ✱24·313 with its second identity turned: `α ∩ β = Λ . ≡ . α − β = α`, if H implies that a predicative function gives
    α. -/
theorem qsym24_313 [Reducibility S] {H : QF V} {α : Sym V (.cls k)} (β : Sym V (.cls k))
    (hα : QThm S (imp H (symGiven α))) : QThm S (imp H (iff (α ∩ₖ β =ₖ Λₖ) (α −ₖ β =ₖ α))) :=
  qimpIffTrans (qput (qiffTrans (qsym24_39 α β) (q10_11_271 fun _ => qiffTrans (QL.t4_71 _ _) (qiffTrans (QL.t4_21 _ _)
    (qiffIffCongr (qiffSymm (qsym22_32 α β _)) (QL.t4_2 _))))))
    (qimpIffSymm (qmembersUnder (qput (qgivenInter α (−ₖβ))) hα))
/-- ✱13·196: `∼ψX . ≡ : ψY . ⊃_Y . Y ≠ X`, for an extensional ψ and an X that a predicative function gives. -/
theorem qsym13_196 [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) {X : Sym V k}
    (hX : QThm S (symGiven X)) : QThm S (iff (.neg (ψ X)) (symAll fun Y => imp (ψ Y) (Y ≠ₖ X))) :=
  qiffTrans (qiffSymm ((Arg.isKind k).s191 (ψ := fun Y => .neg (ψ Y))
    (fun Y Y' => qsyl (hψ Y Y') (qiffMp (QL.t4_11 _ _))) hX))
    (q10_11_271 fun _ => qiffI (QL.t2_03 _ _) (QL.t2_03 _ _))
/-- ✱24·37: `α ∩ β = Λ . ≡ : X ∈ α . Y ∈ β . ⊃_{X,Y} . X ≠ Y` -/
theorem qsym24_37 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (iff (α ∩ₖ β =ₖ Λₖ) (symAll fun X => symAll fun Y => imp (QF.and (X ∈ₖ α) (Y ∈ₖ β)) (X ≠ₖ Y))) :=
  qiffTrans (qsym24_39 α β) (qiffTrans (q10_11_271 fun φ => QThm.mp
      (qiffTrans (qsym13_196 (qextMem β) ((Arg.isKind k).red_p φ))
        (q10_11_271 fun _ => QThm.mp (qiffNeg (qsym13_16 _ _)) (QL.t4_85 _ _ _))) (QL.t4_85 _ _ _))
    (qiffSymm (q11_62 _ _ _)))
/-- ✱24·411: `β ⊂ α . ⊃ . α = β ∪ (α − β)`, with the inclusion and that a predicative function gives α under H. -/
theorem qsym24_411 [Reducibility S] {H : QF V} {α β : Sym V (.cls k)} (hα : QThm S (imp H (symGiven α)))
    (h : QThm S (imp H (β ⊂ₖ α))) : QThm S (imp H (α =ₖ β ∪ₖ (α −ₖ β))) :=
  qclsEqUnder hα (qput (qgivenUnion _ _)) fun φ => qimpIffTransR
    (qsyl (qsyl h (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ β) (Arg.app k φ ∈ₖ α)) φ)) (qiffMp (QL.t4_72 _ _)))
    (qiffTrans (QL.t5_63 _ _) (qiffSymm (qiffTrans (qsym22_34 β (α −ₖ β) _) (qorIffCongr (QL.t4_2 _)
      (qiffTrans (qsym22_32 α β _) (QL.t4_3 _ _))))))
/-- The propositional part of ✱24·47: `a ⊃ ∼b : a ∨ b . ≡ . c :: ≡ :: b ⊃ c : a . ≡ . c . ∼b`. -/
theorem qdisjoinedSum (a b c : QF V) : QThm S (iff (QF.and (imp a (.neg b)) (iff (.or a b) c))
    (QF.and (imp b c) (iff a (QF.and c (.neg b))))) :=
  have l : QThm S (imp (iff (.or a b) c) (iff c (.or b a))) :=
    qsyl (qiffMp (QL.t4_21 _ _)) (qiffMp (qiffIffCongr (QL.t4_2 c) (QL.t4_31 a b)))
  qiffI (qcomp (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QThm.mp (QThm.add a b) (QL.t2_06 _ _ _))))
      (qsyl (qandMono (QL.t2_08 _) l) (qsyl (QL.t5_75 _ _ _) (qiffMp (QL.t4_21 _ _)))))
    (qcomp (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QThm.mp (QL.t3_27 _ _) (QL.t2_05 _ _ _))))
      (qcomp (qsyl (qcomp (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QThm.mp (QL.t3_26 _ _) (QL.t2_05 _ _ _))))
          (QL.t3_26 _ _)) (QL.t3_44 _ _ _))
        (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (qsyl (qiffMp (QL.t5_6 _ _ _))
          (QThm.mp (QThm.perm _ _) (QL.t2_05 _ _ _)))))))
/-- ✱24·47 with the terms in the order in which ✱51·22 uses it: `α ∩ β = Λ . α ∪ β = γ . ≡ . β ⊂ γ . α = γ − β`, if H
    implies that predicative functions give α and γ. -/
theorem qsym24_47 [Reducibility S] {H : QF V} {α γ : Sym V (.cls k)} (β : Sym V (.cls k))
    (hα : QThm S (imp H (symGiven α))) (hγ : QThm S (imp H (symGiven γ))) :
    QThm S (imp H (iff (QF.and (α ∩ₖ β =ₖ Λₖ) (α ∪ₖ β =ₖ γ)) (QF.and (β ⊂ₖ γ) (α =ₖ γ −ₖ β)))) :=
  have a : QThm S (imp H (iff (α ∪ₖ β =ₖ γ) (symAll fun X => iff (.or (X ∈ₖ α) (X ∈ₖ β)) (X ∈ₖ γ)))) :=
    qimpIffTransR (qmembersUnder (qput (qgivenUnion α β)) hγ)
      (q10_11_271 fun _ => qiffIffCongr (qsym22_34 α β _) (QL.t4_2 _))
  have b : QThm S (imp H (iff (α =ₖ γ −ₖ β) (symAll fun X => iff (X ∈ₖ α) (QF.and (X ∈ₖ γ) (X ∼∈ₖ β))))) :=
    qimpIffTransR (qmembersUnder hα (qput (qgivenInter γ (−ₖβ))))
      (q10_11_271 fun _ => qiffIffCongr (QL.t4_2 _) (qsym22_32 γ β _))
  qimpIffTrans (Kind.qimpAndIffCongr (qput (qsym24_39 α β)) a) (qimpIffTransL
    (qiffTrans (qiffSymm (q10_22 _ _)) (qiffTrans (q10_11_271 fun _ => qdisjoinedSum _ _ _) (q10_22 _ _)))
    (qimpIffSymm (Kind.qimpAndIffCongr (qput (QL.t4_2 _)) b)))
/-- ✱24·49: `α ∩ β = Λ . ⊃ : α ⊂ β ∪ γ . ≡ . α ⊂ γ` -/
theorem qsym24_49 [Reducibility S] (α β γ : Sym V (.cls k)) :
    QThm S (imp (α ∩ₖ β =ₖ Λₖ) (iff (α ⊂ₖ β ∪ₖ γ) (α ⊂ₖ γ))) :=
  qsyl (qiffMp (qsym24_39 α β)) (qsyl (q10_11_27 fun _ => qimpIffTransL
      (QThm.mp (qsym22_34 β γ _) (QL.t4_85 _ _ _))
      (qsyl (QThm.mp (qsyl (QL.t4_74 _ _) (qiffMp (QL.t4_21 _ _))) (QL.t2_05 _ _ _)) (qiffMp (QL.t5_74 _ _ _))))
    (q10_271 _ _))
/-- ✱24·51: `∼∃!α . ≡ . α = Λ`, if H implies that a predicative function gives α. -/
theorem qsym24_51Under [Reducibility S] {H : QF V} {α : Sym V (.cls k)} (hα : QThm S (imp H (symGiven α))) :
    QThm S (imp H (iff (.neg (∃!ₖ α)) (α =ₖ Λₖ))) :=
  qimpIffTransL (qiffTrans (q10_252 _) (q10_11_271 fun φ =>
      have n := qsym24_105 (S := S) (Arg.app k φ)
      qiffI (qsyl (qcomp (QL.t2_08 _) (qput n)) (QL.t5_21 _ _)) (qsyl (QL.t3_26 _ _) (qsyl (QL.t2_16 _ _)
        (QThm.mp n (QL.t2_27 _ _))))))
    (qimpIffSymm (qmembersUnder hα (qput qgivenNull)))
/-- ✱24·54: `∃!α . ≡ . α ≠ Λ`, likewise. -/
theorem qsym24_54Under [Reducibility S] {H : QF V} {α : Sym V (.cls k)} (hα : QThm S (imp H (symGiven α))) :
    QThm S (imp H (iff (∃!ₖ α) (α ≠ₖ Λₖ))) := qimpIffTransL (QL.t4_13 _) (qnegUnder (qsym24_51Under hα))
/-- ✱24·55: `∼(α ⊂ β) . ≡ . ∃!(α − β)` -/
theorem qsym24_55 [Reducibility S] (α β : Sym V (.cls k)) : QThm S (iff (.neg (α ⊂ₖ β)) (∃!ₖ α −ₖ β)) :=
  qiffTrans (q10_253 _) (q10_11_281 fun _ => qiffTrans (QL.t4_61 _ _) (qiffSymm (qsym22_32 α β _)))
/-- ✱24·63: `Λ ∼∈ κ . ≡ : α ∈ κ . ⊃_α . ∃!α` -/
theorem qsym24_63 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (iff (Λₖ ∼∈ₖ κ) (symAll fun α => imp (α ∈ₖ κ) (∃!ₖ α))) :=
  qiffTrans (qsym13_196 (qextMem κ) qgivenNull) (q10_11_271 fun φ => QThm.mp
    (qiffSymm (QThm.mp ((Arg.isKind (.cls k)).red_p φ) (qsym24_54Under (QL.t2_08 _)))) (QL.t4_85 _ _ _))

/-! ## ✱23, ✱25, ✱31, ✱33 to ✱36: relations -/

section UnderR
variable {H : QF V}
/-- ✱21·43: `R = T . ≡ : XRY . ≡_{X,Y} . XTY`, if H implies that predicative functions give R and T. Only
    `qrelEqUnder` uses it. -/
theorem qmembersRUnder [Reducibility S] {R T : Sym V (.rel k l)} (hR : QThm S (imp H (symGiven R)))
    (hT : QThm S (imp H (symGiven T))) :
    QThm S (imp H (iff (R =ₖ T) (symAll fun X => symAll fun Y => iff (symHolds X R Y) (symHolds X T Y)))) :=
  have hK := Arg.isKind (S := S) (.rel k l)
  have a : ∀ φ, QThm S (imp (symGiven T) (iff (Arg.app (.rel k l) φ =ₖ T)
      (symAll fun X => symAll fun Y => iff (symHolds X (Arg.app (.rel k l) φ) Y) (symHolds X T Y)))) := fun φ =>
    qgivenImp (G := fun T => iff (Arg.app (.rel k l) φ =ₖ T)
        (symAll fun X => symAll fun Y => iff (symHolds X (Arg.app (.rel k l) φ) Y) (symHolds X T Y)))
      (Kind.ext_iff (Kind.ext_eqR hK _)
        (Kind.ext_all fun _ => Kind.ext_all fun _ => Kind.ext_iff (Kind.ext_const _) (qextHoldsAny _ _)))
      (fun θ => qsym21_43 (hK.red_p φ) (hK.red_p θ)) T
  qimpMpH hT (qsyl hR (qgivenImp
    (G := fun R => imp (symGiven T) (iff (R =ₖ T)
      (symAll fun X => symAll fun Y => iff (symHolds X R Y) (symHolds X T Y))))
    (Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff (Kind.ext_eqL hK _)
      (Kind.ext_all fun _ => Kind.ext_all fun _ => Kind.ext_iff (qextHoldsAny _ _) (Kind.ext_const _)))) a R))
/-- An identity of relations from the pairs between which they hold, under H. Only the counter-models of
    PM/Star50.lean use it. -/
theorem qrelEqUnder [Reducibility S] {R T : Sym V (.rel k l)} (hR : QThm S (imp H (symGiven R)))
    (hT : QThm S (imp H (symGiven T))) (h : ∀ φ θ, QThm S (imp H
      (iff (symHolds (Arg.app k φ) R (Arg.app l θ)) (symHolds (Arg.app k φ) T (Arg.app l θ))))) :
    QThm S (imp H (R =ₖ T)) := qmprIff (q10_11_21 fun φ => q10_11_21 (h φ)) (qmembersRUnder hR hT)
end UnderR

/-- ∸R is given by a predicative function. -/
theorem qgivenRCompl [Reducibility S] (R : Sym V (.rel k l)) : QThm S (symGiven (∸ₖR)) :=
  qgivenRel (qextRCompl R).1 (qextRCompl R).2
/-- ✱23·35 at X and Y that φ! and θ! give. -/
theorem qcomplRAt [Reducibility S] (R : Sym V (.rel k l)) (φ : V k.ty) (θ : V l.ty) :
    QThm S (iff (symHolds (Arg.app k φ) (∸ₖR) (Arg.app l θ)) (.neg (symHolds (Arg.app k φ) R (Arg.app l θ)))) :=
  qsym23_35 R ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)
/-- ✱23·83 from left to right: `R = T . ⊃ . ∸R = ∸T` -/
theorem qsym23_83 [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (imp (R =ₖ T) (∸ₖR =ₖ ∸ₖT)) :=
  qsymEqRH (qgivenRCompl R) (qgivenRCompl T) fun φ θ => qimpIffTransL (qcomplRAt R φ θ) (qimpIffTransR
    (qnegUnder (qextHoldsAny _ _ R T)) (qiffSymm (qcomplRAt T φ θ)))
/-- ✱23·8: `∸∸R = R`, for an R that a predicative function gives. -/
theorem qsym23_8 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) : QThm S (∸ₖ(∸ₖR) =ₖ R) :=
  qsymEqRI (qgivenRCompl _) hR fun φ θ => qiffTrans (qcomplRAt (∸ₖR) φ θ)
    (qiffTrans (qiffNeg (qcomplRAt R φ θ)) (qiffSymm (QL.t4_13 _)))
/-- ✱25·1: Λ̇ ≠ V̇, given something of each of the two kinds. -/
theorem qsym25_1 [Reducibility S] (x : V k.ty) (y : V l.ty) : QThm S ((Λ̇ₖ : Sym V (.rel k l)) ≠ₖ 𝐕̇ₖ) :=
  have gx := (Arg.isKind (S := S) k).red_p x
  have gy := (Arg.isKind (S := S) l).red_p y
  QThm.mp (qsym25_105 gx gy) (QThm.mp (qsyl (qextHoldsAny (Arg.app k x) (Arg.app l y) Λ̇ₖ 𝐕̇ₖ)
    (qsyl (QL.t3_27 _ _) (QThm.mp (qsym25_104 gx gy) (QL.t2_27 _ _)))) (QL.t2_16 _ _))
/-- ✱25·51: `∼∃̇!R . ≡ . R = Λ̇`, for an R that a predicative function gives. -/
theorem qsym25_51 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (iff (.neg (∃̇!ₖ R)) (R =ₖ Λ̇ₖ)) := qiffTrans (q11_25 _) (qsym25_15 hR)
/-- ✱25·55: `∼(R ⪽ T) . ≡ . ∃̇!(R ∸ T)` -/
theorem qsym25_55 [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (iff (.neg (R ⪽ₖ T)) (∃̇!ₖ R ∩̇ₖ ∸ₖT)) :=
  qiffTrans (QThm.mp (q11_5 _) (QL.t3_27 _ _)) (q10_11_281 fun φ => q10_11_281 fun θ => qiffTrans (QL.t4_61 _ _)
    (qiffSymm (qiffTrans (qsym23_33 R (∸ₖT) _ _) (qandCongrR _ (qcomplRAt T φ θ)))))

/-- ✱31·14 as an identity of relations: the converse of P ∩̇ Q is P̆ ∩̇ Q̆. -/
theorem qsym31_14 [Reducibility S] (P Q : Sym V (.rel k l)) : QThm S ((P ∩̇ₖ Q)̆ₖ =ₖ P̆ₖ ∩̇ₖ Q̆ₖ) :=
  qsymEqRI (qkfunConv.1 _) (qgivenRInter _ _) fun _ _ => qiffTrans (qsym31_11 _ _ _) (qiffTrans (qsym23_33 P Q _ _)
    (qiffSymm (qiffTrans (qsym23_33 P̆ₖ Q̆ₖ _ _) (qandIffCongr (qsym31_11 P _ _) (qsym31_11 Q _ _)))))
/-- ✱31·16 likewise: the converse of ∸P is ∸P̆. -/
theorem qsym31_16 [Reducibility S] (P : Sym V (.rel k l)) : QThm S ((∸ₖP)̆ₖ =ₖ ∸ₖ(P̆ₖ)) :=
  qsymEqRI (qkfunConv.1 _) (qgivenRCompl _) fun φ θ => qiffTrans (qsym31_11 _ _ _) (qiffTrans (qcomplRAt P θ φ)
    (qiffSymm (qiffTrans (qcomplRAt P̆ₖ φ θ) (qiffNeg (qsym31_11 P _ _)))))
/-- ✱31·24: `P̆ = Λ̇ . ≡ . P = Λ̇`, for a P that a predicative function gives. -/
theorem qsym31_24 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (iff (P̆ₖ =ₖ Λ̇ₖ) (P =ₖ Λ̇ₖ)) :=
  qiffTrans (qiffSymm (qsym25_15 (qkfunConv.1 P))) (qiffTrans (q11_2 _) (qiffTrans
    (q10_11_271 fun _ => q10_11_271 fun _ => qiffNeg (qsym31_11 P _ _)) (qsym25_15 hP)))
/-- ✱31·4: `P ⪽ Q . ≡ . P̆ ⪽ Q̆` -/
theorem qsym31_4 [Reducibility S] (P Q : Sym V (.rel k l)) : QThm S (iff (P ⪽ₖ Q) (P̆ₖ ⪽ₖ Q̆ₖ)) :=
  qiffTrans (q11_2 _) (q10_11_271 fun _ => q10_11_271 fun _ =>
    qiffSymm (qimpIffCongr (qsym31_11 P _ _) (qsym31_11 Q _ _)))

/-- ✱33·14: `XRY . ⊃ . X ∈ D'R . Y ∈ ᗡ'R`, at X and Y that φ! and θ! give, for the classes. -/
theorem qsym33_14 [Reducibility S] (R : Sym V (.rel k l)) (φ : V k.ty) (θ : V l.ty) :
    QThm S (imp (symHolds (Arg.app k φ) R (Arg.app l θ))
      (QF.and (Arg.app k φ ∈ₖ symDomCls R) (Arg.app l θ ∈ₖ symCdomCls R))) :=
  qcomp (qsyl (q10_24 (fun θ => symHolds (Arg.app k φ) R (Arg.app l θ)) θ) (qiffMpr (qsym33_13 R _)))
    (qsyl (q10_24 (fun φ => symHolds (Arg.app k φ) R (Arg.app l θ)) φ) (qiffMpr (qsym33_131 R _)))
/-- ✱33·18: `D'R = ᗡ'R . ⊃ . D'R = C'R`, for the classes and as a rule. -/
theorem qsym33_18 [Reducibility S] {R : Sym V (.rel k k)} (h : QThm S (symDomCls R =ₖ symCdomCls R)) :
    QThm S (symDomCls R =ₖ symFldCls R) :=
  qsymEqI (qkfunDom.1 R) (qkfunField.1 R) fun φ => qiffSymm (qiffTrans (qsym33_132 R _) (qiffTrans
    (qiffSymm (q10_42 _ _)) (qiffTrans (qorIffCongr (qiffSymm (qsym33_13 R _)) (qiffSymm (qiffTrans
      (QThm.mp h (qextMemCls (Arg.app k φ) _ _)) (qsym33_131 R _)))) (qiffSymm (QL.t4_25 _)))))

/-- ✱34·203 with the identity turned, and with the converse of T̆ put for its description Cnv'T̆. -/
theorem qsym34_203 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) :
    QThm S (R ❘ₖ T̆ₖ̆ₖ =ₖ R ❘ₖ T) :=
  qsymEqRI (qgivenRProd _ _) (qgivenRProd _ _) fun _ _ => qiffTrans (qsym34_1 R T̆ₖ̆ₖ _ _) (qiffTrans
    (q10_11_281 fun _ => qandCongrR _ (qiffTrans (qsym31_11 T̆ₖ _ _) (qsym31_11 T _ _)))
    (qiffSymm (qsym34_1 R T _ _)))
/-- ✱34·54: `XRX . ⊃ . XR²X`, at an X that φ! gives. -/
theorem qsym34_54 [Reducibility S] (R : Sym V (.rel k k)) (φ : V k.ty) :
    QThm S (imp (symHolds (Arg.app k φ) R (Arg.app k φ)) (symHolds (Arg.app k φ) (R ❘ₖ R) (Arg.app k φ))) :=
  qsyl (qiffMp (QL.t4_24 _)) (qsyl (q10_24 (fun η => QF.and (symHolds (Arg.app k φ) R (Arg.app k η))
    (symHolds (Arg.app k η) R (Arg.app k φ))) φ) (qiffMpr (qsym34_1 R R _ _)))

/-- α ↿ R ↾ β is extensional in both its terms. -/
theorem qextLimBoth [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    (∀ Y, Kind.Ext S (Arg.el k) fun X => symLimBoth α R β X Y) ∧ ∀ X, Kind.Ext S (Arg.el l) (symLimBoth α R β X) :=
  ⟨fun Y => Kind.ext_and ((qextLimDom α R).1 Y) (Kind.ext_const _),
    fun X => Kind.ext_and ((qextLimDom α R).2 X) (qextMem β)⟩
/-- A predicative function gives α ↿ R ↾ β, -/
theorem qgivenLimBoth [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (symGiven (symLimBoth α R β)) := qgivenRel (qextLimBoth α R β).1 (qextLimBoth α R β).2
/-- ✱35·102: `X(α ↿ R ↾ β)Y . ≡ . X ∈ α . XRY . Y ∈ β`; for β = α it is ✱36·13. -/
theorem qsym35_102 [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (X : Sym V k)
    (Y : Sym V l) : QThm S (iff (symHolds X (symLimBoth α R β) Y)
      (QF.and (QF.and (X ∈ₖ α) (symHolds X R Y)) (Y ∈ₖ β))) :=
  qsymHoldsAny (qextLimBoth α R β).1 (qextLimBoth α R β).2
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qholdsGiven X R Y)))
/-- ✱35·103: `X(α ↑ β)Y . ≡ . X ∈ α . Y ∈ β` -/
theorem qsym35_103 [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) (X : Sym V k) (Y : Sym V l) :
    QThm S (iff (symHolds X (α ⇡ₖ β) Y) (QF.and (X ∈ₖ α) (Y ∈ₖ β))) :=
  qsymHoldsAny (ψ := α ⇡ₖ β) (fun _ => Kind.ext_and (qextMem α) (Kind.ext_const _))
    (fun _ => Kind.ext_and (Kind.ext_const _) (qextMem β)) (qandMono (qmemGiven X α) (qmemGiven Y β))
/-- ✱35·11: `α ↿ R ↾ β = (α ↿ R) ∩̇ (R ↾ β)` -/
theorem qsym35_11 [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (symLimBoth α R β =ₖ (α ↿ₖ R) ∩̇ₖ (R ↾ₖ β)) :=
  qsymEqRI (qgivenLimBoth α R β) (qgivenRInter _ _) fun _ _ => qiffTrans (qsym35_102 α R β _ _) (qiffSymm
    (qiffTrans (qsym23_33 _ _ _ _) (qiffTrans (qandIffCongr (qsym35_1 α R _ _) (qsym35_101 R β _ _))
      (qiffTrans (qiffSymm (QL.t4_32 _ _ _)) (qandCongrL _ (qiffTrans (QL.t4_32 _ _ _)
        (qandCongrR _ (qiffSymm (QL.t4_24 _)))))))))
/-- ✱35·16, its last member identical with its first: `R ∩̇ α ↿ T = (α ↿ R) ∩̇ T` -/
theorem qsym35_16 [Reducibility S] (α : Sym V (.cls k)) (R T : Sym V (.rel k l)) :
    QThm S (R ∩̇ₖ (α ↿ₖ T) =ₖ (α ↿ₖ R) ∩̇ₖ T) :=
  qsymEqRI (qgivenRInter _ _) (qgivenRInter _ _) fun _ _ => qiffTrans (qsym23_33 _ _ _ _) (qiffTrans
    (qiffTrans (qandCongrR _ (qsym35_1 α T _ _)) (qiffTrans (qiffSymm (QL.t4_32 _ _ _)) (qandCongrL _ (QL.t4_3 _ _))))
    (qiffSymm (qiffTrans (qsym23_33 _ _ _ _) (qandCongrL _ (qsym35_1 α R _ _)))))
/-- ✱35·17, its first member identical with its last: `(R ↾ β) ∩̇ T = R ∩̇ T ↾ β` -/
theorem qsym35_17 [Reducibility S] (R T : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S ((R ↾ₖ β) ∩̇ₖ T =ₖ R ∩̇ₖ (T ↾ₖ β)) :=
  qsymEqRI (qgivenRInter _ _) (qgivenRInter _ _) fun _ _ => qiffTrans (qsym23_33 _ _ _ _) (qiffTrans
    (qiffTrans (qandCongrL _ (qsym35_101 R β _ _)) (qiffTrans (QL.t4_32 _ _ _) (qandCongrR _ (QL.t4_3 _ _))))
    (qiffSymm (qiffTrans (qsym23_33 _ _ _ _) (qandCongrR _ (qsym35_101 T β _ _)))))
/-- ✱35·21, its first member identical with its last: `α ↿ R ↾ β = α ↿ (R ↾ β)` -/
theorem qsym35_21 [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (symLimBoth α R β =ₖ α ↿ₖ (R ↾ₖ β)) :=
  qsymEqRI (qgivenLimBoth α R β) (qgivenLimDom _ _) fun _ _ => qiffTrans (qsym35_102 α R β _ _) (qiffTrans
    (QL.t4_32 _ _ _) (qiffSymm (qiffTrans (qsym35_1 α _ _ _) (qandCongrR _ (qsym35_101 R β _ _)))))
/-- ✱35·23: `T | (R ↾ β) = (T | R) ↾ β` -/
theorem qsym35_23 [Reducibility S] (T : Sym V (.rel k l)) (R : Sym V (.rel l m)) (β : Sym V (.cls m)) :
    QThm S (T ❘ₖ (R ↾ₖ β) =ₖ (T ❘ₖ R) ↾ₖ β) :=
  qsymEqRI (qgivenRProd _ _) (qgivenLimCdom _ _) fun _ _ => qiffTrans (qsym34_1 _ _ _ _) (qiffTrans
    (qiffTrans (q10_11_281 fun _ => qiffTrans (qandCongrR _ (qsym35_101 R β _ _)) (qiffSymm (QL.t4_32 _ _ _)))
      (qex_and_perm _ _)) (qiffSymm (qiffTrans (qsym35_101 _ β _ _) (qandCongrL _ (qsym34_1 T R _ _)))))
/-- ✱35·32: `α ↿ (β ↿ R) = (α ∩ β) ↿ R` -/
theorem qsym35_32 [Reducibility S] (α β : Sym V (.cls k)) (R : Sym V (.rel k l)) :
    QThm S (α ↿ₖ (β ↿ₖ R) =ₖ (α ∩ₖ β) ↿ₖ R) :=
  qsymEqRI (qgivenLimDom _ _) (qgivenLimDom _ _) fun _ _ => qiffTrans (qsym35_1 α _ _ _) (qiffTrans
    (qiffTrans (qandCongrR _ (qsym35_1 β R _ _)) (qiffSymm (QL.t4_32 _ _ _)))
    (qiffSymm (qiffTrans (qsym35_1 _ R _ _) (qandCongrL _ (qsym22_33 α β _)))))
/-- ✱35·354: `(R ↾ α) | T = R | (α ↿ T)` -/
theorem qsym35_354 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (T : Sym V (.rel l m)) :
    QThm S ((R ↾ₖ α) ❘ₖ T =ₖ R ❘ₖ (α ↿ₖ T)) :=
  qsymEqRI (qgivenRProd _ _) (qgivenRProd _ _) fun _ _ => qiffTrans (qsym34_1 _ _ _ _) (qiffTrans
    (q10_11_281 fun _ => qiffTrans (qandCongrL _ (qsym35_101 R α _ _)) (qiffTrans (QL.t4_32 _ _ _)
      (qandCongrR _ (qiffSymm (qsym35_1 α T _ _))))) (qiffSymm (qsym34_1 _ _ _ _)))
/-- ✱35·26, its first link: `(α ↿ R) | (T ↾ β) = α ↿ (R | T) ↾ β` -/
theorem qsym35_26 [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (T : Sym V (.rel l m))
    (β : Sym V (.cls m)) : QThm S ((α ↿ₖ R) ❘ₖ (T ↾ₖ β) =ₖ symLimBoth α (R ❘ₖ T) β) :=
  qsymEqRI (qgivenRProd _ _) (qgivenLimBoth _ _ _) fun _ _ => qiffTrans (qsym34_1 _ _ _ _) (qiffTrans
    (qiffTrans (q10_11_281 fun _ => qiffTrans (qandIffCongr (qsym35_1 α R _ _) (qsym35_101 T β _ _))
        (qiffTrans (qiffSymm (QL.t4_32 _ _ _)) (qandCongrL _ (QL.t4_32 _ _ _))))
      (qiffTrans (qex_and_perm _ _) (qandCongrL _ (q10_35 _ _))))
    (qiffSymm (qiffTrans (qsym35_102 α _ β _ _) (qandCongrL _ (qandCongrR _ (qsym34_1 R T _ _))))))
/-- ✱35·451: `D'R ⊂ α . ⊃ . α ↿ R = R`, for an R that a predicative function gives. -/
theorem qsym35_451 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k)) :
    QThm S (imp (symDomCls R ⊂ₖ α) (α ↿ₖ R =ₖ R)) :=
  qsymEqRH (qgivenLimDom α R) hR fun φ θ => qimpIffTransL (qiffTrans (qsym35_1 α R _ _) (QL.t4_3 _ _))
    (qimpIffSymm (qsymDomIn R α φ θ))
/-- ✱35·51 as an identity of relations: the converse of α ↿ R is R̆ ↾ α. -/
theorem qsym35_51 [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) :
    QThm S ((α ↿ₖ R)̆ₖ =ₖ R̆ₖ ↾ₖ α) :=
  qsymEqRI (qkfunConv.1 _) (qgivenLimCdom _ _) fun _ _ => qiffTrans (qsym31_11 _ _ _) (qiffTrans (qsym35_1 α R _ _)
    (qiffTrans (QL.t4_3 _ _) (qiffSymm (qiffTrans (qsym35_101 _ α _ _) (qandCongrL _ (qsym31_11 R _ _))))))
/-- ✱35·61 for the classes: `D'(α ↿ R) = α ∩ D'R` -/
theorem qsym35_61 [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) :
    QThm S (symDomCls (α ↿ₖ R) =ₖ α ∩ₖ symDomCls R) :=
  qsymEqI (qkfunDom.1 _) (qgivenInter _ _) fun _ => qiffTrans (qsym33_13 _ _) (qiffTrans
    (qiffTrans (q10_11_281 fun _ => qsym35_1 α R _ _) (q10_35 _ _))
    (qiffSymm (qiffTrans (qsym22_33 _ _ _) (qandCongrR _ (qsym33_13 R _)))))
/-- ✱35·64 for the classes: `ᗡ'(R ↾ β) = β ∩ ᗡ'R` -/
theorem qsym35_64 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (symCdomCls (R ↾ₖ β) =ₖ β ∩ₖ symCdomCls R) :=
  qsymEqI (qkfunCdom.1 _) (qgivenInter _ _) fun _ => qiffTrans (qsym33_131 _ _) (qiffTrans
    (qiffTrans (q10_11_281 fun _ => qiffTrans (qsym35_101 R β _ _) (QL.t4_3 _ _)) (q10_35 _ _))
    (qiffSymm (qiffTrans (qsym22_33 _ _ _) (qandCongrR _ (qsym33_131 R _)))))

/-! ## Descriptions -/

section Descriptions
variable {H : QF V} {Φ Φ' : Sym V k → QF V}
/-- G(ιX)(ΦX) . ≡ . G'(ιX)(ΦX) from GX . ≡ . G'X for each X that a predicative function gives. -/
theorem qdescIff {G G' : Sym V k → QF V} (Φ : Sym V k → QF V)
    (h : ∀ φ, QThm S (iff (G (Arg.app k φ)) (G' (Arg.app k φ)))) : QThm S (iff (symDesc Φ G) (symDesc Φ G')) :=
  q10_11_281 fun φ => qandCongrR _ (h φ)
/-- `ΦX . ≡_X . X = Y` under H gives, under H, `G(ιX)(ΦX) . ≡ . GY`, for an extensional G, if H implies that a
    predicative function gives Y. -/
theorem qdescPutUnder [Reducibility S] {G : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G) {Y : Sym V k}
    (hY : QThm S (imp H (symGiven Y))) (h : ∀ χ, QThm S (imp H (iff (Φ (Arg.app k χ)) (Arg.app k χ =ₖ Y)))) :
    QThm S (imp H (iff (symDesc Φ G) (G Y))) :=
  qimpMpH (q10_11_21 h) (qsyl hY (qgivenImp
    (G := fun Y => imp (symAll fun X => iff (Φ X) (X =ₖ Y)) (iff (symDesc Φ G) (G Y)))
    (Kind.ext_imp (Kind.ext_all fun _ => Kind.ext_iff (Kind.ext_const _) (Kind.ext_eqR (Arg.isKind k) _))
      (Kind.ext_iff (Kind.ext_const _) hG)) (fun θ => (Arg.isKind k).descUnder hG θ) Y))
/-- ✱14·202, its last member equivalent to its first: `Y = (ιX)(ΦX) . ≡ : ΦX . ≡_X . X = Y`, if H implies that a
    predicative function gives Y. -/
theorem qsym14_202Under [Reducibility S] (Φ : Sym V k → QF V) {Y : Sym V k} (hY : QThm S (imp H (symGiven Y))) :
    QThm S (imp H (iff (symDesc Φ fun X => Y =ₖ X) (symAll fun X => iff (Φ X) (X =ₖ Y)))) :=
  qsyl hY (qgivenImp (G := fun Y => iff (symDesc Φ fun X => Y =ₖ X) (symAll fun X => iff (Φ X) (X =ₖ Y)))
    (Kind.ext_iff (qextEqDesc Φ) (Kind.ext_all fun _ => Kind.ext_iff (Kind.ext_const _)
      (Kind.ext_eqR (Arg.isKind k) _))) (fun θ => (Arg.isKind k).descEq Φ ((Arg.isKind k).red_p θ)) Y)
/-- The same at a Y that θ! gives. -/
theorem qsym14_202At [Reducibility S] (Φ : Sym V k → QF V) (θ : V k.ty) :
    QThm S (iff (symDesc Φ fun X => Arg.app k θ =ₖ X) (symAll fun X => iff (Φ X) (X =ₖ Arg.app k θ))) :=
  (Arg.isKind k).descEq Φ ((Arg.isKind k).red_p θ)
/-- ✱14·204 with the identity turned: `E!(ιX)(ΦX) . ≡ . (∃Y) . Y = (ιX)(ΦX)` -/
theorem qsym14_204 [Reducibility S] (Φ : Sym V k → QF V) :
    QThm S (iff (symE Φ) (symEx fun Y => symDesc Φ fun X => Y =ₖ X)) :=
  q10_11_281 fun θ => qiffSymm (qsym14_202At Φ θ)
/-- Two descriptions with `Y = (ιX)(ΦX) . ≡_Y . Y = (ιX)(Φ'X)` enter into the same propositions: `G(ιX)(ΦX) . ≡ .
    G(ιX)(Φ'X)`, for any G (✱14·205 for both). -/
theorem qdescSame [Reducibility S] (G : Sym V k → QF V)
    (h : ∀ θ, QThm S (iff (symDesc Φ fun X => Arg.app k θ =ₖ X) (symDesc Φ' fun X => Arg.app k θ =ₖ X))) :
    QThm S (iff (symDesc Φ G) (symDesc Φ' G)) :=
  q10_11_281 fun θ => qandCongrL _ (qiffTrans (qiffSymm (qsym14_202At Φ θ)) (qiffTrans (h θ) (qsym14_202At Φ' θ)))
/-- If so, `(ιX)(ΦX) = (ιX)(Φ'X) . ≡ . E!(ιX)(Φ'X)`. -/
theorem qdescSameEq [Reducibility S]
    (h : ∀ θ, QThm S (iff (symDesc Φ fun X => Arg.app k θ =ₖ X) (symDesc Φ' fun X => Arg.app k θ =ₖ X))) :
    QThm S (iff (symDesc Φ fun X => symDesc Φ' fun Y => X =ₖ Y) (symE Φ')) :=
  qiffI Kind.descEqEx2 (q10_11_28 fun θ => qcomp
    (qiffMpr (qiffTrans (qiffSymm (qsym14_202At Φ θ)) (qiffTrans (h θ) (qsym14_202At Φ' θ))))
        (qiffMpr (qsym14_202At Φ' θ)))
/-- ✱14·203: `E!(ιX)(ΦX) . ≡ : (∃X) . ΦX : ΦX . ΦY . ⊃_{X,Y} . X = Y`, for an extensional Φ. -/
theorem qsym14_203 [Reducibility S] (hΦ : Kind.Ext S (Arg.el k) Φ) :
    QThm S (iff (symE Φ) (QF.and (symEx Φ) (symAll fun X => symAll fun Y => imp (QF.and (Φ X) (Φ Y)) (X =ₖ Y)))) :=
  have hK := Arg.isKind (S := S) k
  qiffI (qcomp hK.exOf (q10_11_21 fun χ => q10_11_21 fun θ => hK.uniq χ θ))
    (qsyl (QL.t3_22 _ _) (qexR fun θ => qsyl (qcomp
        (qsyl (QL.t3_26 _ _) (q10_11_27 fun χ => q10_1 (fun θ => imp (QF.and (Φ (Arg.app k χ)) (Φ (Arg.app k θ)))
          (Arg.app k χ =ₖ Arg.app k θ)) θ)) (QL.t3_27 _ _))
      (qsyl (q10_11_21 fun χ => qcomp
          (qimpMpH (QL.t3_27 _ _) (qsyl (qsyl (QL.t3_26 _ _) (q10_1 (fun χ => imp (QF.and (Φ (Arg.app k χ))
            (Φ (Arg.app k θ))) (Arg.app k χ =ₖ Arg.app k θ)) χ)) (qsyl (QL.t3_3 _ _ _) (QL.t2_04 _ _ _))))
          (qsyl (QL.t3_27 _ _) (QThm.mp (qsyl (hΦ (Arg.app k χ) (Arg.app k θ)) (QL.t3_27 _ _)) (QL.t2_04 _ _ _))))
        (q10_24 (fun θ => .all fun χ => iff (Φ (Arg.app k χ)) (Arg.app k χ =ₖ Arg.app k θ)) θ))))
/-- ✱14·122, the second member equivalent to the first: `ΦX . ≡_X . X = Y : ≡ : ΦX . ⊃_X . X = Y : ΦY`, for an
    extensional Φ, if H implies that a predicative function gives Y; -/
theorem qsym14_122Under [Reducibility S] (hΦ : Kind.Ext S (Arg.el k) Φ) {Y : Sym V k}
    (hY : QThm S (imp H (symGiven Y))) :
    QThm S (imp H (iff (symAll fun X => iff (Φ X) (X =ₖ Y)) (QF.and (symAll fun X => imp (Φ X) (X =ₖ Y)) (Φ Y)))) :=
  qimpIffTransL (q10_22 _ _) (Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (qsym13_191Under hΦ hY))
/-- and `: ≡ : ΦX . ⊃_X . X = Y : (∃X) . ΦX`. -/
theorem qsym14_122ExUnder (hΦ : Kind.Ext S (Arg.el k) Φ) {Y : Sym V k}
    (hY : QThm S (imp H (symGiven Y))) :
    QThm S (imp H (iff (QF.and (symAll fun X => imp (Φ X) (X =ₖ Y)) (Φ Y))
      (QF.and (symAll fun X => imp (Φ X) (X =ₖ Y)) (symEx Φ)))) :=
  qiffUnder (qsyl (qexUnder hΦ hY) (qsyl (QL.t3_45 _ _ _) (qiffMp (qimpIffCongr (QL.t4_3 _ _) (QL.t4_3 _ _)))))
      (qput (qcomp (QL.t3_26 _ _) (qexR fun θ => qimpMpH (QL.t3_27 _ _)
    (qimpMpH (qimpMpH (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (q10_1 (fun X => imp (Φ (Arg.app k X)) (Arg.app k X =ₖ Y))
        θ)))
      (qput (qsyl (hΦ (Arg.app k θ) Y) (QL.t3_26 _ _)))))))
end Descriptions

/-! ## ✱30 and ✱37 -/

/-- A relation that belongs to F belongs to a function whose values are identical with those of F. -/
theorem KRel.congr [Reducibility S] {R : Sym V (.rel m l)} {F G : Sym V l → Sym V m} (h : KRel S R F)
    (hG : KFun S G) (e : ∀ Y, QThm S (F Y =ₖ G Y)) : KRel S R G :=
  ⟨hG, fun φ θ => qiffTrans (h.2 φ θ) (QThm.mp (e _) ((Arg.isKind m).congrR _ _ _))⟩
/-- The identity of relations in ✱30·41, which goes there from left to right, for relations that belong to functions. If
    predicative functions give R and T, and the functions to which R and T belong have identical values at every argument
    that a predicative function gives, then R = T. -/
theorem KRel.eqOf [Reducibility S] {R T : Sym V (.rel m l)} {F G : Sym V l → Sym V m} (hR : KRel S R F)
    (hT : KRel S T G) (gR : QThm S (symGiven R)) (gT : QThm S (symGiven T))
    (e : ∀ θ, QThm S (F (Arg.app l θ) =ₖ G (Arg.app l θ))) : QThm S (R =ₖ T) :=
  qsymEqRI gR gT fun φ θ => qiffTrans (hR.2 φ θ) (qiffTrans (QThm.mp (e θ) ((Arg.isKind m).congrR _ _ _))
    (qiffSymm (hT.2 φ θ)))
/-- ✱37·28, its first factor, for the class: `R''V = D'R` -/
theorem qsym37_28 [Reducibility S] (R : Sym V (.rel k l)) : QThm S (R ʻʻₖ 𝐕ₖ =ₖ symDomCls R) :=
  qsymEqI (qsymGivenImg R _) (qkfunDom.1 R) fun _ => qiffTrans (qsym37_1 R 𝐕ₖ _) (qiffTrans
    (q10_11_281 fun θ => qiffTrans (QL.t4_3 _ _)
      (qiffSymm (QThm.mp (qsym24_104 ((Arg.isKind l).red_p θ)) (QL.t4_73 _ _)))) (qiffSymm (qsym33_13 R _)))
/-- ✱37·412: `(R ↾ α)''β = R''(α ∩ β)` -/
theorem qsym37_412 [Reducibility S] (R : Sym V (.rel k l)) (α β : Sym V (.cls l)) :
    QThm S ((R ↾ₖ α) ʻʻₖ β =ₖ R ʻʻₖ (α ∩ₖ β)) :=
  qsymEqI (qsymGivenImg _ _) (qsymGivenImg _ _) fun _ => qiffTrans (qsym37_1 _ β _) (qiffTrans
    (q10_11_281 fun _ => qiffTrans (qandCongrR _ (qiffTrans (qsym35_101 R α _ _) (QL.t4_3 _ _)))
      (qiffTrans (qiffSymm (QL.t4_32 _ _ _)) (qandCongrL _ (qiffTrans (QL.t4_3 _ _) (qiffSymm (qsym22_33 α β _))))))
    (qiffSymm (qsym37_1 R _ _)))
/-- ✱37·69: `Y ∈ β . ⊃_Y . R'Y = T'Y : ⊃ . R''β = T''β` -/
theorem qsym37_69 [Reducibility S] (R T : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (imp (symAll fun Y => imp (Y ∈ₖ β) (symDesc (R ʻₖ Y) fun U => symDesc (T ʻₖ Y) fun W => U =ₖ W))
      (R ʻʻₖ β =ₖ T ʻʻₖ β)) :=
  qsymEqH (qsymGivenImg R β) (qsymGivenImg T β) fun φ => qimpIffTransL (qsym37_1 R β _) (qimpIffTransR
    (Kind.qimpEx fun θ => qsyl (qsyl (q10_1 (fun θ => imp (Arg.app l θ ∈ₖ β) (symDesc (R ʻₖ Arg.app l θ) fun U =>
        symDesc (T ʻₖ Arg.app l θ) fun W => U =ₖ W)) θ) (QThm.mp ((Arg.isKind k).descEqGives φ) (QL.t2_05 _ _ _)))
      (qiffMp (QL.t5_32 _ _ _))) (qiffSymm (qsym37_1 T β _)))
/-- ✱37·66: `E!!R''β . ⊃ : κ ⊂ R''β . ≡ . (∃γ) . γ ⊂ β . κ = R''γ`, for a κ that a predicative function gives, as a
    rule. -/
theorem qsym37_66 [Reducibility S] {R : Sym V (.rel k l)} {β : Sym V (.cls l)} (h : QThm S (E‼ₖ R ʻʻ β))
    {κ : Sym V (.cls k)} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (κ ⊂ₖ R ʻʻₖ β) (symEx fun γ => QF.and (γ ⊂ₖ β) (κ =ₖ R ʻʻₖ γ))) :=
  have hK := Arg.isKind (S := S) (.cls k)
  have a : ∀ φ, QThm S (imp (Arg.app (.cls k) φ ⊂ₖ R ʻʻₖ β)
      (symEx fun γ => QF.and (γ ⊂ₖ β) (Arg.app (.cls k) φ =ₖ R ʻʻₖ γ))) := fun φ =>
    qsyl (QThm.mp h (QThm.mp (Kind.s37_65 (Arg.isKind k) (Arg.isCls k) (Arg.isKind l) (Arg.isCls l) (Arg.isRel k l)
        (Arg.isRel l k) R β (Kind.ext_app (Arg.isKind k) φ)) (QL.t3_3 _ _ _)))    -- ✱37·65, γ being R̆''κ ∩ β
      (qsyl (qcomp (qput (q10_11 fun _ => qsyl (qiffMp (qsym22_33 _ β _)) (QL.t3_27 _ _))) (QL.t2_08 _))
        (Kind.ex_at (G := fun γ => QF.and (γ ⊂ₖ β) (Arg.app (.cls k) φ =ₖ R ʻʻₖ γ)) (Kind.ext_and (qextSubL β)
          ((qmapImg R).ext (Kind.ext_eqR hK _))) (qgivenInter _ β)))
  have b : ∀ φ, QThm S (imp (symEx fun γ => QF.and (γ ⊂ₖ β) (Arg.app (.cls k) φ =ₖ R ʻʻₖ γ))
      (Arg.app (.cls k) φ ⊂ₖ R ʻʻₖ β)) := fun _ => QThm.mp (q10_11 fun θ => qmprIff (qsyl (QL.t3_26 _ _)
        (q10_11_21 fun χ => qsyl (q10_11_27 fun _ => QL.t3_45 _ _ _)
          (qsyl (q10_28 (fun η => QF.and (Arg.app l η ∈ₖ Arg.app (.cls l) θ) (symHolds (Arg.app k χ) R (Arg.app l η)))
              (fun η => QF.and (Arg.app l η ∈ₖ β) (symHolds (Arg.app k χ) R (Arg.app l η))))
            (qiffMpr (qimpIffCongr (qsym37_1 R _ (Arg.app k χ)) (qsym37_1 R β (Arg.app k χ)))))))
      (qsyl (QL.t3_27 _ _) (qextSubL (R ʻʻₖ β) _ _))) (qiffMp (q10_23 _ _))
  QThm.mp hκ (qgivenImp (G := fun κ => iff (κ ⊂ₖ R ʻʻₖ β) (symEx fun γ => QF.and (γ ⊂ₖ β) (κ =ₖ R ʻʻₖ γ)))
    (Kind.ext_iff (qextSubL _) (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (Kind.ext_eqL hK _)))
    (fun φ => qiffI (a φ) (b φ)) κ)
end PM

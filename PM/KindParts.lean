import PM.Star56
/-!
  Relations of the form κ̂α̂{κ = β̂A(β, α)}, for ✱60 and ✱61, and the propositions of ✱22 to ✱25 that those chapters use
  and the earlier files do not have.

  Cl, Cl ex, Rl and Rl ex (✱60·01·02, ✱61·01·02) are four such relations: A(β, α) is β ⊂ α, β ⊂ α . ∃!β, R ⪽ P and
  R ⪽ P . ∃̇!R. PM leaves out the proofs of ✱61 as "exactly analogous to those in ✱60" (p. 412). Here what is common is
  proved once, for any A that is extensional in β and in α and for any relation that belongs to β̂A(β, α) as a function
  of α (`KRel`, PM/KindProducts.lean); a lemma that needs more of A has it as a hypothesis, so that a proof in ✱60 or
  ✱61 brings the propositions on ⊂ or ⪽ that it uses and no others. β and α are of one kind, a class or a relation.

  The lemmas are named after what is said of the parts β of α: `KRel.partMem` is ✱60·2, `KRel.partEq` ✱60·55, and so on,
  each for an A with the properties that the lemma asks for. Numbered propositions for things of any kind: ✱22·43,
  ✱22·68, ✱22·72, ✱23·43, ✱25·56, ✱25·11 (`qrsubUniv`, for a real R), ✱14·34 with its factors exchanged (`qdescAnd`) and
  ✱55·134 for the relation that x ↓ y is (`qexPairAny`). κ ∩ Rel = κ, for a κ that a predicative function gives, is to
  ✱21·4 what `qinterCls` is to ✱20·4.

  Three conditions on a letter are kept apart. "Any α" is any Lean function of the type. "A predicative function gives
  α" is `symGiven α`: α is identical with what some φ! gives. A value of the apparent variable α is what some φ! gives
  (`Arg.app`); over these PM's (α) and (∃α) run.

  The rest is on descriptions: three of them read at once (`KIs.at3`), a factor brought into the scope (`qdescAnd`), and
  A'(ι'x ∪ ι'y), A'(x ↓ y) and A'(x ↓ y ⊍ z ↓ w) with the inner descriptions in the scope of ✱30·02 (`KRel.viaUnion`,
  `KRel.viaCouple`, `KRel.viaCouples`). No sign of the system, no rule and no primitive is added.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {j k l m : Arg}
/-- The class β̂A(β, α), as a function of α. -/
@[reducible] def symParts (A : Sym V j → Sym V j → QF V) : Sym V j → Sym V (.cls j) := fun α β => A β α
/-- The condition of the description A'(ι'x ∪ ι'y), in which ι'x and ι'y have the scope of ✱30·02. -/
@[reducible] def symFnUnion (A : Sym V (.rel m (.cls k))) (x y : Sym V k) : Sym V m → QF V := fun X =>
  symDesc (symFn symIota x) fun β => symDesc (symFn symIota y) fun γ => symHolds X A (symUnion β γ)
/-- The condition of the description A'(x ↓ y ⊍ z ↓ w), in which the two couples have the scope of ✱30·02. -/
@[reducible] def symFnCouples (A : Sym V (.rel m (.rel k l))) (x : Sym V k) (y : Sym V l) (z : Sym V k)
    (w : Sym V l) : Sym V m → QF V := fun X =>
  symCouple x y fun P => symCouple z w fun Q => symHolds X A (symRUnion P Q)
end QF

variable {V : Ty → Type} {S : Sys V} {j k l m : Arg}

/-! ## ✱22 to ✱25 for things of any kind -/

/-- ✱22·43: `α ∩ β ⊂ α` -/
theorem qsym22_43 [Reducibility S] (α β : Sym V (.cls k)) : QThm S (α ∩ₖ β ⊂ₖ α) :=
  q10_11 fun φ => qsyl (qiffMp (qsym22_33 α β (Arg.app k φ))) (QL.t3_26 _ _)
/-- ✱22·68: `(α ∩ β) ∪ (α ∩ γ) = α ∩ (β ∪ γ)` -/
theorem qsym22_68 [Reducibility S] (α β γ : Sym V (.cls k)) :
    QThm S ((α ∩ₖ β) ∪ₖ (α ∩ₖ γ) =ₖ α ∩ₖ (β ∪ₖ γ)) :=
  qsymEqI (qgivenUnion _ _) (qgivenInter _ _) fun φ =>
    let x := Arg.app (V := V) k φ
    qiffTrans (qsym22_34 _ _ x) (qiffTrans (qorIffCongr (qsym22_33 α β x) (qsym22_33 α γ x))
      (qiffTrans (qiffSymm (QL.t4_4 _ _ _)) (qiffSymm (qiffTrans (qsym22_33 _ _ x)
        (qandCongrR _ (qsym22_34 β γ x))))))
/-- ✱22·72: `α ⊂ γ . β ⊂ δ . ⊃ . α ∪ β ⊂ γ ∪ δ` -/
theorem qsym22_72 [Reducibility S] (α β γ δ : Sym V (.cls k)) :
    QThm S (imp (QF.and (α ⊂ₖ γ) (β ⊂ₖ δ)) (α ∪ₖ β ⊂ₖ γ ∪ₖ δ)) :=
  q10_11_21 fun φ => qsyl (qandMono (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ α) (Arg.app k φ ∈ₖ γ)) φ)
      (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ β) (Arg.app k φ ∈ₖ δ)) φ)) (qsyl (QL.t3_48 _ _ _ _)
    (qimpCongr (qiffMp (qsym22_34 α β _)) (qiffMpr (qsym22_34 γ δ _))))
/-- ✱23·43: `R ∩̇ T ⪽ R` -/
theorem qsym23_43 [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (R ∩̇ₖ T ⪽ₖ R) :=
  q10_11 fun φ => q10_11 fun θ => qsyl (qiffMp (qsym23_33 R T (Arg.app k φ) (Arg.app l θ))) (QL.t3_26 _ _)
/-- ✱25·56: `∃̇!(R ⊍ T) . ≡ : ∃̇!R . ∨ . ∃̇!T` -/
theorem qsym25_56 [Reducibility S] (R T : Sym V (.rel k l)) :
    QThm S (iff (∃̇!ₖ R ⊍ₖ T) (.or (∃̇!ₖ R) (∃̇!ₖ T))) :=
  qiffTrans (q10_11_281 fun _ => qiffTrans (q10_11_281 fun _ => qsym23_34 R T _ _) (qiffSymm (q10_42 _ _)))
    (qiffSymm (q10_42 _ _))
/-- If a predicative function gives λ, then λ ∩ Rel = λ, as `qinterCls` for Cls, by ✱21·4. -/
theorem qinterRel [Reducibility S] {lam : Sym V (.cls (.rel k l))} (h : QThm S (symGiven lam)) :
    QThm S (lam ∩ₖ 𝐑𝐞𝐥ₖ =ₖ lam) :=
  qsymEqI (qgivenInter _ _) h fun φ => qiffTrans (qsym22_33 _ _ _) (qiffSymm (QThm.mp
    (QThm.mp ((Arg.isKind (.rel k l)).red_p φ) (qiffMpr (qsym21_4 _))) (QL.t4_73 _ _)))
/-- A predicative function gives Cls, -/
theorem qgivenCls [Reducibility S] : QThm S (symGiven (𝐂𝐥𝐬ₖ : Sym V (.cls (.cls k)))) := Arg.given_of_ext qextGiven
/-- and Rel. -/
theorem qgivenRelCls [Reducibility S] : QThm S (symGiven (𝐑𝐞𝐥ₖ : Sym V (.cls (.rel k l)))) :=
  Arg.given_of_ext qextGiven
/-- `X ∈ α . ⊃ . ∃!α`, for any X and α. -/
theorem qexOfMem [Reducibility S] (X : Sym V k) (α : Sym V (.cls k)) : QThm S (imp (X ∈ₖ α) (∃!ₖ α)) :=
  qimpMpH (QL.t2_08 _) (qexUnder (qextMem α) (qmemGiven X α))
/-- X is a member of the sum of the four classes Û(U = Y), Û(U = Z), Û(U = W) and Û(U = T) if and only if it is
    identical with Y, Z, W or T. -/
theorem qmemFour [Reducibility S] (X Y Z W T : Sym V k) :
    QThm S (iff (X ∈ₖ symUnit Y ∪ₖ symUnit Z ∪ₖ symUnit W ∪ₖ symUnit T)
      (.or (.or (.or (X =ₖ Y) (X =ₖ Z)) (X =ₖ W)) (X =ₖ T))) :=
  qiffTrans (qsym22_34 _ _ X) (qorIffCongr (qiffTrans (qsym22_34 _ _ X)
    (qorIffCongr (qmemCouple X _ _) (qmemUnit X _))) (qmemUnit X _))
/-- The relation ŷ(y = x) ↑ ẑ(z = y) is not empty, for x and y that predicative functions give (✱55·134). -/
theorem qexPairAny [Reducibility S] {x : Sym V k} {y : Sym V l} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (∃̇!ₖ symPair x y) :=
  QThm.mp (QThm.mp (qandI ((Arg.isKind k).reflX hx) ((Arg.isKind l).reflX hy)) (qiffMpr (qpairAt x x y y)))
    (qexHolds _ x y)

/-! ## Descriptions -/

/-- If F and G preserve identity, FY = GY is extensional in Y. -/
theorem KMap.extEq [Reducibility S] {F G : Sym V l → Sym V m} (hF : KMap S F) (hG : KMap S G) :
    Kind.Ext S (Arg.el l) fun Y => F Y =ₖ G Y := fun Y Y' =>
  qimpIffTrans (qsyl (hF Y Y') ((Arg.isKind m).congrL _ _ (G Y))) (qsyl (hG Y Y') ((Arg.isKind m).congrR _ _ (F Y')))
/-- ✱14·34 for a description of any kind, with p as the second factor on both sides: `G(ιX)(ΦX) . p . ≡ . [(ιX)(ΦX)] :
    G(ιX)(ΦX) . p`, for any G and p. -/
theorem qdescAnd (Φ G : Sym V k → QF V) (p : QF V) :
    QThm S (iff (QF.and (symDesc Φ G) p) (symDesc Φ fun X => QF.and (G X) p)) :=
  qiffTrans (qiffSymm (qex_and_perm _ _)) (q10_11_281 fun _ => QL.t4_32 _ _ _)
/-- G of three descriptions is G(X, Y, Z), if X, Y and Z are their known terms, for a G extensional in each argument;
    the description written first has the largest scope. -/
theorem KIs.at3 [Reducibility S] {Φ : Sym V k → QF V} {Ψ : Sym V l → QF V} {Χ : Sym V m → QF V} {X : Sym V k}
    {Y : Sym V l} {Z : Sym V m} (h : KIs S Φ X) (h' : KIs S Ψ Y) (h'' : KIs S Χ Z)
    {G : Sym V k → Sym V l → Sym V m → QF V} (h1 : ∀ Y Z, Kind.Ext S (Arg.el k) fun X => G X Y Z)
    (h2 : ∀ X Z, Kind.Ext S (Arg.el l) fun Y => G X Y Z) (h3 : ∀ X Y, Kind.Ext S (Arg.el m) (G X Y)) :
    QThm S (iff (symDesc Φ fun X => symDesc Ψ fun Y => symDesc Χ (G X Y)) (G X Y Z)) :=
  qiffTrans (h.at (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => h1 _ _)) (h'.at2 h'' (h2 X) (h3 X))
/-- A'(ι'x ∪ ι'y) = F{ŷ(y = x) ∪ ẑ(z = y)}, if A belongs to F and predicative functions give x and y. -/
theorem KRel.viaUnion [Reducibility S] {A : Sym V (.rel m (.cls k))} {F : Sym V (.cls k) → Sym V m} (h : KRel S A F)
    {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    KIs S (symFnUnion A x y) (F (symUnit x ∪ₖ symUnit y)) :=
  (Arg.isKind m).descIs (h.1.1 _) fun χ => qiffTrans (qiotaUnion hx hy (qextHoldsR A (Arg.app m χ)))
    (h.val (Arg.app m χ) (qgivenUnion _ _))
/-- A'(x ↓ y) = F{ŷ(y = x) ↑ ẑ(z = y)}, if A belongs to F and predicative functions give x and y. -/
theorem KRel.viaCouple [Reducibility S] {A : Sym V (.rel m (.rel k l))} {F : Sym V (.rel k l) → Sym V m}
    (h : KRel S A F) {x : Sym V k} {y : Sym V l} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    KIs S (symFnCouple A x y) (F (symPair x y)) :=
  (Arg.isKind m).descIs (h.1.1 _) fun χ => qiffTrans (qcouple hx hy (qextHoldsR A (Arg.app m χ)))
    (h.val (Arg.app m χ) (qgivenPair x y))
/-- A'(x ↓ y ⊍ z ↓ w) is F of the sum of the two relations, if A belongs to F and predicative functions give the four
    letters. -/
theorem KRel.viaCouples [Reducibility S] {A : Sym V (.rel m (.rel k l))} {F : Sym V (.rel k l) → Sym V m}
    (h : KRel S A F) {x z : Sym V k} {y w : Sym V l} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
    (hz : QThm S (symGiven z)) (hw : QThm S (symGiven w)) :
    KIs S (symFnCouples A x y z w) (F (symPair x y ⊍ₖ symPair z w)) :=
  (Arg.isKind m).descIs (h.1.1 _) fun χ => qiffTrans (qcouple2 hx hy hz hw
      (fun Q => (qmapRUnionL Q).ext (qextHoldsR A (Arg.app m χ)))
      fun P => (qmapRUnionR P).ext (qextHoldsR A (Arg.app m χ)))
    (h.val (Arg.app m χ) (qgivenRUnion _ _))

/-! ## Relations of the form κ̂α̂{κ = β̂A(β, α)} -/

/-- If A(β, α) is extensional in β and in α, then κ̂α̂{κ = β̂A(β, α)} belongs to β̂A(β, α) as a function of α. -/
theorem qrelPart [Reducibility S] {A : Sym V j → Sym V j → QF V} (h1 : ∀ α, Kind.Ext S (Arg.el j) fun β => A β α)
    (h2 : ∀ β, Kind.Ext S (Arg.el j) (A β)) : KRel S (fun κ α => symEq κ (symParts A α)) (symParts A) :=
  (KFun.ofCls h1 h2).toRel

section Part
variable {A : Sym V j → Sym V j → QF V} {R : Sym V (.rel (.cls j) j)}
/-! In this section R belongs to β̂A(β, α) as a function of α. -/
/-- β ∈ β̂A(β, α) . ≡ . A(β, α), for a value of the apparent variable β and any α. -/
theorem KRel.partAt [Reducibility S] (h : KRel S R (symParts A)) (α : Sym V j) (φ : V j.ty) :
    QThm S (iff (Arg.app j φ ∈ₖ symParts A α) (A (Arg.app j φ) α)) := QThm.mp (h.1.1 α) (qmemRed (symParts A α) φ)
/-- β ∈ R'α asserts that predicative functions give β and α. -/
theorem KRel.partGiven [Reducibility S] (h : KRel S R (symParts A)) (α β : Sym V j) :
    QThm S (QF.imp (symDesc (R ʻₖ α) fun κ => β ∈ₖ κ) (QF.and (symGiven β) (symGiven α))) :=
  qcomp (qdescOut _ fun _ => qmemGiven β _) (qsyl (Kind.descE _) (qiffMp (h.existsIff α)))

variable (h1 : ∀ α, Kind.Ext S (Arg.el j) fun β => A β α) (h : KRel S R (symParts A))
include h1 h
/-- For an A extensional in β: `β ∈ R'α . ≡ . A(β, α)` under H, if H implies that predicative functions give α and β.
    -/
theorem KRel.partUnder [Reducibility S] {H : QF V} {α β : Sym V j} (hα : QThm S (QF.imp H (symGiven α)))
    (hβ : QThm S (QF.imp H (symGiven β))) :
    QThm S (QF.imp H (iff (symDesc (R ʻₖ α) fun κ => β ∈ₖ κ) (A β α))) :=
  qimpIffTrans (h.atUnder hα (qextMemCls β)) (qsyl hβ (qgivenImp (G := fun β => iff (β ∈ₖ symParts A α) (A β α))
    (Kind.ext_iff (qextMem _) (h1 α)) (fun φ => h.partAt α φ) β))
/-- For an A extensional in β: `β ∈ R'α . ≡ . A(β, α)`, for α and β that predicative functions give (✱60·2). -/
theorem KRel.partMem [Reducibility S] {α β : Sym V j} (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β)) :
    QThm S (iff (symDesc (R ʻₖ α) fun κ => β ∈ₖ κ) (A β α)) := QThm.mp hα (h.partUnder h1 (QL.t2_08 _) (qput hβ))
/-- For an A extensional in β: `β ∈ R'α . ⊃ . A(β, α)`, for any α and β. -/
theorem KRel.partOut [Reducibility S] (α β : Sym V j) :
    QThm S (QF.imp (symDesc (R ʻₖ α) fun κ => β ∈ₖ κ) (A β α)) :=
  qsyl (h.imp α (qextMemCls β)) (qofMem (h1 α) _ (fun φ => qiffMp (h.partAt α φ)) β)
/-- For an A extensional in β: `β ∈ R'α . ≡ . A(β, α)`, for an α and a β such that A(β, α) asserts that predicative
    functions give both (✱60·21). -/
theorem KRel.partAny [Reducibility S] {α β : Sym V j}
    (hg : QThm S (QF.imp (A β α) (QF.and (symGiven β) (symGiven α)))) :
    QThm S (iff (symDesc (R ʻₖ α) fun κ => β ∈ₖ κ) (A β α)) :=
  qiffOfBoth (h.partGiven α β) hg (h.partUnder h1 (QL.t3_27 _ _) (QL.t3_26 _ _))
/-- If E belongs to β̂{A(β, α) . Nβ}, A and N being extensional in β, and A(β, α) . Nβ asserts that predicative
    functions give β and α, then `β ∈ E'α . ≡ . β ∈ R'α . Nβ` (✱60·22). -/
theorem KRel.partEx [Reducibility S] {N : Sym V j → QF V} {E : Sym V (.rel (.cls j) j)}
    (hE : KRel S E (symParts fun β α => QF.and (A β α) (N β))) (hN : Kind.Ext S (Arg.el j) N) {α β : Sym V j}
    (hg : QThm S (QF.imp (QF.and (A β α) (N β)) (QF.and (symGiven β) (symGiven α)))) :
    QThm S (iff (symDesc (E ʻₖ α) fun κ => β ∈ₖ κ) (QF.and (symDesc (R ʻₖ α) fun κ => β ∈ₖ κ) (N β))) :=
  qiffTrans (hE.partAny (fun α => Kind.ext_and (h1 α) hN) hg)
    (qiffOfBoth hg (qsyl (QL.t3_26 _ _) (h.partGiven α β)) (Kind.qimpAndIffCongr
      (qimpIffSymm (h.partUnder h1 (QL.t3_27 _ _) (QL.t3_26 _ _))) (qput (QL.t4_2 _))))
/-- `α = Z . ≡ . R'α = ι'α`, for any α, if A is extensional in β, a predicative function gives Z, A(Z, α) for every α,
    and β̂A(β, Z) is the class β̂(β = Z) (✱60·321, with Λ for Z). -/
theorem KRel.partOnly [Reducibility S] {Z : Sym V j} (hZ : QThm S (symGiven Z)) (z : ∀ α, QThm S (A Z α))
    (e : QThm S (symParts A Z =ₖ symUnit Z)) (α : Sym V j) :
    QThm S (iff (α =ₖ Z) (symDesc (R ʻₖ α) fun κ => symDesc (ιₖ ʻₖ α) fun μ => κ =ₖ μ)) :=
  have a : QThm S (QF.imp (α =ₖ Z) (symParts A α =ₖ symUnit α)) :=
    qmprIff (qput e) (KMap.extEq h.1.2 qkfunUnit.2 α Z)
  have b : QThm S (QF.imp (symParts A α =ₖ symUnit α) (α =ₖ Z)) :=
    qsyl (qmpIff (qput (QThm.mp (z α) (qiffMpr (qsym20_3 (h1 α) hZ)))) (qextMemCls Z _ _))
      (qsyl (qiffMp (qmemUnit Z α)) ((Arg.isKind j).symm _ _))
  qiffOfBoth (qeqGivenL α Z) (qsyl (Kind.descE _) (qiffMp (h.existsIff α)))
    (qimpIffTransL (qiffI a b) (qimpIffSymm (qsideUnder h (QL.t2_08 _) (QL.t2_08 _))))
/-- For an A extensional in β: if H implies β ∈ R'α, that A(β, α) implies A(γ, α), and that a predicative function
    gives γ, then H implies γ ∈ R'α (✱60·4, with the transitivity of ⊂). -/
theorem KRel.partDown [Reducibility S] {H : QF V} {α β γ : Sym V j} (hγ : QThm S (QF.imp H (symGiven γ)))
    (hβ : QThm S (QF.imp H (symDesc (R ʻₖ α) fun κ => β ∈ₖ κ))) (t : QThm S (QF.imp H (QF.imp (A β α) (A γ α)))) :
    QThm S (QF.imp H (symDesc (R ʻₖ α) fun κ => γ ∈ₖ κ)) :=
  qmprIff (qimpMpH (qsyl hβ (h.partOut h1 α β)) t)
    (h.partUnder h1 (qsyl hβ (qsyl (h.partGiven α β) (QL.t3_27 _ _))) hγ)
/-- For an A extensional in β, a δ with `A(β, α) . A(γ, α) . ≡ . A(δ, α)`, and β, γ and δ that predicative functions
    give: `β ∈ R'α . γ ∈ R'α . ≡ . δ ∈ R'α`, for any α (✱60·43, with β ∪ γ for δ). -/
theorem KRel.partJoin [Reducibility S] {α β γ δ : Sym V j} (u : QThm S (iff (QF.and (A β α) (A γ α)) (A δ α)))
    (hβ : QThm S (symGiven β)) (hγ : QThm S (symGiven γ)) (hδ : QThm S (symGiven δ)) :
    QThm S (iff (QF.and (symDesc (R ʻₖ α) fun κ => β ∈ₖ κ) (symDesc (R ʻₖ α) fun κ => γ ∈ₖ κ))
      (symDesc (R ʻₖ α) fun κ => δ ∈ₖ κ)) :=
  have m := fun {β : Sym V j} (hβ : QThm S (symGiven β)) => h.partUnder h1 (H := symGiven α) (QL.t2_08 _) (qput hβ)
  qiffOfBoth (qsyl (QL.t3_26 _ _) (qsyl (h.partGiven α β) (QL.t3_27 _ _))) (qsyl (h.partGiven α δ) (QL.t3_27 _ _))
    (qimpIffTrans (Kind.qimpAndIffCongr (m hβ) (m hγ)) (qimpIffTransL u (qimpIffSymm (m hδ))))
/-- For an A extensional in β, a δ that a predicative function gives, and `A(β, α) . A(γ, α) . ≡ . A(δ, α)`: if H
    implies β ∈ R'α and γ ∈ R'α, then H implies δ ∈ R'α, for any β and γ (✱60·43, from left to right). -/
theorem KRel.partJoinIn [Reducibility S] {H : QF V} {α β γ δ : Sym V j}
    (u : QThm S (iff (QF.and (A β α) (A γ α)) (A δ α))) (hδ : QThm S (symGiven δ))
    (hβ : QThm S (QF.imp H (symDesc (R ʻₖ α) fun κ => β ∈ₖ κ)))
    (hγ : QThm S (QF.imp H (symDesc (R ʻₖ α) fun κ => γ ∈ₖ κ))) :
    QThm S (QF.imp H (symDesc (R ʻₖ α) fun κ => δ ∈ₖ κ)) :=
  qmprIff (qsyl (qcomp (qsyl hβ (h.partOut h1 α β)) (qsyl hγ (h.partOut h1 α γ))) (qiffMp u))
    (h.partUnder h1 (qsyl hβ (qsyl (h.partGiven α β) (QL.t3_27 _ _))) (qput hδ))
/-- `(∃β) . β ∈ β̂A(β, α) . Tβ . ≡ . Tα`, for A and T extensional in β and an α that a predicative function gives, if
    A(β, α) . Tβ implies Tα at every value of the apparent variable β, and Tα implies A(α, α) (✱60·5 for one
    member x, with x ∈ β for Tβ). -/
theorem KRel.partPoint [Reducibility S] {T : Sym V j → QF V} (hT : Kind.Ext S (Arg.el j) T) {α : Sym V j}
    (hα : QThm S (symGiven α)) (m : ∀ φ, QThm S (QF.imp (QF.and (A (Arg.app j φ) α) (T (Arg.app j φ))) (T α)))
    (r : QThm S (QF.imp (T α) (A α α))) : QThm S (iff (symEx fun β => QF.and (β ∈ₖ symParts A α) (T β)) (T α)) :=
  qiffI (QThm.mp (q10_11 fun φ => qsyl (qandMono (qiffMp (h.partAt α φ)) (QL.t2_08 _)) (m φ)) (qiffMp (q10_23 _ _)))
    (qsyl (qcomp (qsyl r (qiffMpr (qsym20_3 (h1 α) hα))) (QL.t2_08 _)) (Kind.ex_at (Kind.ext_and (qextMem _) hT) hα))
/-- For an A extensional in β and a β that a predicative function gives: `γ ∈ κ . ⊃_γ . A(β, γ) : ≡ . β ∈ p'R''κ`
    (✱60·53, its left member written out by ✱40·15). -/
theorem KRel.partProduct [Reducibility S] (κ : Sym V (.cls j)) {β : Sym V j} (hβ : QThm S (symGiven β)) :
    QThm S (iff (symAll fun γ => QF.imp (γ ∈ₖ κ) (A β γ)) (β ∈ₖ pʻR ʻʻₖ κ)) :=
  qiffSymm (qiffTrans (q40_1 _ hβ) (qiffTrans (h.allImg κ (qextMemCls β))
    (q10_11_271 fun _ => QThm.mp (qsym20_3 (h1 _) hβ) (QL.t4_85 _ _ _))))
omit h in
/-- If β̂A(β, α) = β̂(β = α), then `A(β, α) . ≡ . β = α`, for an A extensional in β and a β that a predicative function
    gives: line (3) of ✱60·38, with ι'x for β. -/
theorem qpartSelfAt [Reducibility S] {α β : Sym V j} (hβ : QThm S (symGiven β)) :
    QThm S (QF.imp (symParts A α =ₖ symUnit α) (iff (A β α) (β =ₖ α))) :=
  qimpIffTransL (qiffSymm (qsym20_3 (h1 α) hβ)) (qimpIffTransR (qextMemCls β _ _) (qmemUnit β α))
/-- `C . ≡ . R'α = ι'α`, for an A extensional in β, if C implies that a predicative function gives α and that β̂A(β, α)
    is the class β̂(β = α), A(α, α) implies N, and β̂A(β, α) = β̂(β = α) implies N ≡ C (✱60·38: α ∈ 1 for C, ∃!α for
    N). -/
theorem KRel.partSelf [Reducibility S] {α : Sym V j} {C N : QF V} (g : QThm S (QF.imp C (symGiven α)))
    (c : QThm S (QF.imp C (symParts A α =ₖ symUnit α))) (n : QThm S (QF.imp (A α α) N))
    (e : QThm S (QF.imp (symParts A α =ₖ symUnit α) (iff N C))) :
    QThm S (iff C (symDesc (R ʻₖ α) fun κ => symDesc (ιₖ ʻₖ α) fun μ => κ =ₖ μ)) :=
  let E : QF V := symParts A α =ₖ symUnit α
  have a : QThm S (QF.imp (symGiven α) (QF.imp E N)) := QThm.mp (qsyl (qmprIff
      (qsyl (qreflUnder (QL.t3_26 _ _)) (qiffMpr (qmemUnit α α))) (qsyl (QL.t3_27 _ _) (qextMemCls α _ _)))
    (qsyl (qofMem (h1 α) _ (fun φ => qiffMp (h.partAt α φ)) α) n)) (QL.t3_3 _ _ _)
  qiffOfBoth g (qsyl (Kind.descE _) (qiffMp (h.existsIff α))) (qimpIffTrans
    (qiffUnder (qput c) (qsyl a (QThm.mp (qsyl e (QL.t3_26 _ _)) (QL.t2_77 _ _ _))))
    (qimpIffSymm (qsideUnder h (QL.t2_08 _) (QL.t2_08 _))))
omit h1
/-- `γ ∈ κ . ⊃_γ . A(γ, β) : ≡ . κ ⊂ R'β`, for a β that a predicative function gives (✱60·52, its left member
    written out by ✱40·151). -/
theorem KRel.partSub [Reducibility S] (κ : Sym V (.cls j)) {β : Sym V j} (hβ : QThm S (symGiven β)) :
    QThm S (iff (symAll fun γ => QF.imp (γ ∈ₖ κ) (A γ β)) (symDesc (R ʻₖ β) fun μ => κ ⊂ₖ μ)) :=
  qiffSymm (qiffTrans ((h.is hβ).at (qextSubR κ)) (q10_11_271 fun φ => QThm.mp (h.partAt β φ) (QL.t4_85 _ _ _)))
/-- `R'α = R'β . ≡ . α = β`, for any α and β, if some W preserves identity and W{β̂A(β, α)} = α at every value of the
    apparent variable α (✱60·55, with s'κ for Wκ). -/
theorem KRel.partEq [Reducibility S] {W : Sym V (.cls j) → Sym V j} (hW : KMap S W)
    (w : ∀ φ, QThm S (W (symParts A (Arg.app j φ)) =ₖ Arg.app j φ)) (α β : Sym V j) :
    QThm S (iff (symDesc (R ʻₖ α) fun κ => symDesc (R ʻₖ β) fun μ => κ =ₖ μ) (α =ₖ β)) :=
  have hK := Arg.isKind (S := S) j
  have hC := Arg.isKind (S := S) (.cls j)
  let H : QF V := QF.and (symGiven α) (symGiven β)
  have hα : QThm S (QF.imp H (symGiven α)) := QL.t3_26 _ _
  have hβ : QThm S (QF.imp H (symGiven β)) := QL.t3_27 _ _
  have c : QThm S (QF.imp H (QF.imp (symParts A α =ₖ symParts A β) (α =ₖ β))) :=
    qliftUnder (G := fun α β => QF.imp (symParts A α =ₖ symParts A β) (α =ₖ β))
      (fun β => Kind.ext_imp (h.1.ext (Kind.ext_eqL hC _)) (Kind.ext_eqL hK β))
      (fun α => Kind.ext_imp (h.1.ext (Kind.ext_eqR hC _)) (Kind.ext_eqR hK α))
      (fun φ θ => qeqTransUnder (qput (qsymEqSymm (w φ))) (qeqTransUnder (hW _ _) (qput (w θ)))) hα hβ
  qiffOfBoth (r := H) (qcomp (qsyl (Kind.descE _) (qiffMp (h.existsIff α)))
      (qdescOut _ fun _ => qsyl (Kind.descE _) (qiffMp (h.existsIff β)))) (qcomp (qeqGivenL α β) (qeqGivenR α β))
    (qimpIffTrans (qimpIffTrans (h.atUnder hα (Kind.ext_desc _ fun _ => Kind.ext_eqL hC _))
      (h.atUnder hβ (Kind.ext_eqR hC _))) (qiffUnder c (qput (h.1.2 α β))))
/-- `∃!R'α . ⊃ . Nα`, for any α, if β̂A(β, Z) = Λ and, under the hypothesis that a predicative function gives α, ∼Nα
    implies α = Z (✱60·361 from right to left, with Λ for Z and ∃!α for Nα). -/
theorem KRel.partNone [Reducibility S] {N : Sym V j → QF V} {Z : Sym V j}
    (e : QThm S (symParts A Z =ₖ Λₖ)) {α : Sym V j}
    (n : QThm S (QF.imp (symGiven α) (QF.imp (.neg (N α)) (α =ₖ Z)))) :
    QThm S (QF.imp (symDesc (R ʻₖ α) fun κ => ∃!ₖ κ) (N α)) :=
  have d : QThm S (QF.imp (α =ₖ Z) (.neg (∃!ₖ symParts A α))) :=
    qmprIff (qput (QThm.mp e (qsym24_51 _))) (qnegUnder (h.1.ext qextNonempty α Z))
  qimpMpH (h.imp α qextNonempty) (qsyl (qsyl (qsyl (Kind.descE _) (qiffMp (h.existsIff α))) (qimpImpTransR n d))
    (QL.t2_17 _ _))
end Part

/-! ## What the premises are for -/

/-- Let A and B be extensional, and equivalent at every value of the apparent variable X. Then `AX . ≡ . BX` for any X
    for which AX and BX each imply that a predicative function gives X. -/
theorem qiffLess {A B : Sym V k → QF V} (hA : Kind.Ext S (Arg.el k) A) (hB : Kind.Ext S (Arg.el k) B)
    (h : ∀ φ, QThm S (iff (A (Arg.app k φ)) (B (Arg.app k φ)))) {X : Sym V k} (a : QThm S (imp (A X) (symGiven X)))
    (b : QThm S (imp (B X) (symGiven X))) : QThm S (iff (A X) (B X)) :=
  qiffOfBoth a b (qgivenImp (G := fun X => iff (A X) (B X)) (Kind.ext_iff hA hB) h X)
/-- For the same A and B, BX implies AX for any X for which BX implies that a predicative function gives X. -/
theorem qiffHalf {A B : Sym V k → QF V} (hA : Kind.Ext S (Arg.el k) A) (hB : Kind.Ext S (Arg.el k) B)
    (h : ∀ φ, QThm S (iff (A (Arg.app k φ)) (B (Arg.app k φ)))) {X : Sym V k}
    (b : QThm S (imp (B X) (symGiven X))) : QThm S (imp (B X) (A X)) :=
  qimpMpH (QL.t2_08 _) (qsyl b (qsyl (qgivenImp (G := fun X => iff (A X) (B X)) (Kind.ext_iff hA hB) h X)
    (QL.t3_27 _ _)))
/-- `X ∈ Λ . ⊃_X . GX`, for any G. -/
theorem qnoneIn [Reducibility S] (G : Sym V k → QF V) : QThm S (symAll fun X => imp (X ∈ₖ (Λₖ : Sym V (.cls k))) (G X)) :=
  q10_11 fun _ => QThm.mp (qsym24_105 _) (QL.t2_21 _ _)
/-- ✱25·11 for a real R: `R ⪽ V̇`, for any R. -/
theorem qrsubUniv [Reducibility S] (R : Sym V (.rel k l)) : QThm S (R ⪽ₖ 𝐕̇ₖ) :=
  q10_11 fun φ => q10_11 fun θ => qput (qsym25_104 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ))
/-- A proposition about A'(ι'x ∪ ι'y) asserts that predicative functions give x and y, -/
theorem qunionGiven [Reducibility S] {A : Sym V (.rel m (.cls k))} {x y : Sym V k} (G : Sym V m → QF V) :
    QThm S (imp (symDesc (symFnUnion A x y) G) (QF.and (symGiven x) (symGiven y))) :=
  qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf) (QThm.mp (q10_11 fun _ => qcomp (qiotaGiven x _)
    (qdescOut _ fun _ => qiotaGiven y _)) (qiffMp (q10_23 _ _)))
/-- one about A'(x ↓ y) that they give x and y, -/
theorem qcoupleViaGiven [Reducibility S] {A : Sym V (.rel m (.rel k l))} {x : Sym V k} {y : Sym V l}
    (G : Sym V m → QF V) : QThm S (imp (symDesc (symFnCouple A x y) G) (QF.and (symGiven x) (symGiven y))) :=
  qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf) (QThm.mp (q10_11 fun _ => qcoupleGiven x y _) (qiffMp (q10_23 _ _)))
/-- and one about A'(x ↓ y ⊍ z ↓ w) that they give the four letters. -/
theorem qcouplesViaGiven [Reducibility S] {A : Sym V (.rel m (.rel k l))} {x z : Sym V k} {y w : Sym V l}
    (G : Sym V m → QF V) : QThm S (imp (symDesc (symFnCouples A x y z w) G)
      (QF.and (QF.and (symGiven x) (symGiven y)) (QF.and (symGiven z) (symGiven w)))) :=
  qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf) (QThm.mp (q10_11 fun _ => qcouple2Given x y z w _)
    (qiffMp (q10_23 _ _)))
end PM

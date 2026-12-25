import PM.Star83
/-!
  ✱84: classes of mutually exclusive classes (1910 print, pp. 540–548; summary pp. 540–541, numbered items pp. 541–548).
  The print has 53 numbered items: the definitions ✱84·01, ✱84·02 and ✱84·03 (p. 541) and 50 propositions, ✱84·1 to
  ✱84·62.

    ✱84·01   Cls² excl = κ̂(α, β ∈ κ . α ≠ β . ⊃_{α,β} . α ∩ β = Λ)   Df   (`QF.symCls2Excl`, `𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ`)
    ✱84·02   Cl excl'γ = Cls² excl ∩ Cl'γ                         Df   (`QF.symClExcl`)
    ✱84·03   Cls ex² excl = Cls² excl − ∈⃖'Λ                       Df   (`QF.symClsEx2Excl`, `𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ`)

  What the number is for: κ ∈ Cls² excl is the condition ∈ ↾ κ ∈ Cls → 1 (✱84·14), with which ✱81 applies to ∈_Δ'κ. PM's
  S is `T` in Lean, where S names the system, and λ is `lam`; the α and β of ✱84·43 are κ and `lam`.

  State of the file: a draft. All 50 are stated; a proof that is still to be written is `sorry`.

  Types. κ, λ, γ and δ are classes of classes of things of any one kind. In ✱84·5 to ✱84·55 R relates things of any two
  kinds. In ✱84·2 Λ ∩ Cls is the null-class of classes. In ✱84·21 the two signs Cls are of different types.

  Conditions that PM does not print. 20 of the 50 have a premise, on 28 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On α: ✱84·23.
  - On κ: ✱84·1, ·11, ·131, ·132, ·133, ·134, ·135, ·14 and ·242.
  - On λ: ✱84·25 and ·26.
  - On α and β: ✱84·62.
  - On κ and β: ✱84·61.
  - On κ and γ: ✱84·12 and ·121.
  - On κ and λ: ✱84·59 and ·6.
  - On κ and μ: ✱84·411.
  - On λ and δ: ✱84·28.

  Scope, as in PM/Star51.lean, PM/Star80.lean and PM/Star81.lean: each printed description has the smallest printed
  proposition around it as its scope, and the one written first has the larger scope. Cl excl'γ is short for a formula
  with the description Cl'γ. In ∈_Δ'(κ − ι'α) and ι'R'α the inner description has the scope of ✱30·02. The chain of two
  ≡ in ✱84·12 is the product of its links.

  Corrected here. ✱84·422 has D''∈_Δ'α at the end in the print, where α is a member of κ, so that this has no meaning;
  D''∈_Δ'κ is read, as in the second edition (p. 522).

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. Beside ✱84·422 no slip was found in the print. The transcription has "Cls² excl"
  for the "Cls ex² excl" of the print in ✱84·03, ·13, ·131, ·132, ·133, ·134, ·135, ·35, ·5 and ·52.

  Names: `q84_1` is ✱84·1, and so on.
-/
namespace PM
namespace QF
open Arg (Sym)
variable {V : Ty → Type} {k : Arg}
/-- ✱84·01 `Cls² excl = κ̂(α, β ∈ κ . α ≠ β . ⊃_{α,β} . α ∩ β = Λ)` Df (p. 541): the classes of mutually exclusive
    classes. -/
@[reducible] def symCls2Excl : Sym V (.cls (.cls (.cls k))) := fun κ => symAll fun α => symAll fun β =>
  imp (QF.and (QF.and (symMem α κ) (symMem β κ)) (symNe α β)) (symEq (symInter α β) symNull)
/-- ✱84·02 `Cl excl'γ = Cls² excl ∩ Cl'γ` Df (p. 541): the classes of mutually exclusive classes contained in γ. Cl'γ is
    a description, so that this is a macro that takes the proposition around it, as x ↓ y is (✱55·01): `symClExcl γ G`
    is G(Cl excl'γ). -/
@[reducible] def symClExcl (γ : Sym V (.cls (.cls k))) (G : Sym V (.cls (.cls (.cls k))) → QF V) : QF V :=
  symDesc (symFn symCl γ) fun μ => G (symInter symCls2Excl μ)
/-- ✱84·03 `Cls ex² excl = Cls² excl − ∈⃖'Λ` Df (p. 541): the classes of mutually exclusive classes none of which is
    null. The scope of the description ∈⃖'Λ is κ ∈ Cls² excl − ∈⃖'Λ, for a κ, so that Cls ex² excl is a class; ∈⃖'Λ
    exists, and another scope would give an equivalent proposition. -/
@[reducible] def symClsEx2Excl : Sym V (.cls (.cls (.cls k))) := fun κ =>
  symDesc (symFn (symRelata symMembership) symNull) fun μ => symMem κ (symDiff symCls2Excl μ)
/-- 1(Cls) of ✱84·21: "the class of all unit classes whose members are classes; this results from ✱65·02. Thus 'α ∈
    1(Cls)' is equivalent to 'α consists of one class'" (p. 543). It is written as the first line of PM's Dem. has it,
    `α ∈ 1(Cls) . ≡ : α ∈ 1 . α ⊂ Cls`. ✱65·02, α(x) = α ∩ t't'x, would give 1 ∩ t't'Cls, where the type of the members
    is fixed by a Cls of some type; here it is a parameter. -/
@[reducible] def symOneCls : Sym V (.cls (.cls (.cls k))) := fun α => QF.and (symMem α symOne) (symSub α symCls)
end QF
/-- Cls² excl (✱84·01) -/
scoped notation "𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ" => QF.symCls2Excl
/-- Cls ex² excl (✱84·03) -/
scoped notation "𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ" => QF.symClsEx2Excl
/-- 1(Cls), as in ✱84·21 -/
scoped notation "𝟏𝐂𝐥𝐬ₖ" => QF.symOneCls
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l : Arg}

/-! ## ✱84·1 to ✱84·14 -/
section Forms
variable (κ : Sym V (.cls (.cls k)))
/-- α, β ∈ κ . α ≠ β . ⊃_{α,β} . α ∩ β = Λ is extensional in κ, -/
theorem qextExcl [Reducibility S] : Kind.Ext S (Arg.el (.cls (.cls k))) (symCls2Excl : Sym V (.cls (.cls (.cls k)))) :=
  Kind.ext_all fun _ => Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_and (Kind.ext_and (qextMemCls _) (qextMemCls _))
    (Kind.ext_const _)) (Kind.ext_const _)
/-- so that some φ! gives Cls² excl. -/
theorem qgivenExcl [Reducibility S] : QThm S (symGiven (𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ : Sym V (.cls (.cls (.cls k))))) :=
  (Arg.isCls _).redOf (Arg.isKind _) qextExcl
/-- ∼∼A under H gives A under H (✱2·14). -/
theorem qdnegOut {H A : QF V} (h : QThm S (imp H (.neg (.neg A)))) : QThm S (imp H A) := qsyl h (QL.t2_14 _)
/-- α ≠ β . ⊃ . α ∩ β = Λ is ∃!α ∩ β . ⊃ . α = β, at classes that some φ! gives and under two factors (✱4·1, ✱24·51). -/
theorem qapartTransp [Reducibility S] (α β : Sym V (.cls k)) (p : QF V) :
    QThm S (iff (imp (QF.and p (α ≠ₖ β)) (α ∩ₖ β =ₖ Λₖ)) (imp (QF.and p (∃!ₖ α ∩ₖ β)) (α =ₖ β))) :=
  have n := qsym24_51n (qgivenInter (S := S) α β)
  qiffI
    (qded (qdnegOut (qrefute (H := QF.and (imp (QF.and p (α ≠ₖ β)) (α ∩ₖ β =ₖ Λₖ)) (QF.and p (∃!ₖ α ∩ₖ β)))
      (A := α ≠ₖ β) (B := ∃!ₖ α ∩ₖ β) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qsyl (qimpMpH (qcomp (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (QL.t3_27 _ _)) (qweak (QL.t3_26 _ _)))
        (qiffMpr n)))))
    (qded (qsyl (qrefute (H := QF.and (imp (QF.and p (∃!ₖ α ∩ₖ β)) (α =ₖ β)) (QF.and p (α ≠ₖ β)))
      (A := ∃!ₖ α ∩ₖ β) (B := α =ₖ β)
      (qimpMpH (qcomp (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (QL.t3_27 _ _)) (qweak (QL.t3_26 _ _)))
      (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (qiffMp n)))
/-- ✱84·1 `⊢ :. κ ∈ Cls² excl . ≡ : α, β ∈ κ . α ≠ β . ⊃_{α,β} . α ∩ β = Λ` [✱20·3 . (✱84·01)] κ has the premise that
    some φ! gives it, which PM does not print. -/
theorem q84_1 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (symAll fun α => symAll fun β => imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β)) (α ∩ₖ β =ₖ Λₖ))) :=
  qsym20_3 qextExcl hκ
/-- ✱84·11 `⊢ :. κ ∈ Cls² excl . ≡ : α, β ∈ κ . ∃!α ∩ β . ⊃_{α,β} . α = β` [✱84·1 . Transp] κ has the premise that some
    φ! gives it, which PM does not print. -/
theorem q84_11 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (symAll fun α => symAll fun β => imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (∃!ₖ α ∩ₖ β)) (α =ₖ β))) :=
  qiffTrans (q84_1 hκ) (q10_11_271 fun _ => q10_11_271 fun _ => qapartTransp _ _ _)
/-- ✱84·12 `⊢ :. κ ∈ Cl excl'γ . ≡ : α, β ∈ κ . α ≠ β . ⊃_{α,β} . α ∩ β = Λ : κ ⊂ γ : ≡ : κ ∈ Cls² excl . κ ⊂ γ` [✱20·3
    . (✱84·02) . ✱22·33 . ✱84·1] κ and γ have the premise that some φ! gives each, which PM does not print. -/
theorem q84_12 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {γ : Sym V (.cls (.cls k))} (hγ : QThm S (symGiven γ)) : QThm S (QF.and
    (iff (symClExcl γ fun μ => κ ∈ₖ μ) (QF.and (symAll fun α => symAll fun β =>
      imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β)) (α ∩ₖ β =ₖ Λₖ)) (κ ⊂ₖ γ)))
    (iff (QF.and (symAll fun α => symAll fun β =>
      imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β)) (α ∩ₖ β =ₖ Λₖ)) (κ ⊂ₖ γ))
      (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (κ ⊂ₖ γ)))) :=
  have c := qrelCl.is (S := S) hγ
  have a : QThm S (iff (symClExcl γ fun μ => κ ∈ₖ μ) (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (κ ⊂ₖ γ))) :=
    qiffTrans (c.at ((qmapInterR _).ext (qextMemCls κ))) (qiffTrans (qsym22_33 _ _ κ)
      (qandCongrR _ (qsym20_3 (qextSubL γ) hκ)))
  have b := qandCongrL (κ ⊂ₖ γ) (q84_1 (S := S) hκ)
  qandI (qiffTrans a b) (qiffSymm b)
/-- ✱84·121 `⊢ :. κ ∈ Cl excl'γ . ≡ : α, β ∈ κ . ∃!α ∩ β . ⊃_{α,β} . α = β : κ ⊂ γ` [✱20·3 . (✱84·02) . ✱22·33 . ✱84·11]
    κ and γ have the premise that some φ! gives each, which PM does not print. -/
theorem q84_121 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {γ : Sym V (.cls (.cls k))} (hγ : QThm S (symGiven γ)) :
    QThm S (iff (symClExcl γ fun μ => κ ∈ₖ μ) (QF.and (symAll fun α => symAll fun β =>
      imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (∃!ₖ α ∩ₖ β)) (α =ₖ β)) (κ ⊂ₖ γ))) := sorry
/-- ✱84·13 `⊢ : κ ∈ Cls ex² excl . ≡ . κ ∈ Cls² excl . Λ ∼∈ κ` -/
theorem q84_13 [Reducibility S] : QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (Λₖ ∼∈ₖ κ))) :=
  have c : ∀ κ : Sym V (.cls (.cls k)), QThm S (iff (symClsEx2Excl κ)
      (κ ∈ₖ (𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ : Sym V (.cls (.cls (.cls k)))) −ₖ symRelCls ϵₖ (Λₖ : Sym V (.cls k)))) := fun κ =>
    ((qrelRelata ϵₖ).is qgivenNull).at ((qmapDiffR _).ext (qextMemCls κ))
  qiffTrans (qsymMem (Kind.ext_of_iff c (qextMem _)) (qsyl (qiffMp (c κ)) (qmemGiven κ _))) (qiffTrans (c κ)
    (qiffTrans (qsym22_32 _ _ κ) (qandCongrR _ (qiffNeg
      (qiffTrans (qmemRelata ϵₖ (Λₖ : Sym V (.cls k)) κ) (q62_1 _ _))))))
/-- ✱84·131 `⊢ :. κ ∈ Cls ex² excl . ≡ : α, β ∈ κ . α ≠ β . ⊃_{α,β} . α ∩ β = Λ : Λ ∼∈ κ` [✱84·13·1] κ has the premise
    that some φ! gives it, which PM does not print. -/
theorem q84_131 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (QF.and (symAll fun α => symAll fun β =>
      imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β)) (α ∩ₖ β =ₖ Λₖ)) (Λₖ ∼∈ₖ κ))) := sorry
/-- ✱84·132 `⊢ :. κ ∈ Cls ex² excl . ≡ : α, β ∈ κ . ∃!α ∩ β . ⊃_{α,β} . α = β : Λ ∼∈ κ` [✱84·13·11] κ has the premise
    that some φ! gives it, which PM does not print. -/
theorem q84_132 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (QF.and (symAll fun α => symAll fun β =>
      imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (∃!ₖ α ∩ₖ β)) (α =ₖ β)) (Λₖ ∼∈ₖ κ))) := sorry
/-- ✱84·133 `⊢ :. κ ∈ Cls ex² excl . ≡ : α, β ∈ κ . ∃!α ∩ β . ⊃_{α,β} . α = β : α ∈ κ . ⊃_α . ∃!α` [✱84·132 . ✱24·63] κ
    has the premise that some φ! gives it, which PM does not print. -/
theorem q84_133 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (QF.and (symAll fun α => symAll fun β =>
      imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (∃!ₖ α ∩ₖ β)) (α =ₖ β)) (symAll fun α => imp (α ∈ₖ κ) (∃!ₖ α)))) := sorry
/-- ✱84·134 `⊢ :: κ ∈ Cls ex² excl . ≡ :. α, β ∈ κ . ⊃_{α,β} : ∃!α . ∃!β : ∃!α ∩ β . ⊃ . α = β`. κ has the premise that
    some φ! gives it, which PM does not print. -/
theorem q84_134 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (symAll fun α => symAll fun β => imp (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
    (QF.and (QF.and (∃!ₖ α) (∃!ₖ β)) (imp (∃!ₖ α ∩ₖ β) (α =ₖ β))))) := sorry
/-- ✱84·135 `⊢ :: κ ∈ Cls ex² excl . ≡ :. α, β ∈ κ . ⊃_{α,β} : ∃!α ∩ β . ≡ . α = β`. κ has the premise that some φ!
    gives it, which PM does not print. -/
theorem q84_135 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (symAll fun α => symAll fun β => imp (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
    (iff (∃!ₖ α ∩ₖ β) (α =ₖ β)))) := sorry
/-- ✱84·14 `⊢ : κ ∈ Cls² excl . ≡ . ∈ ↾ κ ∈ Cls → 1`. "This proposition is important, since it enables us to apply the
    propositions of ✱81 to ∈_Δ'κ when κ ∈ Cls² excl" (p. 543). κ has the premise that some φ! gives it, which PM does
    not print. -/
theorem q84_14 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (ϵₖ ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qiffTrans (q84_11 hκ) (qiffI
    (qmanyMake (qgivenLimCdom _ _) fun φ θ χ =>
      let A := Arg.app (.cls k) θ
      let B := Arg.app (.cls k) χ
      let H := symAll fun α => symAll fun β => imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (∃!ₖ α ∩ₖ β)) (α =ₖ β)
      have a := QL.t3_27 (S := S) H (QF.and (symHolds (Arg.app k φ) (ϵₖ ↾ₖ κ) A) (symHolds (Arg.app k φ) (ϵₖ ↾ₖ κ) B))
      have u := qsyl a (QL.t3_26 _ _)
      have w := qsyl a (QL.t3_27 _ _)
      qimpMpH (qcomp (qcomp (qlimR u) (qlimR w)) (qsyl (qmeetIn (qsyl (qlimL u) (qiffMp (q62_1 _ _)))
          (qsyl (qlimL w) (qiffMp (q62_1 _ _)))) (qexOfMem _ _)))
        (qweak (q11_1 (fun θ χ => imp (QF.and (QF.and (Arg.app (.cls k) θ ∈ₖ κ) (Arg.app (.cls k) χ ∈ₖ κ))
          (∃!ₖ Arg.app (.cls k) θ ∩ₖ Arg.app (.cls k) χ)) (Arg.app (.cls k) θ =ₖ Arg.app (.cls k) χ)) θ χ)))
    (q10_11_21 fun θ => q10_11_21 fun χ => qded (
      let A := Arg.app (.cls k) θ
      let B := Arg.app (.cls k) χ
      have a := QL.t3_27 (S := S) (ϵₖ ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and (QF.and (A ∈ₖ κ) (B ∈ₖ κ)) (∃!ₖ A ∩ₖ B))
      qexOut (qsyl a (QL.t3_27 _ _)) fun φ =>
        have m := QL.t3_27 (S := S) (QF.and (ϵₖ ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and (QF.and (A ∈ₖ κ) (B ∈ₖ κ)) (∃!ₖ A ∩ₖ B)))
          (Arg.app k φ ∈ₖ A ∩ₖ B)
        have g := qweak (A := Arg.app k φ ∈ₖ A ∩ₖ B) (qsyl a (QL.t3_26 _ _))
        qmanyOut (qweak (QL.t3_26 _ _)) (qlimIn (qsyl (qmeetL m) (qiffMpr (q62_1 _ _))) (qsyl g (QL.t3_26 _ _)))
          (qlimIn (qsyl (qmeetR m) (qiffMpr (q62_1 _ _))) (qsyl g (QL.t3_27 _ _))))))
end Forms

/-! ## ✱84·2 to ✱84·28 -/
section Special
variable (κ lam γ δ : Sym V (.cls (.cls k)))
/-- ✱84·2 `⊢ . Λ ∩ Cls ∈ Cls ex² excl`. Λ ∩ Cls is the null-class of classes. -/
theorem q84_2 [Reducibility S] : QThm S ((Λₖ : Sym V (.cls (.cls k))) ∩ₖ 𝐂𝐥𝐬ₖ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) := sorry
/-- ✱84·21 `⊢ . 1(Cls) ⊂ Cls² excl`. On 1(Cls) see `QF.symOneCls`. -/
theorem q84_21 [Reducibility S] : QThm S ((𝟏𝐂𝐥𝐬ₖ : Sym V (.cls (.cls (.cls k)))) ⊂ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) :=
  have e : Kind.Ext S (Arg.el (.cls (.cls k))) (symOneCls : Sym V (.cls (.cls (.cls k)))) :=
    Kind.ext_and (qextMem _) (qextSubL _)
  q10_11 fun ω =>
    let α := Arg.app (.cls (.cls k)) ω
    have g : QThm S (symGiven α) := (Arg.isKind _).red_p ω
    qsyl (qsyl (qsyl (qiffMp (qsym20_3 e g)) (QL.t3_26 _ _)) (qsyl (qiffMp (q52_16 α)) (QL.t3_27 _ _)))
      (qsyl (q10_11_21 fun φ => q10_11_21 fun θ => qded (qimpMpH (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qweak (q11_1 (fun φ θ => imp (QF.and (Arg.app (.cls k) φ ∈ₖ α) (Arg.app (.cls k) θ ∈ₖ α))
          (Arg.app (.cls k) φ =ₖ Arg.app (.cls k) θ)) φ θ)))) (qiffMpr (q84_11 g)))
/-- ✱84·22 `⊢ . 1 ∈ Cls ex² excl` -/
theorem q84_22 [Reducibility S] : QThm S ((𝟏ₖ : Sym V (.cls (.cls k))) ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) := sorry
/-- ✱84·23 `⊢ . ι'α ∈ Cls² excl` [✱84·21 . ✱52·22] α has the premise that some φ! gives it, which PM does not print. -/
theorem q84_23 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (ιₖ ʻₖ α) fun μ => μ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) := sorry
/-- ✱84·24 `⊢ : ∃!α . ⊃ . ι'α ∈ Cls ex² excl` -/
theorem q84_24 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (imp (∃!ₖ α) (symDesc (ιₖ ʻₖ α) fun μ => μ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) := sorry
/-- ✱84·241 `⊢ . ι''α ∈ Cls ex² excl` -/
theorem q84_241 [Reducibility S] (α : Sym V (.cls k)) : QThm S (ιₖ ʻʻₖ α ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) := sorry
/-- ✱84·242 `⊢ : κ ⊂ 1 . ⊃ . κ ∈ Cls ex² excl` [✱52·46 . ✱84·135] κ has the premise that some φ! gives it, which PM does
    not print. -/
theorem q84_242 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (κ ⊂ₖ 𝟏ₖ) (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) := sorry
/-- ✱84·25 `⊢ : κ ∈ Cls² excl . λ ⊂ κ . ⊃ . λ ∈ Cls² excl`. λ has the premise that some φ! gives it, which PM does not
    print. -/
theorem q84_25 [Reducibility S] {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ⊂ₖ κ)) (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) := sorry
/-- ✱84·26 `⊢ : κ ∈ Cls ex² excl . λ ⊂ κ . ⊃ . λ ∈ Cls ex² excl`. λ has the premise that some φ! gives it, which PM does
    not print. -/
theorem q84_26 [Reducibility S] {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (lam ⊂ₖ κ)) (lam ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) := sorry
/-- ✱84·28 `⊢ : κ ∈ Cl excl'γ . λ ⊂ κ . γ ⊂ δ . ⊃ . λ ∈ Cl excl'δ`. λ and δ have the premise that some φ! gives each,
    which PM does not print. -/
theorem q84_28 [Reducibility S] {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam))
    {δ : Sym V (.cls (.cls k))} (hδ : QThm S (symGiven δ)) :
    QThm S (imp (QF.and (QF.and (symClExcl γ fun μ => κ ∈ₖ μ) (lam ⊂ₖ κ)) (γ ⊂ₖ δ)) (symClExcl δ fun μ => lam ∈ₖ μ)) :=
  sorry
end Special

/-! ## ✱84·3 to ✱84·37 -/
section Selections
variable (κ : Sym V (.cls (.cls k))) (R : Sym V (.rel k (.cls k))) (x : Sym V k) (α : Sym V (.cls k))
/-- κ ∈ Cls² excl under H gives ∈ ↾ κ ∈ Cls → 1 under H (✱84·14), for any κ: this is what makes ✱81 applicable. -/
theorem qexclMany [Reducibility S] {H : QF V} {κ : Sym V (.cls (.cls k))} (h : QThm S (imp H (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ))) :
    QThm S (imp H (ϵₖ ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qsyl h (qofMem (G := fun κ => ϵₖ ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) ((qkfunLimCdom ϵₖ).ext (qextMem _)) _
    (fun φ => qiffMp (q84_14 ((Arg.isKind _).red_p φ))) κ)
/-- ✱84·3 `⊢ : κ ∈ Cls² excl . ⊃ . ∈_Δ'κ ⊂ 1 → 1` [✱84·14 . ✱81·1] -/
theorem q84_3 [Reducibility S] : QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ν ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  have e := QL.t2_08 (S := S) (κ ∈ₖ (𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ : Sym V (.cls (.cls (.cls k)))))
  qmprIff (q10_11_21 fun φ => qded (
      have h := qselsOfCls (R := Arg.app (.rel k (.cls k)) φ) (qput qgivenMembership) (QL.t3_27 _ _)
      qoneBoth (qselsOne h) (qselsMany (qweak (qexclMany e)) h)))
    (qselsUnder (qput qgivenMembership) (qsyl e (qmemGiven κ _)) (qextSubL _))
/-- ✱84·31 `⊢ : κ ∈ Cls² excl . R ∈ ∈_Δ'κ . x ∈ D'R . ⊃ . E!R̆'x` [✱84·14 . ✱81·11] -/
theorem q84_31 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))
      (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
    (symE (R̆ₖ ʻₖ x))) := sorry
/-- ✱84·32 `⊢ : κ ∈ Cls² excl . R ∈ ∈_Δ'κ . x ∈ D'R . ⊃ . x ∈ R̆'x . R̆'x ∈ κ` [✱84·14 . ✱81·11 . ✱35·101] -/
theorem q84_32 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))
      (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
    (QF.and (symDesc (R̆ₖ ʻₖ x) fun β => x ∈ₖ β) (symDesc (R̆ₖ ʻₖ x) fun β => β ∈ₖ κ))) := sorry
/-- ✱84·33 `⊢ : κ ∈ Cls² excl . R ∈ ∈_Δ'κ . x ∈ D'R . ⊃ . R̆'x = (ια)(α ∈ κ . x ∈ α) = (κ ↿ ∈̆)'x` [✱84·14 . ✱81·12] -/
theorem q84_33 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))
      (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
    (QF.and
      (symDesc (R̆ₖ ʻₖ x) fun β => symDesc (fun α => QF.and (α ∈ₖ κ) (x ∈ₖ α)) fun γ => β =ₖ γ)
      (symDesc (fun α => QF.and (α ∈ₖ κ) (x ∈ₖ α)) fun β => symDesc ((κ ↿ₖ ϵₖ̆ₖ) ʻₖ x) fun γ => β =ₖ γ))) := sorry
/-- ✱84·34 `⊢ :. κ ∈ Cls² excl . R ∈ ∈_Δ'κ . ⊃ : xRα . ≡ . x ∈ α . x ∈ D'R . α ∈ κ` [✱81·13 . ✱84·14] -/
theorem q84_34 [Reducibility S] : QThm S (imp
    (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))
    (iff (symHolds x R α) (QF.and (QF.and (x ∈ₖ α) (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ)) (α ∈ₖ κ)))) := sorry
/-- ✱84·341 `⊢ : κ ∈ Cls² excl . R ∈ ∈_Δ'κ . ⊃ . R = D'R ↿ ∈ ↾ κ = ∈ ∩̇ D'R ↑ κ` [✱81·14 . ✱84·14] D'R ↿ ∈ ↾ κ is (D'R)
    ↿ ∈ ↾ κ, and ∈ ∩̇ D'R ↑ κ is ∈ ∩̇ {(D'R) ↑ κ}, as in ✱81·14. -/
theorem q84_341 [Reducibility S] : QThm S (imp
    (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))
    (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => R =ₖ symLimBoth γ ϵₖ κ)
      (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => symLimBoth γ ϵₖ κ =ₖ ϵₖ ∩̇ₖ (δ ⇡ₖ κ)))) := sorry
/-- ✱84·342 `⊢ : κ ∈ Cls² excl . R ∈ ∈_Δ'κ . α ∈ κ . ⊃ . ι'R'α = α ∩ D'R` [✱81·15 . ✱84·14 . ✱62·2] -/
theorem q84_342 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (α ∈ₖ κ))
    (symDesc (symFnVia ιₖ (fun x => x) (R ʻₖ α)) fun β => symDesc (𝐃ₖ ʻₖ R) fun γ => β =ₖ α ∩ₖ γ)) := sorry
/-- ✱84·35 `⊢ :. κ ∈ Cls ex² excl . ⊃ : R ∈ ∈_Δ'κ . ≡ . R ∈ 1 → 1 . R ⪽ ∈ ↾ κ . ᗡ'R = ᗡ'∈ ↾ κ`. ᗡ'∈ ↾ κ is ᗡ'(∈ ↾ κ). -/
theorem q84_35 [Reducibility S] : QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (iff (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)
    (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R ⪽ₖ ϵₖ ↾ₖ κ)) (symDesc (ᗡₖ ʻₖ R) fun β =>
      symDesc (ᗡₖ ʻₖ (ϵₖ ↾ₖ κ)) fun γ => β =ₖ γ)))) := sorry
/-- ✱84·37 `⊢ : κ ∈ Cls² excl . ∃!∈_Δ'κ . ⊃ . κ ∈ Cls ex² excl` [✱83·1 . ✱84·13] -/
theorem q84_37 [Reducibility S] :
    QThm S (imp (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ∃!ₖ ν)) (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) := sorry
end Selections

/-! ## ✱84·4 to ✱84·43 -/
section Domains
variable (κ lam : Sym V (.cls (.cls k))) (R T : Sym V (.rel k (.cls k))) (x : Sym V k) (α μ : Sym V (.cls k))
/-- ✱84·4 `⊢ :. κ ∈ Cls² excl . R, S ∈ ∈_Δ'κ . ⊃ : D'R = D'S . ≡ . R = S` [✱81·2 . ✱84·14] -/
theorem q84_4 [Reducibility S] : QThm S (imp
    (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
      (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => T ∈ₖ ν)))
    (iff (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ =ₖ δ) (R =ₖ T))) :=
  qsyl (qcomp (qexclMany (QL.t3_26 _ _)) (QL.t3_27 _ _)) (q81_2 ϵₖ R T κ)
/-- ✱84·41 `⊢ : κ ∈ Cls² excl . ⊃ . D ↾ ∈_Δ'κ ∈ 1 → 1 . D''∈_Δ'κ sm ∈_Δ'κ` [✱81·21 . ✱84·14] "This is an important
    proposition, since it shows that, when κ is a Cls² excl, the number of classes that can be selected from κ is the
    product of the numbers of the various classes that are members of κ" (p. 545). -/
theorem q84_41 [Reducibility S] :
    QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ↾ₖ ν ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ρ => symHolds (𝐃ₖ ʻʻₖ ν) 𝐬𝐦ₖ ρ))) := sorry
/-- ✱84·411 `⊢ :. α ∈ κ . ⊃_α . μ ∩ α ∈ 1 : μ ⊂ s'κ : ⊃ . μ ∈ D''∈_Δ'κ` [✱81·212 . ✱62·2·3] κ and μ have the premise
    that some φ! gives each, which PM does not print. -/
theorem q84_411 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {μ : Sym V (.cls k)} (hμ : QThm S (symGiven μ)) :
    QThm S (imp (QF.and (symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻκ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)) := sorry
/-- ✱84·412 `⊢ : κ ∈ Cls² excl . ⊃ . D''∈_Δ'κ = μ̂{α ∈ κ . ⊃_α . μ ∩ α ∈ 1 : μ ⊂ s'κ}` [✱81·22 . ✱84·14 . ✱62·2·3] "This
    proposition gives what might be taken as the definition of the class of selected classes" (p. 545). -/
theorem q84_412 [Reducibility S] : QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ ν =ₖ fun μ =>
    QF.and (symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻκ))) := sorry
/-- ✱84·42 `⊢ : κ ∈ Cls² excl . α ∈ κ . μ ∈ D''∈_Δ'κ . ⊃ . μ − α ∈ D''∈_Δ'(κ − ι'α)` [✱81·24 . ✱84·14 . ✱62·2] -/
theorem q84_42 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (α ∈ₖ κ)) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))
    (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ α)) fun ν => μ −ₖ α ∈ₖ 𝐃ₖ ʻʻₖ ν)) := sorry
/-- ✱84·421 `⊢ : α ∈ κ . x ∈ α . μ ∈ D''∈_Δ'(κ − ι'α) . ⊃ . μ ∪ ι'x ∈ D''∈_Δ'κ` [✱81·25] -/
theorem q84_421 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (α ∈ₖ κ) (x ∈ₖ α)) (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ α)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))
    (symDesc (ιₖ ʻₖ x) fun β => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∪ₖ β ∈ₖ 𝐃ₖ ʻʻₖ ν)) := sorry
/-- ✱84·422 `⊢ :. κ ∈ Cls² excl . α ∈ κ . μ ∩ α ∈ 1 . ⊃ : μ − α ∈ D''∈_Δ'(κ − ι'α) . ≡ . μ ∈ D''∈_Δ'κ` [✱81·26 . ✱84·14
    . ✱62·2] The print of 1910 (p. 546) has D''∈_Δ'α at the end. α is a member of κ, so that this would have no meaning;
    the second edition has D''∈_Δ'κ (p. 522), as ✱81·26 gives. -/
theorem q84_422 [Reducibility S] : QThm S (imp (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (α ∈ₖ κ)) (μ ∩ₖ α ∈ₖ 𝟏ₖ))
    (iff (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ α)) fun ν => μ −ₖ α ∈ₖ 𝐃ₖ ʻʻₖ ν)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))) := sorry
/-- ✱84·43 `⊢ :. α, β ∈ Cls² excl . s'α = s'β . ⊃ : α ⊂ D''∈_Δ'β . ≡ . β ⊂ D''∈_Δ'α`. "This proposition applies to such
    cases as the relations of rows and columns" (p. 541). PM's α and β, classes of classes here, are κ and `lam` in
    Lean. -/
theorem q84_43 [Reducibility S] : QThm S (imp (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) (sʻκ =ₖ sʻlam))
    (iff (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => κ ⊂ₖ 𝐃ₖ ʻʻₖ ν) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => lam ⊂ₖ 𝐃ₖ ʻʻₖ ν))) := sorry
end Domains

/-! ## ✱84·5 to ✱84·55 -/
section Images
variable (R : Sym V (.rel k l)) (β : Sym V (.cls l))
/-- ✱84·5 `⊢ : R ∈ Cls → 1 . ⊃ . R⃗''ᗡ'R ∈ Cls ex² excl`. "It might be supposed that the converse of the above would
    also hold. But this is not the case" (p. 546). -/
theorem q84_5 [Reducibility S] : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => R⃗ₖ ʻʻₖ γ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) :=
  sorry
/-- ✱84·51 `⊢ : R ↾ κ ∈ Cls → 1 . ⊃ . R⃗''κ ∈ Cls² excl` -/
theorem q84_51 [Reducibility S] (κ : Sym V (.cls l)) : QThm S (imp (R ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R⃗ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) :=
  sorry
/-- ✱84·52 `⊢ : R ↾ κ ∈ Cls → 1 . κ ⊂ ᗡ'R . ⊃ . R⃗''κ ∈ Cls ex² excl` -/
theorem q84_52 [Reducibility S] (κ : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => κ ⊂ₖ γ))
    (R⃗ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) := sorry
/-- ✱84·521 `⊢ : R⃗ ↾ β ∈ 1 → 1 . R⃗''β ∈ Cls² excl . ⊃ . R ↾ β ∈ Cls → 1` -/
theorem q84_521 [Reducibility S] :
    QThm S (imp (QF.and (R⃗ₖ ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R⃗ₖ ʻʻₖ β ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) := sorry
/-- ✱84·522 `⊢ :. β ⊂ ᗡ'R . ⊃ : R ↾ β ∈ Cls → 1 . ≡ . R⃗ ↾ β ∈ 1 → 1 . R⃗''β ∈ Cls² excl` -/
theorem q84_522 [Reducibility S] : QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)
    (iff (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and (R⃗ₖ ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R⃗ₖ ʻʻₖ β ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)))) := sorry
/-- ✱84·53 `⊢ : R ∈ Cls → 1 . κ ∈ Cls² excl . ⊃ . R'''κ ∈ Cls² excl` -/
theorem q84_53 [Reducibility S] (κ : Sym V (.cls (.cls l))) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) (R ʻʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) := sorry
/-- ✱84·54 `⊢ : R ∈ 1 → Cls . κ ∈ Cls² excl . ⊃ . R̆'''κ ∈ Cls² excl` [✱84·53 R̆/R] -/
theorem q84_54 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) (R̆ₖ ʻʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) := sorry
/-- ✱84·55 `⊢ . P_Δ''κ ∈ Cls² excl` [✱80·82] Nothing is asked of P and κ, although ✱80·82 has a premise on P. -/
theorem q84_55 [Reducibility S] (P : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))) : QThm S (P𝚫ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) :=
  sorry
end Images

/-! ## ✱84·59 to ✱84·62 -/
section Sums
/-- ✱84·59 `⊢ : κ ∪ λ ∈ Cls² excl . ≡ . κ, λ ∈ Cls² excl . s'(κ − λ) ∩ s'λ = Λ`. κ and λ have the premise that some φ!
    gives each, which PM does not print. -/
theorem q84_59 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (iff (κ ∪ₖ lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) (sʻ(κ −ₖ lam) ∩ₖ sʻlam =ₖ Λₖ))) := sorry
/-- ✱84·6 `⊢ :. κ ∩ λ = Λ . ⊃ : κ ∪ λ ∈ Cls² excl . ≡ . κ, λ ∈ Cls² excl . s'κ ∩ s'λ = Λ` [✱84·59 . ✱24·313] κ and λ
    have the premise that some φ! gives each, which PM does not print. -/
theorem q84_6 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (iff (κ ∪ₖ lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) (sʻκ ∩ₖ sʻlam =ₖ Λₖ)))) := sorry
/-- ✱84·61 `⊢ :. β ∼∈ κ . ⊃ : κ ∪ ι'β ∈ Cls² excl . ≡ . κ ∈ Cls² excl . β ∩ s'κ = Λ` [✱51·211 . ✱53·02 . ✱84·23·6] κ and
    β have the premise that some φ! gives each, which PM does not print. -/
theorem q84_61 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) :
    QThm S (imp (β ∼∈ₖ κ) (iff (symDesc (ιₖ ʻₖ β) fun μ => κ ∪ₖ μ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (β ∩ₖ sʻκ =ₖ Λₖ)))) := sorry
/-- ✱84·62 `⊢ :. α ≠ β . ⊃ : ι'α ∪ ι'β ∈ Cls² excl . ≡ . α ∩ β = Λ` [✱84·61 . ✱51·15 . ✱53·02 . ✱84·23] α and β have the
    premise that some φ! gives each, which PM does not print. -/
theorem q84_62 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) :
    QThm S (imp (α ≠ₖ β) (iff (symDesc (ιₖ ʻₖ α) fun μ => symDesc (ιₖ ʻₖ β) fun ν => μ ∪ₖ ν ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (α ∩ₖ β =ₖ Λₖ))) := sorry
end Sums
end PM

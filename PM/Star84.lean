import PM.Star83
import PM.KindExclusiveImages
/-!
  ✱84: classes of mutually exclusive classes (1910 print, pp. 540–548; summary pp. 540–541, numbered items pp. 541–548).
  The print has 53 numbered items: the definitions ✱84·01, ✱84·02 and ✱84·03 (p. 541) and 50 propositions, ✱84·1 to
  ✱84·62, all proved here.

    ✱84·01   Cls² excl = κ̂(α, β ∈ κ . α ≠ β . ⊃_{α,β} . α ∩ β = Λ)   Df   (`QF.symCls2Excl`, `𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ`)
    ✱84·02   Cl excl'γ = Cls² excl ∩ Cl'γ                         Df   (`QF.symClExcl`)
    ✱84·03   Cls ex² excl = Cls² excl − ∈⃖'Λ                       Df   (`QF.symClsEx2Excl`, `𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ`)

  What the number is for: κ ∈ Cls² excl is the condition ∈ ↾ κ ∈ Cls → 1 (✱84·14), with which ✱81 applies to ∈_Δ'κ. PM's
  S is `T` in Lean, where S names the system, and λ is `lam`; the α and β of ✱84·43 are κ and `lam`.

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
  In each the proposition implies, for some values of the other letters, that some φ! gives the letter; the other 30
  propositions ask nothing of their letters. Without its premises none of the 20 is a theorem for every Lean function in
  the place of the letter (the counter-models at the end, one for each of the 28 letters). For classes of terms the
  premises on α and β are theorems (`check_star84_terms`). κ, λ, γ and δ are classes of classes at every type, and in
    the counter-model for ✱84·411 μ is one.

  Scope, as in PM/Star51.lean, PM/Star80.lean and PM/Star81.lean: each printed description has the smallest printed
  proposition around it as its scope, and the one written first has the larger scope. Cl excl'γ is short for a formula
  with the description Cl'γ. In ∈_Δ'(κ − ι'α) and ι'R'α the inner description has the scope of ✱30·02. The chain of two
  ≡ in ✱84·12 is the product of its links.

  Corrected here. ✱84·422 has D''∈_Δ'α at the end in the print, where α is a member of κ, so that this has no meaning;
  D''∈_Δ'κ is read, as in the second edition (p. 522).

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. Beside ✱84·422 no slip was found in the print. The transcription has "Cls² excl"
  for the "Cls ex² excl" of the print in ✱84·03, ·13, ·131, ·132, ·133, ·134, ·135, ·35, ·5 and ·52.
  Every line of the Dem.s was also read for a line that is false, or that needs a hypothesis that is not printed. None
    was found. That is one reading, and no program tried the lines.

  What each proof has in common with PM's Dem. or hint, and where it departs, is recorded in `data/star84_ledger.json`,
  with a row for each, and the principal changes are in its docstring too.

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
/-- ✱84·1 `⊢ :. κ ∈ Cls² excl . ≡ : α, β ∈ κ . α ≠ β . ⊃_{α,β} . α ∩ β = Λ` [✱20·3 . (✱84·01)] The hint. κ has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star84_1_without_given`). -/
theorem q84_1 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (symAll fun α => symAll fun β => imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β)) (α ∩ₖ β =ₖ Λₖ))) :=
  qsym20_3 qextExcl hκ
/-- ✱84·11 `⊢ :. κ ∈ Cls² excl . ≡ : α, β ∈ κ . ∃!α ∩ β . ⊃_{α,β} . α = β` [✱84·1 . Transp] The hint. κ has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star84_11_without_given`). -/
theorem q84_11 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (symAll fun α => symAll fun β => imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (∃!ₖ α ∩ₖ β)) (α =ₖ β))) :=
  qiffTrans (q84_1 hκ) (q10_11_271 fun _ => q10_11_271 fun _ => qapartTransp _ _ _)
/-- ✱84·12 `⊢ :. κ ∈ Cl excl'γ . ≡ : α, β ∈ κ . α ≠ β . ⊃_{α,β} . α ∩ β = Λ : κ ⊂ γ : ≡ : κ ∈ Cls² excl . κ ⊂ γ`
    [✱20·3 . (✱84·02) . ✱22·33 . ✱84·1] The hint. κ and γ have the premise that some φ! gives each, which PM does not
    print (`not_qthm_star84_12_without_given_κ`, `not_qthm_star84_12_without_given_γ`). -/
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
/-- ✱84·121 `⊢ :. κ ∈ Cl excl'γ . ≡ : α, β ∈ κ . ∃!α ∩ β . ⊃_{α,β} . α = β : κ ⊂ γ` [✱20·3 . (✱84·02) . ✱22·33 .
    ✱84·11] The hint. κ and γ have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star84_121_without_given_κ`, `not_qthm_star84_121_without_given_γ`). -/
theorem q84_121 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {γ : Sym V (.cls (.cls k))} (hγ : QThm S (symGiven γ)) :
    QThm S (iff (symClExcl γ fun μ => κ ∈ₖ μ) (QF.and (symAll fun α => symAll fun β =>
      imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (∃!ₖ α ∩ₖ β)) (α =ₖ β)) (κ ⊂ₖ γ))) :=
  have c := q84_12 hκ hγ
  qiffTrans (qiffTrans (QThm.mp c (QL.t3_26 _ _)) (QThm.mp c (QL.t3_27 _ _))) (qandCongrL _ (q84_11 hκ))
/-- ✱84·13 `⊢ : κ ∈ Cls ex² excl . ≡ . κ ∈ Cls² excl . Λ ∼∈ κ`. PM's Dem. -/
theorem q84_13 [Reducibility S] : QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (Λₖ ∼∈ₖ κ))) :=
  have c : ∀ κ : Sym V (.cls (.cls k)), QThm S (iff (symClsEx2Excl κ)
      (κ ∈ₖ (𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ : Sym V (.cls (.cls (.cls k)))) −ₖ symRelCls ϵₖ (Λₖ : Sym V (.cls k)))) := fun κ =>
    ((qrelRelata ϵₖ).is qgivenNull).at ((qmapDiffR _).ext (qextMemCls κ))
  qiffTrans (qsymMem (Kind.ext_of_iff c (qextMem _)) (qsyl (qiffMp (c κ)) (qmemGiven κ _))) (qiffTrans (c κ)
    (qiffTrans (qsym22_32 _ _ κ) (qandCongrR _ (qiffNeg
      (qiffTrans (qmemRelata ϵₖ (Λₖ : Sym V (.cls k)) κ) (q62_1 _ _))))))
/-- ✱84·131 `⊢ :. κ ∈ Cls ex² excl . ≡ : α, β ∈ κ . α ≠ β . ⊃_{α,β} . α ∩ β = Λ : Λ ∼∈ κ` [✱84·13·1] The hint. κ has
    the premise that some φ! gives it, which PM does not print (`not_qthm_star84_131_without_given`). -/
theorem q84_131 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (QF.and (symAll fun α => symAll fun β =>
      imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β)) (α ∩ₖ β =ₖ Λₖ)) (Λₖ ∼∈ₖ κ))) :=
  qiffTrans (q84_13 κ) (qandCongrL _ (q84_1 hκ))
/-- ✱84·132 `⊢ :. κ ∈ Cls ex² excl . ≡ : α, β ∈ κ . ∃!α ∩ β . ⊃_{α,β} . α = β : Λ ∼∈ κ` [✱84·13·11] The hint. κ has
    the premise that some φ! gives it, which PM does not print (`not_qthm_star84_132_without_given`). -/
theorem q84_132 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (QF.and (symAll fun α => symAll fun β =>
      imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (∃!ₖ α ∩ₖ β)) (α =ₖ β)) (Λₖ ∼∈ₖ κ))) :=
  qiffTrans (q84_13 κ) (qandCongrL _ (q84_11 hκ))
/-- ✱84·133 `⊢ :. κ ∈ Cls ex² excl . ≡ : α, β ∈ κ . ∃!α ∩ β . ⊃_{α,β} . α = β : α ∈ κ . ⊃_α . ∃!α` [✱84·132 . ✱24·63]
    The hint. κ has the premise that some φ! gives it, which PM does not print (`not_qthm_star84_133_without_given`).
    -/
theorem q84_133 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (QF.and (symAll fun α => symAll fun β =>
      imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (∃!ₖ α ∩ₖ β)) (α =ₖ β)) (symAll fun α => imp (α ∈ₖ κ) (∃!ₖ α)))) :=
  qiffTrans (q84_132 hκ) (qandCongrR _ (qsym24_63 κ))
/-- ✱84·134 `⊢ :: κ ∈ Cls ex² excl . ≡ :. α, β ∈ κ . ⊃_{α,β} : ∃!α . ∃!β : ∃!α ∩ β . ⊃ . α = β`. PM's Dem. κ has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star84_134_without_given`). -/
theorem q84_134 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (symAll fun α => symAll fun β => imp (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
    (QF.and (QF.and (∃!ₖ α) (∃!ₖ β)) (imp (∃!ₖ α ∩ₖ β) (α =ₖ β))))) :=
  let m := fun φ => Arg.app (.cls k) φ ∈ₖ κ
  let n := fun φ => ∃!ₖ Arg.app (.cls k) φ
  let p := fun φ θ => QF.and (m φ) (m θ)
  let r := fun φ θ => QF.and (n φ) (n θ)
  let t := fun φ θ => imp (∃!ₖ Arg.app (.cls k) φ ∩ₖ Arg.app (.cls k) θ) (Arg.app (.cls k) φ =ₖ Arg.app (.cls k) θ)
  have d : QThm S (iff (fimp m n) (fimp2 p r)) := qiffI
    (q10_11_21 fun φ => q10_11_21 fun θ => qsyl
      (qcomp (q10_1 (fun x => imp (m x) (n x)) φ) (q10_1 (fun x => imp (m x) (n x)) θ)) (QL.t3_47 _ _ _ _))
    (q10_11_21 fun φ => qsyl (q11_1 (fun x y => imp (p x y) (r x y)) φ φ)
      (qimpCongr (qiffMp (QL.t4_24 _)) (QL.t3_26 _ _)))
  qiffTrans (q84_133 hκ) (qiffTrans (QL.t4_3 _ _) (qiffTrans
    (qandIffCongr d (q10_11_271 fun _ => q10_11_271 fun _ =>
      QThm.mp (QThm.mp (QL.t4_87 _ _ _) (QL.t3_26 _ _)) (QL.t3_26 _ _))) (q11_391 p r t)))
/-- ✱84·135 `⊢ :: κ ∈ Cls ex² excl . ≡ :. α, β ∈ κ . ⊃_{α,β} : ∃!α ∩ β . ≡ . α = β`. The two halves apart, from
    ✱84·134 and ✱84·133: for α = β, ∃!α ∩ β is ∃!α. PM has a chain of equivalences from ✱84·133. κ has the premise
    that some φ! gives it, which PM does not print (`not_qthm_star84_135_without_given`). -/
theorem q84_135 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (symAll fun α => symAll fun β => imp (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
    (iff (∃!ₖ α ∩ₖ β) (α =ₖ β)))) :=
  let a := Arg.app (V := V) (.cls k)
  let p := fun φ θ => QF.and (a φ ∈ₖ κ) (a θ ∈ₖ κ)
  let t := fun φ θ => imp (p φ θ) (iff (∃!ₖ a φ ∩ₖ a θ) (a φ =ₖ a θ))
  have f := qiffMp (q84_134 hκ)
  qiffI
    (q10_11_21 fun φ => q10_11_21 fun θ => qded (
      have b := qimpMpH (QL.t3_27 _ _) (qweak (qsyl f (q11_1 (fun x y => imp (p x y)
        (QF.and (QF.and (∃!ₖ a x) (∃!ₖ a y)) (imp (∃!ₖ a x ∩ₖ a y) (a x =ₖ a y)))) φ θ)))
      qiffUnder (qsyl b (QL.t3_27 _ _)) (qded (qexOut (qweak (qsyl b (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))
        fun _ => qsyl (qmeetIn (QL.t3_27 _ _) (qeqTake (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _))) (qexOfMem _ _)))))
    (qsyl (qcomp
      (q10_11_21 fun φ => q10_11_21 fun θ => qsyl (q11_1 t φ θ)
        (qsyl (qimpCongr (QL.t2_08 _) (QL.t3_26 _ _)) (QL.t3_31 _ _ _)))
      (q10_11_21 fun φ => qded (
        have b := qimpMpH (qsyl (QL.t3_27 _ _) (qiffMp (QL.t4_24 _))) (qweak (q11_1 (S := S) t φ φ))
        qexOut (qmprIff (qput ((Arg.isKind (.cls k)).reflX ((Arg.isKind _).red_p φ))) b)
          fun _ => qsyl (qmeetL (QL.t3_27 _ _)) (qexOfMem _ _)))) (qiffMpr (q84_133 hκ)))
/-- ✱84·14 `⊢ : κ ∈ Cls² excl . ≡ . ∈ ↾ κ ∈ Cls → 1`. "This proposition is important, since it enables us to apply the
    propositions of ✱81 to ∈_Δ'κ when κ ∈ Cls² excl" (p. 543). The two halves apart, at values. PM has a chain of
    equivalences. κ has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star84_14_without_given`). -/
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
/-- ✱84·2 `⊢ . Λ ∩ Cls ∈ Cls ex² excl`. Λ ∩ Cls is the null-class of classes. PM's Dem. -/
theorem q84_2 [Reducibility S] : QThm S ((Λₖ : Sym V (.cls (.cls k))) ∩ₖ 𝐂𝐥𝐬ₖ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) :=
  QThm.mp (q10_11 fun φ => q10_11 fun _ =>
    qclash (qmeetL (QL.t3_26 _ _)) (qput (qsym24_105 (Arg.app (.cls k) φ))))
    (qiffMpr (q84_135 (qgivenInter _ _)))
/-- ✱84·21 `⊢ . 1(Cls) ⊂ Cls² excl`. On 1(Cls) see `QF.symOneCls`. PM's Dem. -/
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
/-- ✱84·22 `⊢ . 1 ∈ Cls ex² excl`. PM's Dem. -/
theorem q84_22 [Reducibility S] : QThm S ((𝟏ₖ : Sym V (.cls (.cls k))) ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) :=
  QThm.mp (q10_11 fun _ => q10_11 fun _ => qimpIffSymm (qsyl (q52_46 _ _) (QL.t3_27 _ _)))
    (qiffMpr (q84_135 qgivenOne))
/-- The class β̂(β = α) that ι'α is belongs to Cls² excl for any α. -/
theorem qexclUnit [Reducibility S] (α : Sym V (.cls k)) : QThm S (symUnit α ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) :=
  QThm.mp (q10_11 fun _ => q10_11 fun _ => qsyl (QL.t3_26 _ _)
    (qeqTransUnder (qsyl (QL.t3_26 _ _) (qiffMp (qmemUnit _ α)))
      (qturnUnder (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ α)))))) (qiffMpr (q84_11 (qkfunUnit.1 α)))
/-- ✱84·23 `⊢ . ι'α ∈ Cls² excl` [✱84·21 . ✱52·22] By ✱84·11: two members of ι'α are both α (`qexclUnit`). PM takes it
    from ✱84·21. α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star84_23_without_given`). -/
theorem q84_23 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (ιₖ ʻₖ α) fun μ => μ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) :=
  QThm.mp (qexclUnit α) (qiffMpr ((qrelIota.is hα).at (qextMem _)))
/-- ✱84·24 `⊢ : ∃!α . ⊃ . ι'α ∈ Cls ex² excl`. PM's Dem., Λ ∼∈ ι'α being had from α ≠ Λ. -/
theorem q84_24 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (imp (∃!ₖ α) (symDesc (ιₖ ʻₖ α) fun μ => μ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) :=
  have g := qnonemptyGiven (S := S) α
  have d := qmpIff (QL.t2_08 _) (qsym24_54Under g)
  have n := qrefute (qturnUnder (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit Λₖ α)))) (qweak d)
  qmprIff (qsyl (qcomp (qput (qexclUnit α)) n) (qiffMpr (q84_13 _))) (qiotaUnder g (qextMem _))
/-- ✱84·241 `⊢ . ι''α ∈ Cls ex² excl`. PM's Dem. -/
theorem q84_241 [Reducibility S] (α : Sym V (.cls k)) : QThm S (ιₖ ʻʻₖ α ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) :=
  QThm.mp (q10_11 fun _ => q10_11 fun _ =>
    qimpIffSymm (qsyl (qcomp (qsubTake (qput (q52_3 α)) (QL.t3_26 _ _))
      (qsubTake (qput (q52_3 α)) (QL.t3_27 _ _))) (qsyl (q52_46 _ _) (QL.t3_27 _ _))))
    (qiffMpr (q84_135 ((qkfunImg ιₖ).1 α)))
/-- ✱84·242 `⊢ : κ ⊂ 1 . ⊃ . κ ∈ Cls ex² excl` [✱52·46 . ✱84·135] The hint. κ has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star84_242_without_given`). -/
theorem q84_242 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (κ ⊂ₖ 𝟏ₖ) (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) :=
  qsyl (q10_11_21 fun _ => q10_11_21 fun _ => qded (
    have s := QL.t3_26 (S := S) (κ ⊂ₖ 𝟏ₖ) _
    qimpIffSymm (qsyl (qcomp (qsubTake s (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
      (qsubTake s (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (qsyl (q52_46 _ _) (QL.t3_27 _ _)))))
    (qiffMpr (q84_135 hκ))
/-- If H implies κ ∈ Cls² excl, then under H any two distinct members of κ have no common member. -/
theorem qexclOut [Reducibility S] {H : QF V} {κ : Sym V (.cls (.cls k))} (h : QThm S (imp H (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ))) :
    QThm S (imp H (symCls2Excl κ)) :=
  qsyl h (qofMem qextExcl _ (fun φ => qiffMp (q84_1 ((Arg.isKind _).red_p φ))) κ)
/-- ✱84·25 `⊢ : κ ∈ Cls² excl . λ ⊂ κ . ⊃ . λ ∈ Cls² excl`. PM's Dem. λ, `lam` in Lean, has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star84_25_without_given`). -/
theorem q84_25 [Reducibility S] {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ⊂ₖ κ)) (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) :=
  let a := Arg.app (V := V) (.cls k)
  have e := qexclOut (S := S) (QL.t3_26 (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ⊂ₖ κ))
  qsyl (q10_11_21 fun φ => q10_11_21 fun θ => qded (
    have m := qsyl (QL.t3_27 (S := S) _ (QF.and (QF.and (a φ ∈ₖ lam) (a θ ∈ₖ lam)) (a φ ≠ₖ a θ))) (QL.t3_26 _ _)
    have s := qweak (QL.t3_27 (S := S) (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ⊂ₖ κ))
    qimpMpH (qcomp (qcomp (qsubTake s (qsyl m (QL.t3_26 _ _))) (qsubTake s (qsyl m (QL.t3_27 _ _))))
      (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qweak (qsyl e (q11_1 (fun x y =>
        imp (QF.and (QF.and (a x ∈ₖ κ) (a y ∈ₖ κ)) (a x ≠ₖ a y)) (a x ∩ₖ a y =ₖ Λₖ)) φ θ)))))
    (qiffMpr (q84_1 hlam))
/-- ✱84·26 `⊢ : κ ∈ Cls ex² excl . λ ⊂ κ . ⊃ . λ ∈ Cls ex² excl`. PM's Dem. λ, `lam` in Lean, has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star84_26_without_given`). -/
theorem q84_26 [Reducibility S] {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (lam ⊂ₖ κ)) (lam ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) :=
  have e := qsyl (QL.t3_26 (S := S) (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (lam ⊂ₖ κ)) (qiffMp (q84_13 κ))
  qsyl (qcomp (qsyl (qcomp (qsyl e (QL.t3_26 _ _)) (QL.t3_27 _ _)) (q84_25 κ hlam))
    (qrefute (qsubTake (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _)) (qweak (qsyl e (QL.t3_27 _ _)))))
    (qiffMpr (q84_13 lam))
/-- ✱84·28 `⊢ : κ ∈ Cl excl'γ . λ ⊂ κ . γ ⊂ δ . ⊃ . λ ∈ Cl excl'δ`. PM's Dem. λ and δ (`lam` in Lean) have the premise
    that some φ! gives each, which PM does not print (`not_qthm_star84_28_without_given_lambda`,
    `not_qthm_star84_28_without_given_δ`). -/
theorem q84_28 [Reducibility S] {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam))
    {δ : Sym V (.cls (.cls k))} (hδ : QThm S (symGiven δ)) :
    QThm S (imp (QF.and (QF.and (symClExcl γ fun μ => κ ∈ₖ μ) (lam ⊂ₖ κ)) (γ ⊂ₖ δ)) (symClExcl δ fun μ => lam ∈ₖ μ)) :=
  have a := qrelCl.imp (S := S) γ (G := fun μ => κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ ∩ₖ μ) ((qmapInterR _).ext (qextMemCls κ))
  have b := qsyl (qmeetR a) (qofMem (qextSubL γ) _ (fun φ => qiffMp (qrelCl.partAt γ φ)) κ)
  have c := q84_12 hlam hδ
  qsyl (qcomp (qweak (qsyl (qandMono (qmeetL a) (QL.t2_08 _)) (q84_25 κ hlam)))
    (qsyl (qcomp (qweak (qsyl (qcomp (QL.t3_27 _ _) (qweak b)) (qsym22_44 lam κ γ))) (QL.t3_27 _ _))
      (qsym22_44 lam γ δ)))
    (qiffMpr (qiffTrans (QThm.mp c (QL.t3_26 _ _)) (QThm.mp c (QL.t3_27 _ _))))
end Special

/-! ## ✱84·3 to ✱84·37 -/
section Selections
variable (κ : Sym V (.cls (.cls k))) (R : Sym V (.rel k (.cls k))) (x : Sym V k) (α : Sym V (.cls k))
/-- κ ∈ Cls² excl under H gives ∈ ↾ κ ∈ Cls → 1 under H (✱84·14), for any κ: this is what makes ✱81 applicable. -/
theorem qexclMany [Reducibility S] {H : QF V} {κ : Sym V (.cls (.cls k))} (h : QThm S (imp H (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ))) :
    QThm S (imp H (ϵₖ ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qsyl h (qofMem (G := fun κ => ϵₖ ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) ((qkfunLimCdom ϵₖ).ext (qextMem _)) _
    (fun φ => qiffMp (q84_14 ((Arg.isKind _).red_p φ))) κ)
/-- ✱84·3 `⊢ : κ ∈ Cls² excl . ⊃ . ∈_Δ'κ ⊂ 1 → 1` [✱84·14 . ✱81·1] By the lines of ✱81·1, which has a premise on κ,
    under the hypothesis (`qexclMany`). -/
theorem q84_3 [Reducibility S] : QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ν ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  have e := QL.t2_08 (S := S) (κ ∈ₖ (𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ : Sym V (.cls (.cls (.cls k)))))
  qmprIff (q10_11_21 fun φ => qded (
      have h := qselsOfCls (R := Arg.app (.rel k (.cls k)) φ) (qput qgivenMembership) (QL.t3_27 _ _)
      qoneBoth (qselsOne h) (qselsMany (qweak (qexclMany e)) h)))
    (qselsUnder (qput qgivenMembership) (qsyl e (qmemGiven κ _)) (qextSubL _))
/-- ✱84·31 `⊢ : κ ∈ Cls² excl . R ∈ ∈_Δ'κ . x ∈ D'R . ⊃ . E!R̆'x` [✱84·14 . ✱81·11] The hint. -/
theorem q84_31 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))
      (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
    (symE (R̆ₖ ʻₖ x))) :=
  qsyl (qandMono (qcomp (qexclMany (QL.t3_26 _ _)) (QL.t3_27 _ _)) (QL.t2_08 _))
    (qsyl (q81_11 ϵₖ R κ x) (QL.t3_26 _ _))
/-- ✱84·32 `⊢ : κ ∈ Cls² excl . R ∈ ∈_Δ'κ . x ∈ D'R . ⊃ . x ∈ R̆'x . R̆'x ∈ κ` [✱84·14 . ✱81·11 . ✱35·101] The hint.
    -/
theorem q84_32 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))
      (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
    (QF.and (symDesc (R̆ₖ ʻₖ x) fun β => x ∈ₖ β) (symDesc (R̆ₖ ʻₖ x) fun β => β ∈ₖ κ))) :=
  qsyl (qandMono (qcomp (qexclMany (QL.t3_26 _ _)) (QL.t3_27 _ _)) (QL.t2_08 _))
    (qsyl (qsyl (q81_11 ϵₖ R κ x) (QL.t3_27 _ _)) (qcomp
      (qdescMono _ fun _ => qsyl (qlimL (QL.t2_08 _)) (qiffMp (q62_1 _ _)))
      (qdescMono _ fun _ => qlimR (QL.t2_08 _))))
/-- ✱84·33 `⊢ : κ ∈ Cls² excl . R ∈ ∈_Δ'κ . x ∈ D'R . ⊃ . R̆'x = (ια)(α ∈ κ . x ∈ α) = (κ ↿ ∈̆)'x` [✱84·14 . ✱81·12]
    The hint. -/
theorem q84_33 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))
      (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
    (QF.and
      (symDesc (R̆ₖ ʻₖ x) fun β => symDesc (fun α => QF.and (α ∈ₖ κ) (x ∈ₖ α)) fun γ => β =ₖ γ)
      (symDesc (fun α => QF.and (α ∈ₖ κ) (x ∈ₖ α)) fun β => symDesc ((κ ↿ₖ ϵₖ̆ₖ) ʻₖ x) fun γ => β =ₖ γ))) :=
  have h := qsyl (qandMono (qcomp (qexclMany (QL.t3_26 _ _)) (QL.t3_27 _ _)) (QL.t2_08 _))
    (q81_12 (S := S) ϵₖ R κ x)
  qcomp (qmpIff (qsyl h (QL.t3_26 _ _)) (qdescIffUnder _ fun _ => qdescCongrUnder _ fun _ =>
      qput (qandCongrR _ (q62_1 _ _))))
    (qmpIff (qsyl h (QL.t3_27 _ _)) (qdescCongrUnder _ fun _ => qput (qandCongrR _ (q62_1 _ _))))
/-- ✱84·34 `⊢ :. κ ∈ Cls² excl . R ∈ ∈_Δ'κ . ⊃ : xRα . ≡ . x ∈ α . x ∈ D'R . α ∈ κ` [✱81·13 . ✱84·14] The hint. -/
theorem q84_34 [Reducibility S] : QThm S (imp
    (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))
    (iff (symHolds x R α) (QF.and (QF.and (x ∈ₖ α) (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ)) (α ∈ₖ κ)))) :=
  qimpIffTransR (qsyl (qcomp (qexclMany (QL.t3_26 _ _)) (QL.t3_27 _ _)) (q81_13 ϵₖ R κ x α))
    (qandCongrL _ (qiffTrans (QL.t4_3 _ _) (qandCongrL _ (q62_1 x α))))
/-- ✱84·341 `⊢ : κ ∈ Cls² excl . R ∈ ∈_Δ'κ . ⊃ . R = D'R ↿ ∈ ↾ κ = ∈ ∩̇ D'R ↑ κ` [✱81·14 . ✱84·14] D'R ↿ ∈ ↾ κ is
    (D'R) ↿ ∈ ↾ κ, and ∈ ∩̇ D'R ↑ κ is ∈ ∩̇ {(D'R) ↑ κ}, as in ✱81·14. The hint. -/
theorem q84_341 [Reducibility S] : QThm S (imp
    (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))
    (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => R =ₖ symLimBoth γ ϵₖ κ)
      (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => symLimBoth γ ϵₖ κ =ₖ ϵₖ ∩̇ₖ (δ ⇡ₖ κ)))) :=
  qsyl (qcomp (qexclMany (QL.t3_26 _ _)) (QL.t3_27 _ _)) (q81_14 ϵₖ R κ)
/-- ✱84·342 `⊢ : κ ∈ Cls² excl . R ∈ ∈_Δ'κ . α ∈ κ . ⊃ . ι'R'α = α ∩ D'R` [✱81·15 . ✱84·14 . ✱62·2] The hint. -/
theorem q84_342 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (α ∈ₖ κ))
    (symDesc (symFnVia ιₖ (fun x => x) (R ʻₖ α)) fun β => symDesc (𝐃ₖ ʻₖ R) fun γ => β =ₖ α ∩ₖ γ)) :=
  have a := QL.t3_27 (S := S) (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (α ∈ₖ κ)
  have h := qsyl (qandMono (qcomp (qexclMany (QL.t3_26 _ _)) (QL.t3_27 _ _)) (QL.t2_08 _))
    (q81_15 (S := S) ϵₖ R κ α)
  qimpMpH h (qdescMonoH _ fun _ => qdescMonoH _ fun φ => qimpImpTrans
    (qsyl (qmembersAtUnder (qsyl a (qmemGiven α κ)) ((qmapInterR _).ext (Kind.ext_eqR (Arg.isKind _) _)))
      (QL.t3_26 _ _))
    (qput (qiffMp (QThm.mp (qsym22_51 (Arg.app _ φ) α) ((Arg.isKind _).congrR _ _ _)))))
/-- ✱84·35 `⊢ :. κ ∈ Cls ex² excl . ⊃ : R ∈ ∈_Δ'κ . ≡ . R ∈ 1 → 1 . R ⪽ ∈ ↾ κ . ᗡ'R = ᗡ'∈ ↾ κ`. ᗡ'∈ ↾ κ is ᗡ'(∈ ↾ κ).
    PM's Dem. -/
theorem q84_35 [Reducibility S] : QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (iff (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)
    (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R ⪽ₖ ϵₖ ↾ₖ κ)) (symDesc (ᗡₖ ʻₖ R) fun β =>
      symDesc (ᗡₖ ʻₖ (ϵₖ ↾ₖ κ)) fun γ => β =ₖ γ)))) :=
  let H := κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ
  have a := qiffMp (q84_13 (S := S) κ)
  have c := qeqTransUnder (qput (qcdomSelect κ)) (qclsEqUnder (qput (qgivenInter _ _)) (qmemGiven κ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)
    fun _ => qiffIn (qmeetL (QL.t3_27 _ _)) (qlessIn (QL.t3_27 _ _) (qrefute
      (qextGet (G := fun α => α ∈ₖ κ) (qextMem κ) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ _)))
        (qweak (QL.t3_27 _ _))) (qweak (qweak (qsyl a (QL.t3_27 _ _)))))))
  have e := fun {A : QF V} (g : QThm S (imp A (symGiven R))) =>
    qrelCdom.at2Under qrelCdom g (qput (qgivenLimCdom ϵₖ κ)) (G := fun β γ => β =ₖ γ)
      (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _
  qiffIn
    (have h := QL.t3_27 (S := S) H (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)
     have b := qoneBoth (qselsOne h) (qselsMany (qweak (qexclMany (qsyl a (QL.t3_26 _ _)))) h)
     qcomp (qcomp b (qselsLim h)) (qmprIff (qeqTransUnder (qselsCdom h) (qweak (qturnUnder c)))
       (e (qsyl b (qmemGiven R _)))))
    (have h := QL.t3_27 (S := S) H (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R ⪽ₖ ϵₖ ↾ₖ κ))
       (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (ᗡₖ ʻₖ (ϵₖ ↾ₖ κ)) fun γ => β =ₖ γ))
     have b := qsyl h (QL.t3_26 _ _)
     have o := qsyl b (QL.t3_26 _ _)
     qselsMake (qput qgivenMembership) (qoneL o)
       (qrSubOf fun _ _ => qlimL (qrSubTake (qweak (qsyl b (QL.t3_27 _ _))) (QL.t3_27 _ _)))
       (qeqTransUnder (qmpIff (qsyl h (QL.t3_27 _ _)) (e (qsyl o (qmemGiven R _)))) (qweak c)))
/-- ✱84·37 `⊢ : κ ∈ Cls² excl . ∃!∈_Δ'κ . ⊃ . κ ∈ Cls ex² excl` [✱83·1 . ✱84·13] The hint. -/
theorem q84_37 [Reducibility S] :
    QThm S (imp (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ∃!ₖ ν)) (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) :=
  qsyl (qandMono (QL.t2_08 _) (q83_1 κ)) (qiffMpr (q84_13 κ))
end Selections

/-! ## ✱84·4 to ✱84·43 -/
section Domains
variable (κ lam : Sym V (.cls (.cls k))) (R T : Sym V (.rel k (.cls k))) (x : Sym V k) (α μ : Sym V (.cls k))
/-- ✱84·4 `⊢ :. κ ∈ Cls² excl . R, S ∈ ∈_Δ'κ . ⊃ : D'R = D'S . ≡ . R = S` [✱81·2 . ✱84·14] The hint. -/
theorem q84_4 [Reducibility S] : QThm S (imp
    (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
      (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => T ∈ₖ ν)))
    (iff (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ =ₖ δ) (R =ₖ T))) :=
  qsyl (qcomp (qexclMany (QL.t3_26 _ _)) (QL.t3_27 _ _)) (q81_2 ϵₖ R T κ)
/-- ✱84·41 `⊢ : κ ∈ Cls² excl . ⊃ . D ↾ ∈_Δ'κ ∈ 1 → 1 . D''∈_Δ'κ sm ∈_Δ'κ` [✱81·21 . ✱84·14] "This is an important
    proposition, since it shows that, when κ is a Cls² excl, the number of classes that can be selected from κ is the
    product of the numbers of the various classes that are members of κ" (p. 545). By the lines of ✱81·21, which has a
    premise on κ, under the hypothesis. -/
theorem q84_41 [Reducibility S] :
    QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ↾ₖ ν ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ρ => symHolds (𝐃ₖ ʻʻₖ ν) 𝐬𝐦ₖ ρ))) :=
  have m := qexclMany (QL.t2_08 (S := S) (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ))
  have g := qmemGiven (S := S) κ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ
  have c := qsameCorr (H := κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (qrelDom (S := S)) ((qkfunSels ϵₖ).1 κ) fun φ θ => qded (
    have b := QL.t3_27 (S := S) (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
      (QF.and (Arg.app _ φ ∈ₖ symSelectionCls ϵₖ κ) (Arg.app _ θ ∈ₖ symSelectionCls ϵₖ κ))
    qselsDomEq (qweak m) (qselsOfCls (qput qgivenMembership) (qsyl b (QL.t3_26 _ _)))
      (qselsOfCls (qput qgivenMembership) (qsyl b (QL.t3_27 _ _))))
  qcomp (qmprIff (qcorrOne c) (qselsUnder (qput qgivenMembership) g ((qkfunLimCdom 𝐃ₖ).ext (qextMem _))))
    (qmprIff (qsimOf c) ((qrelSels qgivenMembership).at2Under (qrelSels qgivenMembership) g g
      (fun _ => (qmapImg 𝐃ₖ).ext (qextHoldsL 𝐬𝐦ₖ _)) fun _ => qextHoldsR 𝐬𝐦ₖ _))
/-- ✱84·411 `⊢ :. α ∈ κ . ⊃_α . μ ∩ α ∈ 1 : μ ⊂ s'κ : ⊃ . μ ∈ D''∈_Δ'κ` [✱81·212 . ✱62·2·3] The hint. κ and μ have the
    premise that some φ! gives each, which PM does not print (`not_qthm_star84_411_without_given_κ`,
    `not_qthm_star84_411_without_given_μ`). -/
theorem q84_411 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {μ : Sym V (.cls k)} (hμ : QThm S (symGiven μ)) :
    QThm S (imp (QF.and (symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻκ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)) :=
  qsyl (qiffMpr (qmeetMembership κ μ)) (qsyl (q81_212 qgivenMembership hκ hμ) (QL.t3_26 _ _))
/-- ✱84·412 `⊢ : κ ∈ Cls² excl . ⊃ . D''∈_Δ'κ = μ̂{α ∈ κ . ⊃_α . μ ∩ α ∈ 1 : μ ⊂ s'κ}` [✱81·22 . ✱84·14 . ✱62·2·3]
    "This proposition gives what might be taken as the definition of the class of selected classes" (p. 545). The
    hint, at each value of κ, and so for any κ. -/
theorem q84_412 [Reducibility S] : QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ ν =ₖ fun μ =>
    QF.and (symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻκ))) :=
  let C := fun κ : Sym V (.cls (.cls k)) => fun μ : Sym V (.cls k) =>
    QF.and (symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻκ)
  have f : KFun S C := .ofCls qextMeetMembers fun μ => Kind.ext_and
    (Kind.ext_all fun _ => Kind.ext_imp (qextMemCls _) (Kind.ext_const _)) (qmapSum.ext (qextSubR μ))
  have d := qofMem (G := fun κ => 𝐃ₖ ʻʻₖ symSelectionCls ϵₖ κ =ₖ C κ)
    (KMap.extEq (KMap.comp (qmapImg 𝐃ₖ) (qkfunSels ϵₖ).2) f.2) 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ (fun φ =>
      let K := Arg.app (.cls (.cls k)) φ
      have g := (Arg.isKind (S := S) (V := V) (.cls (.cls k))).red_p φ
      have a := qsyl (qiffMp (q84_14 g)) (q81_22 qgivenMembership g)
      qeqTransUnder (qsyl a (qselsOut ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))))
        (qput (qsymEqMem (qextMeets ϵₖ K) fun χ => qiffTrans
          (qsym20_3 (qextMeets ϵₖ K) ((Arg.isKind _).red_p χ)) (qmeetMembership K _)))) κ
  qmprIff d (qselsUnder (qput qgivenMembership) (qmemGiven κ _) ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _)))
/-- ✱84·42 `⊢ : κ ∈ Cls² excl . α ∈ κ . μ ∈ D''∈_Δ'κ . ⊃ . μ − α ∈ D''∈_Δ'(κ − ι'α)` [✱81·24 . ✱84·14 . ✱62·2] The
    hint. -/
theorem q84_42 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (α ∈ₖ κ)) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))
    (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ α)) fun ν => μ −ₖ α ∈ₖ 𝐃ₖ ʻʻₖ ν)) :=
  have a := QL.t3_26 (S := S) (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (α ∈ₖ κ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)
  have b := qsyl a (QL.t3_27 _ _)
  qmpIff (qsyl (qcomp (qcomp (qexclMany (qsyl a (QL.t3_26 _ _))) (QL.t3_27 _ _)) b) (q81_24 ϵₖ κ μ α))
    (qmembersAtUnder (qsyl b (qmemGiven α κ)) (Kind.ext_desc (F := fun ν β => μ −ₖ β ∈ₖ 𝐃ₖ ʻʻₖ ν) _
      fun _ => (qmapDiffR μ).ext (qextMem _)))
/-- ✱84·421 `⊢ : α ∈ κ . x ∈ α . μ ∈ D''∈_Δ'(κ − ι'α) . ⊃ . μ ∪ ι'x ∈ D''∈_Δ'κ` [✱81·25] The hint. -/
theorem q84_421 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (α ∈ₖ κ) (x ∈ₖ α)) (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ α)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))
    (symDesc (ιₖ ʻₖ x) fun β => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∪ₖ β ∈ₖ 𝐃ₖ ʻʻₖ ν)) :=
  qsyl (qandMono (qandMono (QL.t2_08 _) (qiffMpr (q62_1 x α))) (QL.t2_08 _)) (q81_25 ϵₖ κ μ x α)
/-- ✱84·422 `⊢ :. κ ∈ Cls² excl . α ∈ κ . μ ∩ α ∈ 1 . ⊃ : μ − α ∈ D''∈_Δ'(κ − ι'α) . ≡ . μ ∈ D''∈_Δ'κ` [✱81·26 .
    ✱84·14 . ✱62·2] The print of 1910 (p. 546) has D''∈_Δ'α at the end. α is a member of κ, so that this would have no
    meaning; the second edition has D''∈_Δ'κ (p. 522), as ✱81·26 gives. The hint. -/
theorem q84_422 [Reducibility S] : QThm S (imp (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (α ∈ₖ κ)) (μ ∩ₖ α ∈ₖ 𝟏ₖ))
    (iff (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ α)) fun ν => μ −ₖ α ∈ₖ 𝐃ₖ ʻʻₖ ν)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))) :=
  have a := QL.t3_26 (S := S) (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (α ∈ₖ κ)) (μ ∩ₖ α ∈ₖ 𝟏ₖ)
  have b := qsyl a (QL.t3_27 _ _)
  have g := qsyl b (qmemGiven α κ)
  have m := qmprIff (QL.t3_27 _ _) (qmembersAtUnder g ((qmapInterR μ).ext (qextMem 𝟏ₖ)))
  qimpIffTrans (qimpIffSymm (qmembersAtUnder g (Kind.ext_desc (F := fun ν β => μ −ₖ β ∈ₖ 𝐃ₖ ʻʻₖ ν) _
      fun _ => (qmapDiffR μ).ext (qextMem _))))
    (qsyl (qcomp (qcomp (qexclMany (qsyl a (QL.t3_26 _ _))) b) m) (q81_26 ϵₖ κ μ α))
/-- ✱84·43 `⊢ :. α, β ∈ Cls² excl . s'α = s'β . ⊃ : α ⊂ D''∈_Δ'β . ≡ . β ⊂ D''∈_Δ'α`. "This proposition applies to
    such cases as the relations of rows and columns" (p. 541). PM's α and β, classes of classes here, are κ and `lam`
    in Lean. PM's Dem., the two halves apart (`qmeetMembersTurn`). -/
theorem q84_43 [Reducibility S] : QThm S (imp (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) (sʻκ =ₖ sʻlam))
    (iff (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => κ ⊂ₖ 𝐃ₖ ʻʻₖ ν) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => lam ⊂ₖ 𝐃ₖ ʻʻₖ ν))) :=
  let C := fun κ : Sym V (.cls (.cls k)) => fun μ : Sym V (.cls k) =>
    QF.and (symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻκ)
  have d : ∀ κ lam : Sym V (.cls (.cls k)), QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
      (iff (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => lam ⊂ₖ 𝐃ₖ ʻʻₖ ν) (lam ⊂ₖ C κ))) := fun κ lam =>
    qimpIffTrans (qselsUnder (qput qgivenMembership) (qmemGiven κ _) ((qmapImg 𝐃ₖ).ext (qextSubR lam)))
      (qsyl (qsyl (q84_412 κ) (qselsOut ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _)))) (qextSubR lam _ _))
  have a := QL.t3_26 (S := S) (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) (sʻκ =ₖ sʻlam)
  qimpIffTrans (qsyl (qsyl a (QL.t3_27 _ _)) (d lam κ)) (qimpIffTrans
    (qiffIn (qmeetMembersTurn (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _))
      (qmeetMembersTurn (qweak (qturnUnder (QL.t3_27 _ _))) (QL.t3_27 _ _)))
    (qimpIffSymm (qsyl (qsyl a (QL.t3_26 _ _)) (d κ lam))))
end Domains

/-! ## ✱84·5 to ✱84·55 -/
section Images
variable (R : Sym V (.rel k l)) (β : Sym V (.cls l))
/-- T''κ is in Cls² excl under H if F preserves identity, αTy implies α = Fy at all values, and under H a common
    member of Fy and Fz for y and z in κ implies y = z at all values. -/
theorem qexclImage [Reducibility S] {H : QF V} {T : Sym V (.rel (.cls k) l)} {F : Sym V l → Sym V (.cls k)}
    (f : KMap S F) (v : ∀ φ θ, QThm S (imp (symHolds (Arg.app (.cls k) φ) T (Arg.app l θ))
      (Arg.app (.cls k) φ =ₖ F (Arg.app l θ)))) (κ : Sym V (.cls l))
    (h : ∀ ξ θ χ, QThm S (imp (QF.and H (QF.and (QF.and (Arg.app l θ ∈ₖ κ) (Arg.app l χ ∈ₖ κ))
      (QF.and (Arg.app k ξ ∈ₖ F (Arg.app l θ)) (Arg.app k ξ ∈ₖ F (Arg.app l χ)))))
      (Arg.app l θ =ₖ Arg.app l χ))) : QThm S (imp H (T ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) :=
  qsyl (qmanyMake (qgivenLimCdom _ _) fun ξ φ ψ =>
    let A := Arg.app (.cls k) φ
    let B := Arg.app (.cls k) ψ
    let x := Arg.app k ξ
    let P := ϵₖ ↾ₖ (T ʻʻₖ κ)
    let D := QF.and (symHolds x P A) (symHolds x P B)
    have d := QL.t3_27 (S := S) H D
    have a := qsyl d (QL.t3_26 _ _)
    have b := qsyl d (QL.t3_27 _ _)
    qexOut (qsyl (qlimR a) (qiffMp (qsym37_1 T κ A))) fun θ =>
      let U := QF.and (Arg.app l θ ∈ₖ κ) (symHolds A T (Arg.app l θ))
      have u := QL.t3_27 (S := S) (QF.and H D) U
      qexOut (qweak (qsyl (qlimR b) (qiffMp (qsym37_1 T κ B)))) fun χ =>
        have w := QL.t3_27 (S := S) (QF.and (QF.and H D) U)
          (QF.and (Arg.app l χ ∈ₖ κ) (symHolds B T (Arg.app l χ)))
        have e := qweak (A := QF.and (Arg.app l χ ∈ₖ κ) (symHolds B T (Arg.app l χ)))
          (qsyl (qsyl u (QL.t3_27 _ _)) (v φ θ))
        have g := qsyl (qsyl w (QL.t3_27 _ _)) (v ψ χ)
        have m := qcomp (qweak (qsyl u (QL.t3_26 _ _))) (qsyl w (QL.t3_26 _ _))
        have p := qeqTake e (qweak (qweak (qsyl (qlimL a) (qiffMp (q62_1 x A)))))
        have q := qeqTake g (qweak (qweak (qsyl (qlimL b) (qiffMp (q62_1 x B)))))
        have r := qsyl (qcomp (qweak (qweak (QL.t3_26 _ _))) (qcomp m (qcomp p q))) (h ξ θ χ)
        qeqTransUnder e (qeqTransUnder (qsyl r (f _ _)) (qturnUnder g)))
    (qiffMpr (q84_14 (qsymGivenImg T κ)))
/-- R⃗''κ belongs to Cls² excl under H if R ↾ κ belongs to Cls → 1 under H. -/
theorem qexclReferents [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (h : QThm S (imp H (R ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) : QThm S (imp H (R⃗ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) :=
  qexclImage (qkfunReferents R).2 (fun φ θ => qiffMp ((qrelReferents R).2 φ θ)) κ fun ξ θ χ =>
    have a := QL.t3_27 (S := S) H (QF.and (QF.and (Arg.app l θ ∈ₖ κ) (Arg.app l χ ∈ₖ κ))
      (QF.and (Arg.app k ξ ∈ₖ symRefCls R (Arg.app l θ)) (Arg.app k ξ ∈ₖ symRefCls R (Arg.app l χ))))
    have m := qsyl a (QL.t3_26 _ _)
    have n := qsyl a (QL.t3_27 _ _)
    qmanyOut (qweak h)
      (qlimIn (qsyl (qsyl n (QL.t3_26 _ _)) (qiffMp (qmemReferents R _ _))) (qsyl m (QL.t3_26 _ _)))
      (qlimIn (qsyl (qsyl n (QL.t3_27 _ _)) (qiffMp (qmemReferents R _ _))) (qsyl m (QL.t3_27 _ _)))
/-- R⃗''κ belongs to Cls ex² excl under H if H implies R ↾ κ ∈ Cls → 1 and κ ⊂ ᗡ'R for the class that ᗡ'R is. -/
theorem qexclNonemptyReferents [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (h : QThm S (imp H (R ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (s : QThm S (imp H (κ ⊂ₖ symCdomCls R))) :
    QThm S (imp H (R⃗ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) :=
  qsyl (qcomp (qexclReferents h) (qabsurd (qexOut
    (qsyl (QL.t3_27 _ _) (qiffMp ((qrelReferents R).mem Λₖ κ))) fun θ =>
      have m := QL.t3_27 (S := S) (QF.and H (Λₖ ∈ₖ R⃗ₖ ʻʻₖ κ))
        (QF.and (Arg.app l θ ∈ₖ κ) (Λₖ =ₖ symRefCls R (Arg.app l θ)))
      qclash (qsyl (qsubTake (qweak (qweak s)) (qsyl m (QL.t3_26 _ _))) (qiffMp (qsym33_41 R _)))
        (qsyl (qturnUnder (qsyl m (QL.t3_27 _ _))) (qiffMpr (qsym24_51n ((qkfunReferents R).1 _)))))))
    (qiffMpr (q84_13 _))
/-- ✱84·5 `⊢ : R ∈ Cls → 1 . ⊃ . R⃗''ᗡ'R ∈ Cls ex² excl`. "It might be supposed that the converse of the above would
    also hold. But this is not the case" (p. 546). By the lemma of ✱84·52 (`qexclNonemptyReferents`), with ᗡ'R for κ.
    PM goes by ✱84·134. -/
theorem q84_5 [Reducibility S] : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => R⃗ₖ ʻʻₖ γ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) :=
  qcdomPut (qmemGiven R _) ((qmapImg R⃗ₖ).ext (qextMem _))
    (qexclNonemptyReferents (qoneClsSubR (qput (qgivenLimCdom _ _)) (QL.t2_08 _) (qput (qsym35_441 R _)))
      (qput (qsym22_42 _)))
/-- ✱84·51 `⊢ : R ↾ κ ∈ Cls → 1 . ⊃ . R⃗''κ ∈ Cls² excl`. By ✱84·14, at a common member of R⃗'y and R⃗'z
    (`qexclImage`). PM goes by ✱84·11. -/
theorem q84_51 [Reducibility S] (κ : Sym V (.cls l)) : QThm S (imp (R ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R⃗ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) :=
  qexclReferents (QL.t2_08 _)
/-- ✱84·52 `⊢ : R ↾ κ ∈ Cls → 1 . κ ⊂ ᗡ'R . ⊃ . R⃗''κ ∈ Cls ex² excl`. PM's Dem., Λ ∼∈ R⃗''κ being had at each member
    of κ. -/
theorem q84_52 [Reducibility S] (κ : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => κ ⊂ₖ γ))
    (R⃗ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) :=
  qexclNonemptyReferents (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qrelCdom.imp R (qextSubR κ)))
/-- ✱84·521 `⊢ : R⃗ ↾ β ∈ 1 → 1 . R⃗''β ∈ Cls² excl . ⊃ . R ↾ β ∈ Cls → 1`. If xRy and xRz, for y and z in β, then
    R⃗'y and R⃗'z are one member of R⃗''β by ✱84·14, and so y = z. PM goes by ✱84·11 and ✱74·62. -/
theorem q84_521 [Reducibility S] :
    QThm S (imp (QF.and (R⃗ₖ ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R⃗ₖ ʻʻₖ β ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  let H := QF.and (R⃗ₖ ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R⃗ₖ ʻʻₖ β ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
  have f := qrelReferents (S := S) R
  have v := fun θ : V l.ty => QThm.mp ((Arg.isKind _).reflX (f.1.1 (Arg.app l θ)))
    (qiffMpr (f.val _ ((Arg.isKind l).red_p θ)))
  qmanyMake (qgivenLimCdom R β) fun φ θ χ =>
    let x := Arg.app k φ
    let y := Arg.app l θ
    let z := Arg.app l χ
    have a := QL.t3_27 (S := S) H (QF.and (symHolds x (R ↾ₖ β) y) (symHolds x (R ↾ₖ β) z))
    have b := qsyl a (QL.t3_26 _ _)
    have c := qsyl a (QL.t3_27 _ _)
    have u := qsyl (qcomp (qlimR b) (qput (v θ))) (qimgHas R⃗ₖ _ y β)
    have w := qsyl (qcomp (qlimR c) (qput (v χ))) (qimgHas R⃗ₖ _ z β)
    have e := qmanyOut (qweak (qexclMany (QL.t3_27 _ _)))
      (qlimIn (qsyl (qlimL b) (qsyl (qiffMpr (qmemReferents R x y)) (qiffMpr (q62_1 _ _)))) u)
      (qlimIn (qsyl (qlimL c) (qsyl (qiffMpr (qmemReferents R x z)) (qiffMpr (q62_1 _ _)))) w)
    qmanyOut (qweak (qoneR (QL.t3_26 _ _))) (qlimIn (qput (v θ)) (qlimR b))
      (qlimIn (qsyl e (qiffMpr (f.val _ ((Arg.isKind l).red_p χ)))) (qlimR c))
/-- ✱84·522 `⊢ :. β ⊂ ᗡ'R . ⊃ : R ↾ β ∈ Cls → 1 . ≡ . R⃗ ↾ β ∈ 1 → 1 . R⃗''β ∈ Cls² excl`. From left to right R⃗ ↾ β ∈
    Cls → 1 is had at couples, and the rest is ✱84·51; from right to left it is ✱84·521. PM goes by ✱74·62 and ✱71·55.
    -/
theorem q84_522 [Reducibility S] : QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)
    (iff (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and (R⃗ₖ ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R⃗ₖ ʻʻₖ β ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)))) :=
  let D := symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ
  let H := QF.and D (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
  have s := qrelCdom.imp (S := S) R (qextSubR β)
  have f := qrelReferents (S := S) R
  have m := QL.t3_27 (S := S) D (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
  have o := qmanyMake (H := H) (qgivenLimCdom R⃗ₖ β) fun φ θ χ =>
    let A := Arg.app (.cls k) φ
    let y := Arg.app l θ
    let z := Arg.app l χ
    have a := QL.t3_27 (S := S) H (QF.and (symHolds A (R⃗ₖ ↾ₖ β) y) (symHolds A (R⃗ₖ ↾ₖ β) z))
    have b := qsyl a (QL.t3_26 _ _)
    have c := qsyl a (QL.t3_27 _ _)
    have e := qeqTransUnder (qturnUnder (qsyl (qlimL b) (f.half A y))) (qsyl (qlimL c) (f.half A z))
    qcdomOut (qsubTake (qweak (qweak s)) (qlimR b)) fun _ =>
      qmanyOut (qweak (qweak m)) (qlimIn (QL.t3_27 _ _) (qweak (qlimR b)))
        (qlimIn (qsyl (qeqTake (qweak e) (qsyl (QL.t3_27 _ _) (qiffMpr (qmemReferents R _ y))))
          (qiffMp (qmemReferents R _ z))) (qweak (qlimR c)))
  qiffUnder (qded (qcomp (qoneBoth (qput (QThm.mp f.one (q71_26 R⃗ₖ β))) o) (qsyl m (q84_51 R β))))
    (qput (q84_521 R β))
/-- ✱84·53 `⊢ : R ∈ Cls → 1 . κ ∈ Cls² excl . ⊃ . R'''κ ∈ Cls² excl`. PM's Dem., by the lemma of ✱84·51 with R''α for
    R⃗'y (`qexclImage`). -/
theorem q84_53 [Reducibility S] (κ : Sym V (.cls (.cls l))) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) (R ʻʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) :=
  let H := QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
  qexclImage (qmapImg R) (fun φ θ => qiffMp ((qrelEps R).2 φ θ)) κ fun ξ θ χ =>
    let A := Arg.app (.cls l) θ
    let B := Arg.app (.cls l) χ
    let x := Arg.app k ξ
    have a := QL.t3_27 (S := S) H (QF.and (QF.and (A ∈ₖ κ) (B ∈ₖ κ)) (QF.and (x ∈ₖ R ʻʻₖ A) (x ∈ₖ R ʻʻₖ B)))
    have b := qsyl a (QL.t3_26 _ _)
    have c := qsyl a (QL.t3_27 _ _)
    have n := qsyl (qmeetIn (qsyl c (QL.t3_26 _ _)) (qsyl c (QL.t3_27 _ _))) (qexOfMem x _)
    qexOut (qsyl (qcomp (qweak (QL.t3_26 _ _)) n) (q72_421 R A B)) fun _ =>
      qmanyOut (qweak (qweak (qexclMany (QL.t3_27 _ _))))
        (qlimIn (qsyl (qmeetL (QL.t3_27 _ _)) (qiffMpr (q62_1 _ _))) (qweak (qsyl b (QL.t3_26 _ _))))
        (qlimIn (qsyl (qmeetR (QL.t3_27 _ _)) (qiffMpr (q62_1 _ _))) (qweak (qsyl b (QL.t3_27 _ _))))
/-- ✱84·54 `⊢ : R ∈ 1 → Cls . κ ∈ Cls² excl . ⊃ . R̆'''κ ∈ Cls² excl` [✱84·53 R̆/R] The hint. -/
theorem q84_54 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) (R̆ₖ ʻʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) :=
  qsyl (qcomp (qconvOne 𝟏ₖ 𝐂𝐥𝐬ₖ (QL.t3_26 _ _)) (QL.t3_27 _ _)) (q84_53 R̆ₖ κ)
/-- ✱84·55 `⊢ . P_Δ''κ ∈ Cls² excl` [✱80·82] Nothing is asked of P and κ, although ✱80·82 has a premise on P. By the
    lemma of ✱84·51: a common member of P_Δ'α and P_Δ'β has α and β for its converse domain. So ✱80·82 is not used. -/
theorem q84_55 [Reducibility S] (P : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))) : QThm S (P𝚫ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) :=
  have g := qsymGivenImg (S := S) P𝚫ₖ κ
  QThm.mp g (qexclImage (qkfunSels P).2 (fun _ _ => qsyl (qiffMp (qselsAt P _ _)) (QL.t3_27 _ _)) κ
    fun ξ θ χ =>
      let R := Arg.app (.rel k l) ξ
      let A := Arg.app (.cls l) θ
      let B := Arg.app (.cls l) χ
      have a := QL.t3_27 (S := S) (symGiven (P𝚫ₖ ʻʻₖ κ)) (QF.and (QF.and (A ∈ₖ κ) (B ∈ₖ κ))
        (QF.and (R ∈ₖ symSelectionCls P A) (R ∈ₖ symSelectionCls P B)))
      have m := qsyl a (QL.t3_27 _ _)
      have c := qsyl (qsyl m (QL.t3_26 _ _)) (qiffMp (qselsIn P A R))
      have d := qsyl (qsyl m (QL.t3_27 _ _)) (qiffMp (qselsIn P B R))
      qeqTransUnder (qturnUnder (qsyl c (QL.t3_27 _ _))) (qsyl d (QL.t3_27 _ _)))
end Images

/-! ## ✱84·59 to ✱84·62 -/
section Sums
/-- ✱84·59 `⊢ : κ ∪ λ ∈ Cls² excl . ≡ . κ, λ ∈ Cls² excl . s'(κ − λ) ∩ s'λ = Λ`. PM's Dem. κ and λ (`lam` in Lean)
    have the premise that some φ! gives each, which PM does not print (`not_qthm_star84_59_without_given_κ`,
    `not_qthm_star84_59_without_given_lambda`). -/
theorem q84_59 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (iff (κ ∪ₖ lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) (sʻ(κ −ₖ lam) ∩ₖ sʻlam =ₖ Λₖ))) :=
  qiffTrans (q84_14 (qgivenUnion κ lam)) (qiffTrans (q74_821 ϵₖ κ lam)
    (qandIffCongr (qiffSymm (qandIffCongr (q84_14 hκ) (q84_14 hlam)))
      (qiffTrans (QThm.mp (q62_3 (κ −ₖ lam)) (qextInterEqL _ Λₖ _ _))
        (QThm.mp (q62_3 lam) (qextInterEq _ Λₖ _ _)))))
/-- ✱84·6 `⊢ :. κ ∩ λ = Λ . ⊃ : κ ∪ λ ∈ Cls² excl . ≡ . κ, λ ∈ Cls² excl . s'κ ∩ s'λ = Λ` [✱84·59 . ✱24·313] The hint.
    κ and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star84_6_without_given_κ`, `not_qthm_star84_6_without_given_lambda`). -/
theorem q84_6 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (iff (κ ∪ₖ lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) (sʻκ ∩ₖ sʻlam =ₖ Λₖ)))) :=
  have e := qmpIff (QL.t2_08 _) (qsym24_313 lam (qput hκ))
  qimpIffTransL (q84_59 hκ hlam) (Kind.qimpAndIffCongr (qput (QL.t4_2 _))
    (qsyl (qsyl e (qsumCongr _ _)) (qextInterEqL (sʻlam) Λₖ _ _)))
/-- ✱84·61 `⊢ :. β ∼∈ κ . ⊃ : κ ∪ ι'β ∈ Cls² excl . ≡ . κ ∈ Cls² excl . β ∩ s'κ = Λ` [✱51·211 . ✱53·02 . ✱84·23·6] The
    hint. κ and β have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star84_61_without_given_κ`, `not_qthm_star84_61_without_given_β`). -/
theorem q84_61 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) :
    QThm S (imp (β ∼∈ₖ κ) (iff (symDesc (ιₖ ʻₖ β) fun μ => κ ∪ₖ μ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (β ∩ₖ sʻκ =ₖ Λₖ)))) :=
  have d := qmeetTurn (qmpIff (QL.t2_08 _) (qunitNull (qput hβ) κ))
  have e := qsyl d (q84_6 hκ (qkfunUnit.1 β))
  qimpIffTransL ((qrelIota.is hβ).at ((qmapUnionR κ).ext (qextMem _)))
    (qimpIffTransR e (qandIffCongr (qiffTrans (QL.t4_3 _ _) (qand_true_left (qexclUnit β)))
      (qiffTrans (QThm.mp (qsumUnit hβ) (qextInterEq (sʻκ) Λₖ _ _))
        (qiffI (qmeetTurn (QL.t2_08 _)) (qmeetTurn (QL.t2_08 _))))))
/-- ✱84·62 `⊢ :. α ≠ β . ⊃ : ι'α ∪ ι'β ∈ Cls² excl . ≡ . α ∩ β = Λ` [✱84·61 . ✱51·15 . ✱53·02 . ✱84·23] The hint. α
    and β have the premise that some φ! gives each, which PM does not print (`not_qthm_star84_62_without_given_α`,
    `not_qthm_star84_62_without_given_β`). -/
theorem q84_62 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) :
    QThm S (imp (α ≠ₖ β) (iff (symDesc (ιₖ ʻₖ α) fun μ => symDesc (ιₖ ʻₖ β) fun ν => μ ∪ₖ ν ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (α ∩ₖ β =ₖ Λₖ))) :=
  have d := qiffMpr (qiffNeg (qiffTrans (qmemUnit β α) (qsym13_16 β α)))
  have e := qsyl d (q84_61 (qkfunUnit.1 α) hβ)
  qimpIffTransL ((qrelIota.is hα).at (Kind.ext_desc (F := fun ν μ => μ ∪ₖ ν ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) _
      fun φ => (qmapUnionL (Arg.app _ φ)).ext (qextMem _)))
    (qimpIffTransR e (qiffTrans (qand_true_left (qexclUnit α))
      (qiffTrans (QThm.mp (qsumUnit hα) (qextInterEq β Λₖ _ _))
        (qiffI (qmeetTurn (QL.t2_08 _)) (qmeetTurn (QL.t2_08 _))))))
end Sums
/-- For classes of terms ✱84·23 and ✱84·62 hold as printed: the premises on α and β are theorems there. -/
theorem check_star84_terms [Reducibility S] {a : Ty} (α β : Sym V (.cls (.ind a))) :
    QThm S (symDesc (ιₖ ʻₖ α) fun μ => μ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) ∧
    QThm S (imp (α ≠ₖ β) (iff (symDesc (ιₖ ʻₖ α) fun μ => symDesc (ιₖ ʻₖ β) fun ν => μ ∪ₖ ν ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
      (α ∩ₖ β =ₖ Λₖ))) :=
  ⟨q84_23 (Arg.given_cls α), q84_62 (Arg.given_cls α) (Arg.given_cls β)⟩
/-! ### What the counter-models use: a class with no member belongs to Cls² excl -/
section NothingExcl
variable {H : QF V} {κ γ : Sym V (.cls (.cls k))}
/-- κ ∈ Cls² excl, if κ has no member and a predicative function gives it, -/
theorem qnoneExcl [Reducibility S] (hκ : QThm S (symGiven κ))
    (b : ∀ φ, QThm S (imp H (.neg (Arg.app (.cls k) φ ∈ₖ κ)))) : QThm S (imp H (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) :=
  qsyl (q10_11_21 fun φ => q10_11_21 fun _ => qsyl (b φ) (qsyl (QThm.mp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
    (QL.t2_16 _ _)) (QL.t2_21 _ _))) (qiffMpr (q84_1 hκ))
/-- so that κ ∈ Cls ex² excl -/
theorem qnoneExExcl [Reducibility S] (hκ : QThm S (symGiven κ))
    (b : ∀ φ, QThm S (imp H (.neg (Arg.app (.cls k) φ ∈ₖ κ)))) : QThm S (imp H (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) :=
  qsyl (qcomp (qnoneExcl hκ b) (qnoneAny b Λₖ)) (qiffMpr (q84_13 κ))
/-- and κ ∈ Cl excl'γ, if one gives γ. -/
theorem qnoneClExcl [Reducibility S] (hκ : QThm S (symGiven κ)) (hγ : QThm S (symGiven γ))
    (b : ∀ φ, QThm S (imp H (.neg (Arg.app (.cls k) φ ∈ₖ κ)))) : QThm S (imp H (symClExcl γ fun μ => κ ∈ₖ μ)) :=
  have e := q84_12 hκ hγ
  qsyl (qsyl (qcomp (qnoneExcl hκ b) (qnoneSub γ b)) (qiffMpr (QThm.mp e (QL.t3_27 _ _))))
    (qiffMpr (QThm.mp e (QL.t3_26 _ _)))
/-- κ ∪ ι'β ∈ Cls² excl, if a predicative function gives β and none gives κ, so that κ ∪ ι'β = ι'β. -/
theorem qnoneUnitExcl [Reducibility S] (κ : Sym V (.cls (.cls k))) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) :
    QThm S (imp (.neg (symGiven κ)) (symDesc (ιₖ ʻₖ β) fun μ => κ ∪ₖ μ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) :=
  qmprIff (qextPut (G := fun μ => μ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (qextMem _) (qoffUnion κ (qkfunUnit.1 β)) (qput (qexclUnit β)))
    (qiotaUnder (qput hβ) ((qmapUnionR κ).ext (qextMem _)))
/-- A proposition about Cl excl'γ asserts that a predicative function gives γ. -/
theorem qclExclGiven [Reducibility S] (γ : Sym V (.cls (.cls k))) (G : Sym V (.cls (.cls (.cls k))) → QF V) :
    QThm S (imp (symClExcl γ G) (symGiven γ)) :=
  qsyl (Kind.descE fun μ => G (𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ ∩ₖ μ)) (qfnGiven 𝐂𝐥ₖ γ)
end NothingExcl
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱84·1 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ! gives κ,
    then the right member holds; the left, which says that κ is a member of a class, asserts that some φ! gives κ. -/
theorem not_qthm_star84_1_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symAll fun α => symAll fun β => imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β))
          (α ∩ₖ β =ₖ Λₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls))) (qmemGiven _ _)
      (q10_11_21 fun φ => q10_11_21 fun _ => qsyl (qnoneOff _ φ) (qsyl (QThm.mp
        (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t2_08 _))) (QL.t2_16 _ _)) (QL.t2_21 _ _))))
/-- ✱84·11 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ! gives
    κ, then the right member holds; the left, which says that κ is a member of a class, asserts that some φ! gives κ. -/
theorem not_qthm_star84_11_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symAll fun α => symAll fun β => imp
          (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (∃!ₖ α ∩ₖ β)) (α =ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls))) (qmemGiven _ _)
      (q10_11_21 fun φ => q10_11_21 fun _ => qsyl (qnoneOff _ φ) (qsyl (QThm.mp
        (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t2_08 _))) (QL.t2_16 _ _)) (QL.t2_21 _ _))))
/-- ✱84·12 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at γ = Λ, if no
    φ! gives κ, then the right member of the first equivalence holds; the left, which says that κ is a member of a
    class, asserts that some φ! gives κ. -/
theorem not_qthm_star84_12_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (γ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (QF.and (iff (symClExcl γ fun μ => κ ∈ₖ μ) (QF.and (symAll fun α => symAll fun β => imp
          (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β)) (α ∩ₖ β =ₖ Λₖ)) (κ ⊂ₖ γ)))
            (iff (QF.and (symAll fun α => symAll fun β => imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β))
              (α ∩ₖ β =ₖ Λₖ)) (κ ⊂ₖ γ)) (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (κ ⊂ₖ γ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (QThm.mp (qthm_withRed (h Λₖ taggedCls)) (QL.t3_26 _ _)))
      (qdescOut _ fun _ => (qmemGiven _ _)) (qcomp (q10_11_21 fun φ => q10_11_21 fun _ => qsyl (qnoneOff _ φ)
        (qsyl (QThm.mp (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t2_08 _))) (QL.t2_16 _ _)) (QL.t2_21 _ _)))
          (qnoneSub _ (qnoneOff _))))
/-- ✱84·12 is not a theorem for every Lean function γ of the type of a class of classes, in any system: at κ = Λ the
    right member of the first equivalence holds; the left, which is about Cl excl'γ, asserts that some φ! gives γ. -/
theorem not_qthm_star84_12_without_given_γ (S : Sys tagModel.den) :
    ¬ ∀ (γ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (QF.and (iff (symClExcl γ fun μ => κ ∈ₖ μ) (QF.and (symAll fun α => symAll fun β => imp
          (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β)) (α ∩ₖ β =ₖ Λₖ)) (κ ⊂ₖ γ)))
            (iff (QF.and (symAll fun α => symAll fun β => imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β))
              (α ∩ₖ β =ₖ Λₖ)) (κ ⊂ₖ γ)) (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (κ ⊂ₖ γ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (QThm.mp (qthm_withRed (h taggedCls Λₖ)) (QL.t3_26 _ _)))
      (qclExclGiven _ _) (qcomp (q10_11_21 fun φ => q10_11_21 fun _ => qsyl (qnoneNull φ)
        (qsyl (QThm.mp (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t2_08 _))) (QL.t2_16 _ _)) (QL.t2_21 _ _)))
          (qnoneSub _ qnoneNull)))
/-- ✱84·121 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at γ = Λ, if no
    φ! gives κ, then the right member holds; the left, which says that κ is a member of a class, asserts that some φ!
    gives κ. -/
theorem not_qthm_star84_121_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (γ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (symClExcl γ fun μ => κ ∈ₖ μ) (QF.and (symAll fun α => symAll fun β => imp
          (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (∃!ₖ α ∩ₖ β)) (α =ₖ β)) (κ ⊂ₖ γ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h Λₖ taggedCls))) (qdescOut _ fun _ => (qmemGiven _ _))
      (qcomp (q10_11_21 fun φ => q10_11_21 fun _ => qsyl (qnoneOff _ φ)
        (qsyl (QThm.mp (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t2_08 _))) (QL.t2_16 _ _)) (QL.t2_21 _ _)))
          (qnoneSub _ (qnoneOff _))))
/-- ✱84·121 is not a theorem for every Lean function γ of the type of a class of classes, in any system: at κ = Λ the
    right member holds; the left, which is about Cl excl'γ, asserts that some φ! gives γ. -/
theorem not_qthm_star84_121_without_given_γ (S : Sys tagModel.den) :
    ¬ ∀ (γ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (symClExcl γ fun μ => κ ∈ₖ μ) (QF.and (symAll fun α => symAll fun β => imp
          (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (∃!ₖ α ∩ₖ β)) (α =ₖ β)) (κ ⊂ₖ γ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls Λₖ))) (qclExclGiven _ _)
      (qcomp (q10_11_21 fun φ => q10_11_21 fun _ => qsyl (qnoneNull φ) (qsyl
        (QThm.mp (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t2_08 _))) (QL.t2_16 _ _)) (QL.t2_21 _ _)))
          (qnoneSub _ qnoneNull)))
/-- ✱84·131 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ! gives
    κ, then the right member holds; the left, which says that κ is a member of a class, asserts that some φ! gives κ. -/
theorem not_qthm_star84_131_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (QF.and (symAll fun α => symAll fun β => imp
          (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β)) (α ∩ₖ β =ₖ Λₖ)) (Λₖ ∼∈ₖ κ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls))) (qmemGiven _ _)
      (qcomp (q10_11_21 fun φ => q10_11_21 fun _ => qsyl (qnoneOff _ φ)
        (qsyl (QThm.mp (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t2_08 _))) (QL.t2_16 _ _)) (QL.t2_21 _ _)))
          (qnoneAny (qnoneOff _) _)))
/-- ✱84·132 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ! gives
    κ, then the right member holds; the left, which says that κ is a member of a class, asserts that some φ! gives κ. -/
theorem not_qthm_star84_132_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (QF.and (symAll fun α => symAll fun β => imp
          (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (∃!ₖ α ∩ₖ β)) (α =ₖ β)) (Λₖ ∼∈ₖ κ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls))) (qmemGiven _ _)
      (qcomp (q10_11_21 fun φ => q10_11_21 fun _ => qsyl (qnoneOff _ φ)
        (qsyl (QThm.mp (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t2_08 _))) (QL.t2_16 _ _)) (QL.t2_21 _ _)))
          (qnoneAny (qnoneOff _) _)))
/-- ✱84·133 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ! gives
    κ, then the right member holds; the left, which says that κ is a member of a class, asserts that some φ! gives κ. -/
theorem not_qthm_star84_133_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (QF.and (symAll fun α => symAll fun β => imp
          (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (∃!ₖ α ∩ₖ β)) (α =ₖ β)) (symAll fun α => imp (α ∈ₖ κ) (∃!ₖ α))))
            := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls))) (qmemGiven _ _)
      (qcomp (q10_11_21 fun φ => q10_11_21 fun _ => qsyl (qnoneOff _ φ)
        (qsyl (QThm.mp (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t2_08 _))) (QL.t2_16 _ _)) (QL.t2_21 _ _)))
          (q10_11_21 fun φ => qsyl (qnoneOff _ φ) (QL.t2_21 _ _))))
/-- ✱84·134 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ! gives
    κ, then the right member holds; the left, which says that κ is a member of a class, asserts that some φ! gives κ. -/
theorem not_qthm_star84_134_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (symAll fun α => symAll fun β => imp (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
          (QF.and (QF.and (∃!ₖ α) (∃!ₖ β)) (imp (∃!ₖ α ∩ₖ β) (α =ₖ β))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls))) (qmemGiven _ _)
      (q10_11_21 fun φ => q10_11_21 fun _ => qsyl (qnoneOff _ φ) (qsyl (QThm.mp (qsyl (QL.t3_26 _ _) (QL.t2_08 _))
        (QL.t2_16 _ _)) (QL.t2_21 _ _))))
/-- ✱84·135 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ! gives
    κ, then the right member holds; the left, which says that κ is a member of a class, asserts that some φ! gives κ. -/
theorem not_qthm_star84_135_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (symAll fun α => symAll fun β => imp (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
          (iff (∃!ₖ α ∩ₖ β) (α =ₖ β)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls))) (qmemGiven _ _)
      (q10_11_21 fun φ => q10_11_21 fun _ => qsyl (qnoneOff _ φ) (qsyl (QThm.mp (qsyl (QL.t3_26 _ _) (QL.t2_08 _))
        (QL.t2_16 _ _)) (QL.t2_21 _ _))))
/-- ✱84·14 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ! gives
    κ, then the right member holds; the left, which says that κ is a member of a class, asserts that some φ! gives κ. -/
theorem not_qthm_star84_14_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (ϵₖ ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls))) (qmemGiven _ _)
      (qoneR (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _)))))
/-- ✱84·23 is not a theorem for every Lean function α of the type of a class of classes, in any system: it is about ι'α,
    and so asserts that some φ! gives α. -/
theorem not_qthm_star84_23_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (ιₖ ʻₖ α) fun μ => μ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (Kind.descE _) (qfnGiven _ _)))
/-- ✱84·242 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ! gives
    κ, then the hypothesis holds, and the consequent, which says that κ is a member of a class, asserts that some φ!
    gives κ. -/
theorem not_qthm_star84_242_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (κ ⊂ₖ 𝟏ₖ) (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls)) (qmemGiven _ _) (qnoneSub _ (qnoneOff _)))
/-- ✱84·25 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ, if no
    φ! gives λ, then the hypothesis holds, and the consequent, which says that λ is a member of a class, asserts that
    some φ! gives λ. -/
theorem not_qthm_star84_25_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ⊂ₖ κ)) (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λₖ taggedCls)) (qmemGiven _ _)
      (qcomp (qnoneExcl qgivenNull qnoneNull) (qnoneSub _ (qnoneOff _))))
/-- ✱84·26 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ, if no
    φ! gives λ, then the hypothesis holds, and the consequent, which says that λ is a member of a class, asserts that
    some φ! gives λ. -/
theorem not_qthm_star84_26_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (QF.and (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) (lam ⊂ₖ κ)) (lam ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λₖ taggedCls)) (qmemGiven _ _)
      (qcomp (qnoneExExcl qgivenNull qnoneNull) (qnoneSub _ (qnoneOff _))))
/-- ✱84·28 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = γ = δ =
    Λ, if no φ! gives λ, then the hypothesis holds, and the consequent, which says that λ is a member of a class,
    asserts that some φ! gives λ. -/
theorem not_qthm_star84_28_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (γ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (κ : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))) (δ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (QF.and (QF.and (symClExcl γ fun μ => κ ∈ₖ μ) (lam ⊂ₖ κ)) (γ ⊂ₖ δ)) (symClExcl δ fun μ => lam ∈ₖ μ))
          := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λₖ Λₖ taggedCls Λₖ)) (qdescOut _ fun _ => (qmemGiven _ _))
      (qcomp (qcomp (qnoneClExcl qgivenNull qgivenNull qnoneNull) (qnoneSub _ (qnoneOff _))) (qnoneSub _ qnoneNull)))
/-- ✱84·28 is not a theorem for every Lean function δ of the type of a class of classes, in any system: at κ = λ = γ = Λ
    the hypothesis holds, and the consequent, which is about Cl excl'δ, asserts that some φ! gives δ. -/
theorem not_qthm_star84_28_without_given_δ (S : Sys tagModel.den) :
    ¬ ∀ (γ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (κ : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))) (δ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (QF.and (QF.and (symClExcl γ fun μ => κ ∈ₖ μ) (lam ⊂ₖ κ)) (γ ⊂ₖ δ)) (symClExcl δ fun μ => lam ∈ₖ μ))
          := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λₖ Λₖ Λₖ taggedCls)) (qclExclGiven _ _)
      (qcomp (qcomp (qnoneClExcl qgivenNull qgivenNull qnoneNull) (qnoneSub _ qnoneNull)) (qnoneSub _ qnoneNull)))
/-- ✱84·411 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at μ = Λ, if no
    φ! gives κ, then the hypothesis holds, and the consequent, which is about ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star84_411_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (μ : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (imp (QF.and (symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻκ))
          (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls Λₖ)) (qselsNeedsCls _ _ _)
      (qcomp (q10_11_21 fun φ => qsyl (qnoneOff _ φ) (QL.t2_21 _ _)) (qnoneSub _ qnoneNull)))
/-- ✱84·411 is not a theorem for every Lean function μ of the type of a class of classes, in any system: at κ = Λ, if no
    φ! gives μ, then the hypothesis holds, and the consequent, which says that μ is a member of a class, asserts that
    some φ! gives μ. -/
theorem not_qthm_star84_411_without_given_μ (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls cl))) (μ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻκ))
          (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λₖ taggedCls)) (qdescOut _ fun _ => (qmemGiven _ _))
      (qcomp (q10_11_21 fun φ => qsyl (qnoneNull φ) (QL.t2_21 _ _)) (qnoneSub _ (qnoneOff _))))
/-- ✱84·59 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ, if no
    φ! gives κ, then the left member holds; the right, which says that κ is a member of a class, asserts that some φ!
    gives κ. -/
theorem not_qthm_star84_59_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (κ ∪ₖ lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ))
          (sʻ(κ −ₖ lam) ∩ₖ sʻlam =ₖ Λₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h taggedCls Λₖ)))
      (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qmemGiven _ _))) (qnoneExcl (qgivenUnion _ _)
        (qnoneJoin (qnoneOff _) qnoneNull)))
/-- ✱84·59 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ, if no
    φ! gives λ, then the left member holds; the right, which says that λ is a member of a class, asserts that some φ!
    gives λ. -/
theorem not_qthm_star84_59_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (κ ∪ₖ lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ))
          (sʻ(κ −ₖ lam) ∩ₖ sʻlam =ₖ Λₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h Λₖ taggedCls)))
      (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qmemGiven _ _))) (qnoneExcl (qgivenUnion _ _)
        (qnoneJoin qnoneNull (qnoneOff _))))
/-- ✱84·6 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ, if no
    φ! gives κ, then the hypothesis and the left member of the equivalence hold; the right, which says that κ is a
    member of a class, asserts that some φ! gives κ. -/
theorem not_qthm_star84_6_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (iff (κ ∪ₖ lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ))
          (sʻκ ∩ₖ sʻlam =ₖ Λₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h taggedCls Λₖ)) (qnoneEq (qgivenInter _ _) qgivenNull
      (qnoneMeet _ (qnoneOff _)) qnoneNull) (qnoneExcl (qgivenUnion _ _) (qnoneJoin (qnoneOff _) qnoneNull))
        (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qmemGiven _ _))))
/-- ✱84·6 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ, if no
    φ! gives λ, then the hypothesis and the left member of the equivalence hold; the right, which says that λ is a
    member of a class, asserts that some φ! gives λ. -/
theorem not_qthm_star84_6_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (iff (κ ∪ₖ lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ))
          (sʻκ ∩ₖ sʻlam =ₖ Λₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h Λₖ taggedCls)) (qnoneEq (qgivenInter _ _) qgivenNull
      (qnoneMeet _ qnoneNull) qnoneNull) (qnoneExcl (qgivenUnion _ _) (qnoneJoin qnoneNull (qnoneOff _)))
        (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qmemGiven _ _))))
/-- ✱84·61 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at β = Λ, if no
    φ! gives κ, then κ ∪ ι'β = ι'β, and the hypothesis and the left member of the equivalence hold; the right, which
    says that κ is a member of a class, asserts that some φ! gives κ. -/
theorem not_qthm_star84_61_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (β : Sym tagModel.den (.cls (.ind .ind))) (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (β ∼∈ₖ κ) (iff (symDesc (ιₖ ʻₖ β) fun μ => κ ∪ₖ μ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
          (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (β ∩ₖ sʻκ =ₖ Λₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h Λₖ taggedCls)) (qnoneAny (qnoneOff _) _)
      (qnoneUnitExcl _ qgivenNull)
      (qsyl (QL.t3_26 _ _) (qmemGiven _ _)))
/-- ✱84·61 is not a theorem for every Lean function β of the type of a class of classes, in any system: at κ = Λ, if no
    φ! gives β, then the hypothesis and the right member of the equivalence hold; the left, which is about ι'β, asserts
    that some φ! gives β. -/
theorem not_qthm_star84_61_without_given_β (S : Sys tagModel.den) :
    ¬ ∀ (β : Sym tagModel.den (.cls cl)) (κ : Sym tagModel.den (.cls (.cls cl))),
      QThm S (imp (β ∼∈ₖ κ) (iff (symDesc (ιₖ ʻₖ β) fun μ => κ ∪ₖ μ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
          (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (β ∩ₖ sʻκ =ₖ Λₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedL (qthm_withRed (h taggedCls Λₖ)) (qnoneAny qnoneNull _)
      (qcomp (qnoneExcl qgivenNull qnoneNull) (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ (qnoneOff _))
        qnoneNull)) (qsyl (Kind.descE _) (qfnGiven _ _)))
/-- ✱84·62 is not a theorem for every Lean function α of the type of a class of classes, in any system: at β = Λ, if no
    φ! gives α, then the hypothesis and the right member of the equivalence hold; the left, which is about ι'α, asserts
    that some φ! gives α. -/
theorem not_qthm_star84_62_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (α ≠ₖ β) (iff (symDesc (ιₖ ʻₖ α) fun μ => symDesc (ιₖ ʻₖ β) fun ν => μ ∪ₖ ν ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
          (α ∩ₖ β =ₖ Λₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedL (qthm_withRed (h taggedCls Λₖ)) (QThm.mp (qeqGivenL _ _) (QL.t2_16 _ _))
      (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ (qnoneOff _)) qnoneNull) (qsyl (Kind.descE _) (qfnGiven _ _)))
/-- ✱84·62 is not a theorem for every Lean function β of the type of a class of classes, in any system: at α = Λ, if no
    φ! gives β, then the hypothesis and the right member of the equivalence hold; the left, which is about ι'β, asserts
    that some φ! gives β. -/
theorem not_qthm_star84_62_without_given_β (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (α ≠ₖ β) (iff (symDesc (ιₖ ʻₖ α) fun μ => symDesc (ιₖ ʻₖ β) fun ν => μ ∪ₖ ν ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
          (α ∩ₖ β =ₖ Λₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedL (qthm_withRed (h Λₖ taggedCls)) (QThm.mp (qeqGivenR _ _) (QL.t2_16 _ _))
      (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ qnoneNull) qnoneNull)
        (qdescOut _ fun _ => (qsyl (Kind.descE _) (qfnGiven _ _))))
end CounterModels
end PM

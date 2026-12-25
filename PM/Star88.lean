import PM.Star85
import PM.KindMultipliable
/-!
  ✱88: conditions for the existence of selections (1910 print, pp. 561–568; summary pp. 561–562, numbered items pp.
  562–568). The print has 46 numbered items: the definitions ✱88·01, ✱88·02 and ✱88·03 (p. 562) and 43 propositions,
  ✱88·1 to ✱88·53.

    ✱88·01   Rel Mult = P̂{∃!P_Δ'ᗡ'P}                                              Df   (`QF.symRelMult`)
    ✱88·02   Cls² Mult = κ̂{∃!∈_Δ'κ}                                              Df   (`QF.symCls2Mult`)
    ✱88·03   Mult ax . = :. κ ∈ Cls ex² excl . ⊃_κ : (∃μ) : α ∈ κ . ⊃_α . μ ∩ α ∈ 1   Df   (`QF.symMultAx`)

  What the number is for: the multiplicative axiom, and propositions that PM proves to be equivalent to it, Zermelo's
  axiom among them. PM does not assume it: "The existence of selections cannot, so far as is known at present, be proved
  in general" (p. 561). It is a definition here as there, and no proposition has it as a premise of the proof; where PM
  uses it, it is a hypothesis in the formula.

  State of the file: all 43 are stated and proved. PM's S is `T` in Lean,
  where S names the system, and λ is `lam`.

  Types. Mult ax is a proposition without a real letter, and PM writes no type for it. `symMultAx k` is Mult ax for
  classes of classes of things of the kind k. ✱88·3, ✱88·31 and ✱88·32 are about one kind. In ✱88·33 and ✱88·35 to
  ✱88·39 the two halves of PM's Dem. use it for two different kinds, since a class of classes that need not exclude one
  another is replaced by one that does, whose members are classes of couples (✱85·54, ✱85·63). So these equivalences are
  proved as schemata, with the types that each direction needs: each is stated as the product of two implications. In
  ✱88·34 Mult ax has one kind in both, and R two. Nothing here says that one kind would not do.

  Conditions that PM does not print. 9 of the 43 have a premise, on 9 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On P: ✱88·12.
  - On κ: ✱88·14, ·15, ·411, ·42, ·441 and ·53.
  - On λ: ✱88·11 and ·22.
  In each the proposition implies, for some values of the other letters, that some φ! gives the letter; the other 34
  propositions ask nothing of their letters. Without its premise none of the 9 is a theorem for every Lean function in
  the place of the letter (the counter-models at the end). For relations between terms and classes of terms the
  premises of ✱88·11, ·12, ·14 and ·15 are theorems (`check_star88_terms`); in the other five the letter is a class of
  classes.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In P_Δ'ᗡ'P, ∈_Δ'P↧''ᗡ'P, ∈_Δ'Cl ex'α and Cl'(Cls − ι'Λ) the inner description has the
  scope of ✱30·02 (`QF.symFnVia`). s'κ is a class that ✱40·02 defines, and no description.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared
  with the Gutenberg #78050 transcription. The transcription has "Cls² excl" for the "Cls ex² excl" of the print in
  ✱88·3, ✱88·31 and ✱88·32 and in the Dem.s of ✱88·31 to ✱88·35. Its Dem.s of ✱88·12 and ✱88·14 have a last line more
  than the print, the reference ✱88·2 (p. 563). No slip of the print was found.
  Every line of the Dem.s was also read for a line that is false, or that needs a hypothesis that is not printed. None
  was found. That is a reading, and not a proof of the lines.

  The ledger `data/star88_ledger.json` has a row for each proof of a numbered proposition, which compares its citations
  with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps.

  Names: `q88_1` is ✱88·1, and so on.
-/
namespace PM
namespace QF
open Arg (Sym)
variable {V : Ty → Type} {k l : Arg}
/-- ✱88·01 `Rel Mult = P̂{∃!P_Δ'ᗡ'P}` Df (p. 562): the multipliable relations. ᗡ'P has the scope of ✱30·02, and the
    description P_Δ'ᗡ'P has ∃!P_Δ'ᗡ'P for its scope. -/
@[reducible] def symRelMult : Sym V (.cls (.rel k l)) := fun P =>
  symDesc (symFnVia (symSelections P) (fun β => β) (symFn symCdom P)) fun μ => symNonempty μ
/-- ✱88·02 `Cls² Mult = κ̂{∃!∈_Δ'κ}` Df (p. 562): the multipliable classes of classes. -/
@[reducible] def symCls2Mult : Sym V (.cls (.cls (.cls k))) := fun κ =>
  symDesc (symFn (symSelections symMembership) κ) fun μ => symNonempty μ
/-- ✱88·03 `Mult ax . = :. κ ∈ Cls ex² excl . ⊃_κ : (∃μ) : α ∈ κ . ⊃_α . μ ∩ α ∈ 1` Df (p. 562): the multiplicative
    axiom, for classes of classes of things of the kind k. It is a proposition with apparent variables only, and PM
    writes it without a type; here the kind is written. It is an axiom in name only: nothing here asserts it. -/
@[reducible] def symMultAx (k : Arg) : QF V := symAll fun κ : Sym V (.cls (.cls k)) =>
  imp (symMem κ symClsEx2Excl) (symEx fun μ => symAll fun α => imp (symMem α κ) (symMem (symInter μ α) symOne))
end QF
/-- Rel Mult (✱88·01) -/
scoped notation "𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ" => QF.symRelMult
/-- Cls² Mult (✱88·02) -/
scoped notation "𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ" => QF.symCls2Mult
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l : Arg}

/-! ## ✱88·1 to ✱88·15: multipliable relations -/
/-! ### The two classes, for the proofs -/
section Signs
variable {H : QF V} {P : Sym V (.rel k l)} {κ : Sym V (.cls l)}
/-- (∃R) . R ∈ 1 → Cls . R ⪽ P . ᗡ'R = ᗡ'P, with the classes that ᗡ'R and ᗡ'P are, is extensional in P. -/
theorem qextRelMultAt [Reducibility S] : Kind.Ext S (Arg.el (.rel k l)) fun P : Sym V (.rel k l) =>
    symEx fun R => symSelectionCls P (symCdomCls P) R :=
  Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_and (Kind.ext_const _) (qextRSubR _))
    (qkfunCdom.ext (Kind.ext_eqR (Arg.isKind _) _))
/-- ∃!P_Δ'κ is (∃R) . R ∈ 1 → Cls . R ⪽ P . ᗡ'R = κ under H, if H implies that some φ! gives P and κ, -/
theorem qsomeSels [Reducibility S] (hP : QThm S (imp H (symGiven P))) (hκ : QThm S (imp H (symGiven κ))) :
    QThm S (imp H (iff (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (symEx fun R => symSelectionCls P κ R))) :=
  qimpIffTransR (qselsUnder hP hκ qextNonempty) (q10_11_281 fun φ => qselsIn P κ (Arg.app _ φ))
/-- and ∃!P_Δ'ᗡ'P is (∃R) . R ∈ 1 → Cls . R ⪽ P . ᗡ'R = ᗡ'P. -/
theorem qsomeSelsCdom [Reducibility S] (hP : QThm S (imp H (symGiven P))) : QThm S (imp H (iff (symRelMult P)
    (symEx fun R => symSelectionCls P (symCdomCls P) R))) :=
  qimpIffTransR (qselsVia hP (E := fun β => β) .id (fun θ => (Arg.isKind _).red_p θ)
    (qmprIff (qeqSelf (qput (qkfunCdom.1 P))) (qrelCdom.atUnder hP (Kind.ext_eqL (Arg.isKind _) _))) qextNonempty)
      (q10_11_281 fun φ => qselsIn P _ (Arg.app _ φ))
/-- ∃!P_Δ'ᗡ'P is extensional in P, so that some φ! gives Rel Mult; -/
theorem qextRelMult [Reducibility S] : Kind.Ext S (Arg.el (.rel k l)) (symRelMult : Sym V (.cls (.rel k l))) :=
  fun P P' => qimpIffTrans (qsomeSelsCdom (qeqGivenL P P')) (qimpIffTrans (qextRelMultAt P P')
    (qimpIffSymm (qsomeSelsCdom (qeqGivenR P P'))))
/-- ∃!∈_Δ'κ is extensional in κ, so that some φ! gives Cls² Mult. -/
theorem qextCls2Mult [Reducibility S] : Kind.Ext S (Arg.el (.cls (.cls k))) (symCls2Mult : Sym V (.cls (.cls (.cls
  k)))) :=
  qextDescCond (fun X Y => symHolds X ϵₖ𝚫ₖ Y) (fun X => qextHoldsR ϵₖ𝚫ₖ X) _
end Signs
/-- ✱88·1 `⊢ : P ∈ Rel Mult . ≡ . ∃!P_Δ'ᗡ'P` [✱20·3 . (✱88·01)] The hint. -/
theorem q88_1 [Reducibility S] (P : Sym V (.rel k l)) :
    QThm S (iff (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (symFnVia P𝚫ₖ (fun β => β) (ᗡₖ ʻₖ P)) fun μ => ∃!ₖ μ)) :=
  qsymMem qextRelMult (qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf) (QThm.mp (q10_11 fun _ => qcdomGiven P _)
    (qiffMp (q10_23 _ _))))
/-- ✱88·11 `⊢ : P ∈ Rel Mult . λ ⊂ ᗡ'P . ⊃ . ∃!P_Δ'λ`. PM's Dem. λ has the premise that some φ! gives it, which PM
    does not print (`not_qthm_star88_11_without_given`). -/
theorem q88_11 [Reducibility S] (P : Sym V (.rel k l)) {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (ᗡₖ ʻₖ P) fun β => lam ⊂ₖ β)) (symDesc (P𝚫ₖ ʻₖ lam)
      fun μ => ∃!ₖ μ)) :=
  have a := QL.t3_26 (S := S) (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (ᗡₖ ʻₖ P) fun β => lam ⊂ₖ β)
  have g := qsyl a (qmemGiven _ _)
  qexOut (qmpIff (qsyl a (qiffMp (q88_1 P))) (qsomeSelsCdom g)) fun ρ =>
    let R := Arg.app (V := V) (.rel k l) ρ
    have r := qsyl (qcomp (qweak g) (QL.t3_27 _ _)) (qiffMpr (qselsMem P (symCdomCls P) R))
    have h := qsyl (qcomp r (qweak (qsyl (QL.t3_27 _ _) (qrelCdom.imp P (qextSubR lam)))))
      (q80_6 _ _ _ hlam)
    qsyl (qexIn (G := fun T => symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ) (qextMemDesc _)
      (qput (qgivenLimCdom R lam)) h) (qiffMpr (qdescSome _))
/-- ✱88·12 `⊢ :. P ∈ Rel Mult . ≡ : λ ⊂ ᗡ'P . ⊃_λ . ∃!P_Δ'λ`. PM's Dem. P has the premise that some φ! gives it, which
    PM does not print (`not_qthm_star88_12_without_given`). -/
theorem q88_12 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (iff (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symAll fun lam => imp (symDesc (ᗡₖ ʻₖ P) fun β => lam ⊂ₖ β)
      (symDesc (P𝚫ₖ ʻₖ lam) fun μ => ∃!ₖ μ))) :=
  have g := (qkfunCdom (S := S)).1 P
  have e := (qrelCdom.is hP).at (qextSubR (symCdomCls P))
  qiffI (q10_11_21 fun φ => qded (q88_11 P ((Arg.isKind _).red_p φ)))
    (qsyl (qimpMpH (qput (QThm.mp (qsym22_42 _) (qiffMpr e))) (Kind.all_at
      (Kind.ext_imp (Kind.ext_desc (F := fun β lam => lam ⊂ₖ β) (ᗡₖ ʻₖ P) fun _ => qextSubL _)
      (qextDescCond (fun X Y => symHolds X P𝚫ₖ Y) (fun X => qextHoldsR P𝚫ₖ X) symNonempty)) g))
      (qsyl (qiffMp ((qrelSels hP).is g |>.at qextNonempty))
        (qsyl (qiffMpr (QThm.mp hP (qselsVia (H := symGiven P) (QL.t2_08 _) (E := fun β => β) .id
          (fun _ => (Arg.isKind _).red_p _) (qput (qrelCdom.is hP)) qextNonempty))) (qiffMpr (q88_1 P)))))
/-- ✱88·13 `⊢ : P ∈ Rel Mult . ≡ . ∃!∈_Δ'P↧''ᗡ'P` [✱85·54 . ✱73·36 . ✱88·1] The hint. -/
theorem q88_13 [Reducibility S] (P : Sym V (.rel k l)) :
    QThm S (iff (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => P↧ₖ ʻʻₖ β) (ᗡₖ ʻₖ P)) fun μ => ∃!ₖ μ)) :=
  have m : KMap S fun R : Sym V (.rel k l) => R↧ₖ ʻʻₖ symCdomCls R := fun R T =>
    qeqTransUnder (qsyl (qkfunCdom.2 R T) (qmapImg R↧ₖ _ _))
      (qsyl (qsymEqRH (qgivenCouples R) (qgivenCouples T) fun φ θ =>
        have y := (Arg.isKind (S := S) l).red_p θ
        have e := (Arg.isCls k).eqH (Arg.isKind k) (qextHoldsL R (Arg.app l θ)) fun χ =>
          qextHoldsAny (Arg.app k χ) (Arg.app l θ) R T
        qimpIffTransL ((qrelCouples R).val (Arg.app _ φ) y) (qimpIffTransR
          (qsyl (qsyl e (qmapImg (↓ₖ (Arg.app l θ)) _ _)) (Kind.ext_eqR (Arg.isKind _) _ _ _))
          (qiffSymm ((qrelCouples T).val (Arg.app _ φ) y)))) (qmapImgL _ _ _))
  have u := QL.t2_08 (S := S) (symGiven P)
  have c := qcdomPut u (G := fun β => β =ₖ symCdomCls P) (Kind.ext_eqL (Arg.isKind _) _)
    (qeqSelf (qput (qkfunCdom.1 P)))
  qiffOfBoth (qmemGiven _ _) (qsyl (qselsViaGiven _ _ _ _) (qsyl (QL.t3_27 _ _) (qfnGiven ᗡₖ P)))
    (qimpIffTrans (qgivenImp (G := fun R => iff (R ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ)
        (∃!ₖ symSelectionCls ϵₖ (R↧ₖ ʻʻₖ symCdomCls R)))
      (Kind.ext_iff (qextMem _) (m.ext ((qkfunSels ϵₖ).ext qextNonempty))) (fun ρ =>
        let R := Arg.app (V := V) (.rel k l) ρ
        have r := (Arg.isKind (S := S) (.rel k l)).red_p ρ
        have a := (qkfunCdom (S := S)).1 R
        have b := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel (.rel k l) (.cls (.rel k l))))) qgivenMembership)
        have d := QThm.mp (q85_54 r a) (qiffMp (((qrelSels r).is a).at2 (b.is (qsymGivenImg _ _))
          (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _))
        qiffTrans (q88_1 R) (qiffTrans (QThm.mp r (qselsVia (H := symGiven R) (QL.t2_08 _) (E := fun β => β)
          .id (fun _ => (Arg.isKind _).red_p _) (qput (qrelCdom.is r)) qextNonempty)) (QThm.mp d (q73_36 _ _)))) P)
      (qimpIffSymm (qselsVia (qput qgivenMembership) (qmapImg P↧ₖ) (fun _ => qsymGivenImg _ _) c qextNonempty)))
/-- ✱88·14 `⊢ :. κ ⊂ ᗡ'P . ⊃ : P ↾ κ ∈ Rel Mult . ≡ . ∃!P_Δ'κ`. PM's Dem. κ has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star88_14_without_given`). -/
theorem q88_14 [Reducibility S] (P : Sym V (.rel k l)) {κ : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun β => κ ⊂ₖ β) (iff (P ↾ₖ κ ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (P𝚫ₖ ʻₖ κ)
      fun μ => ∃!ₖ μ))) :=
  have g := qcdomGiven (S := S) P fun β => κ ⊂ₖ β
  have r := qgivenLimCdom (S := S) P κ
  have e := qlimCdom (qput hκ) (qrelCdom.imp P (qextSubR κ))
  have a := qselsSame (qput r) g (qput (qlimSelf P κ))
  qimpIffTransL (q88_1 _) (qimpIffTrans (qselsVia (qput r) (E := fun β => β) .id
    (fun _ => (Arg.isKind _).red_p _) (qmprIff e (qrelCdom.atUnder (qput r) (Kind.ext_eqL (Arg.isKind _) _)))
    qextNonempty) (qimpIffTrans (qsyl a (qextNonempty _ _)) (qimpIffSymm (qselsUnder g (qput hκ) qextNonempty))))
/-- ✱88·15 `⊢ :. ᗡ'P = V . ⊃ : P ↾ κ ∈ Rel Mult . ≡ . ∃!P_Δ'κ` [✱88·14 . ✱24·11] The hint. κ has the premise that some
    φ! gives it, which PM does not print (`not_qthm_star88_15_without_given`). -/
theorem q88_15 [Reducibility S] (P : Sym V (.rel k l)) {κ : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun β => β =ₖ 𝐕ₖ) (iff (P ↾ₖ κ ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (P𝚫ₖ ʻₖ κ)
      fun μ => ∃!ₖ μ))) :=
  have g := qcdomGiven (S := S) P fun β => β =ₖ 𝐕ₖ
  qsyl (qcdomPut g (qextSubR κ) (qextPut (G := fun β => κ ⊂ₖ β) (qextSubR κ)
    (qrelCdom.imp P (Kind.ext_eqL (Arg.isKind _) _)) (qput (qsym24_11 κ)))) (q88_14 P hκ)

/-! ## ✱88·2 to ✱88·26: multipliable classes of classes -/
/-- ✱88·2 `⊢ : κ ∈ Cls² Mult . ≡ . ∃!∈_Δ'κ` [✱20·3 . (✱88·02)] The hint. -/
theorem q88_2 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)) :=
  qsymMem qextCls2Mult (qsyl (Kind.descE _) (qfnGiven ϵₖ𝚫ₖ κ))
/-- ✱88·21 `⊢ : P ∈ Rel Mult . ≡ . P↧''ᗡ'P ∈ Cls² Mult` [✱88·13·2] The hint. -/
theorem q88_21 [Reducibility S] (P : Sym V (.rel k l)) :
    QThm S (iff (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (ᗡₖ ʻₖ P) fun β => P↧ₖ ʻʻₖ β ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  have u := QL.t2_08 (S := S) (symGiven P)
  have c := qcdomPut u (G := fun β => β =ₖ symCdomCls P) (Kind.ext_eqL (Arg.isKind _) _)
    (qeqSelf (qput (qkfunCdom.1 P)))
  qiffOfBoth (qmemGiven _ _) (qcdomGiven P _) (qimpIffTransL (q88_13 P)
    (qimpIffTrans (qselsVia (qput qgivenMembership) (qmapImg P↧ₖ) (fun _ => qsymGivenImg _ _) c qextNonempty)
      (qimpIffSymm (qimpIffTrans (qrelCdom.atUnder u ((qmapImg P↧ₖ).ext (qextMem _)))
        (qput (qiffTrans (q88_2 _) (((qrelSels qgivenMembership).is (qsymGivenImg _ _)).at qextNonempty)))))))
/-- R ∈ ∈_Δ'κ under H gives κ ∈ Cls² Mult under H, -/
theorem qmultIn [Reducibility S] {H : QF V} {R : Sym V (.rel k (.cls k))} {κ : Sym V (.cls (.cls k))}
    (h : QThm S (imp H (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) : QThm S (imp H (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  qsyl (qsyl (qexIn (G := fun R => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (qextMemDesc _)
    (qsyl (qselsOne h) (qmemGiven _ _)) h) (qiffMpr (qdescSome _))) (qiffMpr (q88_2 κ))
/-- and from κ ∈ Cls² Mult under H, what follows under H from R ∈ ∈_Δ'κ at every value R. -/
theorem qmultOut [Reducibility S] {H C : QF V} {κ : Sym V (.cls (.cls k))} (h : QThm S (imp H (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)))
    (h1 : ∀ ρ, QThm S (imp (QF.and H (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => Arg.app (.rel k (.cls k)) ρ ∈ₖ μ)) C)) :
    QThm S (imp H C) := qexOut (qsyl (qsyl h (qiffMp (q88_2 κ))) (qiffMp (qdescSome _))) h1
/-- ✱88·22 `⊢ : κ ∈ Cls² Mult . λ ⊂ κ . ⊃ . λ ∈ Cls² Mult`. PM's Dem. λ has the premise that some φ! gives it, which
    PM does not print (`not_qthm_star88_22_without_given`). -/
theorem q88_22 [Reducibility S] (κ : Sym V (.cls (.cls k)))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (lam ⊂ₖ κ)) (lam ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  qmultOut (QL.t3_26 _ _) fun _ => qmultIn (qsyl (qcomp (QL.t3_27 _ _) (qweak (QL.t3_27 _ _)))
    (q80_6 _ _ _ hlam))
/-- ✱88·23 `⊢ : κ ∈ Cls² Mult . ⊃ . Cl'κ ⊂ Cls² Mult` [✱88·22 . ✱60·2] The hint. -/
theorem q88_23 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (symDesc (𝐂𝐥ₖ ʻₖ κ) fun μ => μ ⊂ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  qmprIff (q10_11_21 fun φ => qded (qsyl (qcomp (QL.t3_26 _ _)
    (qsyl (QL.t3_27 _ _) (qiffMp (qsym20_3 (qextSubL κ) ((Arg.isKind _).red_p φ)))))
    (q88_22 κ ((Arg.isKind _).red_p φ)))) (qrelCl.atUnder (qmemGiven κ _) (qextSubL _))
/-- ✱88·24 `⊢ :. P ∈ Cls → 1 . ⊃ : P ∈ Rel Mult . ≡ . P⃗''ᗡ'P ∈ Cls² Mult`. PM's Dem. -/
theorem q88_24 [Reducibility S] (P : Sym V (.rel k l)) :
    QThm S (imp (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (ᗡₖ ʻₖ P) fun β => P⃗ₖ ʻʻₖ β ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ))) :=
  have m : KMap S fun R : Sym V (.rel k l) => R⃗ₖ ʻʻₖ symCdomCls R := fun R T =>
    qeqTransUnder (qsyl (qkfunCdom.2 R T) (qmapImg R⃗ₖ _ _)) (qsyl (qkfunSagitta.2 R T) (qmapImgL _ _ _))
  qimpIffTrans (qofMem (G := fun R => iff (R ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (R⃗ₖ ʻʻₖ symCdomCls R ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ))
    (Kind.ext_iff (qextMem _) (m.ext (qextMem _))) _ (fun ρ =>
      let R := Arg.app (V := V) (.rel k l) ρ
      have r := (Arg.isKind (S := S) (.rel k l)).red_p ρ
      have a := (qkfunCdom (S := S)).1 R
      have b := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).is
        (qsymGivenImg R⃗ₖ (symCdomCls R))
      have d := qsyl (qsyl (q71_271 R (symCdomCls R)) (q85_14 r a))
        (qiffMp (((qrelSels r).is a).at2 b (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _))
      qimpIffTransL (qiffTrans (q88_1 R) (QThm.mp r (qselsVia (H := symGiven R) (QL.t2_08 _) (E := fun β => β)
        .id (fun _ => (Arg.isKind _).red_p _) (qput (qrelCdom.is r)) qextNonempty)))
        (qimpIffTransR (qsyl d (q73_36 _ _)) (qiffSymm (qiffTrans (q88_2 _) (b.at qextNonempty))))) P)
    (qimpIffSymm (qrelCdom.atUnder (qmemGiven P _) ((qmapImg P⃗ₖ).ext (qextMem _))))
/-- ✱88·25 `⊢ :. P ↾ κ ∈ Cls → 1 . κ ⊂ ᗡ'P . ⊃ : P ↾ κ ∈ Rel Mult . ≡ . P⃗''κ ∈ Cls² Mult`. From ✱88·24 for P ↾ κ,
    whose converse domain is κ, the referents of its members being those of P. PM goes by ✱85·14 and ✱73·36 again, and
    by ✱88·14. -/
theorem q88_25 [Reducibility S] (P : Sym V (.rel k l)) (κ : Sym V (.cls l)) :
    QThm S (imp (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ P) fun β => κ ⊂ₖ β)) (iff (P ↾ₖ κ ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ)
      (P⃗ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ))) :=
  let R := P ↾ₖ κ
  have a := QL.t3_26 (S := S) (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ P) fun β => κ ⊂ₖ β)
  have s := qsyl (QL.t3_27 (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) _) (qrelCdom.imp (S := S) P (qextSubR κ))
  have e (y : Sym V l) : QThm S (imp (y ∈ₖ κ) (symRefCls R y =ₖ symRefCls P y)) :=
    qsymEqH ((qkfunReferents _).1 _) ((qkfunReferents _).1 _) fun _ =>
      qimpIffTransL (qmemReferents R _ _) (qimpIffTransR
        (qiffIn (qlimL (QL.t3_27 _ _)) (qlimIn (QL.t3_27 _ _) (QL.t3_26 _ _))) (qiffSymm (qmemReferents P _ _)))
  qimpIffTrans (qsyl a (q88_24 R)) (qimpIffTransL
    ((qrelCdom.is (qgivenLimCdom P κ)).at ((qmapImg R⃗ₖ).ext (qextMem _)))
    (qsyl (qsymEqH (qsymGivenImg _ _) (qsymGivenImg _ _) fun _ =>
      qimpIffTransL ((qrelReferents R).mem _ _) (qimpIffTransR (Kind.qimpEx fun θ =>
        let y := Arg.app (V := V) l θ
        have c := qeqTake (qput (qsym35_64 (S := S) P κ)) (QL.t3_26 (y ∈ₖ symCdomCls R) _)
        qiffIn (qcomp (qsyl (QL.t3_27 _ _) (qmeetL c)) (qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
          (qsyl (QL.t3_27 _ _) (qsyl (qmeetL c) (e y)))))
          (qcomp (qeqTakeR (qput (qsym35_64 P κ)) (qmeetIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
            (qsubTake (qweak s) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))
            (qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
              (qturnUnder (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (e y)))))))
        (qiffSymm ((qrelReferents P).mem _ _)))) (qextMem _ _ _)))
/-- ✱88·26 `⊢ :: κ ∈ Cls² excl . ⊃ :. κ ∈ Cls² Mult . ≡ : (∃μ) : α ∈ κ . ⊃_α . μ ∩ α ∈ 1`. PM's Dem., the two halves
    apart: D'R is the μ if R is a selection from κ, and μ ∩ s'κ is a D'R. So line (1) is not needed. -/
theorem q88_26 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (iff (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (symEx fun μ => symAll fun α => imp (α ∈ₖ κ)
      (μ ∩ₖ α ∈ₖ 𝟏ₖ)))) :=
  let H := κ ∈ₖ (𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ : Sym V (.cls (.cls (.cls k))))
  let C : Sym V (.cls (.cls k)) := fun μ => QF.and (symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻκ)
  have g : QThm S (imp H (symGiven κ)) := qmemGiven κ _
  have u := fun {G : Sym V (.cls (.rel k (.cls k))) → QF V} (hG : Kind.Ext S (Arg.el _) G) =>
    qselsUnder (S := S) (P := ϵₖ) (qput qgivenMembership) g hG
  have e : QThm S (imp H (𝐃ₖ ʻʻₖ symSelectionCls ϵₖ κ =ₖ C)) :=
    qmpIff (q84_412 κ) (u ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _)))
  have x : Kind.Ext S (Arg.el (.cls k)) fun μ : Sym V (.cls k) => symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ) :=
    Kind.ext_all fun a => Kind.ext_imp (Kind.ext_const _) ((qmapInterL (Arg.app (.cls k) a)).ext (qextMem _))
  qiffUnder (qded (qmultOut (QL.t3_27 _ _) fun ρ =>
      let R := Arg.app (V := V) (.rel k (.cls k)) ρ
      have r := qmpIff (QL.t3_27 _ _) (qweak (qweak (A := κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (u (qextMemCls R))))
      have c := qeqTake (qweak (qweak (A := κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) e)) (qsyl (qexIn (G := fun Y => QF.and
        (Y ∈ₖ symSelectionCls ϵₖ κ) (symDomCls R =ₖ symDomCls Y)) (Kind.ext_and (qextMem _)
          (qkfunDom.ext (Kind.ext_eqR (Arg.isKind _) _))) (qsyl r (qmemGiven _ _)) (qcomp r (qeqSelf (qput (qkfunDom.1
            _)))))
        (qiffMpr (qrelDom.mem _ _)))
      qexIn x (qput (qkfunDom.1 R)) (qsyl (qmpIff c (qput (qsym20_3 (qextMeetMembers κ) (qkfunDom.1 R)))) (QL.t3_26 _
        _))))
    (qded (qexOut (QL.t3_27 _ _) fun m =>
      let μ := Arg.app (V := V) (.cls k) m
      have k1 := QL.t3_27 (S := S) (QF.and H (symEx fun μ => symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)))
        (symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ))
      have c := qeqTakeR (qweak (qweak (A := symEx fun μ => symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) e))
        (qmprIff (qcomp (q10_11_21 fun a => qded (qextGet (G := fun β => β ∈ₖ 𝟏ₖ) (qextMem _) (qclsEqUnder (qput
          (qgivenInter _ _))
          (qput (qgivenInter _ _)) fun _ => qiffIn (qmeetIn (qmeetIn (qmeetL (QL.t3_27 _ _)) (qsubTake (qweak (qsyl
            (QL.t3_27 _ _)
            (q40_13 κ _))) (qmeetR (QL.t3_27 _ _)))) (qmeetR (QL.t3_27 _ _)))
              (qmeetIn (qmeetL (qmeetL (QL.t3_27 _ _))) (qmeetR (QL.t3_27 _ _))))
          (qimpMpH (QL.t3_27 _ _) (qweak (qsyl k1 (q10_1 (fun a => imp (Arg.app (.cls k) a ∈ₖ κ)
            (μ ∩ₖ Arg.app (.cls k) a ∈ₖ 𝟏ₖ)) a)))))) (qput (q10_11 fun _ => qsyl (qiffMp (qsym22_33 _ _ _)) (QL.t3_27
              _ _)))) (qput (qsym20_3 (qextMeetMembers κ)
              (qgivenInter μ (sʻκ)))))
      qexOut (qsyl c (qiffMp (qrelDom.mem _ _))) fun ρ => qmultIn (qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qweak (qweak (qweak (u (qextMemCls (Arg.app (.rel k (.cls k)) ρ)))))))))

/-! ## ✱88·3 to ✱88·39: forms of the multiplicative axiom -/
/-- ✱88·3 `⊢ :: Mult ax . ≡ :. κ ∈ Cls ex² excl . ⊃_κ : (∃μ) : α ∈ κ . ⊃_α . μ ∩ α ∈ 1` [✱4·2 . (✱88·03)] k is the
    kind of the members of the α. The hint. -/
theorem q88_3 :
    QThm S (iff (symMultAx k) (symAll fun κ : Sym V (.cls (.cls k)) => imp (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)
      (symEx fun μ => symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)))) :=
  QL.t4_2 (symMultAx k)
/-- ✱88·31 `⊢ : Mult ax . ≡ . Cls ex² excl ⊂ Cls² Mult`. PM's Dem. -/
theorem q88_31 [Reducibility S] :
    QThm S (iff (symMultAx k) ((𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ : Sym V (.cls (.cls (.cls k)))) ⊂ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  q10_11_271 fun φ => QThm.mp (qsyl (qsyl (qiffMp (q84_13 (Arg.app (.cls (.cls k)) φ))) (QL.t3_26 _ _))
    (qsyl (q88_26 (Arg.app (.cls (.cls k)) φ)) (qiffMp (QL.t4_21 _ _)))) (qiffMp (QL.t5_74 _ _ _))
/-- ✱88·32 `⊢ :. Mult ax . ≡ : κ ∈ Cls ex² excl . ⊃_κ . ∃!∈_Δ'κ` [✱88·31·2] The hint. -/
theorem q88_32 [Reducibility S] :
    QThm S (iff (symMultAx k) (symAll fun κ : Sym V (.cls (.cls k)) => imp (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ))) :=
  qiffTrans q88_31 (q10_11_271 fun φ => QThm.mp (q88_2 (Arg.app (.cls (.cls k)) φ)) (QL.t4_85 _ _ _))
/-- Cl ex'α as a class: β ⊂ α . ∃!β. -/
@[reducible] def QF.symClExCls (α : Sym V (.cls k)) : Sym V (.cls (.cls k)) := fun β => QF.and (β ⊂ₖ α) (∃!ₖ β)
/-- ∃!∈_Δ'Eβ for the class β that Cl ex'α is, if some φ! gives α; E is β, or ∈↧''β. -/
theorem qclexSels [Reducibility S] {j : Arg} {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {E : Sym V (.cls (.cls k)) → Sym V (.cls (.cls j))} (hE : KMap S E)
    (hg : ∀ θ, QThm S (symGiven (E (Arg.app (.cls (.cls k)) θ)))) :
    QThm S (iff (symDesc (symFnVia ϵₖ𝚫ₖ E (𝐂𝐥𝐞𝐱ₖ ʻₖ α)) fun μ => ∃!ₖ μ) (∃!ₖ symSelectionCls ϵₖ (E (symClExCls α)))) :=
  QThm.mp (QL.t2_08 (symGiven α)) (qput (QThm.mp hα (qimpIffTransR (qselsVia (H := symGiven α) (qput qgivenMembership)
    hE hg (qput (qrelClEx.is hα)) qextNonempty) (QL.t4_2 _))))
/-- If κ ∈ Cls ex² excl then κ ⊂ Cl ex's'κ, line (2) of the Dem. of ✱88·33, for a value κ of the variable. -/
theorem qsubClEx [Reducibility S] (φ : V (Arg.cls (.cls k)).ty) :
    QThm S (imp (Arg.app (.cls (.cls k)) φ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)
      (Arg.app (.cls (.cls k)) φ ⊂ₖ symClExCls (sʻArg.app (.cls (.cls k)) φ))) :=
  let κ := Arg.app (V := V) (.cls (.cls k)) φ
  q10_11_21 fun a => qded (qsyl (qcomp (qsyl (QL.t3_27 _ _) (q40_13 κ _)) (qimpMpH (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _)
    (qsyl (qsyl (qiffMp (q84_133 ((Arg.isKind _).red_p φ))) (QL.t3_27 _ _))
      (q10_1 (fun a => imp (Arg.app (.cls k) a ∈ₖ κ) (∃!ₖ Arg.app (.cls k) a)) a)))))
    (qiffMpr (qsym20_3 (ψ := symClExCls (sʻκ)) (Kind.ext_and (qextSubL _) qextNonempty) ((Arg.isKind _).red_p a))))
/-- ✱88·33 `⊢ : Mult ax . ≡ . (α) . ∃!∈_Δ'Cl ex'α`. "Note that (α) . ∃!∈_Δ'Cl ex'α is Zermelo's axiom" (p. 564). Mult
    ax names no type (`QF.symMultAx`). The two implications that PM proves are stated, each with the kinds that its
    half of the Dem. uses. The Dem. takes Mult ax for relations of k to classes of k in the first and for k itself in
    the second. PM's Dem., κ ⊂ Cl ex's'κ being had at each member of κ (`qsubClEx`) and not by ✱60·57 and ✱60·24. -/
theorem q88_33 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k (.cls k))) (symAll fun α : Sym V (.cls k) => symDesc (symFnVia ϵₖ𝚫ₖ
      (fun β => β) (𝐂𝐥𝐞𝐱ₖ ʻₖ α)) fun μ => ∃!ₖ μ)) (imp (symAll fun α : Sym V (.cls k) => symDesc
      (symFnVia ϵₖ𝚫ₖ (fun β => β) (𝐂𝐥𝐞𝐱ₖ ʻₖ α)) fun μ => ∃!ₖ μ) (symMultAx k))) :=
  qandI (q10_11_21 fun a =>
      let α := Arg.app (V := V) (.cls k) a
      have hα := (Arg.isKind (S := S) (V := V) (.cls k)).red_p a
      have q := q85_63 (S := S) hα
      have c : QThm S (ϵₖ↧ₖ ʻʻₖ symClExCls α ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ) := QThm.mp (QThm.mp q (QL.t3_26 _ _))
        (qiffMp ((qrelClEx.is hα).at ((qmapImg ϵₖ↧ₖ).ext (qextMem _))))
      qsyl (qsyl (qsyl (qsubTake (qiffMp (q88_31 (k := .rel k (.cls k)))) (qput c)) (qiffMp (q88_2 _)))
        (qiffMp ((qrelSels qgivenMembership).is (qsymGivenImg _ _) |>.at qextNonempty)))
        (qsyl (qiffMpr (qclexSels hα (qkfunImg ϵₖ↧ₖ).2 fun _ => (qkfunImg ϵₖ↧ₖ).1 _)) (qiffMpr (QThm.mp q (QL.t3_27 _
          _)))))
    (qsyl (q10_11_21 fun φ => qded
      (let κ := Arg.app (V := V) (.cls (.cls k)) φ
      have w : Kind.Ext S (Arg.el (.cls k)) fun α : Sym V (.cls k) => ∃!ₖ symSelectionCls ϵₖ (symClExCls α) :=
        KMap.ext (KMap.comp (qkfunSels ϵₖ).2 (F := symSelectionCls ϵₖ) (G := symClExCls) qrelClEx.1.2) qextNonempty
      qexOut (qsyl (QL.t3_26 _ _) (qsyl (qiffMp (q10_11_271 fun a => qclexSels ((Arg.isKind _).red_p a)
        (E := fun β => β) .id fun _ => (Arg.isKind _).red_p _)) (Kind.all_at w (qgivenSum κ)))) fun ρ =>
        qmultIn (qsyl (qcomp (qsyl (QL.t3_27 _ _) (qiffMpr ((qrelSels qgivenMembership).is (qrelClEx.1.1 _) |>.at
          (qextMemCls (Arg.app (.rel k (.cls k)) ρ))))) (qweak (qsyl (QL.t3_27 _ _) (qsubClEx φ))))
            (q80_6 _ _ _ ((Arg.isKind _).red_p φ))))) (qiffMpr q88_31))
/-- ✱88·34 `⊢ : Mult ax . ≡ . Cls → 1 ⊂ Rel Mult`. Mult ax names no type (`QF.symMultAx`). The two implications that
    PM proves are stated, each with the kinds that its half of the Dem. uses. In the first R relates k to things of
    any kind l, in the second k to classes of k, as ∈ ↾ κ does; so for that l it is an equivalence. PM's Dem., with
    ✱88·24 for ✱85·14, ✱73·36 and ✱88·1 in line (1), and ✱88·14 for the last steps of line (2). -/
theorem q88_34 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx k) ((𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ : Sym V (.cls (.rel k l))) ⊂ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ))
      (imp ((𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ : Sym V (.cls (.rel k (.cls k)))) ⊂ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symMultAx k))) :=
  qandI (q10_11_21 fun ρ => qded (
    let R := Arg.app (V := V) (.rel k l) ρ
    have r := (Arg.isKind (S := S) (.rel k l)).red_p ρ
    have c := qrelCdom.is r
    qmprIff (qsyl (qsubTake (qweak (qiffMp q88_31))
      (qsyl (QL.t3_27 _ _) (qsyl (q84_5 R) (qiffMp (c.at ((qmapImg R⃗ₖ).ext (qextMem _)))))))
      (qiffMpr (c.at ((qmapImg R⃗ₖ).ext (qextMem _))))) (qsyl (QL.t3_27 _ _) (q88_24 R))))
    (qsyl (q10_11_21 fun φ => qded (
      let κ := Arg.app (V := V) (.cls (.cls k)) φ
      have g := (Arg.isKind (S := S) (.cls (.cls k))).red_p φ
      have h := qsyl (QL.t3_27 _ _) (qiffMp (q84_13 (S := S) κ))
      qmpIff (qsubTake (QL.t3_26 _ _) (qsyl (qsyl h (QL.t3_26 _ _)) (qiffMp (q84_14 g))))
        (qsyl (qsyl h (QL.t3_27 _ _)) (qsyl (qiffMpr (q62_231 κ)) (q88_14 ϵₖ g))))) (qiffMpr q88_32))
/-- ✱88·35 `⊢ : Mult ax . ≡ . (R) . R ∈ Rel Mult`. Mult ax names no type (`QF.symMultAx`). The two implications that
    PM proves are stated, each with the kinds that its half of the Dem. uses. In the first R relates k to things of
    any kind l and Mult ax is for relations of k to l, because of R↧''ᗡ'R; in the second R relates k to classes of k
    and Mult ax is for k. PM's Dem. as far as line (3), with ✱88·21 for its last two steps. The converse is had from
    ✱88·34, whose Cls → 1 is part of what is assumed; PM takes ∈ ↾ Cl ex'α for R, and then ✱88·33. -/
theorem q88_35 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k l)) (symAll fun R : Sym V (.rel k l) => R ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ))
      (imp (symAll fun R : Sym V (.rel k (.cls k)) => R ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symMultAx k))) :=
  qandI (q10_11_21 fun ρ =>
    let R := Arg.app (V := V) (.rel k l) ρ
    let β := symCdomCls R
    have r := (Arg.isKind (S := S) (.rel k l)).red_p ρ
    have n : QThm S (Λₖ ∼∈ₖ R↧ₖ ʻʻₖ β) := QThm.mp r (qabsurd (qexOut
      (qsyl (QL.t3_27 _ _) (qiffMp ((qrelCouples R).mem Λₖ β))) fun θ =>
        let y := Arg.app (V := V) l θ
        have h := QL.t3_27 (S := S) _ (QF.and (y ∈ₖ β) (Λₖ =ₖ (↓ₖ y) ʻʻₖ symRefCls R y))
        qclash (qsyl (qsyl h (QL.t3_26 _ _)) (qsyl (qiffMp (qsym33_41 R y))
          (qiffMpr (qsym37_45 (fun _ => q55_121 ((Arg.isKind _).red_p _) ((Arg.isKind _).red_p θ)) _))))
          (qsyl (qturnUnder (qsyl h (QL.t3_27 _ _))) (qiffMpr (qsym24_51n (qsymGivenImg _ _))))))
    have c := QThm.mp (qandI (qcouplesExcl R β) n) (qiffMpr (q84_13 _))
    qsyl (qsubTake (qiffMp q88_31) (qput c)) (qsyl
      (qiffMpr ((qrelCdom.is r).at ((qmapImg R↧ₖ).ext (qextMem _)))) (qiffMpr (q88_21 R))))
    (qsyl (q10_11_21 fun ρ => qded (qweak (q10_1
      (fun σ => Arg.app (.rel k (.cls k)) σ ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) ρ))) (QThm.mp (q88_34 (l := .cls k)) (QL.t3_27 _ _)))
/-- ✱88·36 `⊢ :. Mult ax . ≡ : κ ⊂ ᗡ'R . ⊃_{R,κ} . ∃!R_Δ'κ` [✱88·35·12] Mult ax names no type (`QF.symMultAx`). The
    two implications that PM proves are stated, each with the kinds that its half of the Dem. uses. The kinds are
    those of ✱88·35. The hint. -/
theorem q88_36 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k l)) (symAll fun R : Sym V (.rel k l) => symAll fun κ => imp
      (symDesc (ᗡₖ ʻₖ R) fun β => κ ⊂ₖ β) (symDesc (R𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)))
      (imp (symAll fun R : Sym V (.rel k (.cls k)) => symAll fun κ => imp (symDesc (ᗡₖ ʻₖ R) fun β => κ ⊂ₖ β)
      (symDesc (R𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)) (symMultAx k))) :=
  have h := q88_35 (S := S) (k := k) (l := l)
  qandI (qsyl (QThm.mp h (QL.t3_26 _ _))
      (qiffMp (q10_11_271 fun ρ => q88_12 ((Arg.isKind _).red_p ρ))))
    (qsyl (qiffMpr (q10_11_271 fun ρ => q88_12 ((Arg.isKind _).red_p ρ))) (QThm.mp h (QL.t3_27 _ _)))
/-- ✱88·361 `⊢ :. Mult ax . ≡ : κ ⊂ ᗡ'R . ≡_{R,κ} . ∃!R_Δ'κ` [✱88·36 . ✱80·2] Mult ax names no type (`QF.symMultAx`).
    The two implications that PM proves are stated, each with the kinds that its half of the Dem. uses. The kinds are
    those of ✱88·35. The hint. -/
theorem q88_361 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k l)) (symAll fun R : Sym V (.rel k l) => symAll fun κ => iff
      (symDesc (ᗡₖ ʻₖ R) fun β => κ ⊂ₖ β) (symDesc (R𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)))
      (imp (symAll fun R : Sym V (.rel k (.cls k)) => symAll fun κ => iff (symDesc (ᗡₖ ʻₖ R) fun β => κ ⊂ₖ β)
      (symDesc (R𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)) (symMultAx k))) :=
  have h := q88_36 (S := S) (k := k) (l := l)
  qandI (qsyl (QThm.mp h (QL.t3_26 _ _)) (qiffMp (q10_11_271 fun ρ => q10_11_271 fun φ =>
      qiffI (qiffUnder (QL.t2_08 _) (qput (q80_2 (Arg.app (.rel k l) ρ) (Arg.app (.cls l) φ)))) (QL.t3_26 _ _))))
    (qsyl (qiffMp (q10_11_271 fun _ => q10_11_271 fun _ =>
      qiffI (QL.t3_26 _ _) (qiffUnder (QL.t2_08 _) (qput (q80_2 _ _))))) (QThm.mp h (QL.t3_27 _ _)))
/-- ✱88·37 `⊢ :. Mult ax . ≡ : Λ ∼∈ κ . ⊃_κ . ∃!∈_Δ'κ`. It is "usually the most convenient form of the multiplicative
    axiom" (p. 562). Mult ax names no type (`QF.symMultAx`). The two implications that PM proves are stated, each with
    the kinds that its half of the Dem. uses. The kinds are those of ✱88·33. PM's Dem., with ✱88·35 at ∈ and ✱88·11
    for ✱88·36. -/
theorem q88_37 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k (.cls k))) (symAll fun κ : Sym V (.cls (.cls k)) => imp (Λₖ ∼∈ₖ κ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ))) (imp (symAll fun κ : Sym V (.cls (.cls k)) => imp (Λₖ ∼∈ₖ κ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)) (symMultAx k))) :=
  have h := qsyl (QThm.mp (q88_35 (S := S) (k := k) (l := .cls k)) (QL.t3_26 _ _))
    (Kind.all_at (qextMem _) qgivenMembership)
  qandI (q10_11_21 fun φ => qded (qsyl (qcomp (qweak h) (qsyl (QL.t3_27 _ _) (qiffMpr (q62_231 _))))
      (q88_11 ϵₖ ((Arg.isKind _).red_p φ))))
    (qsyl (q10_11_21 fun φ => qded (
      let κ := Arg.app (V := V) (.cls (.cls k)) φ
      qimpMpH (qsyl (QL.t3_27 _ _) (qsyl (qiffMp (q84_13 κ)) (QL.t3_27 _ _)))
        (qweak (q10_1 (fun θ => let γ := Arg.app (V := V) (.cls (.cls k)) θ
          imp (Λₖ ∼∈ₖ γ) (symDesc (ϵₖ𝚫ₖ ʻₖ γ) fun μ => ∃!ₖ μ)) φ)))) (qiffMpr q88_32))
/-- ✱88·371 `⊢ :. Mult ax . ≡ : Λ ∼∈ κ . ≡_κ . ∃!∈_Δ'κ` [✱88·37 . ✱83·1] Mult ax names no type (`QF.symMultAx`). The
    two implications that PM proves are stated, each with the kinds that its half of the Dem. uses. The kinds are
    those of ✱88·33. The hint. -/
theorem q88_371 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k (.cls k))) (symAll fun κ : Sym V (.cls (.cls k)) => iff (Λₖ ∼∈ₖ κ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ))) (imp (symAll fun κ : Sym V (.cls (.cls k)) => iff (Λₖ ∼∈ₖ κ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)) (symMultAx k))) :=
  have h := q88_37 (S := S) (k := k)
  qandI (qsyl (QThm.mp h (QL.t3_26 _ _)) (qiffMp (q10_11_271 fun φ =>
      qiffI (qiffUnder (QL.t2_08 _) (qput (q83_1 (Arg.app (.cls (.cls k)) φ)))) (QL.t3_26 _ _))))
    (qsyl (qiffMp (q10_11_271 fun _ => qiffI (QL.t3_26 _ _) (qiffUnder (QL.t2_08 _) (qput (q83_1 _)))))
      (QThm.mp h (QL.t3_27 _ _)))
/-- ✱88·372 `⊢ :. Mult ax . ≡ : Λ ∈ κ . ≡_κ . ∈_Δ'κ = Λ` [✱88·371 . Transp] "the multiplicative axiom is equivalent to
    the assumption that a cardinal product is zero when, and only when, one of its factors is zero" (p. 566). Mult ax
    names no type (`QF.symMultAx`). The two implications that PM proves are stated, each with the kinds that its half
    of the Dem. uses. The kinds are those of ✱88·33. The hint. -/
theorem q88_372 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k (.cls k))) (symAll fun κ : Sym V (.cls (.cls k)) => iff (Λₖ ∈ₖ κ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => μ =ₖ Λₖ))) (imp (symAll fun κ : Sym V (.cls (.cls k)) => iff (Λₖ ∈ₖ κ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => μ =ₖ Λₖ)) (symMultAx k))) :=
  have h := q88_371 (S := S) (k := k)
  have e : QThm S (iff (symAll fun κ : Sym V (.cls (.cls k)) => iff (Λₖ ∼∈ₖ κ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)) (symAll fun κ : Sym V (.cls (.cls k)) => iff (Λₖ ∈ₖ κ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => μ =ₖ Λₖ))) :=
    q10_11_271 fun φ =>
      have a := (qrelSels (S := S) qgivenMembership).is ((Arg.isKind (.cls (.cls k))).red_p φ)
      qiffTrans (QL.t4_11 _ _) (qiffIffCongr (qiffSymm (QL.t4_13 _))
        (qiffTrans (qiffNeg (a.at qextNonempty)) (qiffTrans (qsym24_51n a.given)
          (qiffSymm (a.at (Kind.ext_eqL (Arg.isKind _) _))))))
  qandI (qsyl (QThm.mp h (QL.t3_26 _ _)) (qiffMp e)) (qsyl (qiffMpr e) (QThm.mp h (QL.t3_27 _ _)))
/-- ✱88·373 `⊢ : Mult ax . ≡ . Cl'(Cls − ι'Λ) ⊂ Cls² Mult`. Mult ax names no type (`QF.symMultAx`). The two
    implications that PM proves are stated, each with the kinds that its half of the Dem. uses. The kinds are those of
    ✱88·33. PM's Dem. -/
theorem q88_373 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k (.cls k))) (symDesc (symFnVia 𝐂𝐥ₖ (fun β => 𝐂𝐥𝐬ₖ −ₖ β)
      (ιₖ ʻₖ (Λₖ : Sym V (.cls k)))) fun μ => μ ⊂ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ))
      (imp (symDesc (symFnVia 𝐂𝐥ₖ (fun β => 𝐂𝐥𝐬ₖ −ₖ β) (ιₖ ʻₖ (Λₖ : Sym V (.cls k)))) fun μ => μ ⊂ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)
      (symMultAx k))) :=
  let C := 𝐂𝐥𝐬ₖ −ₖ symUnit (Λₖ : Sym V (.cls k))
  have i := qrelIota.is (S := S) (qgivenNull (k := k))
  have f : KFun S fun β : Sym V (.cls (.cls k)) => 𝐂𝐥𝐬ₖ −ₖ β :=
    ⟨fun _ => qgivenInter _ _, qmapDiffR _⟩
  have a (κ : Sym V (.cls (.cls k))) : QThm S (iff (Λₖ ∼∈ₖ κ) (κ ⊂ₖ C)) :=
    qiffTrans (qsym24_63 κ) (q10_11_271 fun φ => QThm.mp (qiffTrans (q53_5 (Arg.app (.cls k) φ))
      (i.at (f.ext (qextMemCls _)))) (QL.t4_85 _ _ _))
  have e := qiffTrans ((qrelCl.via f i).at (qextSubL (𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ : Sym V (.cls (.cls (.cls k))))))
    (q10_11_271 fun φ => qimpIffCongr (qiffTrans (qsym20_3 (qextSubL C) ((Arg.isKind _).red_p φ))
      (qiffSymm (a _))) (q88_2 _))
  have h := q88_37 (S := S) (k := k)
  qandI (qsyl (QThm.mp h (QL.t3_26 _ _)) (qiffMpr e)) (qsyl (qiffMp e) (QThm.mp h (QL.t3_27 _ _)))
/-- ✱88·38 `⊢ : Mult ax . ≡ . Cls − ι'Λ ∈ Cls² Mult` [✱88·23·373] Mult ax names no type (`QF.symMultAx`). The two
    implications that PM proves are stated, each with the kinds that its half of the Dem. uses. The kinds are those of
    ✱88·33. The hint, with ✱60·34 for the step from ✱88·373, which PM does not cite. -/
theorem q88_38 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k (.cls k))) (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun β => 𝐂𝐥𝐬ₖ −ₖ
      β ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) (imp (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun β => 𝐂𝐥𝐬ₖ −ₖ β ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)
      (symMultAx k))) :=
  let C := 𝐂𝐥𝐬ₖ −ₖ symUnit (Λₖ : Sym V (.cls k))
  have i := qrelIota.is (S := S) (qgivenNull (k := k))
  have f : KFun S fun β : Sym V (.cls (.cls k)) => 𝐂𝐥𝐬ₖ −ₖ β :=
    ⟨fun _ => qgivenInter _ _, qmapDiffR _⟩
  have g : QThm S (symGiven C) := f.1 _
  have a := (qrelCl.via f i).at (qextSubL (𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ : Sym V (.cls (.cls (.cls k)))))
  have b := (qrelCl.is g).at (qextSubL 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)
  have e := i.at (f.ext (qextMem 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ))
  have h := q88_373 (S := S) (k := k)
  qandI (qsyl (qsubTake (qsyl (QThm.mp h (QL.t3_26 _ _)) (qiffMp a))
      (qput (QThm.mp (q60_34 g) (qiffMp ((qrelCl.is g).at (qextMemCls C)))))) (qiffMpr e))
    (qsyl (qsyl (qiffMp e) (q88_23 C)) (qsyl (qiffMp b) (qsyl (qiffMpr a) (QThm.mp h (QL.t3_27 _ _)))))
/-- ✱88·39 `⊢ : Mult ax . ≡ . (∃R) . R ∈ 1 → Cls . R ⪽ ∈ . D'R = V . ᗡ'R = Cls − ι'Λ`. Mult ax names no type
    (`QF.symMultAx`). The two implications that PM proves are stated, each with the kinds that its half of the Dem.
    uses. The kinds are those of ✱88·33. PM's Dem. -/
theorem q88_39 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k (.cls k))) (symEx fun R : Sym V (.rel k (.cls k)) => QF.and
      (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ⪽ₖ ϵₖ)) (symDesc (𝐃ₖ ʻₖ R) fun α => α =ₖ 𝐕ₖ)) (symDesc (ᗡₖ ʻₖ R)
      fun α => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun β => α =ₖ 𝐂𝐥𝐬ₖ −ₖ β)))
      (imp (symEx fun R : Sym V (.rel k (.cls k)) => QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ⪽ₖ ϵₖ))
      (symDesc (𝐃ₖ ʻₖ R) fun α => α =ₖ 𝐕ₖ)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k)))
      fun β => α =ₖ 𝐂𝐥𝐬ₖ −ₖ β)) (symMultAx k))) :=
  let C := 𝐂𝐥𝐬ₖ −ₖ symUnit (Λₖ : Sym V (.cls k))
  let F := fun R : Sym V (.rel k (.cls k)) => QF.and
    (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ⪽ₖ ϵₖ)) (symDesc (𝐃ₖ ʻₖ R) fun α => α =ₖ 𝐕ₖ))
    (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun β => α =ₖ 𝐂𝐥𝐬ₖ −ₖ β)
  have i := qrelIota.is (S := S) (qgivenNull (k := k))
  have g : QThm S (symGiven C) := qgivenInter _ _
  have e : QThm S (iff (symEx fun R => symSelectionCls ϵₖ C R) (symEx F)) :=
    q10_11_281 fun ρ =>
      let R := Arg.app (V := V) (.rel k (.cls k)) ρ
      have r := (Arg.isKind (S := S) (.rel k (.cls k))).red_p ρ
      have a := QL.t2_08 (S := S) (symSelectionCls ϵₖ C R)
      have c := (qrelCdom.is r).at2 (G := fun α β => α =ₖ 𝐂𝐥𝐬ₖ −ₖ β) i
        (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => (qmapDiffR _).ext (Kind.ext_eqR (Arg.isKind _) _)
      have d : QThm S (imp (symSelectionCls ϵₖ C R) (symDomCls R =ₖ 𝐕ₖ)) :=
        qsyl (q10_11_21 fun φ =>
          let x := Arg.app (V := V) k φ
          have m := qsyl (qexUnit (qput ((Arg.isKind k).red_p φ))) (qsyl (qiffMp (q53_5 (symUnit x)))
            (qiffMp (i.at ((qmapDiffR _).ext (qextMemCls _)))))
          qcdomOut (qeqTakeR (qsyl a (QL.t3_27 _ _)) m) fun _ =>
            qextGet (qextMem _) (qsyl (qrSubTake (qweak (qsyl a (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))))
              (QL.t3_27 _ _)) (qsyl (qiffMp (q62_1 _ _)) (qiffMp (qmemUnit _ _)))) (qdomHas (QL.t3_27 _ _)))
          (qiffMp (qsym24_14 (qkfunDom.1 R)))
      qiffI (qcomp (qcomp (QL.t3_26 _ _) (qdomPut (qput r) (Kind.ext_eqL (Arg.isKind _) _) d))
          (qsyl (QL.t3_27 _ _) (qiffMpr c)))
        (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (qiffMp c)))
  have b := qiffTrans (i.at ((qmapDiffR 𝐂𝐥𝐬ₖ).ext (qextMem 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ))) (qiffTrans (q88_2 C)
    (qiffTrans (QThm.mp g (qsomeSels (qput qgivenMembership) (QL.t2_08 _))) e))
  have h := q88_38 (S := S) (k := k)
  qandI (qsyl (QThm.mp h (QL.t3_26 _ _)) (qiffMp b)) (qsyl (qiffMpr b) (QThm.mp h (QL.t3_27 _ _)))

/-! ## ✱88·4 to ✱88·53: classes from which there are selections -/
/-- ✱88·4 `⊢ . κ ↿ Cl̆ ∈ ∈_Δ'Cl''κ`. PM's Dem. -/
theorem q88_4 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ (𝐂𝐥ₖ ʻʻₖ κ)) fun μ => κ ↿ₖ 𝐂𝐥ₖ̆ₖ ∈ₖ μ) :=
  have c := qsym35_52 (S := S) 𝐂𝐥ₖ κ
  have d := qsymEqTrans (qsymEqSymm (KMap.put qkfunCdom.2 c))
    (qsymEqTrans (qsymEqSymm (qsym33_21 _)) (qsym37_401 𝐂𝐥ₖ κ))
  QThm.mp (q72_19 (k := k)) (qselsMake (qput qgivenMembership)
    (qsyl (qconvOne 𝐂𝐥𝐬ₖ 𝟏ₖ (qoneR (QL.t2_08 _))) (q71_27 κ _))
    (qput (q10_11 fun φ => q10_11 fun θ =>
      let α := Arg.app (V := V) (.cls k) φ
      let μ := Arg.app (V := V) (.cls (.cls k)) θ
      have g := (Arg.isKind (S := S) (.cls k)).red_p φ
      have e := qsyl (qiffMp (qsym35_1 (S := S) κ 𝐂𝐥ₖ̆ₖ α μ)) (qsyl (QL.t3_27 _ _)
        (qsyl (qiffMp (qsym31_11 𝐂𝐥ₖ μ α)) (qiffMp (qrelCl.val μ g))))
      qsyl (qeqTakeR e (qput (QThm.mp (q60_34 g) (qiffMp ((qrelCl.is g).at (qextMemCls α))))))
        (qiffMpr (q62_1 α μ)))) (qput d))
/-- ✱88·41 `⊢ . Cl''κ ∈ Cls² Mult` [✱88·4·2] The hint. -/
theorem q88_41 [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (𝐂𝐥ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) :=
  QThm.mp (q88_4 κ) (qmultIn (QL.t2_08 _))
/-- ✱88·411 `⊢ . κ ∈ D''∈_Δ'Cl''κ`. PM's Dem. κ has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star88_411_without_given`). -/
theorem q88_411 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ (𝐂𝐥ₖ ʻʻₖ κ)) fun μ => κ ∈ₖ 𝐃ₖ ʻʻₖ μ) :=
  have s := QThm.mp (q10_11 fun φ => (qrelCl.is ((Arg.isKind _).red_p φ)).exists1) (qsym33_431 (S := S) 𝐂𝐥ₖ κ)
  have e := qsymEqTrans (qsymEqSymm (KMap.put qkfunDom.2 (qsym35_52 (S := S) 𝐂𝐥ₖ κ))) (qsym33_2 _)
  QThm.mp hκ (qdomsIn (qput (q88_4 κ)) (qturnUnder (qeqTransUnder (qput e) (qlimCdom (qput hκ) (qput s)))))
/-- ✱88·42 `⊢ : κ ∈ Cls² Mult . ∃!α . ≡ . κ ∪ ι'α ∈ Cls² Mult` [✱83·904 . ✱88·2] "every finite class of existent
    classes is a Cls² Mult", "as will be proved later", from this by induction (p. 567). The hint. κ has the premise
    that some φ! gives it, which PM does not print (`not_qthm_star88_42_without_given`). -/
theorem q88_42 [Reducibility S] (α : Sym V (.cls k)) {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (∃!ₖ α)) (symDesc (ιₖ ʻₖ α) fun μ => κ ∪ₖ μ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  have g := QL.t2_08 (S := S) (symGiven α)
  have e := qiffTrans (qandCongrL (∃!ₖ α) (q88_2 (S := S) κ)) (qiffSymm (q83_904 α hκ))
  qiffOfBoth (qsyl (QL.t3_27 _ _) (qnonemptyGiven α)) (qiotaGiven α _)
    (qimpIffTransL e (qimpIffTrans (qselsVia (qput qgivenMembership) (qmapUnionR κ)
      (fun _ => qgivenUnion _ _) (qiotaIs g) qextNonempty) (qimpIffSymm (qimpIffTransR
        (qiotaUnder g ((qmapUnionR κ).ext (qextMem _)))
        (qiffTrans (q88_2 _) (((qrelSels qgivenMembership).is (qgivenUnion _ _)).at qextNonempty))))))
/-- ✱88·43 `⊢ : s'κ ∈ Cls² Mult . ⊃ . ∈_Δ''κ ∈ Cls² Mult`. PM's Dem., at one selection from s'κ, and so without
    ✱37·45. -/
theorem q88_43 [Reducibility S] (κ : Sym V (.cls (.cls (.cls k)))) :
    QThm S (imp (sʻκ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (ϵₖ𝚫ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  have a := (qrelSels (S := S) qgivenMembership).is (qgivenSum κ)
  have b := (qrelSels (S := S) qgivenMembership).is (qsymGivenImg ϵₖ𝚫ₖ κ)
  have s := QThm.mp (q85_24 κ (qgivenMembership (S := S))) (qiffMp (a.at2 b (fun _ => qextSubL _)
    fun _ => (KMap.comp (qmapImg _) (qmapImg _)).ext (qextSubR _)))
  qmultOut (QL.t2_08 _) fun ρ =>
    qsumDomsOut (qsubTake (qput s) (qsyl (QL.t3_27 _ _) (qiffMp (a.at (qextMemCls (Arg.app _ ρ)))))) fun ξ =>
      qmultIn (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMpr (b.at (qextMemCls (Arg.app _ ξ)))))
/-- ✱88·431 `⊢ :. κ ∈ Cls² excl . ⊃ : ∈_Δ''κ ∈ Cls² Mult . ≡ . s'κ ∈ Cls² Mult` [✱88·2 . ✱85·28 . ✱37·45] The hint. -/
theorem q88_431 [Reducibility S] (κ : Sym V (.cls (.cls (.cls k)))) :
    QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (iff (ϵₖ𝚫ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (sʻκ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ))) :=
  have a := (qrelSels (S := S) qgivenMembership).is (qgivenSum κ)
  have b := (qrelSels (S := S) qgivenMembership).is (qsymGivenImg ϵₖ𝚫ₖ κ)
  have e := qsyl (q85_28 (S := S) κ) (qiffMp (a.at2 b (fun _ => Kind.ext_eqL (Arg.isKind _) _)
    fun _ => (KMap.comp (qmapImg _) (qmapImg _)).ext (Kind.ext_eqR (Arg.isKind _) _)))
  qimpIffSymm (qimpIffTransL (qiffTrans (q88_2 _) (a.at qextNonempty))
    (qimpIffTransR (qsyl e (qextNonempty _ _)) (qiffTrans
      (qsym37_45 (fun _ => (qrelRSum.is ((Arg.isKind _).red_p _)).exists1) _)
      (qiffTrans (qsym37_45 (fun _ => (qrelDom.is ((Arg.isKind _).red_p _)).exists1) _)
        (qiffSymm (qiffTrans (q88_2 _) (b.at qextNonempty)))))))
/-- ✱88·44 `⊢ : Cl ex's'κ ∈ Cls² Mult . ⊃ . κ − ι'Λ ∈ Cls² Mult` [✱60·57 . ✱88·22] The hint, but κ − ι'Λ ⊂ Cl ex's'κ
    is had at each member from ✱40·13, and not by ✱60·57. -/
theorem q88_44 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ sʻκ) fun μ => μ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (symDesc (ιₖ ʻₖ Λₖ) fun β => κ −ₖ
      β ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  let δ := κ −ₖ symUnit Λₖ
  have s : QThm S (δ ⊂ₖ symClExCls (sʻκ)) :=
    q10_11 fun φ =>
      let α := Arg.app (V := V) (.cls k) φ
      have a := qiffMp (qsym22_32 (S := S) κ (symUnit Λₖ) α)
      have n := qsyl (qsyl a (QL.t3_27 _ _)) (qiffMp (qiffNeg (qmemUnit α Λₖ)))
      have b := qsyl n (qiffMpr (qiffTrans (QL.t4_13 _) (qiffNeg (qsym24_51n ((Arg.isKind _).red_p φ)))))
      qsyl (qcomp (qsyl (qsyl a (QL.t3_26 _ _)) (q40_13 κ α)) b) (qiffMpr (qrelClEx.partAt (sʻκ) φ))
  qsyl (qcomp (qiffMp ((qrelClEx.is (qgivenSum κ)).at (qextMem _))) (qput s))
    (qsyl (q88_22 _ (qgivenInter _ _)) (qiffMpr (qzeroIs.at ((qmapDiffR κ).ext (qextMem _)))))
/-- ✱88·441 `⊢ : Λ ∼∈ κ . Cl ex's'κ ∈ Cls² Mult . ⊃ . κ ∈ Cls² Mult` [✱88·44] The hint, with ✱88·22 to take the
    multipliability from κ − ι'Λ to κ. That κ ⊂ κ − ι'Λ is had from Λ ∼∈ κ. κ has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star88_441_without_given`). -/
theorem q88_441 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (QF.and (Λₖ ∼∈ₖ κ) (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ sʻκ) fun μ => μ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  have s : QThm S (imp (Λₖ ∼∈ₖ κ) (κ ⊂ₖ κ −ₖ symUnit Λₖ)) :=
    q10_11_21 fun _ => qded (qsyl (qcomp (QL.t3_27 _ _) (qrefute
      (qextGet (qextMem κ) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ _))) (qweak (QL.t3_27 _ _)))
      (qweak (QL.t3_26 _ _)))) (qiffMpr (qsym22_32 _ _ _)))
  qsyl (qcomp (qsyl (QL.t3_27 _ _) (qsyl (q88_44 κ)
    (qiffMp (qzeroIs.at ((qmapDiffR κ).ext (qextMem _)))))) (qsyl (QL.t3_26 _ _) s)) (q88_22 _ hκ)
/-- ✱88·45 `⊢ : D'R ∩ ᗡ'R = Λ . P = x̂α̂{x ∈ ᗡ'R . α = R⃗'x ∪ ι'x} . ⊃ . P ∈ ∈_Δ'ᗡ'P`. PM's Dem. but for line (3). If
    xPα and yPα, then x is a member of R⃗'y ∪ ι'y and, being in ᗡ'R, not of R⃗'y; so x = y. PM shows that α − D'R is
    ι'x. -/
theorem q88_45 [Reducibility S] (R : Sym V (.rel k k)) (P : Sym V (.rel k (.cls k))) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ∩ₖ β =ₖ Λₖ)
      (P =ₖ fun x α => QF.and (symDesc (ᗡₖ ʻₖ R) fun β => x ∈ₖ β) (symDesc (R⃗ₖ ʻₖ x) fun β => symDesc
      (ιₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ))) (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ᗡₖ ʻₖ P)) fun μ => P ∈ₖ μ)) :=
  let F : Sym V (.rel k (.cls k)) := fun x α => QF.and (symDesc (ᗡₖ ʻₖ R) fun β => x ∈ₖ β)
    (symDesc (R⃗ₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ)
  let D := symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ∩ₖ β =ₖ Λₖ
  have e := QL.t3_27 (S := S) D (P =ₖ F)
  have d : QThm S (imp D (symDomCls R ∩ₖ symCdomCls R =ₖ Λₖ)) :=
    qsyl (qrelDom.imp R (Kind.ext_desc (F := fun β α => α ∩ₖ β =ₖ Λₖ) _ fun _ =>
      (qmapInterL _).ext (Kind.ext_eqL (Arg.isKind _) _)))
      (qrelCdom.imp R ((qmapInterR _).ext (Kind.ext_eqL (Arg.isKind _) _)))
  have b (φ : V k.ty) (α : Sym V (.cls k)) :=
    let x := Arg.app (V := V) k φ
    have g := (Arg.isKind (S := S) k).red_p φ
    have a := QL.t2_08 (S := S) (F x α)
    qsyl (qsyl a (QL.t3_27 _ _)) (qiffMp (((qrelReferents R).is g).at2 (G := fun β γ => α =ₖ β ∪ₖ γ)
      (qrelIota.is g) (fun _ => (qmapUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ => (qmapUnionR _).ext (Kind.ext_eqR (Arg.isKind _) _)))
  have m (φ : V k.ty) (θ : V (Arg.cls k).ty) :=
    qeqTakeR (b φ (Arg.app (.cls k) θ)) (qjoinR (qunitHas (qput ((Arg.isKind _).red_p φ))))
  have h := qselectingGraph (qextAdjoinRef R) e m fun φ ψ θ =>
    let x := Arg.app (V := V) k φ
    let y := Arg.app (V := V) k ψ
    let α := Arg.app (V := V) (.cls k) θ
    have t := QL.t3_27 (S := S) (QF.and D (P =ₖ F)) (QF.and (F x α) (F y α))
    have a := qsyl t (QL.t3_26 _ _)
    have c := qsyl a (qsyl (QL.t3_26 _ _) (qrelCdom.imp R (qextMemCls x)))
    qjoinOut (qeqTake (qsyl t (qsyl (QL.t3_27 _ _) (b ψ α))) (qsyl a (m φ θ)))
      (qapart (qweak (qweak (qweak d))) (qdomHas (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents R x y)))) (qweak c))
      (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit x y)))
  qmprIff (qcomp (qput qgivenMembership) (qcomp h (qeqSelf (qput (qkfunCdom.1 P)))))
    (qselsViaMem (E := fun β => β) .id (fun _ => (Arg.isKind _).red_p _)
      (qcdomPut (qsyl e (qeqGivenL _ _)) (G := fun β => β =ₖ symCdomCls P) (Kind.ext_eqL (Arg.isKind _) _)
        (qeqSelf (qput (qkfunCdom.1 P)))) P)
/-- If F is extensional in both arguments and H gives F ∈ ∈_Δ'ᗡ'F, then H gives α̂{(∃x)Fxα} ∈ Cls² Mult. -/
theorem qmultGraph [Reducibility S] {H : QF V} {F : Sym V (.rel k (.cls k))}
    (hF : (∀ α, Kind.Ext S (Arg.el k) fun x => F x α) ∧ ∀ x, Kind.Ext S (Arg.el (.cls k)) (F x))
    (h : QThm S (imp H (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ᗡₖ ʻₖ F)) fun μ => F ∈ₖ μ))) :
    QThm S (imp H ((fun α => symEx fun x => F x α : Sym V (.cls (.cls k))) ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  have c : QThm S (symCdomCls F =ₖ fun α => symEx fun x => F x α) :=
    qsymEqMem (Kind.ext_ex fun _ => qextHoldsR F _) fun θ => qiffTrans (qsym33_131 F _)
      (q10_11_281 fun φ => qsym21_3 hF.1 hF.2 ((Arg.isKind _).red_p φ) ((Arg.isKind _).red_p θ))
  have r := qrelCdom.is (qgivenRel hF.1 hF.2)
  qextGet (G := fun κ => κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (qextMem _) (qput c)
    (qmultIn (qsyl (qmpIff h (qselsViaMem (E := fun β => β) .id (fun _ => (Arg.isKind _).red_p _)
      (qput r) F)) (qiffMpr (qselsMem ϵₖ _ F))))
/-- ✱88·46 `⊢ : D'R ∩ ᗡ'R = Λ . λ = α̂{(∃x) . x ∈ ᗡ'R . α = R⃗'x ∪ ι'x} . ⊃ . λ ∈ Cls² Mult`. PM's Dem. -/
theorem q88_46 [Reducibility S] (R : Sym V (.rel k k)) (lam : Sym V (.cls (.cls k))) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ∩ₖ β =ₖ Λₖ)
      (lam =ₖ fun α => symEx fun x => QF.and (symDesc (ᗡₖ ʻₖ R) fun β => x ∈ₖ β) (symDesc (R⃗ₖ ʻₖ x)
      fun β => symDesc (ιₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ))) (lam ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  let F : Sym V (.rel k (.cls k)) := fun x α => QF.and (symDesc (ᗡₖ ʻₖ R) fun β => x ∈ₖ β)
    (symDesc (R⃗ₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ)
  have f := qextAdjoinRef (S := S) R
  qextPut (G := fun κ => κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (qextMem _) (QL.t3_27 _ _)
    (qmultGraph f (qsyl (qcomp (QL.t3_26 _ _) (qeqSelf (qput (qgivenRel f.1 f.2)))) (q88_45 R F)))
/-- ✱88·47 `⊢ : P = α̂β̂{α ∈ κ . β = ι''α ∪ ι'α} . ⊃ . P ∈ ∈_Δ'ᗡ'P`. PM's Dem. -/
theorem q88_47 [Reducibility S] (κ : Sym V (.cls (.cls k))) (P : Sym V (.rel (.cls k) (.cls (.cls k)))) :
    QThm S (imp (P =ₖ fun α β => QF.and (α ∈ₖ κ) (symDesc (ιₖ ʻₖ α) fun γ => β =ₖ ιₖ ʻʻₖ α ∪ₖ γ))
      (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ᗡₖ ʻₖ P)) fun μ => P ∈ₖ μ)) :=
  let F : Sym V (.rel (.cls k) (.cls (.cls k))) := fun α β => QF.and (α ∈ₖ κ)
    (symDesc (ιₖ ʻₖ α) fun γ => β =ₖ ιₖ ʻʻₖ α ∪ₖ γ)
  have e := QL.t2_08 (S := S) (P =ₖ F)
  have b (φ : V (Arg.cls k).ty) (β : Sym V (.cls (.cls k))) :=
    let α := Arg.app (V := V) (.cls k) φ
    have g := (Arg.isKind (S := S) (.cls k)).red_p φ
    qsyl (qsyl (QL.t2_08 (S := S) (F α β)) (QL.t3_27 _ _))
      (qiffMp ((qrelIota.is g).at ((qmapUnionR (ιₖ ʻʻₖ α)).ext (Kind.ext_eqR (Arg.isKind _) β))))
  have s (φ : V (Arg.cls k).ty) (β : Sym V (.cls (.cls k))) :=
    let α := Arg.app (V := V) (.cls k) φ
    have g := (Arg.isKind (S := S) (.cls k)).red_p φ
    qeqTransUnder (qsyl (b φ β) (qsumCongr _ _)) (qput (qsymEqTrans (qsumAdd (ιₖ ʻʻₖ α) g)
      (qsymEqTrans ((qmapUnionL α).put (q53_22 g)) (qsym22_56 g))))
  have h := qselectingGraph (qextAdjoinUnits κ) e
    (fun φ θ => qeqTakeR (b φ (Arg.app _ θ)) (qjoinR (qunitHas (qput ((Arg.isKind _).red_p φ)))))
    fun φ ψ θ => qeqTransUnder (qturnUnder (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (s φ (Arg.app _ θ)))))
      (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (s ψ (Arg.app _ θ))))
  qmprIff (qcomp (qput qgivenMembership) (qcomp h (qeqSelf (qput (qkfunCdom.1 P)))))
    (qselsViaMem (E := fun β => β) .id (fun _ => (Arg.isKind _).red_p _)
      (qcdomPut (qsyl e (qeqGivenL _ _)) (G := fun β => β =ₖ symCdomCls P) (Kind.ext_eqL (Arg.isKind _) _)
        (qeqSelf (qput (qkfunCdom.1 P)))) P)
/-- ✱88·48 `⊢ . β̂{(∃α) . α ∈ κ . β = ι''α ∪ ι'α} ∈ Cls² Mult` [✱88·47] "The proof proceeds as in ✱88·46" (p. 568). So
    it does, by one lemma for both (`qmultGraph`). -/
theorem q88_48 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S ((fun β => symEx fun α => QF.and (α ∈ₖ κ) (symDesc (ιₖ ʻₖ α) fun γ => β =ₖ ιₖ ʻʻₖ α ∪ₖ
      γ) : Sym V (.cls (.cls (.cls k)))) ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) :=
  have f := qextAdjoinUnits (S := S) κ
  have g := qgivenRel f.1 f.2
  QThm.mp g (qmultGraph f (qsyl (qeqSelf (QL.t2_08 _)) (q88_47 κ _)))
/-- ✱88·5 `⊢ . Λ ∩ Cls ∈ Cls² Mult` [✱83·9 . ✱88·2] Λ ∩ Cls is the null-class of classes. The hint, with ✱88·22 for
    the step from the null-class to Λ ∩ Cls. -/
theorem q88_5 [Reducibility S] : QThm S ((Λₖ : Sym V (.cls (.cls k))) ∩ₖ 𝐂𝐥𝐬ₖ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) :=
  QThm.mp (qandI (QThm.mp q83_9 (qiffMpr (q88_2 Λₖ)))
    (q10_11 fun _ => qsyl (qiffMp (qsym22_33 _ _ _)) (QL.t3_26 _ _)))
    (q88_22 Λₖ (qgivenInter _ _))
/-- ✱88·51 `⊢ : ∃!α . ⊃ . ι'α ∈ Cls² Mult` [✱83·901 . ✱88·2] The hint. -/
theorem q88_51 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (imp (∃!ₖ α) (symDesc (ιₖ ʻₖ α) fun μ => μ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  have g := qnonemptyGiven (S := S) α
  have a := qmpIff (qiffMpr (q83_901 α)) (qselsVia (qput qgivenMembership) (E := fun β => β) .id
    (fun _ => (Arg.isKind _).red_p _) (qiotaIs g) qextNonempty)
  qmprIff (qsyl a (qiffMpr (qiffTrans (q88_2 _) (((qrelSels qgivenMembership).is (qkfunUnit.1 α)).at
    qextNonempty)))) (qiotaUnder g (qextMem _))
/-- ✱88·52 `⊢ . ι''α ∈ Cls² Mult` [✱83·42] The hint, with ✱88·2. -/
theorem q88_52 [Reducibility S] (α : Sym V (.cls k)) : QThm S (ιₖ ʻʻₖ α ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) :=
  QThm.mp (QThm.mp (q83_42 α) (QL.t3_26 _ _))
    (qsyl (qdescMono _ fun _ =>
      qsyl (qeqTakeR (qrelIota.imp (α ↿ₖ ιₖ̆ₖ) (Kind.ext_eqR (Arg.isKind _) _))
        (qunitHas (qput (qgivenLimDom _ _)))) (qexOfMem _ _)) (qiffMpr (q88_2 _)))
/-- ✱88·53 `⊢ : κ ⊂ 1 . ⊃ . κ ∈ Cls² Mult` [✱83·44] The hint, with ✱52·16 and ✱88·2. κ has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star88_53_without_given`). -/
theorem q88_53 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (κ ⊂ₖ 𝟏ₖ) (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  qsyl (q83_44 hκ) (qsyl (qdescMono _ fun _ => qsyl (qiffMp (q52_16 _)) (QL.t3_26 _ _)) (qiffMpr (q88_2 κ)))
/-- For relations between terms and classes of terms ✱88·11, ✱88·12, ✱88·14 and ✱88·15 hold as printed: each premise
    on a letter is a theorem there. -/
theorem check_star88_terms [Reducibility S] {a b : Ty} (P : Sym V (.rel (.ind a) (.ind b)))
    (κ : Sym V (.cls (.ind b))) :
    QThm S (imp (QF.and (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (ᗡₖ ʻₖ P) fun β => κ ⊂ₖ β)) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)) ∧
    QThm S (iff (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symAll fun lam => imp (symDesc (ᗡₖ ʻₖ P) fun β => lam ⊂ₖ β)
      (symDesc (P𝚫ₖ ʻₖ lam) fun μ => ∃!ₖ μ))) ∧
    QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun β => κ ⊂ₖ β) (iff (P ↾ₖ κ ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ))) ∧
    QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun β => β =ₖ 𝐕ₖ) (iff (P ↾ₖ κ ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ))) :=
  ⟨q88_11 P (Arg.given_cls κ), q88_12 (Arg.given_rel P), q88_14 P (Arg.given_cls κ), q88_15 P (Arg.given_cls κ)⟩
/-! ## The premises that PM does not print, 9 letters in 9 propositions

  Without them none is a theorem for every Lean function in the place of the letter.

  By an instance: at the values that a docstring names, and if no φ! gives the letter, the proposition would assert that
  some φ! gives it. ✱88·12, ·22, ·441 and ·53 have the letter in a member that asserts it; ✱88·411 asserts it outright.
  Where predicative functions give the letters, as in PM they give every class and every relation (✱20·151, ✱21·151),
  the propositions are PM's. -/
/-! ### What the counter-models of ✱88 use -/
section Nothing
variable {H : QF V} {P : Sym V (.rel k l)} {κ : Sym V (.cls (.cls k))}
/-- P ∈ Rel Mult under H, if some φ! gives P and P holds between nothing under H; -/
theorem qnoneMult [Reducibility S] (hP : QThm S (symGiven P))
    (r : ∀ φ θ, QThm S (imp H (.neg (symHolds (Arg.app k φ) P (Arg.app l θ))))) :
    QThm S (imp H (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ)) :=
  qsyl (q10_11_21 fun θ => qded (qdescHas (qselsNull (qput hP) (qeqSelf (qput qgivenRNull)) (qnoneEq
    ((Arg.isKind _).red_p θ) qgivenNull (fun φ => qabsurd (qcdomOut (qsubTake (qmpIff (qweak (QL.t3_27 _ _))
      (qput ((qrelCdom.is hP).at (qextSubR _)))) (QL.t3_27 _ _)) fun ψ => qclash (QL.t3_27 _ _)
        (qweak (qweak (qweak (r ψ φ)))))) qnoneNull)))) (qiffMpr (q88_12 hP))
/-- and κ ∈ Cls² Mult under H, if some φ! gives κ and κ has no member under H. -/
theorem qnoneClsMult [Reducibility S] (hκ : QThm S (symGiven κ))
    (b : ∀ φ, QThm S (imp H (.neg (Arg.app (.cls k) φ ∈ₖ κ)))) : QThm S (imp H (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  qmultIn (R := Λ̇ₖ) (qselsNull (qput qgivenMembership) (qeqSelf (qput qgivenRNull))
    (qnoneEq hκ qgivenNull b qnoneNull))
/-- ᗡ'V̇ = V. -/
theorem qallCdom [Reducibility S] :
    QThm S (symDesc (ᗡₖ ʻₖ (𝐕̇ₖ : Sym V (.rel (.cls k) l))) fun β => β =ₖ 𝐕ₖ) :=
  QThm.mp (qsymEqI (qkfunCdom.1 _) qgivenUniv fun φ => have g := (Arg.isKind (S := S) l).red_p φ
    qiffI (qput (qsym24_104 g)) (qput (QThm.mp (qsym25_104 qgivenNull g) (qcdomHas (QL.t2_08 _)))))
    (qiffMpr ((qrelCdom.is qgivenRUniv).at (Kind.ext_eqL (Arg.isKind _) _)))
/-- If no φ! gives κ, then κ ∪ ι'V ∈ Cls² Mult, by ✱88·42 with Λ for κ. It is proved for a given variable that its
    statement does not show: V must have a member. -/
theorem qnoneMultAdd [Reducibility S] (κ : Sym V (.cls (.cls k))) (y : V k.ty) :
    QThm S (imp (.neg (symGiven κ)) (symDesc (ιₖ ʻₖ (𝐕ₖ : Sym V (.cls k))) fun μ => κ ∪ₖ μ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  have m : QThm S (symDesc (ιₖ ʻₖ (𝐕ₖ : Sym V (.cls k))) fun μ => Λₖ ∪ₖ μ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) :=
    QThm.mp (qandI (QThm.mp (qgivenNull (k := .cls k))
      (qnoneClsMult (H := symGiven (Λₖ : Sym V (.cls (.cls k)))) qgivenNull qnoneNull))
      (QThm.mp (qsym24_104 ((Arg.isKind k).red_p y)) (q10_24 (fun x => Arg.app k x ∈ₖ (𝐕ₖ : Sym V (.cls k))) y)))
        (qiffMp (q88_42 𝐕ₖ qgivenNull))
  have n := QThm.mp m (qiffMp ((qrelIota.is qgivenUniv).at ((qmapUnionR _).ext (qextMem _))))
  qsyl (qextPut (G := fun μ => μ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (qextMem _)
    (qclsEqUnder (qput (qgivenUnion _ _)) (qput (qgivenUnion _ _))
    fun φ => qiffIn (qjoinOut (QL.t3_27 _ _) (qclash (QL.t3_27 _ _) (qweak (qweak (qnoneOff κ φ)))) (qjoinR
      (QL.t3_27 _ _))) (qjoinOut (QL.t3_27 _ _) (qclash (QL.t3_27 _ _) (qput (qsym24_105 _))) (qjoinR (QL.t3_27 _ _))))
        (qput n)) (qiffMpr ((qrelIota.is qgivenUniv).at ((qmapUnionR _).ext (qextMem _))))
/-- If no φ! gives κ, then Cl ex's'κ ∈ Cls² Mult. -/
theorem qnoneClEx [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (.neg (symGiven κ)) (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ sʻκ) fun μ => μ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  qsyl (qnoneClsMult (qrelClEx.1.1 _) fun φ => qabsurd (have m := qsyl (QL.t3_27 (S := S) _ _) (qiffMp (qrelClEx.partAt
    (sʻκ) φ)); qexOut (qsyl m (QL.t3_27 _ _)) fun ψ => qclash (qsubTake (qweak (qsyl m (QL.t3_26 _ _))) (QL.t3_27 _ _))
      (qweak (qweak (qnoneSum (qnoneOff κ) ψ))))) (qiffMpr ((qrelClEx.is (qgivenSum κ)).at (qextMem _)))
end Nothing
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱88·11 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = Λ̇, if
    no φ! gives λ, then the hypothesis holds, and the consequent, which is about P_Δ'λ, asserts that some φ! gives λ.
    -/
theorem not_qthm_star88_11_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (ᗡₖ ʻₖ P) fun β => lam ⊂ₖ β))
        (symDesc (P𝚫ₖ ʻₖ lam) fun μ => ∃!ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qselsNeedsCls _ _ _)
    (qcomp (qnoneMult qgivenRNull qnoneRNull) (qnoneCdom (qnoneOff _))))
/-- ✱88·12 is not a theorem for every Lean function P of the type of a relation between classes, in any system: the
    left member asserts that some φ! gives P, and the right one, if no φ! gives P, holds, since ᗡ'P does not exist. -/
theorem not_qthm_star88_12_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symAll fun lam => imp (symDesc (ᗡₖ ʻₖ P) fun β => lam ⊂ₖ β)
        (symDesc (P𝚫ₖ ʻₖ lam) fun μ => ∃!ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (q10_11_21 fun _ => qnotGiven (qcdomGiven _ _)))
/-- ✱88·14 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇, if
    no φ! gives κ, then the hypothesis holds and Λ̇ ↾ κ ∈ Rel Mult, and P_Δ'κ would exist, which asserts that some φ!
    gives κ. -/
theorem not_qthm_star88_14_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun β => κ ⊂ₖ β)
        (iff (P ↾ₖ κ ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h Λ̇ₖ taggedCls)) (qnoneCdom (qnoneOff _))
    (qnoneMult (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _))) (qselsNeedsCls _ _ _))
/-- ✱88·15 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = V̇, if
    no φ! gives κ, then V̇ ↾ κ is null and so in Rel Mult, and P_Δ'κ would exist, which asserts that some φ! gives κ.
    -/
theorem not_qthm_star88_15_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun β => β =ₖ 𝐕ₖ)
        (iff (P ↾ₖ κ ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h 𝐕̇ₖ taggedCls)) (qput qallCdom)
    (qnoneMult (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _))) (qselsNeedsCls _ _ _))
/-- ✱88·22 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ, if
    no φ! gives λ, then the hypothesis holds, and the consequent asserts that some φ! gives λ. -/
theorem not_qthm_star88_22_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (lam ⊂ₖ κ)) (lam ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λₖ taggedCls)) (qmemGiven _ _)
    (qcomp (qnoneClsMult qgivenNull qnoneNull) (qnoneSub _ (qnoneOff _))))
/-- ✱88·411 is not a theorem for every Lean function κ of the type of a class of classes, in any system: the
    proposition itself asserts that κ is a member of a class, and so that some φ! gives κ. -/
theorem not_qthm_star88_411_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ (𝐂𝐥ₖ ʻʻₖ κ)) fun μ => κ ∈ₖ 𝐃ₖ ʻʻₖ μ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qdescOut _ fun _ => (qmemGiven _ _)))
/-- ✱88·42 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at α = V, if
    no φ! gives κ, then κ ∪ ι'V is Λ ∪ ι'V, which is in Cls² Mult by ✱88·42, and the left member would assert that
    some φ! gives κ. -/
theorem not_qthm_star88_42_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den cl) (κ : Sym tagModel.den (.cls cl)),
      QThm S (iff (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (∃!ₖ α)) (symDesc (ιₖ ʻₖ α) fun μ => κ ∪ₖ μ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h 𝐕ₖ taggedCls)))
    (qsyl (QL.t3_26 _ _) (qmemGiven _ _)) (qnoneMultAdd _ ()))
/-- ✱88·441 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ!
    gives κ, then Λ is no member of κ and Cl ex's'κ is null, so that the hypothesis holds, and the consequent asserts
    that some φ! gives κ. -/
theorem not_qthm_star88_441_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (Λₖ ∼∈ₖ κ) (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ sʻκ) fun μ => μ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls)) (qmemGiven _ _)
    (qcomp (qnoneAny (qnoneOff _) _) (qnoneClEx _)))
/-- ✱88·53 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ! gives
    κ, then κ ⊂ 1 holds, and the consequent asserts that some φ! gives κ. -/
theorem not_qthm_star88_53_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (κ ⊂ₖ 𝟏ₖ) (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls)) (qmemGiven _ _) (qnoneSub _ (qnoneOff _)))
end CounterModels
end PM

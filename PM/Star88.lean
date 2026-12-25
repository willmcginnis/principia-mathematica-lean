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

  State of the file: a draft. All 43 are stated; a proof that is still to be written is `sorry`. PM's S is `T` in Lean,
  where S names the system, and λ is `lam`.

  Types. Mult ax is a proposition without a real letter, and PM writes no type for it. `symMultAx k` is Mult ax for
  classes of classes of things of the kind k. ✱88·3, ✱88·31 and ✱88·32 are about one kind. In ✱88·33 and ✱88·35 to
  ✱88·39 the two halves of PM's Dem. use it for two different kinds, since a class of classes that need not exclude one
  another is replaced by one that does, whose members are classes of couples (✱85·54, ✱85·63). These are stated as
  products of two implications, each with its kind; and so is ✱88·34, where Mult ax has one kind and R two. Nothing here
  says that one kind would not do.

  Conditions that PM does not print. 9 of the 43 have a premise, on 9 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On P: ✱88·12.
  - On κ: ✱88·14, ·15, ·411, ·42, ·441 and ·53.
  - On λ: ✱88·11 and ·22.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In P_Δ'ᗡ'P, ∈_Δ'P↧''ᗡ'P, ∈_Δ'Cl ex'α and Cl'(Cls − ι'Λ) the inner description has the
  scope of ✱30·02 (`QF.symFnVia`). s'κ is a class that ✱40·02 defines, and no description.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. The transcription has "Cls² excl" for the "Cls ex² excl" of the print in ✱88·3,
  ✱88·31 and ✱88·32 and in the Dem.s of ✱88·31 to ✱88·35. No slip of the print was found.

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
/-- ✱88·1 `⊢ : P ∈ Rel Mult . ≡ . ∃!P_Δ'ᗡ'P` [✱20·3 . (✱88·01)] -/
theorem q88_1 [Reducibility S] (P : Sym V (.rel k l)) :
    QThm S (iff (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (symFnVia P𝚫ₖ (fun β => β) (ᗡₖ ʻₖ P)) fun μ => ∃!ₖ μ)) :=
  qsymMem qextRelMult (qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf) (QThm.mp (q10_11 fun _ => qcdomGiven P _)
    (qiffMp (q10_23 _ _))))
/-- ✱88·11 `⊢ : P ∈ Rel Mult . λ ⊂ ᗡ'P . ⊃ . ∃!P_Δ'λ`. λ has the premise that some φ! gives it, which PM does not print.
    -/
theorem q88_11 [Reducibility S] (P : Sym V (.rel k l)) {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (ᗡₖ ʻₖ P) fun β => lam ⊂ₖ β)) (symDesc (P𝚫ₖ ʻₖ lam)
      fun μ => ∃!ₖ μ)) := sorry
/-- ✱88·12 `⊢ :. P ∈ Rel Mult . ≡ : λ ⊂ ᗡ'P . ⊃_λ . ∃!P_Δ'λ`. P has the premise that some φ! gives it, which PM does not
    print. -/
theorem q88_12 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (iff (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symAll fun lam => imp (symDesc (ᗡₖ ʻₖ P) fun β => lam ⊂ₖ β)
      (symDesc (P𝚫ₖ ʻₖ lam) fun μ => ∃!ₖ μ))) := sorry
/-- ✱88·13 `⊢ : P ∈ Rel Mult . ≡ . ∃!∈_Δ'P↧''ᗡ'P` [✱85·54 . ✱73·36 . ✱88·1] -/
theorem q88_13 [Reducibility S] (P : Sym V (.rel k l)) :
    QThm S (iff (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => P↧ₖ ʻʻₖ β) (ᗡₖ ʻₖ P)) fun μ => ∃!ₖ μ)) := sorry
/-- ✱88·14 `⊢ :. κ ⊂ ᗡ'P . ⊃ : P ↾ κ ∈ Rel Mult . ≡ . ∃!P_Δ'κ`. κ has the premise that some φ! gives it, which PM does
    not print. -/
theorem q88_14 [Reducibility S] (P : Sym V (.rel k l)) {κ : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun β => κ ⊂ₖ β) (iff (P ↾ₖ κ ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (P𝚫ₖ ʻₖ κ)
      fun μ => ∃!ₖ μ))) := sorry
/-- ✱88·15 `⊢ :. ᗡ'P = V . ⊃ : P ↾ κ ∈ Rel Mult . ≡ . ∃!P_Δ'κ` [✱88·14 . ✱24·11] κ has the premise that some φ! gives
    it, which PM does not print. -/
theorem q88_15 [Reducibility S] (P : Sym V (.rel k l)) {κ : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun β => β =ₖ 𝐕ₖ) (iff (P ↾ₖ κ ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (P𝚫ₖ ʻₖ κ)
      fun μ => ∃!ₖ μ))) := sorry

/-! ## ✱88·2 to ✱88·26: multipliable classes of classes -/
/-- ✱88·2 `⊢ : κ ∈ Cls² Mult . ≡ . ∃!∈_Δ'κ` [✱20·3 . (✱88·02)] -/
theorem q88_2 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (iff (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)) :=
  qsymMem qextCls2Mult (qsyl (Kind.descE _) (qfnGiven ϵₖ𝚫ₖ κ))
/-- ✱88·21 `⊢ : P ∈ Rel Mult . ≡ . P↧''ᗡ'P ∈ Cls² Mult` [✱88·13·2] -/
theorem q88_21 [Reducibility S] (P : Sym V (.rel k l)) :
    QThm S (iff (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (ᗡₖ ʻₖ P) fun β => P↧ₖ ʻʻₖ β ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) := sorry
/-- R ∈ ∈_Δ'κ under H gives κ ∈ Cls² Mult under H, -/
theorem qmultIn [Reducibility S] {H : QF V} {R : Sym V (.rel k (.cls k))} {κ : Sym V (.cls (.cls k))}
    (h : QThm S (imp H (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) : QThm S (imp H (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  qsyl (qsyl (qexIn (G := fun R => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (qextMemDesc _)
    (qsyl (qselsOne h) (qmemGiven _ _)) h) (qiffMpr (qdescSome _))) (qiffMpr (q88_2 κ))
/-- and from κ ∈ Cls² Mult under H, what follows under H from R ∈ ∈_Δ'κ at every value R. -/
theorem qmultOut [Reducibility S] {H C : QF V} {κ : Sym V (.cls (.cls k))} (h : QThm S (imp H (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)))
    (h1 : ∀ ρ, QThm S (imp (QF.and H (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => Arg.app (.rel k (.cls k)) ρ ∈ₖ μ)) C)) :
    QThm S (imp H C) := qexOut (qsyl (qsyl h (qiffMp (q88_2 κ))) (qiffMp (qdescSome _))) h1
/-- ✱88·22 `⊢ : κ ∈ Cls² Mult . λ ⊂ κ . ⊃ . λ ∈ Cls² Mult`. λ has the premise that some φ! gives it, which PM does not
    print. -/
theorem q88_22 [Reducibility S] (κ : Sym V (.cls (.cls k)))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (lam ⊂ₖ κ)) (lam ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  qmultOut (QL.t3_26 _ _) fun _ => qmultIn (qsyl (qcomp (QL.t3_27 _ _) (qweak (QL.t3_27 _ _)))
    (q80_6 _ _ _ hlam))
/-- ✱88·23 `⊢ : κ ∈ Cls² Mult . ⊃ . Cl'κ ⊂ Cls² Mult` [✱88·22 . ✱60·2] -/
theorem q88_23 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (symDesc (𝐂𝐥ₖ ʻₖ κ) fun μ => μ ⊂ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) := sorry
/-- ✱88·24 `⊢ :. P ∈ Cls → 1 . ⊃ : P ∈ Rel Mult . ≡ . P⃗''ᗡ'P ∈ Cls² Mult` -/
theorem q88_24 [Reducibility S] (P : Sym V (.rel k l)) :
    QThm S (imp (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (P ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symDesc (ᗡₖ ʻₖ P) fun β => P⃗ₖ ʻʻₖ β ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ))) := sorry
/-- ✱88·25 `⊢ :. P ↾ κ ∈ Cls → 1 . κ ⊂ ᗡ'P . ⊃ : P ↾ κ ∈ Rel Mult . ≡ . P⃗''κ ∈ Cls² Mult` -/
theorem q88_25 [Reducibility S] (P : Sym V (.rel k l)) (κ : Sym V (.cls l)) :
    QThm S (imp (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ P) fun β => κ ⊂ₖ β)) (iff (P ↾ₖ κ ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ)
      (P⃗ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ))) := sorry
/-- ✱88·26 `⊢ :: κ ∈ Cls² excl . ⊃ :. κ ∈ Cls² Mult . ≡ : (∃μ) : α ∈ κ . ⊃_α . μ ∩ α ∈ 1` -/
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
/-- ✱88·3 `⊢ :: Mult ax . ≡ :. κ ∈ Cls ex² excl . ⊃_κ : (∃μ) : α ∈ κ . ⊃_α . μ ∩ α ∈ 1` [✱4·2 . (✱88·03)] k is the kind
    of the members of the α. -/
theorem q88_3 [Reducibility S] :
    QThm S (iff (symMultAx k) (symAll fun κ : Sym V (.cls (.cls k)) => imp (κ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)
      (symEx fun μ => symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)))) :=
  QL.t4_2 (symMultAx k)
/-- ✱88·31 `⊢ : Mult ax . ≡ . Cls ex² excl ⊂ Cls² Mult` -/
theorem q88_31 [Reducibility S] :
    QThm S (iff (symMultAx k) ((𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ : Sym V (.cls (.cls (.cls k)))) ⊂ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) :=
  q10_11_271 fun φ => QThm.mp (qsyl (qsyl (qiffMp (q84_13 (Arg.app (.cls (.cls k)) φ))) (QL.t3_26 _ _))
    (qsyl (q88_26 (Arg.app (.cls (.cls k)) φ)) (qiffMp (QL.t4_21 _ _)))) (qiffMp (QL.t5_74 _ _ _))
/-- ✱88·32 `⊢ :. Mult ax . ≡ : κ ∈ Cls ex² excl . ⊃_κ . ∃!∈_Δ'κ` [✱88·31·2] -/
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
/-- ✱88·33 `⊢ : Mult ax . ≡ . (α) . ∃!∈_Δ'Cl ex'α`. "Note that (α) . ∃!∈_Δ'Cl ex'α is Zermelo's axiom" (p. 564). Mult ax
    names no type (`QF.symMultAx`). The two implications that PM proves are stated, each with the kinds that its half of
    the Dem. uses. The Dem. takes Mult ax for relations of k to classes of k in the first and for k itself in the
    second. -/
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
/-- ✱88·34 `⊢ : Mult ax . ≡ . Cls → 1 ⊂ Rel Mult`. Mult ax names no type (`QF.symMultAx`). The two implications that PM
    proves are stated, each with the kinds that its half of the Dem. uses. In the first R relates k to things of any
    kind l, in the second k to classes of k, as ∈ ↾ κ does; so for that l it is an equivalence. -/
theorem q88_34 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx k) ((𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ : Sym V (.cls (.rel k l))) ⊂ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ))
      (imp ((𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ : Sym V (.cls (.rel k (.cls k)))) ⊂ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symMultAx k))) := sorry
/-- ✱88·35 `⊢ : Mult ax . ≡ . (R) . R ∈ Rel Mult`. Mult ax names no type (`QF.symMultAx`). The two implications that PM
    proves are stated, each with the kinds that its half of the Dem. uses. In the first R relates k to things of any
    kind l and Mult ax is for relations of k to l, because of R↧''ᗡ'R; in the second R relates k to classes of k and
    Mult ax is for k. -/
theorem q88_35 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k l)) (symAll fun R : Sym V (.rel k l) => R ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ))
      (imp (symAll fun R : Sym V (.rel k (.cls k)) => R ∈ₖ 𝐑𝐞𝐥𝐌𝐮𝐥𝐭ₖ) (symMultAx k))) := sorry
/-- ✱88·36 `⊢ :. Mult ax . ≡ : κ ⊂ ᗡ'R . ⊃_{R,κ} . ∃!R_Δ'κ` [✱88·35·12] Mult ax names no type (`QF.symMultAx`). The two
    implications that PM proves are stated, each with the kinds that its half of the Dem. uses. The kinds are those of
    ✱88·35. -/
theorem q88_36 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k l)) (symAll fun R : Sym V (.rel k l) => symAll fun κ => imp
      (symDesc (ᗡₖ ʻₖ R) fun β => κ ⊂ₖ β) (symDesc (R𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)))
      (imp (symAll fun R : Sym V (.rel k (.cls k)) => symAll fun κ => imp (symDesc (ᗡₖ ʻₖ R) fun β => κ ⊂ₖ β)
      (symDesc (R𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)) (symMultAx k))) := sorry
/-- ✱88·361 `⊢ :. Mult ax . ≡ : κ ⊂ ᗡ'R . ≡_{R,κ} . ∃!R_Δ'κ` [✱88·36 . ✱80·2] Mult ax names no type (`QF.symMultAx`).
    The two implications that PM proves are stated, each with the kinds that its half of the Dem. uses. The kinds are
    those of ✱88·35. -/
theorem q88_361 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k l)) (symAll fun R : Sym V (.rel k l) => symAll fun κ => iff
      (symDesc (ᗡₖ ʻₖ R) fun β => κ ⊂ₖ β) (symDesc (R𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)))
      (imp (symAll fun R : Sym V (.rel k (.cls k)) => symAll fun κ => iff (symDesc (ᗡₖ ʻₖ R) fun β => κ ⊂ₖ β)
      (symDesc (R𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)) (symMultAx k))) := sorry
/-- ✱88·37 `⊢ :. Mult ax . ≡ : Λ ∼∈ κ . ⊃_κ . ∃!∈_Δ'κ`. It is "usually the most convenient form of the multiplicative
    axiom" (p. 562). Mult ax names no type (`QF.symMultAx`). The two implications that PM proves are stated, each with
    the kinds that its half of the Dem. uses. The kinds are those of ✱88·33. -/
theorem q88_37 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k (.cls k))) (symAll fun κ : Sym V (.cls (.cls k)) => imp (Λₖ ∼∈ₖ κ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ))) (imp (symAll fun κ : Sym V (.cls (.cls k)) => imp (Λₖ ∼∈ₖ κ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)) (symMultAx k))) := sorry
/-- ✱88·371 `⊢ :. Mult ax . ≡ : Λ ∼∈ κ . ≡_κ . ∃!∈_Δ'κ` [✱88·37 . ✱83·1] Mult ax names no type (`QF.symMultAx`). The two
    implications that PM proves are stated, each with the kinds that its half of the Dem. uses. The kinds are those of
    ✱88·33. -/
theorem q88_371 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k (.cls k))) (symAll fun κ : Sym V (.cls (.cls k)) => iff (Λₖ ∼∈ₖ κ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ))) (imp (symAll fun κ : Sym V (.cls (.cls k)) => iff (Λₖ ∼∈ₖ κ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)) (symMultAx k))) := sorry
/-- ✱88·372 `⊢ :. Mult ax . ≡ : Λ ∈ κ . ≡_κ . ∈_Δ'κ = Λ` [✱88·371 . Transp] "the multiplicative axiom is equivalent to
    the assumption that a cardinal product is zero when, and only when, one of its factors is zero" (p. 566). Mult ax
    names no type (`QF.symMultAx`). The two implications that PM proves are stated, each with the kinds that its half of
    the Dem. uses. The kinds are those of ✱88·33. -/
theorem q88_372 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k (.cls k))) (symAll fun κ : Sym V (.cls (.cls k)) => iff (Λₖ ∈ₖ κ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => μ =ₖ Λₖ))) (imp (symAll fun κ : Sym V (.cls (.cls k)) => iff (Λₖ ∈ₖ κ)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => μ =ₖ Λₖ)) (symMultAx k))) := sorry
/-- ✱88·373 `⊢ : Mult ax . ≡ . Cl'(Cls − ι'Λ) ⊂ Cls² Mult`. Mult ax names no type (`QF.symMultAx`). The two implications
    that PM proves are stated, each with the kinds that its half of the Dem. uses. The kinds are those of ✱88·33. -/
theorem q88_373 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k (.cls k))) (symDesc (symFnVia 𝐂𝐥ₖ (fun β => 𝐂𝐥𝐬ₖ −ₖ β)
      (ιₖ ʻₖ (Λₖ : Sym V (.cls k)))) fun μ => μ ⊂ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ))
      (imp (symDesc (symFnVia 𝐂𝐥ₖ (fun β => 𝐂𝐥𝐬ₖ −ₖ β) (ιₖ ʻₖ (Λₖ : Sym V (.cls k)))) fun μ => μ ⊂ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)
      (symMultAx k))) := sorry
/-- ✱88·38 `⊢ : Mult ax . ≡ . Cls − ι'Λ ∈ Cls² Mult` [✱88·23·373] Mult ax names no type (`QF.symMultAx`). The two
    implications that PM proves are stated, each with the kinds that its half of the Dem. uses. The kinds are those of
    ✱88·33. -/
theorem q88_38 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k (.cls k))) (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun β => 𝐂𝐥𝐬ₖ −ₖ
      β ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) (imp (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun β => 𝐂𝐥𝐬ₖ −ₖ β ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)
      (symMultAx k))) := sorry
/-- ✱88·39 `⊢ : Mult ax . ≡ . (∃R) . R ∈ 1 → Cls . R ⪽ ∈ . D'R = V . ᗡ'R = Cls − ι'Λ`. Mult ax names no type
    (`QF.symMultAx`). The two implications that PM proves are stated, each with the kinds that its half of the Dem.
    uses. The kinds are those of ✱88·33. -/
theorem q88_39 [Reducibility S] :
    QThm S (QF.and (imp (symMultAx (.rel k (.cls k))) (symEx fun R : Sym V (.rel k (.cls k)) => QF.and
      (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ⪽ₖ ϵₖ)) (symDesc (𝐃ₖ ʻₖ R) fun α => α =ₖ 𝐕ₖ)) (symDesc (ᗡₖ ʻₖ R)
      fun α => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun β => α =ₖ 𝐂𝐥𝐬ₖ −ₖ β)))
      (imp (symEx fun R : Sym V (.rel k (.cls k)) => QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ⪽ₖ ϵₖ))
      (symDesc (𝐃ₖ ʻₖ R) fun α => α =ₖ 𝐕ₖ)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k)))
      fun β => α =ₖ 𝐂𝐥𝐬ₖ −ₖ β)) (symMultAx k))) := sorry

/-! ## ✱88·4 to ✱88·53: classes from which there are selections -/
/-- ✱88·4 `⊢ . κ ↿ Cl̆ ∈ ∈_Δ'Cl''κ` -/
theorem q88_4 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ (𝐂𝐥ₖ ʻʻₖ κ)) fun μ => κ ↿ₖ 𝐂𝐥ₖ̆ₖ ∈ₖ μ) := sorry
/-- ✱88·41 `⊢ . Cl''κ ∈ Cls² Mult` [✱88·4·2] -/
theorem q88_41 [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (𝐂𝐥ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) := sorry
/-- ✱88·411 `⊢ . κ ∈ D''∈_Δ'Cl''κ`. κ has the premise that some φ! gives it, which PM does not print. -/
theorem q88_411 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ (𝐂𝐥ₖ ʻʻₖ κ)) fun μ => κ ∈ₖ 𝐃ₖ ʻʻₖ μ) := sorry
/-- ✱88·42 `⊢ : κ ∈ Cls² Mult . ∃!α . ≡ . κ ∪ ι'α ∈ Cls² Mult` [✱83·904 . ✱88·2] "every finite class of existent classes
    is a Cls² Mult", "as will be proved later", from this by induction (p. 567). κ has the premise that some φ! gives
    it, which PM does not print. -/
theorem q88_42 [Reducibility S] (α : Sym V (.cls k)) {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (∃!ₖ α)) (symDesc (ιₖ ʻₖ α) fun μ => κ ∪ₖ μ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) := sorry
/-- ✱88·43 `⊢ : s'κ ∈ Cls² Mult . ⊃ . ∈_Δ''κ ∈ Cls² Mult` -/
theorem q88_43 [Reducibility S] (κ : Sym V (.cls (.cls (.cls k)))) :
    QThm S (imp (sʻκ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (ϵₖ𝚫ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) := sorry
/-- ✱88·431 `⊢ :. κ ∈ Cls² excl . ⊃ : ∈_Δ''κ ∈ Cls² Mult . ≡ . s'κ ∈ Cls² Mult` [✱88·2 . ✱85·28 . ✱37·45] -/
theorem q88_431 [Reducibility S] (κ : Sym V (.cls (.cls (.cls k)))) :
    QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (iff (ϵₖ𝚫ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (sʻκ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ))) := sorry
/-- ✱88·44 `⊢ : Cl ex's'κ ∈ Cls² Mult . ⊃ . κ − ι'Λ ∈ Cls² Mult` [✱60·57 . ✱88·22] -/
theorem q88_44 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ sʻκ) fun μ => μ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) (symDesc (ιₖ ʻₖ Λₖ) fun β => κ −ₖ
      β ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) := sorry
/-- ✱88·441 `⊢ : Λ ∼∈ κ . Cl ex's'κ ∈ Cls² Mult . ⊃ . κ ∈ Cls² Mult` [✱88·44] κ has the premise that some φ! gives it,
    which PM does not print. -/
theorem q88_441 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (QF.and (Λₖ ∼∈ₖ κ) (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ sʻκ) fun μ => μ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) := sorry
/-- ✱88·45 `⊢ : D'R ∩ ᗡ'R = Λ . P = x̂α̂{x ∈ ᗡ'R . α = R⃗'x ∪ ι'x} . ⊃ . P ∈ ∈_Δ'ᗡ'P` -/
theorem q88_45 [Reducibility S] (R : Sym V (.rel k k)) (P : Sym V (.rel k (.cls k))) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ∩ₖ β =ₖ Λₖ)
      (P =ₖ fun x α => QF.and (symDesc (ᗡₖ ʻₖ R) fun β => x ∈ₖ β) (symDesc (R⃗ₖ ʻₖ x) fun β => symDesc
      (ιₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ))) (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ᗡₖ ʻₖ P)) fun μ => P ∈ₖ μ)) := sorry
/-- ✱88·46 `⊢ : D'R ∩ ᗡ'R = Λ . λ = α̂{(∃x) . x ∈ ᗡ'R . α = R⃗'x ∪ ι'x} . ⊃ . λ ∈ Cls² Mult` -/
theorem q88_46 [Reducibility S] (R : Sym V (.rel k k)) (lam : Sym V (.cls (.cls k))) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ∩ₖ β =ₖ Λₖ)
      (lam =ₖ fun α => symEx fun x => QF.and (symDesc (ᗡₖ ʻₖ R) fun β => x ∈ₖ β) (symDesc (R⃗ₖ ʻₖ x)
      fun β => symDesc (ιₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ))) (lam ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) := sorry
/-- ✱88·47 `⊢ : P = α̂β̂{α ∈ κ . β = ι''α ∪ ι'α} . ⊃ . P ∈ ∈_Δ'ᗡ'P` -/
theorem q88_47 [Reducibility S] (κ : Sym V (.cls (.cls k))) (P : Sym V (.rel (.cls k) (.cls (.cls k)))) :
    QThm S (imp (P =ₖ fun α β => QF.and (α ∈ₖ κ) (symDesc (ιₖ ʻₖ α) fun γ => β =ₖ ιₖ ʻʻₖ α ∪ₖ γ))
      (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ᗡₖ ʻₖ P)) fun μ => P ∈ₖ μ)) := sorry
/-- ✱88·48 `⊢ . β̂{(∃α) . α ∈ κ . β = ι''α ∪ ι'α} ∈ Cls² Mult` [✱88·47] "The proof proceeds as in ✱88·46" (p. 568). -/
theorem q88_48 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S ((fun β => symEx fun α => QF.and (α ∈ₖ κ) (symDesc (ιₖ ʻₖ α) fun γ => β =ₖ ιₖ ʻʻₖ α ∪ₖ
      γ) : Sym V (.cls (.cls (.cls k)))) ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) := sorry
/-- ✱88·5 `⊢ . Λ ∩ Cls ∈ Cls² Mult` [✱83·9 . ✱88·2] Λ ∩ Cls is the null-class of classes. -/
theorem q88_5 [Reducibility S] : QThm S ((Λₖ : Sym V (.cls (.cls k))) ∩ₖ 𝐂𝐥𝐬ₖ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) := sorry
/-- ✱88·51 `⊢ : ∃!α . ⊃ . ι'α ∈ Cls² Mult` [✱83·901 . ✱88·2] -/
theorem q88_51 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (imp (∃!ₖ α) (symDesc (ιₖ ʻₖ α) fun μ => μ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) := sorry
/-- ✱88·52 `⊢ . ι''α ∈ Cls² Mult` [✱83·42] -/
theorem q88_52 [Reducibility S] (α : Sym V (.cls k)) : QThm S (ιₖ ʻʻₖ α ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ) := sorry
/-- ✱88·53 `⊢ : κ ⊂ 1 . ⊃ . κ ∈ Cls² Mult` [✱83·44] κ has the premise that some φ! gives it, which PM does not print. -/
theorem q88_53 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (κ ⊂ₖ 𝟏ₖ) (κ ∈ₖ 𝐂𝐥𝐬²𝐌𝐮𝐥𝐭ₖ)) := sorry
end PM

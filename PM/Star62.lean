import PM.KindReferents
/-!
  ✱62: the relation of membership of a class (1910 print, pp. 414–418; summary pp. 414–415, numbered items pp.
  415–418). The print has 29 numbered items: the definition ✱62·01 (p. 415) and 28 propositions, ✱62·1 to ✱62·57. All
  28 are proved here.

    ✱62·01   ∈ = x̂α̂(x ∈ α)     Df   (`QF.symMembership`, `ϵₖ`)
  ∈² for ∈ ❘ ∈, which PM allows on p. 416, is `QF.symMembershipSq`, `ϵ²ₖ`.

  The two meanings of ∈. ✱20 has x ∈ α as a propositional function. By ✱62·01 ∈ is a relation too, and "x ∈ α" is then
  "an instance of the notation 'uRv'" (p. 414). PM has one sign for both, and says that the definition is "strictly
  incorrect", but "cannot lead to any harmful confusions" (p. 414). Here we use two signs, as PM's summary briefly
  uses ∈ and ∈′:
  `x ∈ₖ α` is the propositional function, and `ϵₖ` is the relation. x ∈ α in the new meaning is `symHolds x ϵₖ α`, and
  ✱62·1 is that the two are equivalent.

  How each printed ∈ is read.
  - ∈ between two expressions, as in x ∈ α, α ∈ 1, Λ ∼∈ κ and R'α ∈ α, is that of ✱20, but for the first ∈ of ✱62·1;
    ∈ by itself, as in D'∈, R ⪽ ∈ and ∈'α, is the relation of ✱62·01. In Lean the one is `∈ₖ` and the other `ϵₖ`.
    ∈ is also by itself in ∈⃗, ∈⃖, ᗡ'∈, ∈̆, ∈ ❘ ∈̆, ∈̆ ❘ ∈, ∈ ❘ R⃗, ∈''κ, ∈², P ❘ ∈ and ∈ ↾ κ.
  - PM says that the new meaning may replace the old "throughout the remainder of this work" (p. 414). The seven other
    propositions with an ∈ between two expressions, ✱62·21, ·231, ·4, ·42, ·45, ·52 and ·54, are proved with the new
    meaning also, each under the premise that it has here, if it has one (`check_star62_new_meaning`).
  - The small ∈ of ∈_∈ and P_∈ belongs to the sign R_∈ of ✱37·02, `QF.symEps`.

  Types. x is a thing of any kind (`Arg`, PM/Star38.lean), α a class of such things and κ a class of such classes. The
  kind is a parameter of ϵₖ and of each proposition, and ϵₖ relates things of a kind to classes of them.
  - In ✱62·24 and ✱62·25 the two ∈ have the same kind of members.
  - In ∈² they have not. PM says that, "since ∈ is not a homogeneous relation, i.e. not one in which referent and
    relatum belong to the same type, ∈² is strictly meaningless", but allows it "on the understanding that the
    ambiguity of ∈ is to be differently determined for the two factors" (p. 416). Here the first ∈ of ∈ ❘ ∈ is for
    things of the kind k and the second for classes of them, which is "the next type above", and with these kinds ∈ ❘ ∈
    is a relative product like any other (`QF.symRProd`).
  - In ✱62·26 ∈ has the kind of the referents of R, and in ✱62·34 the ∈ of P ❘ ∈ has the kind of the relata of P.
  - In ✱62·44 and ✱62·45 R relates things of a kind to classes of them, and in ✱62·5 to ✱62·57 ῐ does.

  Conditions that PM does not print. Six of the 28 have a premise on one letter, that some φ! gives it (`symGiven`), of
  a class α that (∃φ) . α = ẑ(φ!z), and the like of a relation: α in ✱62·2, x in ✱62·21, R in ✱62·26 and ✱62·45, κ in
  ✱62·31 and ✱62·42. PM proves this of every class and every relation (✱20·151, ✱21·151), and its letters for them
  stand for nothing else; its remark on ✱62·33 is that α "is merely an abbreviation for an expression of the form
  ẑ(ψz)" (p. 416). A Lean letter may be any Lean function of its type, and of some of these it is not a theorem
  (`taggedCls`, PM/Star50.lean).
  - ✱62·2, ·21 and ·31 are about ∈⃗'α, ∈⃖'x and the like description with ∈² and κ, which exist only if some φ! gives
    the letter. ✱62·26, and ✱62·42 in its consequent, are identities of the letter itself.
  - In ✱62·45 the premise is for the implication from right to left; the other holds for any R
    (`check_star62_45_half`).
  - For fixed letters it is enough in ✱62·42 that Λ ∼∈ κ, and in ✱62·45 that the right member, imply that some φ! gives
    the letter (`check_star62_42_less`, `check_star62_45_less`).
  - It is a theorem for a term, a class of terms and a relation between terms, so that ✱62·2, ·21 and ·26 hold for
    these as printed (`check_star62_terms`). κ is a class of classes even at the lowest types, and R in ✱62·45 a
    relation of terms to classes: there it is a theorem for a κ, or an R, that is extensional (`Arg.given_of_ext`,
    `qgivenRel`).
  - Without its premise none of the six is a theorem for every Lean function (the counter-models at the end, one for
    each). The other 22 ask nothing of their letters.

  Scope, as in PM/Star51.lean: each printed R'x, D'R, ᗡ'R, ι'Λ and sg'R has the smallest printed proposition around it
  as its scope; the description written first has the larger scope. s'κ and R''β are classes here and no descriptions.

  The print. The statements and Dem.s were read from the page images of a scan of the 1910 print and compared with the
  Gutenberg #78050 transcription, whose numbered statements are those of the print. Two slips were found in the print,
  both in the dots at the end of a line of a Dem.: in the last line of ✱62·55 ":" for ":.", and in the third line of
  ✱62·22 ":" for ".". The second edition has both and changes no statement of ✱62 (1925, pp. 395–399).

  The ledger `data/star62_ledger.json` has a row for each proof of a numbered proposition, which compares its citations with those
  of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps. Names: `q62_1` is ✱62·1,
  and so on.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k : Arg}
/-- ✱62·01 `∈ = x̂α̂(x ∈ α)` Df (p. 415): membership as a relation of things of the kind k to classes of them. The ∈ on
    the right is that of ✱20. -/
@[reducible] def symMembership : Sym V (.rel k (.cls k)) := fun x α => symMem x α
/-- ∈² is ∈ ❘ ∈ (✱34·02), the second ∈ for classes of the things for which the first is (p. 416). -/
@[reducible] def symMembershipSq : Sym V (.rel k (.cls (.cls k))) := symRProd symMembership symMembership
end QF

/-- ∈ as a relation (✱62·01) -/
scoped notation "ϵₖ" => QF.symMembership
/-- ∈² (p. 416) -/
scoped notation "ϵ²ₖ" => QF.symMembershipSq

variable {V : Ty → Type} {S : Sys V} {k l : Arg}

/-- x ∈ α is extensional in x and in α, -/
theorem qextMembership [Reducibility S] : (∀ α, Kind.Ext S (Arg.el k) fun x => (ϵₖ : Sym V (.rel k (.cls k))) x α) ∧
    ∀ x, Kind.Ext S (Arg.el (.cls k)) ((ϵₖ : Sym V (.rel k (.cls k))) x) := ⟨qextMem, qextMemCls⟩
/-- and so a predicative function gives ∈, by ✱12·11. -/
theorem qgivenMembership [Reducibility S] : QThm S (symGiven (ϵₖ : Sym V (.rel k (.cls k)))) :=
  qgivenRel qextMembership.1 qextMembership.2

/-! ## ✱62·1 to ✱62·26 -/

/-- ✱62·1 `⊢ : x ∈ α . ≡ . x ∈ α` [✱21·3 . (✱62·01)] In it "the first ∈ has the newly-defined meaning, while the second
    has the old meaning" (p. 415). ✱21·3 is used in its form for any x and α (`qsymHoldsAny`): each member asserts that
    some φ! gives them. -/
theorem q62_1 [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)) : QThm S (iff (symHolds x ϵₖ α) (x ∈ₖ α)) :=
  qsymHoldsAny qextMembership.1 qextMembership.2 (qcomp (qmemGiven x α) (qmemGivenR x α))

/-- ✱62·2 for the class x̂(x ∈ α) that ∈⃗'α is, for an α that a predicative function gives. -/
theorem qmembersSelf [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symRefCls ϵₖ α =ₖ α) :=
  qsymEqI ((qkfunReferents ϵₖ).1 α) hα fun φ => qiffTrans (qmemReferents ϵₖ (Arg.app k φ) α) (q62_1 _ α)
/-- ✱62·2 `⊢ . ∈⃗'α = α`. PM's Dem.; ✱62·1 takes x̂(x ∈ α) in the new meaning to the old (`qmembersSelf`). α has the
    premise that some φ! gives it, which PM does not print, since ∈⃗'α is a description
    (`not_qthm_star62_2_without_given`). -/
theorem q62_2 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (ϵₖ⃗ₖ ʻₖ α) fun β => β =ₖ α) :=
  ((qrelReferents ϵₖ).is hα).eqL .id (qmembersSelf hα)
/-- ✱62·21 `⊢ . ∈⃖'x = α̂(x ∈ α)` [✱32·131] With ✱62·1, the ∈ on the right being the old one. x has the premise that
    some φ! gives it, which PM does not print, since ∈⃖'x is a description (`not_qthm_star62_21_without_given`). -/
theorem q62_21 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (ϵₖ⃖ₖ ʻₖ x) fun κ => κ =ₖ fun α => x ∈ₖ α) :=
  ((qrelRelata ϵₖ).is hx).eqL .id
    ((Arg.isCls _).eqI (Arg.isKind _) (qextHoldsR ϵₖ x) fun θ => q62_1 x (Arg.app (.cls k) θ))
/-- ✱62·22 for the class that D'∈ is. PM's Dem.; V is the α of its second line, and ✱62·1 takes x ∈ V to the new
    meaning. -/
theorem qdomMembership [Reducibility S] : QThm S (symDomCls (ϵₖ : Sym V (.rel k (.cls k))) =ₖ 𝐕ₖ) :=
  QThm.mp (q10_11 fun φ => QThm.mp (qexOf (G := fun α => symHolds (Arg.app k φ) ϵₖ α) (qextHoldsR ϵₖ _) qgivenUniv
      (QThm.mp (qsym24_104 ((Arg.isKind k).red_p φ)) (qiffMpr (q62_1 _ 𝐕ₖ))))
    (qiffMpr (qsym33_13 ϵₖ (Arg.app k φ)))) (qiffMp (qsym24_14 (qkfunDom.1 ϵₖ)))
/-- ✱62·22 `⊢ . D'∈ = V`. PM's Dem. for the class (`qdomMembership`), which is then put for the description. -/
theorem q62_22 [Reducibility S] : QThm S (symDesc (𝐃ₖ ʻₖ (ϵₖ : Sym V (.rel k (.cls k)))) fun α => α =ₖ 𝐕ₖ) :=
  (qrelDom.is qgivenMembership).eqL .id qdomMembership
/-- α ∈ ᗡ'∈ . ≡ . ∃!α, for the class that ᗡ'∈ is and any α: ✱33·131 with ✱62·1. -/
theorem qcdomMembershipAt [Reducibility S] (α : Sym V (.cls k)) : QThm S (iff (α ∈ₖ symCdomCls ϵₖ) (∃!ₖ α)) :=
  qiffTrans (qsym33_131 ϵₖ α) (q10_11_281 fun φ => q62_1 (Arg.app k φ) α)
/-- ✱62·23 `⊢ . ᗡ'∈ = Cls − ι'Λ`. PM's Dem. for the classes that ᗡ'∈ and ι'Λ are; the last line is `qcdomMembershipAt`.
    Cls is `QF.symCls` (✱20·03). -/
theorem q62_23 [Reducibility S] : QThm S (symDesc (ᗡₖ ʻₖ (ϵₖ : Sym V (.rel k (.cls k)))) fun κ =>
    symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ => κ =ₖ 𝐂𝐥𝐬ₖ −ₖ μ) :=
  have i := qrelIota.is (qgivenNull (S := S) (V := V) (k := k))
  (qrelCdom.is qgivenMembership).eq i .id (qmapDiffR 𝐂𝐥𝐬ₖ) (qsymEqI (qkfunCdom.1 ϵₖ) (qgivenInter _ _) fun φ =>
    qiffTrans (qcdomMembershipAt (Arg.app (.cls k) φ)) (qiffTrans (q53_5 _)
      (i.at ((qmapDiffR 𝐂𝐥𝐬ₖ).ext (qextMemCls _)))))
/-- ✱62·231 `⊢ : κ ⊂ ᗡ'∈ . ≡ . Λ ∼∈ κ` [✱24·63 . ✱33·131] The hint, for the class that ᗡ'∈ is (`qcdomMembershipAt`).
    Nothing is asked of κ. -/
theorem q62_231 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (iff (symDesc (ᗡₖ ʻₖ (ϵₖ : Sym V (.rel k (.cls k)))) fun μ => κ ⊂ₖ μ) (Λₖ ∼∈ₖ κ)) :=
  qiffTrans ((qrelCdom.is qgivenMembership).at (qextSubR κ)) (qiffTrans
    (q10_11_271 fun φ => QThm.mp (qcdomMembershipAt (Arg.app (.cls k) φ)) (QL.t4_85 _ _ _)) (qiffSymm (qsym24_63 κ)))
/-- ✱62·24 `⊢ . ∈ ❘ ∈̆ = V̇`. PM's Dem., with ✱62·1. The lines are taken for each pair of values of the apparent
    variables x and y and generalized at the end, so that ✱11·57 is not needed. -/
theorem q62_24 [Reducibility S] : QThm S ((ϵₖ : Sym V (.rel k (.cls k))) ❘ₖ ϵₖ̆ₖ =ₖ 𝐕̇ₖ) :=
  QThm.mp (q10_11 fun φ => q10_11 fun θ =>
    let x := Arg.app (V := V) k φ
    let y := Arg.app (V := V) k θ
    have m : ∀ φ, QThm S (symHolds (Arg.app k φ) ϵₖ 𝐕ₖ) := fun φ =>
      QThm.mp (qsym24_104 ((Arg.isKind k).red_p φ)) (qiffMpr (q62_1 _ 𝐕ₖ))
    QThm.mp (qexOf (G := fun α => QF.and (symHolds x ϵₖ α) (symHolds α ϵₖ̆ₖ y))
      (Kind.ext_and (qextHoldsR ϵₖ x) (qextHoldsL ϵₖ̆ₖ y)) qgivenUniv
      (qandI (m φ) (QThm.mp (m θ) (qiffMpr (qsym31_11 ϵₖ y 𝐕ₖ))))) (qiffMpr (qsym34_1 ϵₖ ϵₖ̆ₖ x y)))
    (qiffMp (qsym25_14 (qgivenRProd _ _)))
/-- ✱62·25 `⊢ . ∈̆ ❘ ∈ = α̂β̂{∃!(α ∩ β)}`. PM's Dem., with ✱62·1. -/
theorem q62_25 [Reducibility S] :
    QThm S ((ϵₖ : Sym V (.rel k (.cls k)))̆ₖ ❘ₖ ϵₖ =ₖ fun α β => ∃!ₖ (α ∩ₖ β)) :=
  have e1 : ∀ β, Kind.Ext S (Arg.el (.cls k)) fun α => ∃!ₖ (α ∩ₖ β) := fun β => (qmapInterL β).ext qextNonempty
  qsymEqRI (qgivenRProd _ _) (qgivenRel e1 qextNonemptyInter) fun φ θ =>
    let α := Arg.app (V := V) (.cls k) φ
    let β := Arg.app (V := V) (.cls k) θ
    qiffTrans (qsym34_1 ϵₖ̆ₖ ϵₖ α β) (qiffTrans (q10_11_281 fun η => qandIffCongr
        (qiffTrans (qsym31_11 ϵₖ (Arg.app k η) α) (q62_1 _ α)) (q62_1 _ β))
      (qiffTrans (q10_11_281 fun η => qiffSymm (qsym22_33 α β (Arg.app k η)))
        (qiffSymm (qsym21_3 e1 qextNonemptyInter ((Arg.isKind (.cls k)).red_p φ) ((Arg.isKind (.cls k)).red_p θ)))))
/-- ✱62·26 `⊢ . R = ∈ ❘ R⃗`. PM's Dem., with ✱62·1 and the factors of its second line exchanged. The identity asserts
    that some φ! gives R: R has that premise, which PM does not print (`not_qthm_star62_26_without_given`). -/
theorem q62_26 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) : QThm S (R =ₖ ϵₖ ❘ₖ R⃗ₖ) :=
  qsymEqRI hR (qgivenRProd _ _) fun φ θ =>
    let x := Arg.app (V := V) k φ
    let y := Arg.app (V := V) l θ
    have hy := (Arg.isKind (S := S) l).red_p θ
    qiffTrans (qiffSymm (qsym32_18 R x hy))
      (qiffTrans (QThm.mp (qsym32_12 R hy) ((Arg.isKind (.cls k)).d30_33 fun α => x ∈ₖ α))
      (qiffTrans (q10_11_281 fun _ => qiffTrans (QL.t4_3 _ _) (qandCongrL _ (qiffSymm (q62_1 x _))))
        (qiffSymm (qsym34_1 ϵₖ R⃗ₖ x y))))

/-! ## ✱62·3 to ✱62·34 -/

/-- ✱62·3 `⊢ . ∈''κ = s'κ`. PM's Dem., with ✱62·1. -/
theorem q62_3 [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (ϵₖ ʻʻₖ κ =ₖ sʻκ) :=
  qsymEqMem (qsymExtImg ϵₖ κ) fun φ => qiffTrans (qsym37_1 ϵₖ κ (Arg.app k φ))
    (q10_11_281 fun _ => qandCongrR _ (q62_1 _ _))
/-- ✱62·31 for the class x̂(x ∈² κ) that is the referent there, for any κ. -/
theorem qmembersSq [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (symRefCls ϵ²ₖ κ =ₖ sʻκ) :=
  qsymEqMem (qextHoldsL ϵ²ₖ κ) fun φ => qiffTrans (qmemReferents ϵ²ₖ (Arg.app k φ) κ)
    (qiffTrans (qsym34_1 ϵₖ ϵₖ _ κ) (q10_11_281 fun _ =>
      qiffTrans (qandIffCongr (q62_1 _ _) (q62_1 _ κ)) (QL.t4_3 _ _)))
/-- ✱62·31 `⊢ . ∈²⃗'κ = s'κ`, ∈² being ∈ ❘ ∈ with its two ∈ for things of two kinds. PM's Dem. for the class
    (`qmembersSq`), with ✱62·1 for each ∈ and the factors exchanged at the end; ✱34·5 is ✱34·1 here. κ has the premise
    that some φ! gives it, which PM does not print, since the first member is a description
    (`not_qthm_star62_31_without_given`). -/
theorem q62_31 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (symDesc (ϵ²ₖ⃗ₖ ʻₖ κ) fun α => α =ₖ sʻκ) := ((qrelReferents ϵ²ₖ).is hκ).eqL .id (qmembersSq κ)
/-- ✱62·32 `⊢ . s = ∈_∈ = ∈²⃗` [✱30·41 . ✱62·3·31 . ✱37·11] s is the relation of s'κ to κ (PM/Star42.lean). ✱30·41 is
    used for relations that belong to functions (`KRel.eqOf`), with ✱37·11 as `qrelEps`, and ✱62·31 for the class
    (`qmembersSq`). -/
theorem q62_32 [Reducibility S] : QThm S (QF.and
    ((𝐬ₖ : Sym V (.rel (.cls k) (.cls (.cls k)))) =ₖ symEps ϵₖ) (symEps (ϵₖ : Sym V (.rel k (.cls k))) =ₖ ϵ²ₖ⃗ₖ)) :=
  have g2 := (qkfunImg (S := S) (ϵₖ : Sym V (.rel k (.cls k)))).given
  qandI (KRel.eqOf qrelSum (qrelEps ϵₖ) qrelSum.1.given g2
      fun _ => qsymEqSymm (q62_3 _))
    (KRel.eqOf (qrelEps ϵₖ) (qrelReferents ϵ²ₖ) g2 (qkfunReferents ϵ²ₖ).given
      fun _ => qsymEqTrans (q62_3 _) (qsymEqSymm (qmembersSq _)))
/-- ✱62·33 `⊢ . ∈⃗ = I ↾ Cls`. PM's Dem., but that its first line has β∈⃗α . ≡ . β = x̂(x ∈ α) (`qrelReferents`) and
    that this class is α (`qmembersSelf`) for ✱62·2 and ✱30·3; ✱20·4 is used for ✱20·41. α is a value of the apparent
    variable, which some φ! gives. -/
theorem q62_33 [Reducibility S] :
    QThm S ((ϵₖ : Sym V (.rel k (.cls k)))⃗ₖ =ₖ 𝐈ₖ ↾ₖ 𝐂𝐥𝐬ₖ) :=
  qsymEqRI (qkfunReferents ϵₖ).given (qgivenLimCdom _ _) fun φ θ =>
    let β := Arg.app (V := V) (.cls k) φ
    let α := Arg.app (V := V) (.cls k) θ
    have hα := (Arg.isKind (S := S) (.cls k)).red_p θ
    qiffTrans (qiffTrans ((qrelReferents ϵₖ).val β hα) (QThm.mp (qmembersSelf hα) ((Arg.isKind (.cls k)).congrR _ _ β)))
      (qiffTrans (QThm.mp (QThm.mp hα (qiffMpr (qsym20_4 α))) (QL.t4_73 _ _))
        (qiffSymm (qiffTrans (qsym35_101 𝐈ₖ 𝐂𝐥𝐬ₖ β α) (qandCongrL _ (q50_1 β α)))))
/-- ✱62·34 with the relation that sg'(P ❘ ∈) is. PM's Dem., with ✱62·1 in the line of ✱34·1. -/
theorem qepsReferents [Reducibility S] (P : Sym V (.rel k l)) : QThm S (symEps P =ₖ (P ❘ₖ ϵₖ)⃗ₖ) :=
  qsymEqRI (qkfunImg P).given (qkfunReferents (P ❘ₖ ϵₖ)).given fun φ θ =>
    let α := Arg.app (V := V) (.cls k) φ
    let β := Arg.app (V := V) (.cls l) θ
    have hβ := (Arg.isKind (S := S) (.cls l)).red_p θ
    have e : QThm S (P ʻʻₖ β =ₖ symRefCls (P ❘ₖ ϵₖ) β) := qsymEqMem (qsymExtImg P β) fun χ =>
      qiffTrans (qsym37_1 P β (Arg.app k χ)) (qiffTrans (q10_11_281 fun η =>
        qiffTrans (QL.t4_3 _ _) (qandCongrR _ (qiffSymm (q62_1 (Arg.app l η) β))))
        (qiffSymm (qsym34_1 P ϵₖ (Arg.app k χ) β)))
    qiffTrans (qsym37_101 P α hβ) (qiffTrans (QThm.mp e ((Arg.isKind (.cls k)).congrR _ _ α))
      (qiffSymm ((qrelReferents (P ❘ₖ ϵₖ)).val α hβ)))
/-- ✱62·34 `⊢ . P_∈ = sg'(P ❘ ∈)`. PM's Dem. (`qepsReferents`), with ✱32·23 for things of any kinds as `qrelSagitta`.
    Nothing is asked of P: a predicative function gives P_∈ and P ❘ ∈ whatever P is. -/
theorem q62_34 [Reducibility S] (P : Sym V (.rel k l)) :
    QThm S (symDesc (𝐬𝐠ₖ ʻₖ (P ❘ₖ ϵₖ)) fun T => symEps P =ₖ T) :=
  (qrelSagitta.is (qgivenRProd P ϵₖ)).eqR .id (qepsReferents P)

/-! ## ✱62·4 to ✱62·45: ∈ ↾ κ, and the relations contained in ∈ -/

/-- ✱62·4 `⊢ . ∈ ↾ κ = x̂α̂(x ∈ α . α ∈ κ)` [✱21·2 . (✱35·02)] With the first ∈ on the right in the new meaning the two
    members are one expression by ✱35·02, and this is ✱21·2 (`check_star62_4_hint`). With the old one ✱62·1 is needed.
    -/
theorem q62_4 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (ϵₖ ↾ₖ κ =ₖ fun x α => QF.and (x ∈ₖ α) (α ∈ₖ κ)) :=
  QThm.mp (q10_11 fun φ => q10_11 fun θ => qandCongrL _ (q62_1 (Arg.app k φ) (Arg.app (.cls k) θ)))
    ((Arg.isRel k (.cls k)).eqOf (qgivenLimCdom ϵₖ κ) fun x α => QF.and (x ∈ₖ α) (α ∈ₖ κ))
/-- ✱62·41 for the classes that ᗡ'(∈ ↾ κ) and ι'Λ are. PM's Dem., with ✱62·1; the factors are exchanged for ✱53·52. -/
theorem qcdomSelect [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (symCdomCls (ϵₖ ↾ₖ κ) =ₖ κ −ₖ symUnit Λₖ) :=
  qsymEqI (qkfunCdom.1 _) (qgivenInter _ _) fun φ =>
    let α := Arg.app (V := V) (.cls k) φ
    qiffTrans (qsym33_131 (ϵₖ ↾ₖ κ) α) (qiffTrans (q10_11_281 fun η =>
        qiffTrans (qsym35_101 ϵₖ κ (Arg.app k η) α) (qandCongrL _ (q62_1 _ α)))
      (qiffTrans (qex_and_perm _ _) (qiffTrans (QL.t4_3 _ _) (qiffTrans (q53_52 α κ)
        ((qrelIota.is qgivenNull).at ((qmapDiffR κ).ext (qextMemCls α)))))))
/-- ✱62·41 `⊢ . ᗡ'∈ ↾ κ = κ − ι'Λ`. PM's Dem. for the classes (`qcdomSelect`). Nothing is asked of κ: some φ! gives κ −
    ι'Λ whatever κ is. -/
theorem q62_41 [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (symDesc (ᗡₖ ʻₖ (ϵₖ ↾ₖ κ)) fun lam =>
    symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ => lam =ₖ κ −ₖ μ) :=
  (qrelCdom.is (qgivenLimCdom ϵₖ κ)).eq (qrelIota.is qgivenNull) .id (qmapDiffR κ) (qcdomSelect κ)
/-- ✱62·42 for a κ of which Λ ∼∈ κ implies that a predicative function gives it. PM's Dem., with ✱62·41 for the
    classes. -/
theorem qcdomSelectAll [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (imp (Λₖ ∼∈ₖ κ) (symGiven κ))) :
    QThm S (imp (Λₖ ∼∈ₖ κ) (symDesc (ᗡₖ ʻₖ (ϵₖ ↾ₖ κ)) fun lam => lam =ₖ κ)) :=
  have hC := Arg.isKind (S := S) (.cls (.cls k))
  qsyl (qmpIff (qsyl (qiffMp (q51_36 qgivenNull κ))
        (qiffMp ((qrelIota.is qgivenNull).at (qmapCompl.ext (qextSubR κ))))) (qsym22_621 (−ₖ(symUnit Λₖ)) hκ))
    (qsyl (qiffMpr (QThm.mp (qcdomSelect κ) (hC.congrL _ _ κ)))
      (qiffMpr ((qrelCdom.is (qgivenLimCdom ϵₖ κ)).at (Kind.ext_eqL hC κ))))
/-- ✱62·42 `⊢ : Λ ∼∈ κ . ⊃ . ᗡ'∈ ↾ κ = κ`. PM's Dem. (`qcdomSelectAll`). κ has the premise that some φ! gives it, which
    PM does not print: the consequent asserts it, and Λ ∼∈ κ does not (`not_qthm_star62_42_without_given`). -/
theorem q62_42 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (Λₖ ∼∈ₖ κ) (symDesc (ᗡₖ ʻₖ (ϵₖ ↾ₖ κ)) fun lam => lam =ₖ κ)) := qcdomSelectAll (qput hκ)
/-- ✱62·43 for the class that D'(∈ ↾ κ) is, for any κ. PM's Dem., with ✱62·1 and the factors exchanged at the end. -/
theorem qdomSelect [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (symDomCls (ϵₖ ↾ₖ κ) =ₖ sʻκ) :=
  qsymEqMem (Kind.ext_ex fun θ => qextHoldsL (ϵₖ ↾ₖ κ) (Arg.app (.cls k) θ)) fun φ =>
    qiffTrans (qsym33_13 (ϵₖ ↾ₖ κ) (Arg.app k φ)) (q10_11_281 fun η =>
      qiffTrans (qsym35_101 ϵₖ κ _ (Arg.app (.cls k) η)) (qiffTrans (qandCongrL _ (q62_1 _ _)) (QL.t4_3 _ _)))
/-- ✱62·43 `⊢ . D'∈ ↾ κ = s'κ`. PM's Dem. for the class (`qdomSelect`), which is then put for the description. -/
theorem q62_43 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (symDesc (𝐃ₖ ʻₖ (ϵₖ ↾ₖ κ)) fun α => α =ₖ sʻκ) :=
  (qrelDom.is (qgivenLimCdom ϵₖ κ)).eqL .id (qdomSelect κ)
/-- ✱62·44 `⊢ : R ⪽ ∈ . ≡ . (α) . R⃗'α ⊂ α`. PM's Dem., with ✱62·1; ✱32·18 is used for the class that R⃗'α is
    (`qmemReferents`). Nothing is asked of R. -/
theorem q62_44 [Reducibility S] (R : Sym V (.rel k (.cls k))) :
    QThm S (iff (R ⪽ₖ ϵₖ) (symAll fun α => symDesc (R⃗ₖ ʻₖ α) fun β => β ⊂ₖ α)) :=
  qiffTrans (q10_11_271 fun φ => q10_11_271 fun θ =>
      let x := Arg.app (V := V) k φ
      let α := Arg.app (V := V) (.cls k) θ
      qiffTrans (QThm.mp (qiffSymm (qmemReferents R x α)) (QL.t4_84 _ _ _)) (QThm.mp (q62_1 x α) (QL.t4_85 _ _ _)))
    (qiffTrans (q11_2 _) (q10_11_271 fun θ => qiffSymm
      (((qrelReferents R).is ((Arg.isKind (.cls k)).red_p θ)).at (qextSubL (Arg.app (.cls k) θ)))))
/-- ✱62·45, line (1), with any Y in the place of α in R'α: `R'Y ∈ α . ≡ : E!R'Y : xRY . ⊃_x . x ∈ α`, for any R, Y and
    α. -/
theorem qdescMember [Reducibility S] (R : Sym V (.rel k l)) (Y : Sym V l) (α : Sym V (.cls k)) :
    QThm S (iff (symDesc (R ʻₖ Y) fun x => x ∈ₖ α)
      (QF.and (symE (R ʻₖ Y)) (symAll fun x => imp (symHolds x R Y) (x ∈ₖ α)))) :=
  qiffTrans (QThm.mp (Kind.descE _) (qiffMp (QL.t4_71 _ _))) (qiffTrans (QL.t4_3 _ _)
    (QThm.mp ((Arg.isKind k).d30_33_all (qextMem α)) (qiffMp (QL.t5_32 _ _ _))))
/-- ✱62·45 with the class that ᗡ'R is, for any R. PM's Dem., with line (1) as `qdescMember` and ✱62·1 at the end. -/
theorem qselectIff [Reducibility S] (R : Sym V (.rel k (.cls k))) :
    QThm S (iff (QF.and (R ⪽ₖ ϵₖ) (E‼ₖ R ʻʻ symCdomCls R))
      (symAll fun α => imp (α ∈ₖ symCdomCls R) (symDesc (R ʻₖ α) fun x => x ∈ₖ α))) :=
  have e : ∀ θ φ, QThm S (iff
      (QF.and (Arg.app (.cls k) θ ∈ₖ symCdomCls R) (symHolds (Arg.app k φ) R (Arg.app (.cls k) θ)))
      (symHolds (Arg.app k φ) R (Arg.app (.cls k) θ))) := fun θ φ =>
    qiffTrans (QL.t4_3 _ _) (qiffSymm (QThm.mp (qsyl (qsym33_14 R φ θ) (QL.t3_27 _ _)) (qiffMp (QL.t4_71 _ _))))
  qiffSymm (qiffTrans (QThm.mp (QThm.mp (qandI (q10_11 fun _ => QL.t4_2 _) (q10_11 fun θ =>
      qdescMember R (Arg.app (.cls k) θ) (Arg.app (.cls k) θ))) (q10_413 (fun θ => Arg.app (.cls k) θ ∈ₖ symCdomCls R)
        _ _ _)) (q10_271 _ _)) (qiffTrans (qiffSymm (q10_29 _ _ _))
      (qiffTrans (qandCongrR _ (qiffTrans (qiffSymm (q11_62 _ _ _))
        (q10_11_271 fun θ => q10_11_271 fun φ => QThm.mp (e θ φ) (QL.t4_84 _ _ _))))
      (qiffTrans (QL.t4_3 _ _) (qandCongrL _ (qiffTrans (q11_2 _) (q10_11_271 fun φ => q10_11_271 fun θ =>
          QThm.mp (qiffSymm (q62_1 (Arg.app k φ) (Arg.app (.cls k) θ))) (QL.t4_85 _ _ _))))))))
/-- E!!R''β is extensional in β, for any R. -/
theorem qextImgE [Reducibility S] (R : Sym V (.rel k l)) : Kind.Ext S (Arg.el (.cls l)) fun β => E‼ₖ R ʻʻ β :=
  Kind.ext_all fun _ => Kind.ext_imp (qextMemCls _) (Kind.ext_const _)
/-- ✱62·45 under the hypothesis that a predicative function gives R, for any R. -/
theorem qselectUnder [Reducibility S] (R : Sym V (.rel k (.cls k))) :
    QThm S (imp (symGiven R) (iff (QF.and (R ⪽ₖ ϵₖ) (symDesc (ᗡₖ ʻₖ R) fun β => E‼ₖ R ʻʻ β))
      (symAll fun α => imp (symDesc (ᗡₖ ʻₖ R) fun β => α ∈ₖ β) (symDesc (R ʻₖ α) fun x => x ∈ₖ α)))) :=
  have d := fun {G : Sym V (.cls (.cls k)) → QF V} (hG : Kind.Ext S (Arg.el _) G) =>
    qrelCdom.atUnder (Y := R) (QL.t2_08 _) hG
  qimpIffTrans (Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (d (qextImgE R))) (qimpIffTransL (qselectIff R)
    (Kind.qimpAll fun θ => qsyl (qimpIffSymm (d (qextMemCls (Arg.app (.cls k) θ)))) (QL.t4_84 _ _ _)))
/-- ✱62·45 `⊢ :. R ⪽ ∈ . E!!R''ᗡ'R . ≡ : α ∈ ᗡ'R . ⊃_α . R'α ∈ α`. PM's Dem. for the class that ᗡ'R is (`qselectIff`),
    which is then put for ᗡ'R in E!!R''ᗡ'R and in α ∈ ᗡ'R. R has the premise that some φ! gives it, which PM does not
    print; it is for the implication from right to left (`not_qthm_star62_45_without_given`). -/
theorem q62_45 [Reducibility S] {R : Sym V (.rel k (.cls k))} (hR : QThm S (symGiven R)) :
    QThm S (iff (QF.and (R ⪽ₖ ϵₖ) (symDesc (ᗡₖ ʻₖ R) fun β => E‼ₖ R ʻʻ β))
      (symAll fun α => imp (symDesc (ᗡₖ ʻₖ R) fun β => α ∈ₖ β) (symDesc (R ʻₖ α) fun x => x ∈ₖ α))) :=
  QThm.mp hR (qselectUnder R)

/-! ## ✱62·5 to ✱62·57: ∈ and ῐ -/

/-- ᗡ'ῐ = 1 for the class that ᗡ'ῐ is: ✱33·21 and ✱52·13. -/
theorem qcdomIotaInv [Reducibility S] : QThm S (symCdomCls ιₖ̆ₖ =ₖ (𝟏ₖ : Sym V (.cls (.cls k)))) :=
  qsymEqSymm (qsymEqTrans qoneDom (qsym33_21 ιₖ))
/-- ✱62·5 `⊢ . ῐ ⪽ ∈`. PM's Dem., with `qcdomIotaInv` for its first line. ✱62·45 is used at ῐ, which a predicative
    function gives, and its first factor is taken. -/
theorem q62_5 [Reducibility S] : QThm S ((ιₖ : Sym V (.rel (.cls k) k))̆ₖ ⪽ₖ ϵₖ) :=
  have g := (qkfunConv (S := S)).1 (ιₖ : Sym V (.rel (.cls k) k))
  QThm.mp (QThm.mp (q10_11 fun θ =>
    let α := Arg.app (V := V) (.cls k) θ
    qiffMp (qiffTrans (qiffTrans ((qrelCdom.is g).at (qextMemCls α)) (QThm.mp qcdomIotaInv (qextMemCls α _ _)))
      (q52_173 α))) (qiffMpr (q62_45 g))) (QL.t3_26 _ _)
/-- ✱62·51 `⊢ : E!ῐ'α . ⊃ . ῐ'α = ∈'α`. PM's Dem., with ✱62·1, taken for each value b of the apparent variable for
    which xῐα . ≡_x . x = b; E!ῐ'α is that there is one. Nothing is asked of α. -/
theorem q62_51 [Reducibility S] (α : Sym V (.cls k)) : QThm S (imp (symE (ιₖ̆ₖ ʻₖ α))
    (symDesc (ιₖ̆ₖ ʻₖ α) fun x => symDesc (ϵₖ ʻₖ α) fun y => x =ₖ y)) :=
  have hC := Arg.isKind (S := S) (.cls k)
  QThm.mp (q10_11 fun θ =>
    let b := Arg.app (V := V) k θ
    have a : QThm S (imp (symAll fun x => iff (symHolds x ιₖ̆ₖ α) (x =ₖ b)) (symUnit b =ₖ α)) :=
      qmpIff (qsyl (q10_24 (fun θ => symAll fun x => iff (symHolds x ιₖ̆ₖ α) (x =ₖ Arg.app k θ)) θ)
        (qsyl (qiffMpr (q52_15 α)) (qiffMp (q52_172 α)))) (qrelIota.viaUnder (ιₖ̆ₖ ʻₖ α) θ (Kind.ext_eqL hC α))
    have c : QThm S (imp (symAll fun x => iff (symHolds x ιₖ̆ₖ α) (x =ₖ b)) (symDesc (ϵₖ ʻₖ α) fun y => b =ₖ y)) :=
      qsyl (q10_11_21 fun φ => qimpIffTransL (q62_1 (Arg.app k φ) α)
        (qimpIffTransR (qimpIffSymm (qsyl a (qextMemCls (Arg.app k φ) _ _))) (qmemUnit _ b)))
        (qiffMpr (qsym14_202At (ϵₖ ʻₖ α) θ))
    qmprIff c ((Arg.isKind k).descUnder (Φ := ιₖ̆ₖ ʻₖ α) (G := fun x => symDesc (ϵₖ ʻₖ α) fun y => x =ₖ y)
      (Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind k) _) θ))
    (qiffMp (q10_23 _ _))
/-- ✱62·52 `⊢ : E!∈'α . ≡ . α ∈ 1 . ≡ . E!ῐ'α`. PM's Dem.; ✱30·2 is the definition of E!∈'α, and ✱62·1 is used in it.
    Nothing is asked of α. -/
theorem q62_52 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (QF.and (iff (symE (ϵₖ ʻₖ α)) (α ∈ₖ 𝟏ₖ)) (iff (α ∈ₖ 𝟏ₖ) (symE (ιₖ̆ₖ ʻₖ α)))) :=
  qandI (qiffTrans (Kind.exists1Congr (Φ' := fun x => x ∈ₖ α) fun φ => q62_1 (Arg.app k φ) α) (qiffSymm (q52_11 α)))
    (q52_15 α)
/-- ✱62·53 `⊢ : E!∈'α . ⊃ . ∈'α = ῐ'α` [✱62·51·52] The identity of ✱62·51 is turned by ✱14·131 for things of any kind
    (`qdescTurn`), which PM does not cite. Nothing is asked of α. -/
theorem q62_53 [Reducibility S] (α : Sym V (.cls k)) : QThm S (imp (symE (ϵₖ ʻₖ α))
    (symDesc (ϵₖ ʻₖ α) fun x => symDesc (ιₖ̆ₖ ʻₖ α) fun y => x =ₖ y)) :=
  have h := q62_52 (S := S) α
  qsyl (qsyl (qsyl (qiffMp (QThm.mp h (QL.t3_26 _ _))) (qiffMp (QThm.mp h (QL.t3_27 _ _)))) (q62_51 α)) (qdescTurn _ _)
/-- ✱62·54 `⊢ : α ∈ 1 . ⊃ . ∈'α = ῐ'α` [✱62·51·52] As ✱62·53, with ✱14·131 likewise. -/
theorem q62_54 [Reducibility S] (α : Sym V (.cls k)) : QThm S (imp (α ∈ₖ 𝟏ₖ)
    (symDesc (ϵₖ ʻₖ α) fun x => symDesc (ιₖ̆ₖ ʻₖ α) fun y => x =ₖ y)) :=
  qsyl (qsyl (qiffMp (QThm.mp (q62_52 α) (QL.t3_27 _ _))) (q62_51 α)) (qdescTurn _ _)
/-- ✱62·55 `⊢ : κ ⊂ 1 . ⊃ . ∈ ↾ κ = ῐ ↾ κ`. PM's Dem. Nothing is asked of κ. -/
theorem q62_55 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (κ ⊂ₖ 𝟏ₖ) (ϵₖ ↾ₖ κ =ₖ ιₖ̆ₖ ↾ₖ κ)) :=
  qsyl (q10_11_21 fun θ => qsyl (q10_1 (fun θ => imp (Arg.app (.cls k) θ ∈ₖ κ) (Arg.app (.cls k) θ ∈ₖ 𝟏ₖ)) θ)
    (QThm.mp (q62_54 _) (QL.t2_05 _ _ _))) (qsym35_71 ϵₖ ιₖ̆ₖ κ)
/-- ✱62·56 `⊢ . ∈ ↾ ι''α = ῐ ↾ ι''α = α ↿ ῐ`. PM's Dem., with the class ŷ(y = x) for ι'x in line (2), where ✱37·6 is
    used for a relation that belongs to a function (`KRel.mem`). Nothing is asked of α. -/
theorem q62_56 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (QF.and (ϵₖ ↾ₖ (ιₖ ʻʻₖ α) =ₖ ιₖ̆ₖ ↾ₖ (ιₖ ʻʻₖ α)) (ιₖ̆ₖ ↾ₖ (ιₖ ʻʻₖ α) =ₖ α ↿ₖ ιₖ̆ₖ)) :=
  qandI (QThm.mp (q52_3 α) (q62_55 _)) (qsymEqRI (qgivenLimCdom _ _) (qgivenLimDom _ _) fun φ θ =>
    let x := Arg.app (V := V) k φ
    let β := Arg.app (V := V) (.cls k) θ
    have hx := (Arg.isKind (S := S) k).red_p φ
    have hC := Arg.isKind (S := S) (.cls k)
    have c : QThm S (iff (symHolds x ιₖ̆ₖ β) (β =ₖ symUnit x)) := qiffTrans (qsym31_11 ιₖ β x) (qrelIota.val β hx)
    qiffTrans (qsym35_101 ιₖ̆ₖ (ιₖ ʻʻₖ α) x β) (qiffTrans (qandIffCongr c (qrelIota.mem β α))
      (qiffTrans (qiffSymm (q10_35 _ _)) (qiffTrans (q10_11_281 fun η =>
          let y := Arg.app (V := V) k η
          have s := qsym13_193 (S := S) (ψ := fun γ => QF.and (y ∈ₖ α) (γ =ₖ symUnit y))
            (Kind.ext_and (Kind.ext_const _) (Kind.ext_eqL hC _)) β (symUnit x)
          qiffTrans (qiffTrans (QL.t4_3 _ _) (qiffTrans s (QL.t4_3 _ _)))
            (qandCongrR _ (qandCongrR _ (QThm.mp hx (qunitEq (QL.t2_08 _))))))
        (qiffTrans (q10_35 _ _) (qiffTrans (qandCongrR _ (qexSame (qextMem α) φ))
          (qiffTrans (qandCongrL _ (qiffSymm c)) (qiffTrans (QL.t4_3 _ _) (qiffSymm (qsym35_1 α ιₖ̆ₖ x β))))))))))
/-- ✱62·57 `⊢ . ῐ = ∈ ↾ 1`. PM's Dem., with 1 ⊂ 1 for the hypothesis of ✱62·55; ✱35·452 is used with ᗡ'ῐ ⊂ 1
    (`qcdomIotaInv`), and the identity is turned at the end. -/
theorem q62_57 [Reducibility S] : QThm S ((ιₖ : Sym V (.rel (.cls k) k))̆ₖ =ₖ ϵₖ ↾ₖ 𝟏ₖ) :=
  qsymEqSymm (qsymEqTrans (QThm.mp (qsym22_42 𝟏ₖ) (q62_55 𝟏ₖ)) (QThm.mp
    (QThm.mp (qsym22_42 _) (qiffMp (qextSubR _ _ _ |> QThm.mp qcdomIotaInv))) (qsym35_452 (qkfunConv.1 ιₖ) 𝟏ₖ)))

/-! ## The new meaning of ∈ -/
/-- For terms ϵₖ is x̂α̂(x ∈ α) in the notation of the earlier files. -/
theorem check_star62_01 (a : Ty) : @symMembership V (.ind a) = fun (x : V a) (α : V a → QF V) => x ∈ α := rfl
/-- ✱62·21, ·231, ·4, ·42, ·45, ·52 and ·54, in this order, with the new meaning for every ∈ that their formulas have
    between two expressions. ✱62·21, ·42 and ·45 have the premise that they have above, and the other four have none.
    An ∈ in the definition of another sign, as of ⊂, ↾ and E!!R''β, stays the old one. -/
theorem check_star62_new_meaning [Reducibility S] :
    (∀ x : Sym V k, QThm S (symGiven x) → QThm S (symDesc (ϵₖ⃖ₖ ʻₖ x) fun κ => κ =ₖ fun α => symHolds x ϵₖ α)) ∧
    (∀ κ : Sym V (.cls (.cls k)),
      QThm S (iff (symDesc (ᗡₖ ʻₖ (ϵₖ : Sym V (.rel k (.cls k)))) fun μ => κ ⊂ₖ μ) (.neg (symHolds Λₖ ϵₖ κ)))) ∧
    (∀ κ : Sym V (.cls (.cls k)), QThm S (ϵₖ ↾ₖ κ =ₖ fun x α => QF.and (symHolds x ϵₖ α) (symHolds α ϵₖ κ))) ∧
    (∀ κ : Sym V (.cls (.cls k)), QThm S (symGiven κ) →
      QThm S (imp (.neg (symHolds Λₖ ϵₖ κ)) (symDesc (ᗡₖ ʻₖ (ϵₖ ↾ₖ κ)) fun lam => lam =ₖ κ))) ∧
    (∀ R : Sym V (.rel k (.cls k)), QThm S (symGiven R) →
      QThm S (iff (QF.and (R ⪽ₖ ϵₖ) (symDesc (ᗡₖ ʻₖ R) fun β => E‼ₖ R ʻʻ β))
        (symAll fun α => imp (symDesc (ᗡₖ ʻₖ R) fun β => symHolds α ϵₖ β)
          (symDesc (R ʻₖ α) fun x => symHolds x ϵₖ α)))) ∧
    (∀ α : Sym V (.cls k),
      QThm S (QF.and (iff (symE (ϵₖ ʻₖ α)) (symHolds α ϵₖ 𝟏ₖ)) (iff (symHolds α ϵₖ 𝟏ₖ) (symE (ιₖ̆ₖ ʻₖ α))))) ∧
    (∀ α : Sym V (.cls k),
      QThm S (imp (symHolds α ϵₖ 𝟏ₖ) (symDesc (ϵₖ ʻₖ α) fun x => symDesc (ιₖ̆ₖ ʻₖ α) fun y => x =ₖ y))) :=
  have m := fun {j : Arg} (X : Sym V j) (β : Sym V (.cls j)) => q62_1 (S := S) X β
  ⟨fun _ hx => (qrelRelata ϵₖ).is hx, fun κ => qiffTrans (q62_231 κ) (qiffNeg (qiffSymm (m _ κ))),
    fun κ => QThm.mp (q10_11 fun _ => q10_11 fun θ => qandCongrR _ (qiffSymm (m (Arg.app (.cls k) θ) κ)))
      ((Arg.isRel k (.cls k)).eqOf (qgivenLimCdom ϵₖ κ) fun x α => QF.and (symHolds x ϵₖ α) (symHolds α ϵₖ κ)),
    fun κ hκ => qsyl (qiffMp (qiffNeg (m _ κ))) (q62_42 hκ),
    fun R hR => qiffTrans (q62_45 hR) (q10_11_271 fun θ => qiffTrans
      (QThm.mp (qdescIff _ fun _ => qiffSymm (m _ _)) (QL.t4_84 _ _ _))
      (QThm.mp (qdescIff (G := fun x => x ∈ₖ Arg.app (.cls k) θ) (G' := fun x => symHolds x ϵₖ (Arg.app (.cls k) θ))
        (R ʻₖ Arg.app (.cls k) θ) fun _ => qiffSymm (m _ _)) (QL.t4_85 _ _ _))),
    fun α => qandI (qiffTrans (QThm.mp (q62_52 α) (QL.t3_26 _ _)) (qiffSymm (m α 𝟏ₖ)))
      (qiffTrans (m α 𝟏ₖ) (QThm.mp (q62_52 α) (QL.t3_27 _ _))),
    fun α => qsyl (qiffMp (m α 𝟏ₖ)) (q62_54 α)⟩
/-- ✱62·4 with the new meaning for its x ∈ α only: ∈ ↾ κ is by ✱35·02 the relation on the right, and the identity is
    ✱21·2, as in PM's hint. -/
theorem check_star62_4_hint [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (ϵₖ ↾ₖ κ =ₖ fun x α => QF.and (symHolds x ϵₖ α) (α ∈ₖ κ)) :=
  (Arg.isKind (.rel k (.cls k))).reflX (qgivenLimCdom ϵₖ κ)

/-! ## What the premises are for -/

/-- ✱62·2 for every class α of terms, ✱62·21 for every term x and ✱62·26 for every relation R between terms, without a
    premise. -/
theorem check_star62_terms [Reducibility S] {a b : Ty} :
    (∀ α : Sym V (.cls (.ind a)), QThm S (symDesc (ϵₖ⃗ₖ ʻₖ α) fun β => β =ₖ α)) ∧
    (∀ x : V a, QThm S (symDesc ((ϵₖ : Sym V (.rel (.ind a) (.cls (.ind a))))⃖ₖ ʻₖ x)
      fun κ => κ =ₖ fun α => x ∈ₖ α)) ∧
    (∀ R : Sym V (.rel (.ind a) (.ind b)), QThm S (R =ₖ ϵₖ ❘ₖ R⃗ₖ)) :=
  ⟨fun α => q62_2 (Arg.given_cls α), fun x => q62_21 (Arg.given_ind x), fun R => q62_26 (Arg.given_rel R)⟩
/-- A proposition about ᗡ'R asserts that a predicative function gives R. -/
theorem qcdomAsserts [Reducibility S] (R : Sym V (.rel k l)) (G : Sym V (.cls l) → QF V) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) G) (symGiven R)) := qsyl (Kind.descE _) (qfnGiven ᗡₖ R)
/-- The implication of ✱62·45 from left to right, for any R. -/
theorem check_star62_45_half [Reducibility S] (R : Sym V (.rel k (.cls k))) :
    QThm S (imp (QF.and (R ⪽ₖ ϵₖ) (symDesc (ᗡₖ ʻₖ R) fun β => E‼ₖ R ʻʻ β))
      (symAll fun α => imp (symDesc (ᗡₖ ʻₖ R) fun β => α ∈ₖ β) (symDesc (R ʻₖ α) fun x => x ∈ₖ α))) :=
  qimpOfUnder (qsyl (QL.t3_27 _ _) (qcdomAsserts R _)) (qselectUnder R)
/-- ✱62·42 for a fixed κ, if Λ ∼∈ κ implies that a predicative function gives κ. -/
theorem check_star62_42_less [Reducibility S] {κ : Sym V (.cls (.cls k))}
    (hκ : QThm S (imp (Λₖ ∼∈ₖ κ) (symGiven κ))) :
    QThm S (imp (Λₖ ∼∈ₖ κ) (symDesc (ᗡₖ ʻₖ (ϵₖ ↾ₖ κ)) fun lam => lam =ₖ κ)) := qcdomSelectAll hκ
/-- ✱62·45 for a fixed R, if its right member implies that a predicative function gives R. -/
theorem check_star62_45_less [Reducibility S] {R : Sym V (.rel k (.cls k))}
    (hR : QThm S (imp (symAll fun α => imp (symDesc (ᗡₖ ʻₖ R) fun β => α ∈ₖ β) (symDesc (R ʻₖ α) fun x => x ∈ₖ α))
      (symGiven R))) :
    QThm S (iff (QF.and (R ⪽ₖ ϵₖ) (symDesc (ᗡₖ ʻₖ R) fun β => E‼ₖ R ʻʻ β))
      (symAll fun α => imp (symDesc (ᗡₖ ʻₖ R) fun β => α ∈ₖ β) (symDesc (R ʻₖ α) fun x => x ∈ₖ α))) :=
  qiffOfBoth (qsyl (QL.t3_27 _ _) (qcdomAsserts R _)) hR (qselectUnder R)

section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- A Lean function in the place of a relation of classes of individuals to classes of such classes: X has it to Y if
    `tagExpr` (PM/Star35.lean) is true of X, whatever Y is, and `tagExpr` is not extensional. -/
@[reducible] def taggedMembership : Sym tagModel.den (.rel cl (.cls cl)) := fun X _ => tagExpr X
/-- That some φ! gives it is not a theorem of any system. -/
theorem not_qthm_taggedMembership_given (S : Sys tagModel.den) : ¬ QThm S (symGiven taggedMembership) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  let o : tagModel.den (Arg.cls cl).ty := tagModel.lam1 fun _ => true
  have r := fun φ => QThm.mp (qthm_withRed h)
    ((Arg.isRel cl (.cls cl)).holdsRed (Arg.isKind cl) (Arg.isKind (.cls cl)) taggedMembership φ o)
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    qimpIffTransL (qiffSymm (r θ)) (qimpIffTransR (qextHoldsL taggedMembership (Arg.app (.cls cl) o) (pf θ) (pf φ))
      (r φ))
/-- ✱62·2 is not a theorem for every Lean function α, in any system: it is a proposition about ∈⃗'α. -/
theorem not_qthm_star62_2_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (symDesc (ϵₖ⃗ₖ ʻₖ α) fun β => β =ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))
/-- ✱62·21 is not a theorem for every Lean function x of the type of a class of classes, in any system: it is a
    proposition about ∈⃖'x. -/
theorem not_qthm_star62_21_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl), QThm S (symDesc (ϵₖ⃖ₖ ʻₖ x) fun κ => κ =ₖ fun α => x ∈ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))
/-- ✱62·26 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    identity asserts that some φ! gives R. -/
theorem not_qthm_star62_26_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl), QThm S (R =ₖ ϵₖ ❘ₖ R⃗ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qeqGivenL _ _))
/-- ✱62·31 is not a theorem for every Lean function κ, in any system: it is a proposition about ∈²⃗'κ. -/
theorem not_qthm_star62_31_without_given (S : Sys tagModel.den) :
    ¬ ∀ κ : Sym tagModel.den (.cls cl), QThm S (symDesc (ϵ²ₖ⃗ₖ ʻₖ κ) fun α => α =ₖ sʻκ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))
/-- ✱62·42 is not a theorem for every Lean function κ, in any system: if no φ! gives κ, then Λ ∼∈ κ holds, and the
    consequent asserts that one does. -/
theorem not_qthm_star62_42_without_given (S : Sys tagModel.den) :
    ¬ ∀ κ : Sym tagModel.den (.cls cl),
      QThm S (imp (Λₖ ∼∈ₖ κ) (symDesc (ᗡₖ ʻₖ (ϵₖ ↾ₖ κ)) fun lam => lam =ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls)) (qdescOut _ fun _ => qeqGivenR _ _)
    (QThm.mp (qmemGivenR _ taggedCls) (QL.t2_16 _ _)))
/-- ✱62·45 is not a theorem for every Lean function R of the type of a relation of classes to classes of classes, in any
    system: if no φ! gives R, then α ∈ ᗡ'R is false for every α, so that the right member holds, and E!!R''ᗡ'R asserts
    that one does. -/
theorem not_qthm_star62_45_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl (.cls cl)),
      QThm S (iff (QF.and (R ⪽ₖ ϵₖ) (symDesc (ᗡₖ ʻₖ R) fun β => E‼ₖ R ʻʻ β))
        (symAll fun α => imp (symDesc (ᗡₖ ʻₖ R) fun β => α ∈ₖ β) (symDesc (R ʻₖ α) fun x => x ∈ₖ α))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedMembership_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedMembership)))
    (qsyl (QL.t3_27 _ _) (qcdomAsserts _ _)) (q10_11_21 fun _ => qnotGiven (qcdomAsserts _ _)))
end CounterModels
end PM

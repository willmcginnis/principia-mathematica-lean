import PM.Star93
import PM.KindPosterity
import PM.KindJunctions
/-!
  ✱96: on the posterity of a term (1910 print, pp. 637–653; summary pp. 637–639, numbered items pp. 640–653). The print
  has 84 numbered items: the definitions ✱96·01 and ✱96·02 (p. 640) and 82 propositions, ✱96·1 to ✱96·52. It asserts
  five more without a number: two after ✱96·47 (p. 650), `q96_47_a` and `q96_47_b`, and three after ✱96·492 (p. 652),
  `q96_492_a`, `q96_492_b` and `q96_492_c`.

    ✱96·01   I_R'x = R⃖_✱'x ∩ ẑ(zR_poz)   Dft [✱96]   (`QF.symIR`, `𝐈₍R₎ʻx`)
    ✱96·02   J_R'x = R⃖_✱'x − I_R'x        Dft [✱96]   (`QF.symJR`, `𝐉₍R₎ʻx`)

  What the number is for: the shape of R⃖_✱'x, the posterity of x, when R ∈ Cls → 1: it is "shaped like a Q, with x at
  the tip of the tail" (p. 637). J_R'x is the tail and I_R'x the circle; one term at most has two predecessors in
  R⃖_✱'x, and it is where they meet (✱96·47·475). ✱120 to ✱122 use the number.

  State of the file: a draft. All 82 and the five without a number are stated; a proof that is still to be written is
  `sorry`. PM's S is `T` in Lean, where S names the system, and where S and T both occur PM's T is `U`.

  Types. R relates things of one kind, and x, y, z and w are such things.

  Given. I_R'x and J_R'x are classes, with the scope z ∈ I_R'x and z ∈ J_R'x for the description R⃖_✱'x; so some φ!
  gives them whatever R and x are, and they are Λ if none gives x. J without a letter is diversity (✱50·02), `𝐉ₖ`.

  Conditions that PM does not print. 20 of the 87 have a premise, on 23 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On R: ✱96·142 and ·143.
  - On x: ✱96·102, ·104, ·13, ·152, ·153, ·154, ·158, ·16, ·2, ·22, ·351, ·352, ·451 and the third proposition after
    ·492.
  - On α: ✱96·51.
  - On R and x: ✱96·15, ·155 and ·156.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In D'{(R⃖_✱'x) ↿ R}, R̆'max_R'J_R'x and {(I_R'x) ↿ R}'R̆'max_R'J_R'x each inner
  description has the scope of ✱30·02 (`QF.symFnVia`), and the last holds two, one in the other.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. The print numbers ✱96·31 as ✱95·31, and so does the transcription, which loses a ∼
  in the Dem. of ✱96·25 and has one too many in that of ✱96·51. The second of the propositions after ✱96·492 is false in
  the print (`check_star96_492_b_as_printed`), and the second edition strikes it out; the mended form is ours. No number
  is false.

  Names: `q96_1` is ✱96·1, and so on.
-/
namespace PM
namespace QF
open Arg (Sym)
variable {V : Ty → Type} {k : Arg}
/-- ✱96·01 `I_R'x = R⃖_✱'x ∩ ẑ(zR_poz)` Dft [✱96] (p. 640): the circular part of the posterity of x. The description
    R⃖_✱'x has the scope z ∈ R⃖_✱'x ∩ ẑ(zR_poz), for a z, so that I_R'x is a class, as gen'P is (✱93·03). -/
@[reducible] def symIR (R : Sym V (.rel k k)) (x : Sym V k) : Sym V (.cls k) := fun z =>
  symDesc (symFn (symRelata (symAncestral R)) x) fun α => symMem z (symInter α fun z => symHolds z (symRpo R) z)
/-- ✱96·02 `J_R'x = R⃖_✱'x − I_R'x` Dft [✱96] (p. 640): the open part. R⃖_✱'x has the scope z ∈ R⃖_✱'x − I_R'x. -/
@[reducible] def symJR (R : Sym V (.rel k k)) (x : Sym V k) : Sym V (.cls k) := fun z =>
  symDesc (symFn (symRelata (symAncestral R)) x) fun α => symMem z (symDiff α (symIR R x))
end QF
/-- `𝐈₍R₎ʻx`, PM's I_R'x (✱96·01), a definition "only to apply within ✱96" (p. 638) -/
scoped notation:max "𝐈₍" R "₎ʻ" x:max => QF.symIR R x
/-- `𝐉₍R₎ʻx`, PM's J_R'x (✱96·02), a definition "only to apply within ✱96" (p. 638) -/
scoped notation:max "𝐉₍" R "₎ʻ" x:max => QF.symJR R x
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k : Arg}

/-! ## ✱96·1 to ✱96·16: I_R'x and J_R'x -/
/-- z ∈ R⃖_✱'x ∩ ẑ(zR_poz) is extensional in z. -/
theorem qextIR [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) : Kind.Ext S (Arg.el k) (𝐈₍R₎ʻx) :=
  Kind.ext_desc (F := fun α z => z ∈ₖ α ∩ₖ fun z => symHolds z R₍ₚₒ₎ₖ z) _ fun _ => qextMem _
/-- z ∈ R⃖_✱'x − I_R'x is extensional in z. -/
theorem qextJR [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) : Kind.Ext S (Arg.el k) (𝐉₍R₎ʻx) :=
  Kind.ext_desc (F := fun α z => z ∈ₖ α −ₖ 𝐈₍R₎ʻx) _ fun _ => qextMem _
/-- zR_poz is extensional in z. -/
theorem qextLoop [Reducibility S] (R : Sym V (.rel k k)) : Kind.Ext S (Arg.el k) fun z => symHolds z R z :=
  fun z z' => qimpIffTrans (qextHoldsL R z z z') (qextHoldsR R z' z z')
/-- A proposition G(R⃖_✱'x) asserts that some φ! gives x; -/
theorem qpostGiven [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) (G : Sym V (.cls k) → QF V) :
    QThm S (imp (symDesc (R✱ₖ⃖ₖ ʻₖ x) G) (symGiven x)) := qsyl (Kind.descE _) (qfnGiven R✱ₖ⃖ₖ x)
/-- and under H it is G of the class ẑ(xR_✱z), if H implies that some φ! gives x, for an extensional G. -/
theorem qpostUnder [Reducibility S] {H : QF V} (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (imp H (symGiven x)))
    {G : Sym V (.cls k) → QF V} (hG : Kind.Ext S (Arg.el (.cls k)) G) :
    QThm S (imp H (iff (symDesc (R✱ₖ⃖ₖ ʻₖ x) G) (G (symRelCls R✱ₖ x)))) := (qrelRelata R✱ₖ).atUnder hx hG
/-- ✱96·1 `⊢ : z ∈ I_R'x . ≡ . xR_✱z . zR_poz` [✱20·3 . ✱32·181 . (✱96·01)] -/
theorem q96_1 [Reducibility S] (R : Sym V (.rel k k)) (x z : Sym V k) :
    QThm S (iff (z ∈ₖ 𝐈₍R₎ʻx) (QF.and (symHolds x R✱ₖ z) (symHolds z R₍ₚₒ₎ₖ z))) :=
  qiffTrans (qsymMem (qextIR R x) (qdescOut _ fun _ => qmemGiven z _)) (qiffOfBoth
    (qpostGiven R x fun α => z ∈ₖ α ∩ₖ fun z => symHolds z R₍ₚₒ₎ₖ z) (qsyl (QL.t3_26 _ _) (qholdsLeft _ _ _))
      (qimpIffTransR (qpostUnder R (QL.t2_08 _) (G := fun α => z ∈ₖ α ∩ₖ fun z => symHolds z R₍ₚₒ₎ₖ z)
        ((qmapMeetL _).ext (qextMemCls z))) (qiffTrans (qsym22_33 _ _ z) (qandIffCongr (qmemRelata R✱ₖ x z)
          (qsymMem (ψ := fun z => symHolds z R₍ₚₒ₎ₖ z) (qextLoop _) (qholdsLeft _ _ _))))))
/-- ✱96·101 `⊢ : z ∈ J_R'x . ≡ . xR_✱z . ∼(zR_poz)` [✱96·1 . ✱22·93 . (✱96·02)] -/
theorem q96_101 [Reducibility S] (R : Sym V (.rel k k)) (x z : Sym V k) :
    QThm S (iff (z ∈ₖ 𝐉₍R₎ʻx) (QF.and (symHolds x R✱ₖ z) (.neg (symHolds z R₍ₚₒ₎ₖ z)))) :=
  qiffTrans (qsymMem (qextJR R x) (qdescOut _ fun _ => qmemGiven z _)) (qiffOfBoth
    (qpostGiven R x fun α => z ∈ₖ α −ₖ 𝐈₍R₎ʻx) (qsyl (QL.t3_26 _ _) (qholdsLeft _ _ _))
      (qimpIffTransR (qpostUnder R (QL.t2_08 _) (G := fun α => z ∈ₖ α −ₖ 𝐈₍R₎ʻx) ((qmapDiffL _).ext (qextMemCls z)))
        (qiffTrans (qsym22_32 _ _ z) (qiffTrans (qandCongrL _ (qmemRelata R✱ₖ x z)) (QThm.mp (qnegUnder (qimpIffTransL
          (q96_1 R x z) (qiffIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (QL.t2_08 _)))) (qiffMp (QL.t5_32 _ _ _)))))))
/-- ✱96·102 `⊢ . R⃖_✱'x = J_R'x ∪ I_R'x . J_R'x ∩ I_R'x = Λ` [✱24·41·21 . (✱96·01·02)] x has the premise that some φ!
    gives it, which PM does not print. -/
theorem q96_102 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α =ₖ 𝐉₍R₎ʻx ∪ₖ 𝐈₍R₎ʻx) (𝐉₍R₎ʻx ∩ₖ 𝐈₍R₎ʻx =ₖ Λₖ)) :=
  qandI
    (QThm.mp (qsymEqI ((qkfunRelata R✱ₖ).1 x) (qgivenUnion 𝐉₍R₎ʻx 𝐈₍R₎ʻx) fun _ => qiffTrans (qmemRelata R✱ₖ x _)
        (qiffTrans (qiffTrans (QL.t4_42 _ (symHolds _ R₍ₚₒ₎ₖ _)) (QL.t4_31 _ _))
          (qiffTrans (qorCongr (qiffSymm (q96_101 R x _)) (qiffSymm (q96_1 R x _))) (qiffSymm (qsym22_34 _ _ _)))))
      (qiffMpr (((qrelRelata R✱ₖ).is hx).at (Kind.ext_eqL (Arg.isKind _) _))))
    (QThm.mp (q10_11 fun _ => qrefute (qsyl (QL.t3_27 _ _) (qsyl (qiffMp (q96_1 R x _)) (QL.t3_27 _ _)))
      (qweak (qsyl (qiffMp (q96_101 R x _)) (QL.t3_27 _ _)))) (qiffMpr (qsym24_39 _ _)))
/-- ✱96·103 `⊢ . (J_R'x) ↿ R_po ⪽ J`. The last J is diversity (✱50·02). -/
theorem q96_103 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) : QThm S (𝐉₍R₎ʻx ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ) :=
  q10_11 fun φ => q10_11 fun θ =>
    have h := qiffMp (qsym35_1 𝐉₍R₎ʻx R₍ₚₒ₎ₖ (Arg.app k φ) (Arg.app k θ))
    qsyl (qrefute (B := symHolds (Arg.app k φ) R₍ₚₒ₎ₖ (Arg.app k φ))
        (qextPut (G := fun b => symHolds (Arg.app k φ) R₍ₚₒ₎ₖ b) (qextHoldsR _ _) (QL.t3_27 _ _)
          (qweak (qsyl h (QL.t3_27 _ _))))
        (qweak (qsyl (qsyl h (QL.t3_26 _ _)) (qsyl (qiffMp (q96_101 R x _)) (QL.t3_27 _ _)))))
      (qiffMpr (q50_11 ((Arg.isKind k).red_p φ) ((Arg.isKind k).red_p θ)))
/-- ✱96·104 `⊢ : I_R'x = Λ . ≡ . (R⃖_✱'x) ↿ R_po ⪽ J . ≡ . J_R'x = R⃖_✱'x`. x has the premise that some φ! gives it,
    which PM does not print. -/
theorem q96_104 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and (iff (𝐈₍R₎ʻx =ₖ Λₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ))
      (iff (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => 𝐉₍R₎ʻx =ₖ α))) := sorry
/-- ✱96·11 `⊢ . (α ↿ R)_po ⪽ α ↿ R_po` -/
theorem q96_11 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S ((α ↿ₖ R)₍ₚₒ₎ₖ ⪽ₖ α ↿ₖ R₍ₚₒ₎ₖ) := sorry
/-- ✱96·111 `⊢ : R̆''α ⊂ α . ⊃ . (α ↿ R)_po = α ↿ R_po` -/
theorem q96_111 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (R̆ₖ ʻʻₖ α ⊂ₖ α) ((α ↿ₖ R)₍ₚₒ₎ₖ =ₖ α ↿ₖ R₍ₚₒ₎ₖ)) := sorry
/-- ✱96·112 `⊢ : α ⊂ D'R . R̆''α ⊂ α . ⊃ . (α ↿ R)_✱ = α ↿ R_✱` -/
theorem q96_112 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β) (R̆ₖ ʻʻₖ α ⊂ₖ α)) ((α ↿ₖ R)✱ₖ =ₖ α ↿ₖ R✱ₖ)) := sorry
/-- ✱96·121 `⊢ : R''α ⊂ α . ⊃ . (R ↾ α)_po = R_po ↾ α` [Proof as in ✱96·111] -/
theorem q96_121 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (R ʻʻₖ α ⊂ₖ α) ((R ↾ₖ α)₍ₚₒ₎ₖ =ₖ R₍ₚₒ₎ₖ ↾ₖ α)) := sorry
/-- ✱96·122 `⊢ : α ⊂ ᗡ'R . R''α ⊂ α . ⊃ . (R ↾ α)_✱ = R_✱ ↾ α` [Proof as in ✱96·112] -/
theorem q96_122 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β) (R ʻʻₖ α ⊂ₖ α)) ((R ↾ₖ α)✱ₖ =ₖ R✱ₖ ↾ₖ α)) := sorry
/-- ✱96·13 `⊢ . (R⃖_✱'x) ↿ R_po = {(R⃖_✱'x) ↿ R}_po` [✱96·111 . ✱90·163] x has the premise that some φ! gives it, which
    PM does not print. -/
theorem q96_13 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => α ↿ₖ R₍ₚₒ₎ₖ =ₖ (β ↿ₖ R)₍ₚₒ₎ₖ) := sorry
/-- ✱96·131 `⊢ . x ∈ D'R . ⊃ . (R⃖_✱'x) ↿ R_✱ = {(R⃖_✱'x) ↿ R}_✱` [✱96·112 . ✱90·163] Its hint would need R⃖_✱'x ⊂ D'R;
    ✱96·13·151 and ✱91·54 give it. -/
theorem q96_131 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun β => α ↿ₖ R✱ₖ =ₖ (β ↿ₖ R)✱ₖ)) := sorry
/-- ✱96·14 `⊢ : x ∈ C'R . ⊃ . R⃖_✱'x = ι'x ∪ R⃖_po'x` [✱91·54 . ✱32·33] -/
theorem q96_14 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ x)
      fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ)) := sorry
/-- ✱96·141 `⊢ . C'(α ↿ R_✱) = R̆_✱''α` -/
theorem q96_141 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (symDesc (𝐂ₖ ʻₖ ((α ↿ₖ R✱ₖ))) fun β => β =ₖ R✱ₖ̆ₖ ʻʻₖ α) := sorry
/-- ✱96·142 `⊢ . C'(α ↿ R_po) = (α ∩ D'R) ∪ R̆_po''α` [✱35·61 . ✱37·4 . ✱91·504] R has the premise that some φ! gives
    it, which PM does not print. -/
theorem q96_142 [Reducibility S] (α : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ ((α ↿ₖ R₍ₚₒ₎ₖ))) fun β => symDesc (𝐃ₖ ʻₖ R) fun γ => β =ₖ α ∩ₖ γ ∪ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α) := sorry
/-- ✱96·143 `⊢ . C'(α ↿ R_po) = R̆_✱''(α ∩ D'R)`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q96_143 [Reducibility S] (α : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ ((α ↿ₖ R₍ₚₒ₎ₖ))) fun β => symDesc (𝐃ₖ ʻₖ R) fun γ => β =ₖ R✱ₖ̆ₖ ʻʻₖ (α ∩ₖ γ)) := sorry
/-- ✱96·144 `⊢ : α ∩ ᗡ'R ⊂ R̆_✱''(α ∩ D'R) . ⊃ . C'(α ↿ R_po) = R̆_✱''α` -/
theorem q96_144 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun γ => α ∩ₖ β ⊂ₖ R✱ₖ̆ₖ ʻʻₖ (α ∩ₖ γ))
      (symDesc (𝐂ₖ ʻₖ ((α ↿ₖ R₍ₚₒ₎ₖ))) fun β => β =ₖ R✱ₖ̆ₖ ʻʻₖ α)) := sorry
/-- ✱96·15 `⊢ : D'{(R⃖_✱'x) ↿ R} = R⃖_✱'x ∩ D'R . ᗡ'{(R⃖_✱'x) ↿ R} = R⃖_po'x`. R and x have the premise that some φ!
    gives each, which PM does not print. -/
theorem q96_15 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and (symDesc (symFnVia 𝐃ₖ (fun α => α ↿ₖ R) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => β =ₖ γ ∩ₖ δ) (symDesc (symFnVia ᗡₖ (fun α => α ↿ₖ R) (R✱ₖ⃖ₖ ʻₖ x))
      fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)) := sorry
/-- ✱96·151 `⊢ : x ∈ D'R . ⊃ . C'{(R⃖_✱'x) ↿ R} = R⃖_✱'x` -/
theorem q96_151 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (symFnVia 𝐂ₖ (fun α => α ↿ₖ R) (R✱ₖ⃖ₖ ʻₖ x))
      fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)) := sorry
/-- ✱96·152 `⊢ . R̆_✱''R⃖_✱'x = R⃖_✱'x` [✱90·17] x has the premise that some φ! gives it, which PM does not print. -/
theorem q96_152 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => R✱ₖ̆ₖ ʻʻₖ α =ₖ β) := sorry
/-- ✱96·153 `⊢ . R̆_✱''R⃖_po'x = R̆_po''R⃖_✱'x = R⃖_po'x` [✱91·574] x has the premise that some φ! gives it, which PM
    does not print. -/
theorem q96_153 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and (symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun β => R✱ₖ̆ₖ ʻʻₖ α =ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ β) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x)
      fun β => R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α =ₖ β)) := sorry
/-- ✱96·154 `⊢ . C'{(R⃖_✱'x) ↿ R_✱} = R⃖_✱'x` [✱96·141·152] x has the premise that some φ! gives it, which PM does not
    print. -/
theorem q96_154 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (symFnVia 𝐂ₖ (fun α => α ↿ₖ R✱ₖ) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun γ => β =ₖ γ) := sorry
/-- ✱96·155 `⊢ . D'{(R⃖_✱'x) ↿ R_po} = R⃖_✱'x ∩ D'R . ᗡ'{(R⃖_✱'x) ↿ R_po} = R⃖_po'x`. R and x have the premise that some
    φ! gives each, which PM does not print. -/
theorem q96_155 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and (symDesc (symFnVia 𝐃ₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => β =ₖ γ ∩ₖ δ) (symDesc (symFnVia ᗡₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ)
      (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)) := sorry
/-- ✱96·156 `⊢ . C'{(R⃖_✱'x) ↿ R_po} = (ι'x ∩ D'R) ∪ R⃖_po'x`. R and x have the premise that some φ! gives each, which
    PM does not print. -/
theorem q96_156 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (symFnVia 𝐂ₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (ιₖ ʻₖ x)
      fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun ε => β =ₖ γ ∩ₖ δ ∪ₖ ε) := sorry
/-- ✱96·157 `⊢ : x ∈ D'R . ⊃ . C'{(R⃖_✱'x) ↿ R_po} = R⃖_✱'x` [✱96·156·14] -/
theorem q96_157 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (symFnVia 𝐂ₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ) (R✱ₖ⃖ₖ ʻₖ x))
      fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)) := sorry
/-- ✱96·158 `⊢ : x ∼∈ D'R . ⊃ . (R⃖_✱'x) ↿ R_po = Λ̇`. x has the premise that some φ! gives it, which PM does not print.
    -/
theorem q96_158 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun α => x ∼∈ₖ α) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ R₍ₚₒ₎ₖ =ₖ Λ̇ₖ)) := sorry
/-- ✱96·159 `⊢ : ∃̇!(R⃖_✱'x) ↿ R_po . ⊃ . C'{(R⃖_✱'x) ↿ R_po} = R⃖_✱'x` [✱96·157·158] -/
theorem q96_159 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => ∃̇!ₖ (α ↿ₖ R₍ₚₒ₎ₖ))
      (symDesc (symFnVia 𝐂ₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun γ => β =ₖ γ)) := sorry
/-- ✱96·16 `⊢ . (R⃖_✱'x) ↿ R = R ⥏ R⃖_✱'x`. x has the premise that some φ! gives it, which PM does not print. -/
theorem q96_16 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => α ↿ₖ R =ₖ R ⥏ₖ β) := sorry

/-! ## ✱96·2 to ✱96·32: one-many relations -/
/-- ✱96·2 `⊢ : R ∈ 1 → Cls . ⊃ . (R⃖_✱'x) ↿ R = R ↾ R⃖_po'x`. x has the premise that some φ! gives it, which PM does not
    print. -/
theorem q96_2 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun β => α ↿ₖ
      R =ₖ R ↾ₖ β)) := sorry
/-- ✱96·21 `⊢ : R ∈ 1 → Cls . xBR . ⊃ . (R⃖_✱'x) ↿ R = R ↾ R⃖_✱'x` -/
theorem q96_21 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x 𝐁ₖ R)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc
      (R✱ₖ⃖ₖ ʻₖ x) fun β => α ↿ₖ R =ₖ R ↾ₖ β)) := sorry
/-- ✱96·22 `⊢ : R ∈ 1 → Cls . ∼(xRx) . ⊃ . (R⃖_✱'x) ↿ R ⪽ J`. J is diversity. x has the premise that some φ! gives it,
    which PM does not print. -/
theorem q96_22 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (.neg (symHolds x R x))) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ
      R ⪽ₖ 𝐉ₖ)) := sorry
/-- ✱96·23 `⊢ : R ∈ 1 → Cls . xBR . ⊃ . I_R'x = Λ . (R⃖_✱'x) ↿ R_po ⪽ J`. J is diversity. -/
theorem q96_23 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x 𝐁ₖ R)) (QF.and (𝐈₍R₎ʻx =ₖ Λₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => α ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ))) := sorry
/-- ✱96·24 `⊢ : R ∈ 1 → Cls . C'R = R̆_✱''B⃗'R . ⊃ . R_po ⪽ J`. J is diversity. -/
theorem q96_24 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => α =ₖ R✱ₖ̆ₖ ʻʻₖ β)) (R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ)) := sorry
/-- ✱96·25 `⊢ :. R ∈ 1 → Cls . xBR . xR_✱y : yR_✱z . ∨ . zR_✱y : ⊃ . xR_✱z` -/
theorem q96_25 [Reducibility S] (R : Sym V (.rel k k)) (x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x 𝐁ₖ R)) (symHolds x R✱ₖ y))
      (.or (symHolds y R✱ₖ z) (symHolds z R✱ₖ y))) (symHolds x R✱ₖ z)) := sorry
/-- ẑ(xR_✱z) is a hereditary class (✱90·163), for any x: with xR_✱y and yR_✱z under H, xR_✱z under H. -/
theorem qpostTrans [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y z : Sym V k}
    (h1 : QThm S (imp H (symHolds x R✱ₖ y))) (h2 : QThm S (imp H (symHolds y R✱ₖ z))) :
    QThm S (imp H (symHolds x R✱ₖ z)) :=
  qsyl (qancTake (μ := symRelCls R✱ₖ x) h2 (qherMake fun _ _ => qsyl (qancStep (qsyl (qsyl (QL.t3_27 _ _)
      (QL.t3_26 _ _)) (qiffMp (qmemRelata R✱ₖ x _))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qiffMpr (qmemRelata R✱ₖ x
        _)))
    (qsyl h1 (qiffMpr (qmemRelata R✱ₖ x y)))) (qiffMp (qmemRelata R✱ₖ x z))
/-- ✱96·3 `⊢ : xR_✱y . ⊃ . R⃖_✱'y ⊂ R⃖_✱'x` [✱90·17] -/
theorem q96_3 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (symHolds x R✱ₖ y) (symDesc (R✱ₖ⃖ₖ ʻₖ y) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => α ⊂ₖ β)) :=
  qmprIff (q10_11_21 fun _ => qded (qsyl (qpostTrans (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qiffMp (qmemRelata R✱ₖ y _))))
      (qiffMpr (qmemRelata R✱ₖ x _))))
    ((qrelRelata R✱ₖ).at2Under (qrelRelata R✱ₖ) (qholdsRight x _ y) (qholdsLeft x _ y) (G := fun α β => α ⊂ₖ β)
      (fun _ => qextSubL _) fun _ => qextSubR _)
/-- ✱96·301 `⊢ : xR_✱y . ⊃ . R⃗_✱'x ⊂ R⃗_✱'y` [✱90·17] -/
theorem q96_301 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (symHolds x R✱ₖ y) (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ y) fun β => α ⊂ₖ β)) := sorry
/-- ✱96·302 `⊢ :. R ∈ Cls → 1 . xR_✱y . xR_✱z . ⊃ : yR_✱z . ∨ . zR_✱y` [✱92·311] -/
theorem q96_302 [Reducibility S] (R : Sym V (.rel k k)) (x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y)) (symHolds x R✱ₖ z))
      (.or (symHolds y R✱ₖ z) (symHolds z R✱ₖ y))) := sorry
/-- ✱96·303 `⊢ :. R ∈ Cls → 1 . xR_✱y . xR_✱z . y ≠ z . ⊃ : yR_poz . ∨ . zR_poy` [✱96·302 . ✱91·542] -/
theorem q96_303 [Reducibility S] (R : Sym V (.rel k k)) (x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y)) (symHolds x R✱ₖ z)) (y ≠ₖ z))
      (.or (symHolds y R₍ₚₒ₎ₖ z) (symHolds z R₍ₚₒ₎ₖ y))) := sorry
/-- ✱96·31 `⊢ : R ∈ Cls → 1 . xR_✱y . ⊃ . R⃖_✱'x ⊂ R⃗_✱'y ∪ R⃖_✱'y` [✱96·302] The print numbers it ✱95·31 (p. 644), a
    slip that the second edition corrects. -/
theorem q96_31 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc
      (R✱ₖ⃗ₖ ʻₖ y) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ y) fun γ => α ⊂ₖ β ∪ₖ γ)) := sorry
/-- ✱96·311 `⊢ : R ∈ 1 → Cls . xR_✱y . ⊃ . R⃗_✱'y ⊂ R⃗_✱'x ∪ R⃖_✱'x` [✱92·31] -/
theorem q96_311 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x R✱ₖ y)) (symDesc (R✱ₖ⃗ₖ ʻₖ y) fun α => symDesc
      (R✱ₖ⃗ₖ ʻₖ x) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun γ => α ⊂ₖ β ∪ₖ γ)) := sorry
/-- ✱96·32 `⊢ : R ∈ 1 → 1 . xR_✱y . ⊃ . R⃗_✱'x ∪ R⃖_✱'x = R⃗_✱'y ∪ R⃖_✱'y` -/
theorem q96_32 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y)) (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc
      (R✱ₖ⃖ₖ ʻₖ x) fun β => symDesc (R✱ₖ⃗ₖ ʻₖ y) fun γ => symDesc (R✱ₖ⃖ₖ ʻₖ y) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ)) := sorry

/-! ## ✱96·33 to ✱96·352: many-one relations -/
/-- ✱96·33 `⊢ : R ∈ Cls → 1 . xRx . ⊃ . R⃖_✱'x = ι'x`. Line (2) of the Dem. lacks "Hp", and is false so, in both
    editions. -/
theorem q96_33 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R x)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ x)
      fun β => α =ₖ β)) :=
  have m := QL.t3_26 (S := S) (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R x)
  have h := QL.t3_27 (S := S) (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R x)
  have g := qsyl h (qholdsLeft x R x)
  qmprIff (qsymEqH ((qkfunRelata R✱ₖ).1 x) (qkfunUnit.1 x) fun _ => qiffIn
      (qsyl (qancInd (φ := fun z => z =ₖ x) (Kind.ext_eqL (Arg.isKind _) x) (qsyl (QL.t3_27 _ _) (qiffMp (qmemRelata
        R✱ₖ x _)))
        (fun _ _ => qmanyOut (qweak (qweak m)) (qextGet (G := fun a => symHolds a R _) (qextHoldsL R _)
          (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qweak (qweak h)))
        (qeqSelf (qweak g))) (qiffMpr (qmemUnit _ x)))
      (qsyl (qextPut (G := fun b => symHolds x R✱ₖ b) (qextHoldsR _ x) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ x)))
        (qweak (qancSelf (qfieldLeft h)))) (qiffMpr (qmemRelata R✱ₖ x _))))
    ((qrelRelata R✱ₖ).at2Under qrelIota g g (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _)
      fun _ => Kind.ext_eqR (Arg.isKind _) _)
/-- ✱96·331 `⊢ : R ∈ Cls → 1 . xRy . yRx . ⊃ . R⃖_✱'x = ι'x ∪ ι'y`. "This process of proof can obviously be extended to
    any finite cycle of terms" (p. 645). -/
theorem q96_331 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R y)) (symHolds y R x)) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)) := sorry
/-- ✱96·34 `⊢ : R ∈ Cls → 1 . ⊃ . R̆_po''ẑ(zR_poz) ⊂ ẑ(zR_poz)` -/
theorem q96_34 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R₍ₚₒ₎ₖ̆ₖ ʻʻₖ (fun z => symHolds z R₍ₚₒ₎ₖ z : Sym V (.cls k)) ⊂ₖ fun z =>
      symHolds z R₍ₚₒ₎ₖ z)) := sorry
/-- ✱96·341 `⊢ : R ∈ Cls → 1 . ⊃ . R̆_po''I_R'x ⊂ I_R'x` -/
theorem q96_341 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R₍ₚₒ₎ₖ̆ₖ ʻʻₖ 𝐈₍R₎ʻx ⊂ₖ 𝐈₍R₎ʻx)) := sorry
/-- ✱96·342 `⊢ : R ∈ Cls → 1 . ⊃ . R̆_✱''I_R'x ⊂ I_R'x` [✱96·341 . ✱91·71] -/
theorem q96_342 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R✱ₖ̆ₖ ʻʻₖ 𝐈₍R₎ʻx ⊂ₖ 𝐈₍R₎ʻx)) := sorry
/-- ✱96·35 `⊢ :. R ∈ Cls → 1 . ⊃ : ∼(wR_pow) . zR_pow . ⊃ . ∼(zR_poz)` [✱96·34 . Transp] -/
theorem q96_35 [Reducibility S] (R : Sym V (.rel k k)) (w z : Sym V k) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (imp (QF.and (.neg (symHolds w R₍ₚₒ₎ₖ w)) (symHolds z R₍ₚₒ₎ₖ w))
      (.neg (symHolds z R₍ₚₒ₎ₖ z)))) := sorry
/-- ✱96·351 `⊢ : R ∈ Cls → 1 . ⊃ . R_po''J_R'x ∩ R⃖_✱'x ⊂ J_R'x`. x has the premise that some φ! gives it, which PM does
    not print. -/
theorem q96_351 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => (R₍ₚₒ₎ₖ ʻʻₖ 𝐉₍R₎ʻx) ∩ₖ α ⊂ₖ 𝐉₍R₎ʻx)) := sorry
/-- ✱96·352 `⊢ : R ∈ Cls → 1 . ⊃ . R_✱''J_R'x ∩ R⃖_✱'x ⊂ J_R'x` [✱91·543 . ✱96·351] x has the premise that some φ! gives
    it, which PM does not print. -/
theorem q96_352 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => (R✱ₖ ʻʻₖ 𝐉₍R₎ʻx) ∩ₖ α ⊂ₖ 𝐉₍R₎ʻx)) := sorry

/-! ## ✱96·4 to ✱96·442: two terms with one successor -/
/-- ✱96·4 `⊢ : R ∈ Cls → 1 . S, T ∈ Pot'R . ySy . yTz . ⊃ . zSz` -/
theorem q96_4 [Reducibility S] (R : Sym V (.rel k k)) (T U : Sym V (.rel k k)) (y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPot R fun lam => T ∈ₖ lam))
      (symPot R fun lam => U ∈ₖ lam)) (symHolds y T y)) (symHolds y U z)) (symHolds z T z)) := sorry
/-- ✱96·401 `⊢ : R ∈ Cls → 1 . S, T ∈ Pot'R . ySy . yTz . yRw . zRw . ⊃ . wSw . wTw` -/
theorem q96_401 [Reducibility S] (R : Sym V (.rel k k)) (T U : Sym V (.rel k k)) (w y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (symPot R fun lam => T ∈ₖ lam)) (symPot R fun lam => U ∈ₖ lam)) (symHolds y T y)) (symHolds y U z))
      (symHolds y R w)) (symHolds z R w)) (QF.and (symHolds w T w) (symHolds w U w))) := sorry
/-- ✱96·402 `⊢ : R ∈ Cls → 1 . T ∈ Pot'R . yRy . yTz . yRw . zRw . ⊃ . y = w . y = z` -/
theorem q96_402 [Reducibility S] (R : Sym V (.rel k k)) (U : Sym V (.rel k k)) (w y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPot R fun lam => U ∈ₖ lam))
      (symHolds y R y)) (symHolds y U z)) (symHolds y R w)) (symHolds z R w)) (QF.and (y =ₖ w) (y =ₖ z))) := sorry
/-- ✱96·403 `⊢ : R ∈ Cls → 1 . S, T ∈ Pot'R . yS | Ry . yTz . yRw . zRw . ⊃ . wSy . wSz . y = z` -/
theorem q96_403 [Reducibility S] (R : Sym V (.rel k k)) (T U : Sym V (.rel k k)) (w y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (symPot R fun lam => T ∈ₖ lam)) (symPot R fun lam => U ∈ₖ lam)) (symHolds y (T ❘ₖ R) y))
      (symHolds y U z)) (symHolds y R w)) (symHolds z R w)) (QF.and (QF.and (symHolds w T y) (symHolds w T z))
      (y =ₖ z))) := sorry
/-- ✱96·41 `⊢ : R ∈ Cls → 1 . S, T ∈ Pot'R . ySy . yTz . yRw . zRw . ⊃ . y = z` -/
theorem q96_41 [Reducibility S] (R : Sym V (.rel k k)) (T U : Sym V (.rel k k)) (w y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (symPot R fun lam => T ∈ₖ lam)) (symPot R fun lam => U ∈ₖ lam)) (symHolds y T y)) (symHolds y U z))
      (symHolds y R w)) (symHolds z R w)) (y =ₖ z)) := sorry
/-- ✱96·42 `⊢ : R ∈ Cls → 1 . yRw . zRw . yR_poz . ⊃ . zR_poz` -/
theorem q96_42 [Reducibility S] (R : Sym V (.rel k k)) (w y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds y R w)) (symHolds z R w))
      (symHolds y R₍ₚₒ₎ₖ z)) (symHolds z R₍ₚₒ₎ₖ z)) := sorry
/-- ✱96·421 `⊢ :. R ∈ Cls → 1 . y, z ∈ R⃖_✱'x . yRw . zRw . y ≠ z . ⊃ : yR_poy . ∨ . zR_poz` -/
theorem q96_421 [Reducibility S] (R : Sym V (.rel k k)) (w x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => y ∈ₖ α)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => z ∈ₖ α)) (symHolds y R w)) (symHolds z R w)) (y ≠ₖ z))
      (.or (symHolds y R₍ₚₒ₎ₖ y) (symHolds z R₍ₚₒ₎ₖ z))) := sorry
/-- ✱96·431 `⊢ : R ∈ Cls → 1 . y ∈ J_R'x . z ∈ I_R'x . ⊃ . yR_poz` -/
theorem q96_431 [Reducibility S] (R : Sym V (.rel k k)) (x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ 𝐉₍R₎ʻx)) (z ∈ₖ 𝐈₍R₎ʻx)) (symHolds y R₍ₚₒ₎ₖ z)) := sorry
/-- ✱96·432 `⊢ : R ∈ Cls → 1 . y, z ∈ I_R'x . yRw . zRw . ⊃ . y = z` -/
theorem q96_432 [Reducibility S] (R : Sym V (.rel k k)) (w x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ 𝐈₍R₎ʻx)) (z ∈ₖ 𝐈₍R₎ʻx))
      (symHolds y R w)) (symHolds z R w)) (y =ₖ z)) := sorry
/-- ✱96·44 `⊢ :. R ∈ Cls → 1 . y, z ∈ R⃖_✱'x . yRw . zRw . y ≠ z . ⊃ : y ∈ I_R'x . ∨ . z ∈ I_R'x` [✱96·421·1] -/
theorem q96_44 [Reducibility S] (R : Sym V (.rel k k)) (w x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => y ∈ₖ α)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => z ∈ₖ α)) (symHolds y R w)) (symHolds z R w)) (y ≠ₖ z))
      (.or (y ∈ₖ 𝐈₍R₎ʻx) (z ∈ₖ 𝐈₍R₎ʻx))) := sorry
/-- ✱96·441 `⊢ :. R ∈ Cls → 1 . y, z ∈ R⃖_✱'x . yRw . zRw . y ≠ z . ⊃ : w ∈ I_R'x : y ∈ J_R'x . z ∈ I_R'x . ∨ . y ∈
    I_R'x . z ∈ J_R'x` -/
theorem q96_441 [Reducibility S] (R : Sym V (.rel k k)) (w x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => y ∈ₖ α)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => z ∈ₖ α)) (symHolds y R w)) (symHolds z R w)) (y ≠ₖ z))
      (QF.and (w ∈ₖ 𝐈₍R₎ʻx) (.or (QF.and (y ∈ₖ 𝐉₍R₎ʻx) (z ∈ₖ 𝐈₍R₎ʻx)) (QF.and (y ∈ₖ 𝐈₍R₎ʻx) (z ∈ₖ 𝐉₍R₎ʻx))))) := sorry
/-- ✱96·442 `⊢ : R ∈ Cls → 1 . y, z ∈ J_R'x . yRw . zRw . ⊃ . y = z` [✱96·44 . Transp] -/
theorem q96_442 [Reducibility S] (R : Sym V (.rel k k)) (w x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ 𝐉₍R₎ʻx)) (z ∈ₖ 𝐉₍R₎ʻx))
      (symHolds y R w)) (symHolds z R w)) (y =ₖ z)) := sorry

/-! ## ✱96·45 to ✱96·475: the last term of J_R'x -/
/-- ✱96·45 `⊢ : R ∈ Cls → 1 . ⊃ . (J_R'x) ↿ R, (I_R'x) ↿ R ∈ 1 → 1` [✱96·442·432] "The following proposition (✱96·45) is
    important" (p. 648). -/
theorem q96_45 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and (𝐉₍R₎ʻx ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (𝐈₍R₎ʻx ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) := sorry
/-- ✱96·451 `⊢ :. R ∈ Cls → 1 : J_R'x = Λ . ∨ . I_R'x = Λ : ⊃ . (R⃖_✱'x) ↿ R ∈ 1 → 1` [✱96·45·102] x has the premise
    that some φ! gives it, which PM does not print. -/
theorem q96_451 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (.or (𝐉₍R₎ʻx =ₖ Λₖ) (𝐈₍R₎ʻx =ₖ Λₖ))) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := sorry
/-- ✱96·452 `⊢ :. R ∈ Cls → 1 . ⊃ : ∃!J_R'x . ≡ . x ∈ J_R'x` -/
theorem q96_452 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (∃!ₖ (𝐉₍R₎ʻx)) (x ∈ₖ 𝐉₍R₎ʻx))) := sorry
/-- ✱96·453 `⊢ :. R ∈ Cls → 1 : xR_pox . ∨ . (R⃖_✱'x) ↿ R_po ⪽ J : ⊃ . (R⃖_✱'x) ↿ R ∈ 1 → 1`. J is diversity. -/
theorem q96_453 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (.or (symHolds x R₍ₚₒ₎ₖ x) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ
      R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ))) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := sorry
/-- ✱96·46 `⊢ : R ∈ Cls → 1 . y, y' ∈ J_R'x . R̆'y, R̆'y' ∈ I_R'x . ⊃ . y = y'` -/
theorem q96_46 [Reducibility S] (R : Sym V (.rel k k)) (x y y' : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ 𝐉₍R₎ʻx)) (y' ∈ₖ 𝐉₍R₎ʻx))
      (symDesc (R̆ₖ ʻₖ y) fun v => v ∈ₖ 𝐈₍R₎ʻx)) (symDesc (R̆ₖ ʻₖ y') fun v => v ∈ₖ 𝐈₍R₎ʻx)) (y =ₖ y')) := sorry
/-- ✱96·461 `⊢ : R ∈ Cls → 1 . y ∈ J_R'x . R̆'y ∈ I_R'x . ⊃ . y = max_R'J_R'x` -/
theorem q96_461 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ 𝐉₍R₎ʻx)) (symDesc (R̆ₖ ʻₖ y) fun v => v ∈ₖ 𝐈₍R₎ʻx))
      (symDesc (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx) fun v => y =ₖ v)) := sorry
/-- ✱96·462 `⊢ : R ∈ Cls → 1 . y ∈ J_R'x . z ∈ I_R'x . yRw . zRw . ⊃ . y = max_R'J_R'x . w = R̆'max_R'J_R'x . z =
    {(I_R'x) ↿ R}'R̆'max_R'J_R'x` -/
theorem q96_462 [Reducibility S] (R : Sym V (.rel k k)) (w x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ 𝐉₍R₎ʻx)) (z ∈ₖ 𝐈₍R₎ʻx))
      (symHolds y R w)) (symHolds z R w)) (QF.and (QF.and (symDesc (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx) fun v => y =ₖ v)
      (symDesc (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)) fun v => w =ₖ v))
      (symDesc (symFnVia (𝐈₍R₎ʻx ↿ₖ R) (fun v => v) (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)))
      fun v => z =ₖ v))) := sorry
/-- ✱96·47 `⊢ :. R ∈ Cls → 1 . y, z ∈ R⃖_✱'x . yRw . zRw . y ≠ z . ⊃ : w = R̆'max_R'J_R'x : y = max_R'J_R'x . z =
    {(I_R'x) ↿ R}'R̆'max_R'J_R'x . ∨ . z = max_R'J_R'x . y = {(I_R'x) ↿ R}'R̆'max_R'J_R'x` [✱96·441·462] -/
theorem q96_47 [Reducibility S] (R : Sym V (.rel k k)) (w x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => y ∈ₖ α)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => z ∈ₖ α)) (symHolds y R w)) (symHolds z R w)) (y ≠ₖ z))
      (QF.and (symDesc (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)) fun v => w =ₖ v)
      (.or (QF.and (symDesc (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx) fun v => y =ₖ v) (symDesc (symFnVia (𝐈₍R₎ʻx ↿ₖ R) (fun v => v)
      (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx))) fun v => z =ₖ v)) (QF.and (symDesc (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)
      fun v => z =ₖ v) (symDesc (symFnVia (𝐈₍R₎ʻx ↿ₖ R) (fun v => v) (symFnVia R̆ₖ (fun v => v)
      (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx))) fun v => y =ₖ v))))) := sorry
/-- Without a number, after ✱96·47: `⊢ : R ∈ Cls → 1 . ∃!J_R'x . ∃!I_R'x . ⊃ . (∃y, z, w) . y, z ∈ R⃖_✱'x . yRw . zRw .
    y ≠ z`. "We still have to prove" it. "This is effected in the following propositions", ✱96·472 to ✱96·474. -/
theorem q96_47_a [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (∃!ₖ (𝐉₍R₎ʻx))) (∃!ₖ (𝐈₍R₎ʻx)))
      (symEx fun y => symEx fun z => symEx fun w => QF.and
      (QF.and (QF.and (QF.and (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => y ∈ₖ α) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => z ∈ₖ α))
      (symHolds y R w)) (symHolds z R w)) (y ≠ₖ z))) := sorry
/-- Without a number, after ✱96·47: `⊢ : R ∈ Cls → 1 . ∃!J_R'x . ∃!I_R'x . ⊃ . (∃y, z, w) . y ∈ J_R'x . z ∈ I_R'x . yRw
    . zRw`. It "comes to the same thing" as the formula before it, "because of ✱96·441". -/
theorem q96_47_b [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (∃!ₖ (𝐉₍R₎ʻx))) (∃!ₖ (𝐈₍R₎ʻx)))
      (symEx fun y => symEx fun z => symEx fun w => QF.and (QF.and (QF.and (y ∈ₖ 𝐉₍R₎ʻx) (z ∈ₖ 𝐈₍R₎ʻx))
      (symHolds y R w)) (symHolds z R w))) := sorry
/-- ✱96·472 `⊢ : R ∈ Cls → 1 . ∃!J_R'x . ∃!I_R'x . ⊃ . (∃y) . y ∈ J_R'x . R̆'y ∈ I_R'x` -/
theorem q96_472 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (∃!ₖ (𝐉₍R₎ʻx))) (∃!ₖ (𝐈₍R₎ʻx))) (symEx fun y => QF.and
      (y ∈ₖ 𝐉₍R₎ʻx) (symDesc (R̆ₖ ʻₖ y) fun v => v ∈ₖ 𝐈₍R₎ʻx))) := sorry
/-- ✱96·473 `⊢ : R ∈ Cls → 1 . ∃!J_R'x . ∃!I_R'x . ⊃ . E!max_R'J_R'x . E!R̆'max_R'J_R'x` [✱96·461·472] -/
theorem q96_473 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (∃!ₖ (𝐉₍R₎ʻx))) (∃!ₖ (𝐈₍R₎ʻx)))
      (QF.and (symE (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)) (symE (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx))))) := sorry
/-- ✱96·474 `⊢ : R ∈ Cls → 1 . w = R̆'max_R'J_R'x . ⊃ . E!{(I_R'x) ↿ R}'w . E!max_R'J_R'x . {(J_R'x) ↿ R}'w =
    max_R'J_R'x` -/
theorem q96_474 [Reducibility S] (R : Sym V (.rel k k)) (w x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx))
      fun v => w =ₖ v)) (QF.and (QF.and (symE ((𝐈₍R₎ʻx ↿ₖ R) ʻₖ w)) (symE (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)))
      (symDesc (((𝐉₍R₎ʻx ↿ₖ R)) ʻₖ w) fun u => symDesc (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx) fun v => u =ₖ v))) := sorry
/-- ✱96·475 `⊢ :. R ∈ Cls → 1 . ⊃ : E!R̆'max_R'J_R'x . ≡ . ∃!J_R'x . ∃!I_R'x` [✱96·473·474] "This proposition and
    ✱96·45·47 embody the main results of this number" (p. 651). -/
theorem q96_475 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (symE (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)))
      (QF.and (∃!ₖ (𝐉₍R₎ʻx)) (∃!ₖ (𝐈₍R₎ʻx))))) := sorry

/-! ## ✱96·48 to ✱96·52: one-one relations -/
/-- ✱96·48 `⊢ :. R ∈ Cls → 1 . S = (R⃖_✱'x) ↿ R . w ∈ R⃖_po'x . ⊃ : ∼(w = R̆'max_R'J_R'x) . ≡ . S⃗'w ∈ 1 : w =
    R̆'max_R'J_R'x . ≡ . S⃗'w ∈ 2`. "we write ∼(w = R̆'max_R'J_R'x) rather than w ≠ R̆'max_R'J_R'x, because the latter
    implies the existence of R̆'max_R'J_R'x" (p. 651). -/
theorem q96_48 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) (w x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => T =ₖ α ↿ₖ R))
      (symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun α => w ∈ₖ α))
      (QF.and (iff (.neg (symDesc (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)) fun v => w =ₖ v))
      (symDesc (T⃗ₖ ʻₖ w) fun α => α ∈ₖ 𝟏ₖ)) (iff (symDesc (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx))
      fun v => w =ₖ v) (symDesc (T⃗ₖ ʻₖ w) fun α => α ∈ₖ 𝟐ₖ)))) := sorry
/-- ✱96·49 `⊢ :: R ∈ Cls → 1 . x ∈ D'R . ⊃ :. (R⃖_✱'x) ↿ R ∈ 1 → 1 . ≡ : I_R'x = Λ . ∨ . J_R'x = Λ`. The second edition
    has it without x ∈ D'R. -/
theorem q96_49 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α))
      (iff (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (.or (𝐈₍R₎ʻx =ₖ Λₖ) (𝐉₍R₎ʻx =ₖ Λₖ)))) := sorry
/-- ✱96·491 `⊢ :. R ∈ 1 → 1 . ⊃ : I_R'x = Λ . ∨ . J_R'x = Λ` -/
theorem q96_491 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (.or (𝐈₍R₎ʻx =ₖ Λₖ) (𝐉₍R₎ʻx =ₖ Λₖ))) := sorry
/-- ✱96·492 `⊢ :. R ∈ 1 → 1 . x ∈ D'R . ⊃ : ∼(xR_pox) . ≡ . I_R'x = Λ : xR_pox . ≡ . J_R'x = Λ` -/
theorem q96_492 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α))
      (QF.and (iff (.neg (symHolds x R₍ₚₒ₎ₖ x)) (𝐈₍R₎ʻx =ₖ Λₖ)) (iff (symHolds x R₍ₚₒ₎ₖ x) (𝐉₍R₎ʻx =ₖ Λₖ)))) := sorry
/-- Without a number, after ✱96·492: `⊢ : R ∈ Cls → 1 . ∃!J_R'x . ∃!I_R'x . ⊃ . I_R'x ∩ R̆''J_R'x ∈ 1 . J_R'x ∩ R''I_R'x
    ∈ 1`. The words before it: "not being needed in the sequel, are merely stated" (p. 652). -/
theorem q96_492_a [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (∃!ₖ (𝐉₍R₎ʻx))) (∃!ₖ (𝐈₍R₎ʻx)))
      (QF.and (𝐈₍R₎ʻx ∩ₖ (R̆ₖ ʻʻₖ 𝐉₍R₎ʻx) ∈ₖ 𝟏ₖ) (𝐉₍R₎ʻx ∩ₖ (R ʻʻₖ 𝐈₍R₎ʻx) ∈ₖ 𝟏ₖ))) := sorry
/-- Without a number, after ✱96·492: `⊢ : R ∈ Cls → 1 . ⊃ . (∃S) . S ∈ Pot'R . (I_R'x) ↿ I ⪽ S`. The print has (I_R'x) ↿
    R_po for (I_R'x) ↿ I, and is false so, as for a cycle of two terms: `check_star96_492_b_as_printed`. The second
    edition strikes the line out (p. 621). The mended form is ours; the Summary says it in words (p. 637). -/
theorem q96_492_b [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symEx fun T => QF.and (symPot R fun lam => T ∈ₖ lam) (𝐈₍R₎ʻx ↿ₖ 𝐈ₖ ⪽ₖ T))) := sorry
/-- Without a number, after ✱96·492: `⊢ : R ∈ Cls → 1 . J_R'x = Λ . ⊃ . (R⃖_✱'x) ↿ I ∈ Pot'{(R⃖_✱'x) ↿ R}`. The words
    before it: "not being needed in the sequel, are merely stated" (p. 652). x has the premise that some φ! gives it,
    which PM does not print. -/
theorem q96_492_c [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (𝐉₍R₎ʻx =ₖ Λₖ)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun β => symPot (β ↿ₖ R) fun lam => α ↿ₖ 𝐈ₖ ∈ₖ lam)) := sorry
/-- ✱96·5 `⊢ : R ∈ 1 → 1 . x ∈ D'R . ⊃ . R⃗_po'R̆'x = R⃗_✱'x = R⃗_po'x ∪ ι'x` -/
theorem q96_5 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α))
      (QF.and (symDesc (symFnVia R₍ₚₒ₎ₖ⃗ₖ (fun v => v) (R̆ₖ ʻₖ x)) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ x)
      fun β => α =ₖ β) (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃗ₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ x)
      fun γ => α =ₖ β ∪ₖ γ))) := sorry
/-- ✱96·501 `⊢ : R ∈ 1 → 1 . x ∈ ᗡ'R . ⊃ . R⃖_po'R'x = R⃖_✱'x = R⃖_po'x ∪ ι'x` -/
theorem q96_501 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun α => x ∈ₖ α))
      (QF.and (symDesc (symFnVia R₍ₚₒ₎ₖ⃖ₖ (fun v => v) (R ʻₖ x)) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun β => α =ₖ β) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ x)
      fun γ => α =ₖ β ∪ₖ γ))) := sorry
/-- ✱96·502 `⊢ : R ∈ 1 → Cls . xRy . ⊃ . R⃗_✱'y = R⃗_✱'x ∪ ι'y` -/
theorem q96_502 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x R y)) (symDesc (R✱ₖ⃗ₖ ʻₖ y) fun α => symDesc
      (R✱ₖ⃗ₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)) := sorry
/-- ✱96·51 `⊢ : R ∈ 1 → 1 . α ⊂ R̆_✱''B⃗'R . α ⊂ R̆_po''α . ⊃ . α = Λ`. α has the premise that some φ! gives it, which
    PM does not print. -/
theorem q96_51 [Reducibility S] (R : Sym V (.rel k k)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ β))
      (α ⊂ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α)) (α =ₖ Λₖ)) := sorry
/-- ✱96·52 `⊢ : R ∈ 1 → 1 . α ⊂ R̆_✱''B⃗'R . ∃!α . ⊃ . ∃!min⃗(R_po)'α`. "The proposition is used in ✱122·23" (p. 653).
    -/
theorem q96_52 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ β)) (∃!ₖ α))
      (symDesc (((𝐦𝐢𝐧ₖ R₍ₚₒ₎ₖ)⃗ₖ) ʻₖ α) fun β => ∃!ₖ β)) := sorry

/-! ## The printed form of the second proposition after ✱96·492 -/
/-- The second of the three propositions after ✱96·492 as the print of 1910 has it (p. 652): `⊢ : R ∈ Cls → 1 . ⊃ . (∃S)
    . S ∈ Pot'R . (I_R'x) ↿ R_po ⪽ S`. -/
@[reducible] def QF.printed96_492_b (R : Sym V (.rel k k)) (x : Sym V k) : QF V :=
  imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symEx fun T => QF.and (symPot R fun lam => T ∈ₖ lam) (𝐈₍R₎ʻx ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ T))
/-- xR_poy under H, from P ∈ Pot'R and xPy under H. -/
theorem qrpoHas [Reducibility S] {H : QF V} {R P : Sym V (.rel k k)} {x y : Sym V k}
    (h : QThm S (imp H (symPot R fun lam => P ∈ₖ lam))) (h' : QThm S (imp H (symHolds x P y))) :
    QThm S (imp H (symHolds x R₍ₚₒ₎ₖ y)) :=
  qsyl (qexIn (G := fun P => QF.and (symPot R fun lam => P ∈ₖ lam) (symHolds x P y))
    (Kind.ext_and (qextMemDesc _) (qextHoldsAny x y)) (qsyl h' (qholdsGivenM x P y)) (qcomp h h')) (qiffMpr (qrpoAt R
      x y))
/-- The printed form of the second proposition after ✱96·492 is refuted by the relation that exchanges two things x and
    y. -/
theorem refute96_492_b [Reducibility S] {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
    (hne : QThm S (y ≠ₖ x)) : QThm S (.neg (QF.printed96_492_b (symSwap x y) x)) :=
  let R := symSwap x y
  have g : QThm S (symGiven R) := qgivenRUnion _ _
  have w := qswapHolds hx hy
  have p := q91_351 (S := S) g
  have two := QThm.mp w.1 (qprodIn (P := R) (Q := R) (QL.t2_08 _) (qput w.2))
  have a := QThm.mp p (qrpoHas (QL.t2_08 _) (qput w.1))
  have b := QThm.mp (QThm.mp p (q91_282 R R)) (qrpoHas (QL.t2_08 _) (qput two))
  have i := QThm.mp (qandI (QThm.mp w.1 (qancSelf (qfieldLeft (QL.t2_08 _)))) b) (qiffMpr (q96_1 R x x))
  have m := QThm.mp hx (qswapMany (H := symGiven x) hne)
  qrefuteImp m (qsyl (QL.t2_08 _) (qexOut (C := y =ₖ x) (QL.t2_08 _) fun _ =>
    have s := fun {b : Sym V k} (h : QThm S (symHolds x R₍ₚₒ₎ₖ b)) => qrSubTake (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qput (QThm.mp (qandI i h) (qiffMpr (qsym35_1 𝐈₍R₎ʻx R₍ₚₒ₎ₖ x b))))
    qmanyOut (qtsInd (φ := fun T => T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (qextMem _) (qpotOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
      (fun τ => qsyl (qcomp (QL.t3_27 _ _) (qput m)) (q71_251 (Arg.app (.rel k k) τ) R)) (qput m)) (s a) (s b))) hne
/-- It is false as printed: with R = x ↓ y ⊍ y ↓ x for two things, I_R'x holds both, R_po holds between any two of them,
    and a power of R relates x to one thing only. The things are here classes of classes, x being Λ and y V. -/
theorem check_star96_492_b_as_printed [Reducibility S] :
    QThm S (.neg (QF.printed96_492_b (symSwap (Λₖ : Sym V (.cls (.cls k))) 𝐕ₖ) Λₖ)) :=
  refute96_492_b qgivenNull qgivenUniv qunivNotNull
end PM

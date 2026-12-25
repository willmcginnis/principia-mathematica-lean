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

  All 82 and the five without a number are proved here. PM's S is `T` in Lean, where S names the system, and where S
  and T both occur PM's T is `U`.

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
  In each the proposition implies, for some values of the other letters, that some φ! gives the letter; the other 67
  ask no such thing of their letters. Without the premises on any of its letters none of the 20 is a theorem for every
  Lean function in their place (the counter-models at the end, one for each of the 23 letters). For relations between
  terms and classes of terms each of the premises is a theorem; three such cases are in `check_star96_terms`.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In D'{(R⃖_✱'x) ↿ R}, R̆'max_R'J_R'x and {(I_R'x) ↿ R}'R̆'max_R'J_R'x each inner
  description has the scope of ✱30·02 (`QF.symFnVia`), and the last holds two, one in the other.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. The print numbers ✱96·31 as ✱95·31, and so does the transcription, which loses a ∼
  in the Dem. of ✱96·25 and has one too many in that of ✱96·51. The second of the propositions after ✱96·492 is false in
  the print (`check_star96_492_b_as_printed`), and the second edition strikes it out; the mended form is ours. No number
  is false.
  Every line of the Dem.s was also read, once, for a line that is false or needs a hypothesis that is not printed.
  Line (2) of the Dem. of ✱96·33 lacks "Hp", and beside it none was found. No program tried the lines.

  What each proof has in common with PM's Dem. or hint, and where it departs, is recorded in
  `data/star96_ledger.json`, with a row for each, and the principal changes are in its docstring too.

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
/-- ✱96·1 `⊢ : z ∈ I_R'x . ≡ . xR_✱z . zR_poz` [✱20·3 . ✱32·181 . (✱96·01)] The class of the definition. -/
theorem q96_1 [Reducibility S] (R : Sym V (.rel k k)) (x z : Sym V k) :
    QThm S (iff (z ∈ₖ 𝐈₍R₎ʻx) (QF.and (symHolds x R✱ₖ z) (symHolds z R₍ₚₒ₎ₖ z))) :=
  qiffTrans (qsymMem (qextIR R x) (qdescOut _ fun _ => qmemGiven z _)) (qiffOfBoth
    (qpostGiven R x fun α => z ∈ₖ α ∩ₖ fun z => symHolds z R₍ₚₒ₎ₖ z) (qsyl (QL.t3_26 _ _) (qholdsLeft _ _ _))
      (qimpIffTransR (qpostUnder R (QL.t2_08 _) (G := fun α => z ∈ₖ α ∩ₖ fun z => symHolds z R₍ₚₒ₎ₖ z)
        ((qmapMeetL _).ext (qextMemCls z))) (qiffTrans (qsym22_33 _ _ z) (qandIffCongr (qmemRelata R✱ₖ x z)
          (qsymMem (ψ := fun z => symHolds z R₍ₚₒ₎ₖ z) (qextLoop _) (qholdsLeft _ _ _))))))
/-- ✱96·101 `⊢ : z ∈ J_R'x . ≡ . xR_✱z . ∼(zR_poz)` [✱96·1 . ✱22·93 . (✱96·02)] The class of the definition. -/
theorem q96_101 [Reducibility S] (R : Sym V (.rel k k)) (x z : Sym V k) :
    QThm S (iff (z ∈ₖ 𝐉₍R₎ʻx) (QF.and (symHolds x R✱ₖ z) (.neg (symHolds z R₍ₚₒ₎ₖ z)))) :=
  qiffTrans (qsymMem (qextJR R x) (qdescOut _ fun _ => qmemGiven z _)) (qiffOfBoth
    (qpostGiven R x fun α => z ∈ₖ α −ₖ 𝐈₍R₎ʻx) (qsyl (QL.t3_26 _ _) (qholdsLeft _ _ _))
      (qimpIffTransR (qpostUnder R (QL.t2_08 _) (G := fun α => z ∈ₖ α −ₖ 𝐈₍R₎ʻx) ((qmapDiffL _).ext (qextMemCls z)))
        (qiffTrans (qsym22_32 _ _ z) (qiffTrans (qandCongrL _ (qmemRelata R✱ₖ x z)) (QThm.mp (qnegUnder (qimpIffTransL
          (q96_1 R x z) (qiffIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (QL.t2_08 _)))) (qiffMp (QL.t5_32 _ _ _)))))))
/-- ✱96·102 `⊢ . R⃖_✱'x = J_R'x ∪ I_R'x . J_R'x ∩ I_R'x = Λ` [✱24·41·21 . (✱96·01·02)] The hint. At values, by
    ✱96·1·101. x has the premise that some φ! gives it, which PM does not print (`not_qthm_star96_102_without_given`).
    -/
theorem q96_102 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α =ₖ 𝐉₍R₎ʻx ∪ₖ 𝐈₍R₎ʻx) (𝐉₍R₎ʻx ∩ₖ 𝐈₍R₎ʻx =ₖ Λₖ)) :=
  qandI
    (QThm.mp (qsymEqI ((qkfunRelata R✱ₖ).1 x) (qgivenUnion 𝐉₍R₎ʻx 𝐈₍R₎ʻx) fun _ => qiffTrans (qmemRelata R✱ₖ x _)
        (qiffTrans (qiffTrans (QL.t4_42 _ (symHolds _ R₍ₚₒ₎ₖ _)) (QL.t4_31 _ _))
          (qiffTrans (qorCongr (qiffSymm (q96_101 R x _)) (qiffSymm (q96_1 R x _))) (qiffSymm (qsym22_34 _ _ _)))))
      (qiffMpr (((qrelRelata R✱ₖ).is hx).at (Kind.ext_eqL (Arg.isKind _) _))))
    (QThm.mp (q10_11 fun _ => qrefute (qsyl (QL.t3_27 _ _) (qsyl (qiffMp (q96_1 R x _)) (QL.t3_27 _ _)))
      (qweak (qsyl (qiffMp (q96_101 R x _)) (QL.t3_27 _ _)))) (qiffMpr (qsym24_39 _ _)))
/-- ✱96·103 `⊢ . (J_R'x) ↿ R_po ⪽ J`. PM's Dem., by ✱96·101. The last J is diversity (✱50·02). -/
theorem q96_103 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) : QThm S (𝐉₍R₎ʻx ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ) :=
  q10_11 fun φ => q10_11 fun θ =>
    have h := qiffMp (qsym35_1 𝐉₍R₎ʻx R₍ₚₒ₎ₖ (Arg.app k φ) (Arg.app k θ))
    qsyl (qrefute (B := symHolds (Arg.app k φ) R₍ₚₒ₎ₖ (Arg.app k φ))
        (qextPut (G := fun b => symHolds (Arg.app k φ) R₍ₚₒ₎ₖ b) (qextHoldsR _ _) (QL.t3_27 _ _)
          (qweak (qsyl h (QL.t3_27 _ _))))
        (qweak (qsyl (qsyl h (QL.t3_26 _ _)) (qsyl (qiffMp (q96_101 R x _)) (QL.t3_27 _ _)))))
      (qiffMpr (q50_11 ((Arg.isKind k).red_p φ) ((Arg.isKind k).red_p θ)))
/-- ✱96·104 `⊢ : I_R'x = Λ . ≡ . (R⃖_✱'x) ↿ R_po ⪽ J . ≡ . J_R'x = R⃖_✱'x`. PM's Dem. The diagonal of (R⃖_✱'x) ↿ R_po is
    read by ✱96·1, for ✱13·196, and the second link by ✱96·102·103. x has the premise that some φ! gives it, which PM
    does not print (`not_qthm_star96_104_without_given`). -/
theorem q96_104 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and (iff (𝐈₍R₎ʻx =ₖ Λₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ))
      (iff (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => 𝐉₍R₎ʻx =ₖ α))) :=
  let A := symRelCls R✱ₖ x
  have d := (qrelRelata R✱ₖ).is hx
  have e := (qmapLeftRestriction (S := S) R₍ₚₒ₎ₖ).ext (qextRSubL 𝐉ₖ)
  have u := QThm.mp (QThm.mp (q96_102 R hx) (QL.t3_26 _ _))
    (qiffMp (d.at (Kind.ext_eqL (Arg.isKind _) _)))
  have a : QThm S (imp (𝐈₍R₎ʻx =ₖ Λₖ) (𝐉₍R₎ʻx =ₖ A)) :=
    qsyl (qeqTransUnder (qput u) (qeqTransUnder (qmapUnionR 𝐉₍R₎ʻx _ _)
      (qput (qsym24_24 (Arg.given_of_ext (qextJR R x)))))) ((Arg.isKind _).symm _ _)
  have b : QThm S (imp (𝐉₍R₎ʻx =ₖ A) (A ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ)) :=
    qextGet (G := fun α => α ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ) e (QL.t2_08 _) (qput (q96_103 R x))
  have c : QThm S (imp (A ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ) (𝐈₍R₎ʻx =ₖ Λₖ)) :=
    qsyl (q10_11_21 fun φ =>
      let y := Arg.app k φ
      have g := (Arg.isKind k).red_p (S := S) φ
      have h := qiffMp (q96_1 (S := S) R x y)
      qrefute (qput ((Arg.isKind k).reflX g))
        (qsyl (qrSubTake (QL.t3_26 _ _) (qsyl (qsyl (QL.t3_27 _ _) (qsyl h
          (qandMono (qiffMpr (qmemRelata R✱ₖ x y)) (QL.t2_08 _)))) (qiffMpr (qsym35_1 A R₍ₚₒ₎ₖ y y))))
          (qiffMp (q50_11 g g)))) (qiffMp (qsym24_15 (Arg.given_of_ext (qextIR R x))))
  qandI (qiffTrans (qiffI (qsyl a b) c) (qiffSymm (d.at e)))
    (qiffTrans (d.at e) (qiffTrans (qiffI (qsyl c a) b) (qiffSymm (d.at (Kind.ext_eqR (Arg.isKind _) _)))))
/-- ✱96·11 `⊢ . (α ↿ R)_po ⪽ α ↿ R_po`. PM's Dem. By the first step of R_po, R_po = R | R_✱, and an induction on R_✱
    (✱90·18). PM's induction is ✱91·171 on the powers. -/
theorem q96_11 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S ((α ↿ₖ R)₍ₚₒ₎ₖ ⪽ₖ α ↿ₖ R₍ₚₒ₎ₖ) :=
  let T := α ↿ₖ R
  have s : QThm S (T ⪽ₖ R) :=
    q10_11 fun _ => q10_11 fun _ => qsyl (qiffMp (qsym35_1 α R _ _)) (QL.t3_27 _ _)
  have a := QThm.mp s (q90_18 T R)
  q10_11 fun _ => q10_11 fun _ => qprodOut (qrEqTake (qput (qrpoFirst T)) (QL.t2_08 _)) fun _ =>
    have r := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qsym35_1 α R _ _))
    qsyl (qcomp (qsyl r (QL.t3_26 _ _)) (qrEqTake (qput (qsymEqSymm (qrpoFirst R)))
      (qprodIn (qsyl r (QL.t3_27 _ _)) (qrSubTake (qput a) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))))
      (qiffMpr (qsym35_1 _ _ _ _))
/-- ✱96·111 `⊢ : R̆''α ⊂ α . ⊃ . (α ↿ R)_po = α ↿ R_po`. PM's Dem. By ✱91·511·502 and ✱96·11. α stays α along R_✱ since
    R̆''α ⊂ α (`qherTake`). -/
theorem q96_111 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (R̆ₖ ʻʻₖ α ⊂ₖ α) ((α ↿ₖ R)₍ₚₒ₎ₖ =ₖ α ↿ₖ R₍ₚₒ₎ₖ)) :=
  let T := α ↿ₖ R
  qsymEqRH (qgivenRpo T) (qgivenLimDom _ _) fun φ θ =>
    let x := Arg.app k φ
    let z := Arg.app k θ
    have h := qiffMp (qsym35_1 (S := S) α R₍ₚₒ₎ₖ x z)
    qiffIn (qrSubTake (qput (q96_11 R α)) (QL.t3_27 _ _))
      (qprodOut (qrEqTake (qput (qrpoFirst R)) (qsyl (qsyl (QL.t3_27 _ _) h) (QL.t3_27 _ _))) fun _ =>
        have a := qweak (qsyl (qsyl (QL.t3_27 _ _) h) (QL.t3_26 _ _))
        have r := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
        have c := qweak (QL.t3_26 _ _)
        qsyl (qancInd (φ := fun y => QF.and (y ∈ₖ α) (symHolds x T₍ₚₒ₎ₖ y))
          (Kind.ext_and (qextMem α) (qextHoldsR _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
          (fun _ _ =>
            have i := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
            have m := qsyl i (QL.t3_26 _ _)
            have s := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
            qcomp (qherTake (qweak c) m s) (qrSubTake (qput (q91_511 T)) (qprodIn (qsyl i (QL.t3_27 _ _))
              (qsyl (qcomp m s) (qiffMpr (qsym35_1 α R _ _))))))
          (qcomp (qherTake c a r) (qrSubTake (qput (q91_502 T))
            (qsyl (qcomp a r) (qiffMpr (qsym35_1 α R _ _)))))) (QL.t3_27 _ _))
/-- If xR_✱y under H, then x = y or xR_poy under H. -/
theorem qpostCases [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y : Sym V k}
    (h : QThm S (imp H (symHolds x R✱ₖ y))) : QThm S (imp H (.or (x =ₖ y) (symHolds x R₍ₚₒ₎ₖ y))) :=
  qrJoinOut (qrEqTake (qput (qancRpo R)) h)
    (qsyl (qsyl (qlimL (QL.t3_27 _ _)) (qiffMp (q50_1 x y))) (QL.t2_2 _ _))
    (qsyl (QL.t3_27 _ _) (qorIn _ _))
/-- If under H α is hereditary for R and lies in the field of α ↿ R, then (α ↿ R)_✱ = α ↿ R_✱ under H. -/
theorem qpostRestrict [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {α : Sym V (.cls k)}
    (c : QThm S (imp H (R̆ₖ ʻʻₖ α ⊂ₖ α))) (f : QThm S (imp H (α ⊂ₖ symFldCls (α ↿ₖ R)))) :
    QThm S (imp H ((α ↿ₖ R)✱ₖ =ₖ α ↿ₖ R✱ₖ)) :=
  let T := α ↿ₖ R
  have s : QThm S (T ⪽ₖ R) :=
    q10_11 fun _ => q10_11 fun _ => qsyl (qiffMp (qsym35_1 α R _ _)) (QL.t3_27 _ _)
  have a := QThm.mp s (q90_18 T R)
  have t : QThm S (imp H (symFldCls T ⊂ₖ α)) :=
    q10_11_21 fun _ => qded (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym33_132 T _))) fun _ =>
      qorOut (QL.t3_27 _ _) (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 α R _ _))) (QL.t3_26 _ _))
        (have b := qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 α R _ _))
         qherTake (qweak (qweak (qweak c))) (qsyl b (QL.t3_26 _ _)) (qsyl b (QL.t3_27 _ _))))
  qsymEqRH (qgivenAncestral _) (qgivenLimDom _ _) fun φ θ =>
    let x := Arg.app k φ
    let y := Arg.app k θ
    have h := qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 (S := S) α R✱ₖ x y))
    have m := qsyl h (QL.t3_26 _ _)
    qiffIn (qsyl (qcomp (qsubTake (qweak t) (qancLeft (QL.t3_27 _ _))) (qrSubTake (qput a) (QL.t3_27 _ _)))
        (qiffMpr (qsym35_1 α R✱ₖ x y)))
      (qorOut (qpostCases (qsyl h (QL.t3_27 _ _)))
        (qextGet (G := fun z => symHolds x T✱ₖ z) (qextHoldsR _ x) (QL.t3_27 _ _)
          (qweak (qancSelf (qsubTake (qweak f) m))))
        (qrSubTake (qput (qrpoAnc T)) (qrEqTake (qweak (qweak (qturnUnder (qsyl c (q96_111 R α)))))
          (qsyl (qcomp (qweak m) (QL.t3_27 _ _)) (qiffMpr (qsym35_1 α R₍ₚₒ₎ₖ x y))))))
/-- ✱96·112 `⊢ : α ⊂ D'R . R̆''α ⊂ α . ⊃ . (α ↿ R)_✱ = α ↿ R_✱`. PM's Dem. By ✱96·111 and ✱91·54 for the class: every
    term of α is in the field of α ↿ R (`qpostRestrict`). -/
theorem q96_112 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β) (R̆ₖ ʻʻₖ α ⊂ₖ α)) ((α ↿ₖ R)✱ₖ =ₖ α ↿ₖ R✱ₖ)) :=
  have d := qmpIff (QL.t2_08 _) (qrelDom.atUnder (qdomGiven (S := S) R (fun β => α ⊂ₖ β)) (qextSubR α))
  qpostRestrict (QL.t3_27 _ _) (q10_11_21 fun _ => qded
    (qdomOut (qsubTake (qweak (qsyl (QL.t3_26 _ _) d)) (QL.t3_27 _ _)) fun _ =>
      qfieldLeft (qsyl (qcomp (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _)) (qiffMpr (qsym35_1 α R _ _)))))
/-- Equal relations have equal proper ancestrals. -/
theorem qpostMapRpo [Reducibility S] : KMap S (symRpo : Sym V (.rel k k) → Sym V (.rel k k)) :=
  fun R T => qeqTransUnder (qput (qrpoFirst R))
    (qeqTransUnder (Double.symRProd.2.1 R T R✱ₖ)
      (qeqTransUnder (qsyl (qmapAncestral R T) (Double.symRProd.2.2 T _ _)) (qput (qsymEqSymm (qrpoFirst T)))))
/-- ✱96·121 `⊢ : R''α ⊂ α . ⊃ . (R ↾ α)_po = R_po ↾ α` [Proof as in ✱96·111] ✱96·111 for the converse, by ✱91·53 and
    ✱35·52. PM asks for the proof of ✱96·111 again. -/
theorem q96_121 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (R ʻʻₖ α ⊂ₖ α) ((R ↾ₖ α)₍ₚₒ₎ₖ =ₖ R₍ₚₒ₎ₖ ↾ₖ α)) :=
  have c := qextPut (G := fun β => β ⊂ₖ α) (qextSubL α) (qput (qimgConvTwice (S := S) R α))
    (QL.t2_08 (R ʻʻₖ α ⊂ₖ α))
  have e := qsymEqTrans (q91_53 (S := S) (R ↾ₖ α)) (qpostMapRpo.put (qsym35_52 R α))
  have b := qsymEqTrans (qsym35_52 (S := S) R₍ₚₒ₎ₖ α) (QThm.mp (q91_53 R) (Double.symLimDom.2.2 α _ _))
  qmpIff (qeqTransUnder (qput e) (qeqTransUnder (qsyl c (q96_111 R̆ₖ α)) (qput (qsymEqSymm b))))
    (qconvEq _ _ (qput (qgivenRpo _)) (qgivenLimCdom _ _))
/-- ✱96·122 `⊢ : α ⊂ ᗡ'R . R''α ⊂ α . ⊃ . (R ↾ α)_✱ = R_✱ ↾ α` [Proof as in ✱96·112] ✱96·112 for the converse, by
    ✱90·132. -/
theorem q96_122 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β) (R ʻʻₖ α ⊂ₖ α)) ((R ↾ₖ α)✱ₖ =ₖ R✱ₖ ↾ₖ α)) :=
  have c := qextPut (G := fun β => β ⊂ₖ α) (qextSubL α) (qput (qimgConvTwice (S := S) R α))
    (QL.t2_08 (R ʻʻₖ α ⊂ₖ α))
  have d := qmpIff (QL.t2_08 _) (qrelCdom.atUnder (qcdomGiven (S := S) R (fun β => α ⊂ₖ β)) (qextSubR α))
  have f := qdomPut (qput (qkfunConv.1 R)) (qextSubR α)
    (qextPut (G := fun β => α ⊂ₖ β) (qextSubR α) (qput (qsym33_2 R)) d)
  have e := qsymEqTrans (qsymEqSymm (q90_132 (S := S) (R ↾ₖ α))) (qmapAncestral.put (qsym35_52 R α))
  have b := qsymEqTrans (qsym35_52 (S := S) R✱ₖ α)
    (QThm.mp (qsymEqSymm (q90_132 R)) (Double.symLimDom.2.2 α _ _))
  qmpIff (qeqTransUnder (qput e) (qeqTransUnder (qsyl (qandMono f c) (q96_112 R̆ₖ α)) (qput (qsymEqSymm b))))
    (qconvEq _ _ (qput (qgivenAncestral _)) (qgivenLimCdom _ _))
/-- The posterity class of any x is hereditary for R. -/
theorem qpostClosed [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (R̆ₖ ʻʻₖ symRelCls R✱ₖ x ⊂ₖ symRelCls R✱ₖ x) :=
  QThm.mp (q10_11 fun _ => q10_11 fun _ =>
    qsyl (qancStep (qsyl (QL.t3_26 _ _) (qiffMp (qmemRelata _ _ _))) (QL.t3_27 _ _))
      (qiffMpr (qmemRelata _ _ _))) (qiffMpr (qsym37_171 R _ _))
/-- ✱96·13 `⊢ . (R⃖_✱'x) ↿ R_po = {(R⃖_✱'x) ↿ R}_po` [✱96·111 . ✱90·163] The hint. ✱96·111, R⃖_✱'x being hereditary
    (`qpostClosed`). x has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star96_13_without_given`). -/
theorem q96_13 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => α ↿ₖ R₍ₚₒ₎ₖ =ₖ (β ↿ₖ R)₍ₚₒ₎ₖ) :=
  have d := (qrelRelata R✱ₖ).is hx
  d.eq d (qmapLeftRestriction _) (qpostMapRpo.comp (qmapLeftRestriction R))
    (qsymEqSymm (QThm.mp (qpostClosed R x) (q96_111 R _)))
/-- When x is in the domain of R and R ⪽ T ⪽ R_✱, restricting T to the posterity of x gives that class as field. -/
theorem qpostRestrictedField [Reducibility S] {R T : Sym V (.rel k k)} (x : Sym V k)
    (s : QThm S (R ⪽ₖ T)) (t : QThm S (T ⪽ₖ R✱ₖ)) :
    QThm S (imp (x ∈ₖ symDomCls R) (symFldCls (symRelCls R✱ₖ x ↿ₖ T) =ₖ symRelCls R✱ₖ x)) :=
  let A := symRelCls R✱ₖ x
  have b : QThm S (imp (x ∈ₖ symDomCls R) (x ∈ₖ symFldCls (A ↿ₖ T))) :=
    qdomOut (QL.t2_08 _) fun _ =>
      have r := QL.t3_27 _ _
      qfieldLeft (qsyl (qcomp (qsyl (qancSelf (qfieldLeft r)) (qiffMpr (qmemRelata _ _ _)))
        (qrSubTake (qput s) r)) (qiffMpr (qsym35_1 A T _ _)))
  qsymEqH (qkfunField.1 _) ((qkfunRelata R✱ₖ).1 x) fun φ =>
    let y := Arg.app k φ
    qiffIn (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym33_132 (A ↿ₖ T) y))) fun _ =>
      qorOut (QL.t3_27 _ _) (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 A T _ _))) (QL.t3_26 _ _))
        (have r := qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 A T _ _))
         qsyl (qancTrans (qsyl (qsyl r (QL.t3_26 _ _)) (qiffMp (qmemRelata _ _ _)))
           (qrSubTake (qput t) (qsyl r (QL.t3_27 _ _)))) (qiffMpr (qmemRelata _ _ _))))
      (qorOut (qpostCases (qsyl (QL.t3_27 _ _) (qiffMp (qmemRelata R✱ₖ x y))))
        (qextGet (G := fun z => z ∈ₖ symFldCls (A ↿ₖ T)) (qextMem _) (QL.t3_27 _ _)
          (qweak (qweak b)))
        (qprodOut (qrEqTake (qput (qrpoLast R)) (QL.t3_27 _ _)) fun _ =>
          qfieldRight (qsyl (qcomp (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMpr (qmemRelata _ _ _)))
            (qrSubTake (qput s) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (qiffMpr (qsym35_1 A T _ _)))))
/-- ✱96·131 `⊢ . x ∈ D'R . ⊃ . (R⃖_✱'x) ↿ R_✱ = {(R⃖_✱'x) ↿ R}_✱` [✱96·112 . ✱90·163] Not from ✱96·112, whose hypothesis
    is not to be had: a last term of R⃖_✱'x need not be in D'R. The step to it puts it in the field of (R⃖_✱'x) ↿ R, and
    that is all the proof asks (`qpostRestrictedField`). Its hint would need R⃖_✱'x ⊂ D'R; ✱96·13·151 and ✱91·54 give
    it. -/
theorem q96_131 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun β => α ↿ₖ R✱ₖ =ₖ (β ↿ₖ R)✱ₖ)) :=
  have d := qiffMp (qinDom (S := S) R x)
  have g := qsyl d (qmemGiven x _)
  have f := qsyl d (qpostRestrictedField x (qsym23_42 R) (q90_151 R))
  qmprIff (qturnUnder (qpostRestrict (qput (qpostClosed R x)) (qsubOfEq (qturnUnder f))))
    ((qrelRelata R✱ₖ).at2Under (qrelRelata R✱ₖ) g g (G := fun α β => α ↿ₖ R✱ₖ =ₖ (β ↿ₖ R)✱ₖ)
      (fun _ => (qmapLeftRestriction _).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun _ => (qmapAncestral.comp (qmapLeftRestriction R)).ext (Kind.ext_eqR (Arg.isKind _) _))
/-- ✱96·14 `⊢ : x ∈ C'R . ⊃ . R⃖_✱'x = ι'x ∪ R⃖_po'x` [✱91·54 . ✱32·33] The hint. By ✱91·54 for the class
    (`qpostCases`). -/
theorem q96_14 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ x)
      fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ)) :=
  have f := qiffMp (qinField (S := S) R x)
  have g := qsyl f (qmemGiven x _)
  qmprIff (qsymEqH ((qkfunRelata R✱ₖ).1 x) (qgivenUnion _ _) fun φ =>
    let y := Arg.app k φ
    qiffIn (qorOut (qpostCases (qsyl (QL.t3_27 _ _) (qiffMp (qmemRelata R✱ₖ x y))))
        (qjoinL (qsyl (qturnUnder (QL.t3_27 _ _)) (qiffMpr (qmemUnit y x))))
        (qjoinR (qsyl (QL.t3_27 _ _) (qiffMpr (qmemRelata _ _ _)))))
      (qsyl (qjoinOut (QL.t3_27 _ _)
        (qextPut (G := fun z => symHolds x R✱ₖ z) (qextHoldsR _ _)
          (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit y x))) (qweak (qweak (qancSelf f))))
        (qrSubTake (qput (qrpoAnc R)) (qsyl (QL.t3_27 _ _) (qiffMp (qmemRelata _ _ _)))))
        (qiffMpr (qmemRelata _ _ _))))
    (qthreeUnder (qrelRelata R✱ₖ) qrelIota (qrelRelata R₍ₚₒ₎ₖ) g g g (G := fun α β γ => α =ₖ β ∪ₖ γ)
      (fun _ _ => Kind.ext_eqL (Arg.isKind _) _) (fun _ _ => (qmapUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ _ => (qmapUnionR _).ext (Kind.ext_eqR (Arg.isKind _) _))
/-- ✱96·141 `⊢ . C'(α ↿ R_✱) = R̆_✱''α`. PM's Dem. At values, x being its own descendant if it is in C'R. -/
theorem q96_141 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (symDesc (𝐂ₖ ʻₖ ((α ↿ₖ R✱ₖ))) fun β => β =ₖ R✱ₖ̆ₖ ʻʻₖ α) :=
  (qrelField.is (qgivenLimDom α R✱ₖ)).eqL .id
    (qsymEqI (qkfunField.1 _) (qsymGivenImg _ _) fun φ =>
      let z := Arg.app k φ
      qiffI (qexOut (qiffMp (qsym33_132 _ _)) fun _ =>
        qorOut (QL.t3_27 _ _)
          (have h := qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 α R✱ₖ z _))
           qforwardImage (qsyl h (QL.t3_26 _ _)) (qancSelf (qancLeft (qsyl h (QL.t3_27 _ _)))))
          (qeqTake (qput (qsym37_4 α R✱ₖ)) (qcdomHas (QL.t3_27 _ _))))
        (qsubTake (qput (QThm.mp (qsym33_161 _) (QL.t3_27 _ _)))
          (qeqTake (qput (qsymEqSymm (qsym37_4 α R✱ₖ))) (QL.t2_08 _))))
/-- For any R the domain class of R_po is that of R. -/
theorem qpostDom [Reducibility S] (R : Sym V (.rel k k)) : QThm S (symDomCls R₍ₚₒ₎ₖ =ₖ symDomCls R) :=
  qsymEqI (qkfunDom.1 _) (qkfunDom.1 _) fun _ => qiffI
    (qdomOut (QL.t2_08 _) fun _ => qprodOut (qrEqTake (qput (qrpoFirst R)) (QL.t3_27 _ _)) fun _ =>
      qdomHas (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
    (qdomOut (QL.t2_08 _) fun _ => qdomHas (qrSubTake (qput (q91_502 R)) (QL.t3_27 _ _)))
/-- The field of α ↿ R_po is the union of α ∩ D'R and the proper successors of α, with the domain as a class. -/
theorem qpostFieldSum [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (symFldCls (α ↿ₖ R₍ₚₒ₎ₖ) =ₖ α ∩ₖ symDomCls R ∪ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α) :=
  qsymEqTrans (qsym33_16 _) (qsymEqTrans ((qmapUnionL _).put
    (qsymEqTrans (qsym35_61 _ _) ((qmapInterR α).put (qpostDom R)))) ((qmapUnionR _).put (qsym37_4 _ _)))
/-- ✱96·142 `⊢ . C'(α ↿ R_po) = (α ∩ D'R) ∪ R̆_po''α` [✱35·61 . ✱37·4 . ✱91·504] The hint. ✱35·61 and ✱37·4, D'(α ↿
    R_po) being α ∩ D'R by the first step (`qpostDom`), for ✱91·504. R has the premise that some φ! gives it, which PM
    does not print (`not_qthm_star96_142_without_given`). -/
theorem q96_142 [Reducibility S] (α : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ ((α ↿ₖ R₍ₚₒ₎ₖ))) fun β => symDesc (𝐃ₖ ʻₖ R) fun γ => β =ₖ α ∩ₖ γ ∪ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α) :=
  (qrelField.is (qgivenLimDom α R₍ₚₒ₎ₖ)).eq (qrelDom.is hR) .id
    ((qmapUnionL _).comp (qmapInterR α)) (qpostFieldSum R α)
/-- For any α and R the field of α ↿ R_po is the posterity of α ∩ D'R, with the domain as a class. -/
theorem qpostFieldImage [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (symFldCls (α ↿ₖ R₍ₚₒ₎ₖ) =ₖ R✱ₖ̆ₖ ʻʻₖ (α ∩ₖ symDomCls R)) :=
  have d := QThm.mp (qsym33_161 (S := S) R) (QL.t3_26 _ _)
  qsymEqTrans (qpostFieldSum R α) (qsymEqI (qgivenUnion _ _) (qsymGivenImg _ _) fun _ => qiffI
    (qjoinOut (QL.t2_08 _)
      (qforwardImage (QL.t3_27 _ _) (qancSelf (qsubTake (qput d) (qmeetR (QL.t3_27 _ _)))))
      (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym37_105 R₍ₚₒ₎ₖ α _))) fun _ =>
        have r := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
        qforwardImage (qmeetIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qeqTake (qput (qpostDom R)) (qdomHas r)))
          (qrSubTake (qput (qrpoAnc R)) r)))
    (qexOut (qiffMp (qsym37_105 R✱ₖ _ _)) fun _ =>
      have m := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
      qorOut (qpostCases (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
        (qjoinL (qextGet (G := fun z => z ∈ₖ α ∩ₖ symDomCls R) (qextMem _) (QL.t3_27 _ _) (qweak m)))
        (qjoinR (qforwardImage (qweak (qmeetL m)) (QL.t3_27 _ _)))))
/-- ✱96·143 `⊢ . C'(α ↿ R_po) = R̆_✱''(α ∩ D'R)`. PM's Dem. By ✱96·142 for the class and ✱91·54 (`qpostCases`), for
    ✱91·546. R has the premise that some φ! gives it, which PM does not print (`not_qthm_star96_143_without_given`). -/
theorem q96_143 [Reducibility S] (α : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ ((α ↿ₖ R₍ₚₒ₎ₖ))) fun β => symDesc (𝐃ₖ ʻₖ R) fun γ => β =ₖ R✱ₖ̆ₖ ʻʻₖ (α ∩ₖ γ)) :=
  (qrelField.is (qgivenLimDom α R₍ₚₒ₎ₖ)).eq (qrelDom.is hR) .id
    ((qmapImg R✱ₖ̆ₖ).comp (qmapInterR α)) (qpostFieldImage R α)
/-- ✱96·144 `⊢ : α ∩ ᗡ'R ⊂ R̆_✱''(α ∩ D'R) . ⊃ . C'(α ↿ R_po) = R̆_✱''α`. PM's Dem. By ✱96·143 for the class, α being in
    D'R or in ᗡ'R. -/
theorem q96_144 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun γ => α ∩ₖ β ⊂ₖ R✱ₖ̆ₖ ʻʻₖ (α ∩ₖ γ))
      (symDesc (𝐂ₖ ʻₖ ((α ↿ₖ R₍ₚₒ₎ₖ))) fun β => β =ₖ R✱ₖ̆ₖ ʻʻₖ α)) :=
  let H := symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun γ => α ∩ₖ β ⊂ₖ R✱ₖ̆ₖ ʻʻₖ (α ∩ₖ γ)
  have g : QThm S (imp H (symGiven R)) := qcdomGiven R _
  have h := qmpIff (QL.t2_08 H) (qrelCdom.at2Under qrelDom g g
    (G := fun β γ => α ∩ₖ β ⊂ₖ R✱ₖ̆ₖ ʻʻₖ (α ∩ₖ γ)) (fun _ => (qmapInterR α).ext (qextSubL _))
    fun _ => ((qmapImg _).comp (qmapInterR α)).ext (qextSubR _))
  have e := qpostFieldImage (S := S) R α
  have u := qpostFieldSum (S := S) R α
  have p := qimgIdSum (S := S) α (qancRpoConv R)
  qsyl (qsymEqH (qkfunField.1 _) (qsymGivenImg _ _) fun _ => qiffIn
    (qsubTake (qimgMono R✱ₖ̆ₖ (qput (qsym22_43 α _))) (qeqTake (qput e) (QL.t3_27 _ _)))
    (qjoinOut (qeqTake (qput p) (QL.t3_27 _ _))
      (have m := qmeetL (QL.t3_27 _ _)
       qjoinOut (qeqTake (qput (qsym33_16 R)) (qmeetR (QL.t3_27 _ _)))
         (qeqTake (qput (qsymEqSymm u)) (qjoinL (qmeetIn (qweak m) (QL.t3_27 _ _))))
         (qeqTake (qput (qsymEqSymm e)) (qsubTake (qweak (qweak (qweak h))) (qmeetIn (qweak m) (QL.t3_27 _ _)))))
      (qeqTake (qput (qsymEqSymm u)) (qjoinR (QL.t3_27 _ _)))))
    (qiffMpr ((qrelField.is (qgivenLimDom α R₍ₚₒ₎ₖ)).at (Kind.ext_eqL (Arg.isKind _) _)))
/-- If R and x are given, D'T = D'R and R_✱ | T = R_po, then restricting T on the left to the posterity of x gives
    domain R⃖_✱'x ∩ D'R and converse domain R⃖_po'x. -/
theorem qpostSides [Reducibility S] {R T : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {x : Sym V k} (hx : QThm S (symGiven x)) (d : QThm S (symDomCls T =ₖ symDomCls R))
    (p : QThm S (R✱ₖ ❘ₖ T =ₖ R₍ₚₒ₎ₖ)) :
    QThm S (QF.and (symDesc (symFnVia 𝐃ₖ (fun α => α ↿ₖ T) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => β =ₖ γ ∩ₖ δ) (symDesc (symFnVia ᗡₖ (fun α => α ↿ₖ T) (R✱ₖ⃖ₖ ʻₖ x))
      fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)) :=
  have a := (qrelRelata R✱ₖ).is hx
  have f : KFun S fun α => α ↿ₖ T := ⟨fun α => qgivenLimDom α T, qmapLeftRestriction T⟩
  qandI (QThm.mp (qsymEqTrans (qsym35_61 _ T) ((qmapInterR _).put d))
    (qiffMpr ((qrelDom.via f a).at3 a (qrelDom.is hR) (G := fun β γ δ => β =ₖ γ ∩ₖ δ)
      (fun _ _ => Kind.ext_eqL (Arg.isKind _) _) (fun _ _ => (qmapMeetL _).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ _ => (qmapInterR _).ext (Kind.ext_eqR (Arg.isKind _) _))))
    ((qrelCdom.via f a).eq ((qrelRelata R₍ₚₒ₎ₖ).is hx) .id .id
      (qsymEqTrans (qsym37_4 _ T) (qrelProductImage x p)))
/-- ✱96·15 `⊢ : D'{(R⃖_✱'x) ↿ R} = R⃖_✱'x ∩ D'R . ᗡ'{(R⃖_✱'x) ↿ R} = R⃖_po'x`. PM's Dem., by ✱35·61 and ✱37·4, and R_✱ |
    R is R_po by the last step (`qrpoLast`), for ✱91·74. R and x have the premise that some φ! gives each, which PM does
    not print (`not_qthm_star96_15_without_given_R`, `not_qthm_star96_15_without_given_x`). -/
theorem q96_15 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and (symDesc (symFnVia 𝐃ₖ (fun α => α ↿ₖ R) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => β =ₖ γ ∩ₖ δ) (symDesc (symFnVia ᗡₖ (fun α => α ↿ₖ R) (R✱ₖ⃖ₖ ʻₖ x))
      fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)) :=
  qpostSides hR hx ((Arg.isKind _).reflX (qkfunDom.1 R)) (qsymEqSymm (qrpoLast R))
/-- If H gives x and under H the field of T restricted on the left to the posterity class of x is that class,
    the same equality holds under H with R⃖_✱'x and the field written as descriptions. -/
theorem qpostFieldPut [Reducibility S] {H : QF V} (R T : Sym V (.rel k k)) {x : Sym V k}
    (g : QThm S (imp H (symGiven x)))
    (e : QThm S (imp H (symFldCls (symRelCls R✱ₖ x ↿ₖ T) =ₖ symRelCls R✱ₖ x))) :
    QThm S (imp H (symDesc (symFnVia 𝐂ₖ (fun α => α ↿ₖ T) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun γ => β =ₖ γ)) :=
  qmprIff (qmprIff e (qpostUnder R g (Kind.ext_eqR (Arg.isKind _) _)))
    (qdescPutUnder (G := fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)
      (Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind _) _)
      (qput (qkfunField.1 (symRelCls R✱ₖ x ↿ₖ T))) fun φ =>
        qimpIffTransR (qpostUnder R g (G := fun α => symHolds (Arg.app (.cls k) φ) 𝐂ₖ (α ↿ₖ T))
          ((qmapLeftRestriction T).ext (qextHoldsR _ _))) (qrelField.val _ (qgivenLimDom _ _)))
/-- ✱96·151 `⊢ : x ∈ D'R . ⊃ . C'{(R⃖_✱'x) ↿ R} = R⃖_✱'x`. PM's Dem. The field is had at once for every relation between
    R and R_✱ (`qpostRestrictedField`), and ✱96·15 is not used. -/
theorem q96_151 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (symFnVia 𝐂ₖ (fun α => α ↿ₖ R) (R✱ₖ⃖ₖ ʻₖ x))
      fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)) :=
  have d := qiffMp (qinDom (S := S) R x)
  qpostFieldPut R R (qsyl d (qmemGiven _ _)) (qsyl d (qpostRestrictedField x (qsym23_42 R) (q90_151 R)))
/-- ✱96·152 `⊢ . R̆_✱''R⃖_✱'x = R⃖_✱'x` [✱90·17] The hint. ✱90·17. x has the premise that some φ! gives it, which PM
    does not print (`not_qthm_star96_152_without_given`). -/
theorem q96_152 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => R✱ₖ̆ₖ ʻʻₖ α =ₖ β) :=
  have a := (qrelRelata R✱ₖ).is hx
  a.eq a (qmapImg R✱ₖ̆ₖ) .id (qrelProductImage x (q90_17 R))
/-- ✱96·153 `⊢ . R̆_✱''R⃖_po'x = R̆_po''R⃖_✱'x = R⃖_po'x` [✱91·574] The hint. ✱91·574. x has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star96_153_without_given`). -/
theorem q96_153 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and (symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun β => R✱ₖ̆ₖ ʻʻₖ α =ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ β) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x)
      fun β => R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α =ₖ β)) :=
  have a := (qrelRelata R✱ₖ).is hx
  have b := (qrelRelata R₍ₚₒ₎ₖ).is hx
  have e := QThm.mp (QThm.mp (q91_574 (S := S) R) (QL.t3_26 _ _)) (QL.t3_26 _ _)
  have p := QThm.mp e (QL.t3_27 _ _)
  have r := qrelProductImage x (qsymEqTrans (QThm.mp e (QL.t3_26 _ _)) p)
  qandI (b.eq a (qmapImg R✱ₖ̆ₖ) (qmapImg R₍ₚₒ₎ₖ̆ₖ) (qsymEqTrans (qrelProductImage x p) (qsymEqSymm r)))
    (a.eq b (qmapImg R₍ₚₒ₎ₖ̆ₖ) .id r)
/-- ✱96·154 `⊢ . C'{(R⃖_✱'x) ↿ R_✱} = R⃖_✱'x` [✱96·141·152] The hint. By ✱96·141 and ✱96·152 for the classes. x has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star96_154_without_given`). -/
theorem q96_154 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (symFnVia 𝐂ₖ (fun α => α ↿ₖ R✱ₖ) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun γ => β =ₖ γ) :=
  let A := symRelCls R✱ₖ x
  have a := (qrelRelata R✱ₖ).is hx
  have f : KFun S fun α => α ↿ₖ R✱ₖ := ⟨fun α => qgivenLimDom α _, qmapLeftRestriction _⟩
  have e := QThm.mp (q96_141 (S := S) R A)
    (qiffMp ((qrelField.is (qgivenLimDom A R✱ₖ)).at (Kind.ext_eqL (Arg.isKind _) _)))
  (qrelField.via f a).eq a .id .id (qsymEqTrans e (qrelProductImage x (q90_17 R)))
/-- Following R_✱ by R_po gives R_po for any R. -/
theorem qpostProduct [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R✱ₖ ❘ₖ R₍ₚₒ₎ₖ =ₖ R₍ₚₒ₎ₖ) :=
  have e := QThm.mp (QThm.mp (q91_574 (S := S) R) (QL.t3_26 _ _)) (QL.t3_26 _ _)
  qsymEqTrans (QThm.mp e (QL.t3_26 _ _)) (QThm.mp e (QL.t3_27 _ _))
/-- ✱96·155 `⊢ . D'{(R⃖_✱'x) ↿ R_po} = R⃖_✱'x ∩ D'R . ᗡ'{(R⃖_✱'x) ↿ R_po} = R⃖_po'x`. PM's Dem. By ✱35·61, ✱37·4 and
    ✱96·153 for the classes, D'R_po being D'R (`qpostDom`). R and x have the premise that some φ! gives each, which PM
    does not print (`not_qthm_star96_155_without_given_R`, `not_qthm_star96_155_without_given_x`). -/
theorem q96_155 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and (symDesc (symFnVia 𝐃ₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => β =ₖ γ ∩ₖ δ) (symDesc (symFnVia ᗡₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ)
      (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)) :=
  qpostSides hR hx (qpostDom R) (qpostProduct R)
/-- ✱96·156 `⊢ . C'{(R⃖_✱'x) ↿ R_po} = (ι'x ∩ D'R) ∪ R⃖_po'x`. PM's Dem. The field as a sum, by ✱91·54 for the class
    (`qpostFieldSum`). R and x have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star96_156_without_given_R`, `not_qthm_star96_156_without_given_x`). -/
theorem q96_156 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (symFnVia 𝐂ₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (ιₖ ʻₖ x)
      fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun ε => β =ₖ γ ∩ₖ δ ∪ₖ ε) :=
  let A := symRelCls R✱ₖ x
  let B := symRelCls R₍ₚₒ₎ₖ x
  let D := symDomCls R
  have a := (qrelRelata R✱ₖ).is hx
  have f : KFun S fun α => α ↿ₖ R₍ₚₒ₎ₖ := ⟨fun α => qgivenLimDom α _, qmapLeftRestriction _⟩
  have e := qsymEqTrans (qpostFieldSum (S := S) R A)
    ((qmapUnionR _).put (qrelProductImage x (qpostProduct R)))
  have b : QThm S (A ∩ₖ D ∪ₖ B =ₖ symUnit x ∩ₖ D ∪ₖ B) :=
    qsymEqI (qgivenUnion _ _) (qgivenUnion _ _) fun φ =>
      let z := Arg.app k φ
      qiffI (qjoinOut (QL.t2_08 _)
        (qorOut (qpostCases (qsyl (qmeetL (QL.t3_27 _ _)) (qiffMp (qmemRelata R✱ₖ x z))))
          (qjoinL (qmeetIn (qsyl (qturnUnder (QL.t3_27 _ _)) (qiffMpr (qmemUnit z x)))
            (qweak (qmeetR (QL.t3_27 _ _))))) (qjoinR (qsyl (QL.t3_27 _ _) (qiffMpr (qmemRelata _ _ _)))))
        (qjoinR (QL.t3_27 _ _)))
        (qjoinOut (QL.t2_08 _)
          (have d := qmeetR (QL.t3_27 _ _)
           have m := qsyl (qmeetL (QL.t3_27 _ _)) (qiffMp (qmemUnit z x))
           have r := qancSelf (qsubTake (qput (QThm.mp (qsym33_161 R) (QL.t3_26 _ _))) d)
           qjoinL (qmeetIn (qsyl (qextGet (G := fun y => symHolds y R✱ₖ z) (qextHoldsL _ _) m r)
             (qiffMpr (qmemRelata _ _ _))) d)) (qjoinR (QL.t3_27 _ _)))
  QThm.mp (qsymEqTrans e b) (qiffMpr (qiffTrans ((qrelField.via f a).at
    (G := fun β => symDesc (ιₖ ʻₖ x) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ =>
      symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun ε => β =ₖ γ ∩ₖ δ ∪ₖ ε)
    (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind _) _))
    ((qrelIota.is hx).at3 (qrelDom.is hR) ((qrelRelata R₍ₚₒ₎ₖ).is hx)
      (G := fun γ δ ε => symFldCls (A ↿ₖ R₍ₚₒ₎ₖ) =ₖ γ ∩ₖ δ ∪ₖ ε)
      (fun _ _ => ((qmapUnionL _).comp (qmapMeetL _)).ext (Kind.ext_eqR (Arg.isKind _) _))
      (fun _ _ => ((qmapUnionL _).comp (qmapInterR _)).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ _ => (qmapUnionR _).ext (Kind.ext_eqR (Arg.isKind _) _))))
/-- ✱96·157 `⊢ : x ∈ D'R . ⊃ . C'{(R⃖_✱'x) ↿ R_po} = R⃖_✱'x` [✱96·156·14] The hint. As ✱96·151 (`qpostRestrictedField`).
    -/
theorem q96_157 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (symFnVia 𝐂ₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ) (R✱ₖ⃖ₖ ʻₖ x))
      fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)) :=
  have d := qiffMp (qinDom (S := S) R x)
  qpostFieldPut R R₍ₚₒ₎ₖ (qsyl d (qmemGiven _ _)) (qsyl d (qpostRestrictedField x (q91_502 R) (qrpoAnc R)))
/-- A proper ancestral link from a descendant of x puts x in the domain class of R. -/
theorem qpostSource [Reducibility S] (R : Sym V (.rel k k)) (x y z : Sym V k) :
    QThm S (imp (symHolds y (symRelCls R✱ₖ x ↿ₖ R₍ₚₒ₎ₖ) z) (x ∈ₖ symDomCls R)) :=
  have h := qiffMp (qsym35_1 (S := S) (symRelCls R✱ₖ x) R₍ₚₒ₎ₖ y z)
  qeqTake (qput (qpostDom R)) (qdomHas (qrEqTake (qput (qpostProduct R))
    (qprodIn (qsyl (qsyl h (QL.t3_26 _ _)) (qiffMp (qmemRelata _ _ _))) (qsyl h (QL.t3_27 _ _)))))
/-- ✱96·158 `⊢ : x ∼∈ D'R . ⊃ . (R⃖_✱'x) ↿ R_po = Λ̇`. PM's Dem. If x has no successor, no term of R⃖_✱'x has one that x
    does not lead to by a first step (`qpostSource`). x has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star96_158_without_given`). -/
theorem q96_158 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun α => x ∼∈ₖ α) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ R₍ₚₒ₎ₖ =ₖ Λ̇ₖ)) :=
  have n := qmpIff (QL.t2_08 _) (qrelDom.atUnder (qdomGiven (S := S) R (fun α => x ∼∈ₖ α))
    (qextNeg (qextMemCls x)))
  qsyl (qsyl (q10_11_21 fun _ => q10_11_21 fun _ => qrefute
    (qsyl (QL.t3_27 _ _) (qpostSource R x _ _)) (qweak n))
    (qiffMp (qsym25_15 (qgivenLimDom (symRelCls R✱ₖ x) R₍ₚₒ₎ₖ))))
    (qiffMpr (((qrelRelata R✱ₖ).is hx).at ((qmapLeftRestriction _).ext (Kind.ext_eqL (Arg.isKind _) _))))
/-- ✱96·159 `⊢ : ∃̇!(R⃖_✱'x) ↿ R_po . ⊃ . C'{(R⃖_✱'x) ↿ R_po} = R⃖_✱'x` [✱96·157·158] The hint. By ✱96·157 and the lemma
    of ✱96·158. PM divides by whether x is in D'R. -/
theorem q96_159 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => ∃̇!ₖ (α ↿ₖ R₍ₚₒ₎ₖ))
      (symDesc (symFnVia 𝐂ₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun γ => β =ₖ γ)) :=
  have g := qpostGiven (S := S) R x fun α => ∃̇!ₖ (α ↿ₖ R₍ₚₒ₎ₖ)
  have h := qmpIff (QL.t2_08 _) (qpostUnder R g (G := fun α => ∃̇!ₖ (α ↿ₖ R₍ₚₒ₎ₖ))
    ((qmapLeftRestriction _).ext qextRNonempty))
  qsyl (qexOut h fun _ => qexOut (QL.t3_27 _ _) fun _ => qsyl (QL.t3_27 _ _) (qpostSource R x _ _))
    (qsyl (qiffMpr (qinDom R x)) (q96_157 R x))
/-- ✱96·16 `⊢ . (R⃖_✱'x) ↿ R = R ⥏ R⃖_✱'x`. PM's Dem., by ✱90·163 for the class (`qpostClosed`), at a couple. x has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star96_16_without_given`). -/
theorem q96_16 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => α ↿ₖ R =ₖ R ⥏ₖ β) :=
  let A := symRelCls R✱ₖ x
  have d := (qrelRelata R✱ₖ).is hx
  d.eq d (qmapLeftRestriction R) (Double.symLimFld.2.2 R)
    (qsymEqRI (qgivenLimDom _ _) (Double.symLimFld.given _ _) fun _ _ =>
      qiffTrans (qsym35_1 A R _ _) (qiffTrans (qiffI (qcomp (QL.t2_08 _)
        (qherTake (qput (qpostClosed R x)) (QL.t3_26 _ _) (QL.t3_27 _ _))) (QL.t3_26 _ _))
        (qiffSymm (qsym35_102 A R A _ _))))

/-! ## ✱96·2 to ✱96·32: one-many relations -/
/-- ✱96·2 `⊢ : R ∈ 1 → Cls . ⊃ . (R⃖_✱'x) ↿ R = R ↾ R⃖_po'x`. PM's Dem., by ✱72·55, and ✱91·74 for the class
    (`qrpoLast`). x has the premise that some φ! gives it, which PM does not print (`not_qthm_star96_2_without_given`).
    -/
theorem q96_2 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun β => α ↿ₖ
      R =ₖ R ↾ₖ β)) :=
  have e := qrelProductImage (S := S) x (qsymEqSymm (qrpoLast R))
  qsyl (qeqTransUnder (qsyl (q72_55 R (symRelCls R✱ₖ x)) (QL.t3_26 _ _)) (qput ((qmapLim R).put e)))
    (qiffMpr (((qrelRelata R✱ₖ).is hx).at2 ((qrelRelata R₍ₚₒ₎ₖ).is hx) (G := fun α β => α ↿ₖ R =ₖ R ↾ₖ β)
      (fun _ => (qmapLeftRestriction R).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun _ => (qmapLim R).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱96·21 `⊢ : R ∈ 1 → Cls . xBR . ⊃ . (R⃖_✱'x) ↿ R = R ↾ R⃖_✱'x`. PM's Dem. By ✱96·2 for the class: a predecessor of a
    term of R⃖_✱'x other than x is a descendant of x (`qpostCases`), with ✱92·11. -/
theorem q96_21 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x 𝐁ₖ R)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc
      (R✱ₖ⃖ₖ ʻₖ x) fun β => α ↿ₖ R =ₖ R ↾ₖ β)) :=
  let A := symRelCls R✱ₖ x
  have b := QL.t3_27 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x 𝐁ₖ R)
  have g := qsyl b (qholdsLeft _ _ _)
  have n := qsyl (qsyl (qsyl b (qiffMp (qbegAt x R))) (qiffMp (qsym22_32 _ _ _))) (QL.t3_27 _ _)
  have s := qsyl (qsyl (QL.t3_26 _ _) (q92_11 (S := S) R)) (QL.t3_26 _ _)
  qmprIff (qsymEqRH (qgivenLimDom A R) (qgivenLimCdom R A) fun φ θ =>
    let y := Arg.app k φ
    let z := Arg.app k θ
    have h := qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 (S := S) A R y z))
    have r := qlimL (QL.t3_27 (S := S) _ (symHolds y (R ↾ₖ A) z))
    qiffIn (qlimIn (qsyl h (QL.t3_27 _ _)) (qherTake (qput (qpostClosed R x))
      (qsyl h (QL.t3_26 _ _)) (qsyl h (QL.t3_27 _ _))))
      (qsyl (qcomp (qsyl (qorOut (qpostCases (qsyl (qlimR (QL.t3_27 _ _)) (qiffMp (qmemRelata R✱ₖ x z))))
        (qclash (qextPut (G := fun w => w ∈ₖ symCdomCls R) (qextMem _) (QL.t3_27 _ _)
          (qcdomHas (qweak r))) (qweak (qweak n)))
        (qrSubTake (qweak (qweak s)) (qprodIn (QL.t3_27 _ _) (qconvIn (qweak r)))))
        (qiffMpr (qmemRelata R✱ₖ x y))) r) (qiffMpr (qsym35_1 A R y z))))
    ((qrelRelata R✱ₖ).at2Under (qrelRelata R✱ₖ) g g (G := fun α β => α ↿ₖ R =ₖ R ↾ₖ β)
      (fun _ => (qmapLeftRestriction R).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun _ => (qmapLim R).ext (Kind.ext_eqR (Arg.isKind _) _))
/-- ✱96·22 `⊢ : R ∈ 1 → Cls . ∼(xRx) . ⊃ . (R⃖_✱'x) ↿ R ⪽ J`. PM's Dem. xRx is carried back along R_✱ by R ∈ 1 → Cls, by
    induction (`qancIndBack`). PM takes a power and ✱92·132. J is diversity. x has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star96_22_without_given`). -/
theorem q96_22 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (.neg (symHolds x R x))) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ
      R ⪽ₖ 𝐉ₖ)) :=
  let A := symRelCls R✱ₖ x
  have m := QL.t3_26 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (.neg (symHolds x R x))
  qsyl (qrSubOf fun φ θ =>
    let y := Arg.app k φ
    let z := Arg.app k θ
    have h := qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 (S := S) A R y z))
    qsyl (qrefute (B := symHolds x R x)
      (qancIndBack (φ := fun w => symHolds w R w) (qextLoop R)
        (qweak (qsyl (qsyl h (QL.t3_26 _ _)) (qiffMp (qmemRelata _ _ _))))
        (fun _ _ =>
          have r := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
          qextPut (G := fun w => symHolds _ R w) (qextHoldsR R _)
            (qoneOut (qweak (qweak (qweak m))) r (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) r)
        (qextPut (G := fun w => symHolds y R w) (qextHoldsR _ _) (QL.t3_27 _ _) (qweak (qsyl h (QL.t3_27 _ _)))))
      (qweak (qweak (QL.t3_27 _ _)))) (qiffMpr (q50_11 ((Arg.isKind k).red_p φ) ((Arg.isKind k).red_p θ))))
    (qiffMpr (((qrelRelata R✱ₖ).is hx).at ((qmapLeftRestriction R).ext (qextRSubL 𝐉ₖ))))
/-- Under H, if R is one-many, x begins R and xR_✱y, then y does not lie on a proper cycle. -/
theorem qpostNoCycle [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y : Sym V k}
    (m : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) (b : QThm S (imp H (symHolds x 𝐁ₖ R)))
    (h : QThm S (imp H (symHolds x R✱ₖ y))) : QThm S (imp H (.neg (symHolds y R₍ₚₒ₎ₖ y))) :=
  have e := qmpIff (qsyl m (q92_112 R)) (qrelDom.atUnder (qsyl m (qmemGiven _ _))
    ((qmapLim R₍ₚₒ₎ₖ).ext (Kind.ext_eqR (Arg.isKind _) _)))
  have n := qsyl (qsyl (qsyl b (qiffMp (qbegAt x R))) (qiffMp (qsym22_32 _ _ _))) (QL.t3_27 _ _)
  qrefute (qprodOut (qrEqTake (qput (qrpoLast R))
    (qancIndBack (φ := fun w => symHolds w R₍ₚₒ₎ₖ w) (qextLoop _) (qweak h)
      (fun _ _ =>
        have r := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
        qlimL (qrEqTake (qweak (qweak e))
          (qprodIn (qprodIn r (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qconvIn r))))
      (QL.t3_27 _ _))) fun _ => qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qweak n)
/-- ✱96·23 `⊢ : R ∈ 1 → Cls . xBR . ⊃ . I_R'x = Λ . (R⃖_✱'x) ↿ R_po ⪽ J`. PM's Dem. A term with zR_poz cannot be led to
    from a term of B⃗'R (`qpostNoCycle`), by ✱92·112 and an induction backwards. J is diversity. -/
theorem q96_23 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x 𝐁ₖ R)) (QF.and (𝐈₍R₎ʻx =ₖ Λₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => α ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ))) :=
  have m := QL.t3_26 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x 𝐁ₖ R)
  have b := QL.t3_27 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x 𝐁ₖ R)
  have g := qsyl b (qholdsLeft _ _ _)
  qcomp (qsyl (q10_11_21 fun _ =>
    have h := qsyl (QL.t3_27 _ _) (qiffMp (q96_1 (S := S) R x _))
    qrefute (qsyl h (QL.t3_27 _ _)) (qpostNoCycle (qweak m) (qweak b) (qsyl h (QL.t3_26 _ _))))
    (qiffMp (qsym24_15 (Arg.given_of_ext (qextIR R x)))))
    (qmprIff (qrSubOf fun φ θ =>
      let y := Arg.app k φ
      have h := qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 (S := S) (symRelCls R✱ₖ x) R₍ₚₒ₎ₖ y (Arg.app k θ)))
      have r := qsyl (qsyl h (QL.t3_26 _ _)) (qiffMp (qmemRelata R✱ₖ x y))
      qsyl (qrefute (qextPut (G := fun z => symHolds y R₍ₚₒ₎ₖ z) (qextHoldsR _ _) (QL.t3_27 _ _)
        (qweak (qsyl h (QL.t3_27 _ _)))) (qweak (qpostNoCycle (qweak m) (qweak b) r)))
        (qiffMpr (q50_11 ((Arg.isKind k).red_p φ) ((Arg.isKind k).red_p θ))))
      (qpostUnder R g (G := fun α => α ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ) ((qmapLeftRestriction _).ext (qextRSubL _))))
/-- ✱96·24 `⊢ : R ∈ 1 → Cls . C'R = R̆_✱''B⃗'R . ⊃ . R_po ⪽ J`. PM's Dem. By ✱96·23, with ✱37·105. J is diversity. -/
theorem q96_24 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ R)
      fun β => α =ₖ R✱ₖ̆ₖ ʻʻₖ β)) (R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ)) :=
  have g := qsyl (QL.t3_26 _ _) (qmemGiven (S := S) R (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
  have e := qmpIff (QL.t3_27 _ _) (qrelField.at2Under qrelBeg g g (G := fun α β => α =ₖ R✱ₖ̆ₖ ʻʻₖ β)
    (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => (qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _))
  qrSubOf fun φ θ =>
    let y := Arg.app k φ
    let z := Arg.app k θ
    have f := qancLeft (qrSubTake (qput (qrpoAnc R)) (QL.t3_27 _ _))
    qexOut (qsyl (qeqTake (qweak e) f) (qiffMp (qsym37_105 R✱ₖ _ y))) fun ξ =>
      let x := Arg.app k ξ
      have b := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMpr (qbegAt x R))
      have s := qsyl (qsyl (qcomp (qweak (qweak (QL.t3_26 _ _))) b) (q96_23 R x)) (QL.t3_27 _ _)
      have d := ((qrelRelata R✱ₖ).is ((Arg.isKind k).red_p (S := S) ξ)).at
        (G := fun α => α ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ) ((qmapLeftRestriction _).ext (qextRSubL _))
      qrSubTake (qsyl s (qiffMp d)) (qsyl (qcomp
        (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMpr (qmemRelata R✱ₖ x y)))
        (qweak (QL.t3_27 _ _))) (qiffMpr (qsym35_1 _ _ y z)))
/-- Under H two ancestors x and z of y are comparable by R_✱ if R is one-many under H. -/
theorem qpostCompare [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y z : Sym V k}
    (m : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) (a : QThm S (imp H (symHolds x R✱ₖ y)))
    (b : QThm S (imp H (symHolds z R✱ₖ y))) :
    QThm S (imp H (.or (symHolds x R✱ₖ z) (symHolds z R✱ₖ x))) :=
  qrJoinOut (qrEqTake (qsyl m (q92_31 R)) (qprodIn a (qconvIn b)))
    (qsyl (QL.t3_27 _ _) (QL.t2_2 _ _)) (qsyl (qconvOut (QL.t3_27 _ _)) (qorIn _ _))
/-- ✱96·25 `⊢ :. R ∈ 1 → Cls . xBR . xR_✱y : yR_✱z . ∨ . zR_✱y : ⊃ . xR_✱z`. PM's Dem. By ✱92·31 for the classes, and
    ✱90·17 (`qpostCompare`, `qancTrans`). PM has ✱91·75 for the class. -/
theorem q96_25 [Reducibility S] (R : Sym V (.rel k k)) (x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x 𝐁ₖ R)) (symHolds x R✱ₖ y))
      (.or (symHolds y R✱ₖ z) (symHolds z R✱ₖ y))) (symHolds x R✱ₖ z)) :=
  have p := QL.t3_26 (S := S) (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x 𝐁ₖ R)) (symHolds x R✱ₖ y))
    (.or (symHolds y R✱ₖ z) (symHolds z R✱ₖ y))
  have a := qsyl p (QL.t3_27 _ _)
  have b := qsyl p (QL.t3_26 _ _)
  have n := qsyl (qsyl (qsyl (qsyl b (QL.t3_27 _ _)) (qiffMp (qbegAt x R)))
    (qiffMp (qsym22_32 _ _ _))) (QL.t3_27 _ _)
  qorOut (QL.t3_27 _ _) (qancTrans (qweak a) (QL.t3_27 _ _))
    (qorOut (qpostCompare (qweak (qsyl b (QL.t3_26 _ _))) (qweak a) (QL.t3_27 _ _)) (QL.t3_27 _ _)
      (qorOut (qpostCases (QL.t3_27 _ _))
        (qextPut (G := fun w => symHolds x R✱ₖ w) (qextHoldsR _ _) (QL.t3_27 _ _)
          (qweak (qweak (qweak (qancSelf (qancLeft a))))))
        (qprodOut (qrEqTake (qput (qrpoLast R)) (QL.t3_27 _ _)) fun _ =>
          qclash (qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qweak (qweak (qweak (qweak n)))))))
/-- ẑ(xR_✱z) is a hereditary class (✱90·163), for any x: with xR_✱y and yR_✱z under H, xR_✱z under H. -/
theorem qpostTrans [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y z : Sym V k}
    (h1 : QThm S (imp H (symHolds x R✱ₖ y))) (h2 : QThm S (imp H (symHolds y R✱ₖ z))) :
    QThm S (imp H (symHolds x R✱ₖ z)) :=
  qsyl (qancTake (μ := symRelCls R✱ₖ x) h2 (qherMake fun _ _ => qsyl (qancStep (qsyl (qsyl (QL.t3_27 _ _)
      (QL.t3_26 _ _)) (qiffMp (qmemRelata R✱ₖ x _))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qiffMpr (qmemRelata R✱ₖ x
        _)))
    (qsyl h1 (qiffMpr (qmemRelata R✱ₖ x y)))) (qiffMp (qmemRelata R✱ₖ x z))
/-- ✱96·3 `⊢ : xR_✱y . ⊃ . R⃖_✱'y ⊂ R⃖_✱'x` [✱90·17] The hint (`qpostTrans`). -/
theorem q96_3 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (symHolds x R✱ₖ y) (symDesc (R✱ₖ⃖ₖ ʻₖ y) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => α ⊂ₖ β)) :=
  qmprIff (q10_11_21 fun _ => qded (qsyl (qpostTrans (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qiffMp (qmemRelata R✱ₖ y _))))
      (qiffMpr (qmemRelata R✱ₖ x _))))
    ((qrelRelata R✱ₖ).at2Under (qrelRelata R✱ₖ) (qholdsRight x _ y) (qholdsLeft x _ y) (G := fun α β => α ⊂ₖ β)
      (fun _ => qextSubL _) fun _ => qextSubR _)
/-- ✱96·301 `⊢ : xR_✱y . ⊃ . R⃗_✱'x ⊂ R⃗_✱'y` [✱90·17] The hint. The descendants of x are a hereditary class
    (`qpostTrans`), for ✱90·17. -/
theorem q96_301 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (symHolds x R✱ₖ y) (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ y) fun β => α ⊂ₖ β)) :=
  qmprIff (q10_11_21 fun _ => qded (qsyl (qpostTrans
    (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents R✱ₖ _ x))) (QL.t3_26 _ _))
    (qiffMpr (qmemReferents R✱ₖ _ y))))
    ((qrelReferents R✱ₖ).at2Under (qrelReferents R✱ₖ) (qholdsLeft x _ y) (qholdsRight x _ y)
      (G := fun α β => α ⊂ₖ β) (fun _ => qextSubL _) fun _ => qextSubR _)
/-- ✱96·302 `⊢ :. R ∈ Cls → 1 . xR_✱y . xR_✱z . ⊃ : yR_✱z . ∨ . zR_✱y` [✱92·311] The hint. ✱92·311, for the two classes.
    -/
theorem q96_302 [Reducibility S] (R : Sym V (.rel k k)) (x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y)) (symHolds x R✱ₖ z))
      (.or (symHolds y R✱ₖ z) (symHolds z R✱ₖ y))) :=
  qrJoinOut (qrEqTake (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (q92_311 R))
    (qprodIn (qconvIn (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (QL.t3_27 _ _)))
    (qsyl (QL.t3_27 _ _) (QL.t2_2 _ _)) (qsyl (qconvOut (QL.t3_27 _ _)) (qorIn _ _))
/-- ✱96·303 `⊢ :. R ∈ Cls → 1 . xR_✱y . xR_✱z . y ≠ z . ⊃ : yR_poz . ∨ . zR_poy` [✱96·302 . ✱91·542] The hint. By
    ✱96·302, and R_po holds from an ancestor that is not the thing itself (`qancDistinct`), for ✱91·542. -/
theorem q96_303 [Reducibility S] (R : Sym V (.rel k k)) (x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y)) (symHolds x R✱ₖ z)) (y ≠ₖ z))
      (.or (symHolds y R₍ₚₒ₎ₖ z) (symHolds z R₍ₚₒ₎ₖ y))) :=
  have n := QL.t3_27 (S := S) (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y))
    (symHolds x R✱ₖ z)) (y ≠ₖ z)
  qorOut (qsyl (QL.t3_26 _ _) (q96_302 R x y z))
    (qsyl (qancDistinct (QL.t3_27 _ _) (qweak n)) (QL.t2_2 _ _))
    (qsyl (qancDistinct (QL.t3_27 _ _) (qrefute (qturnUnder (QL.t3_27 _ _)) (qweak (qweak n)))) (qorIn _ _))
/-- Membership of z in the union of the ancestors and descendants of x means zR_✱x or xR_✱z. -/
theorem qpostComparable [Reducibility S] (R : Sym V (.rel k k)) (x z : Sym V k) :
    QThm S (iff (z ∈ₖ symRefCls R✱ₖ x ∪ₖ symRelCls R✱ₖ x)
      (.or (symHolds z R✱ₖ x) (symHolds x R✱ₖ z))) :=
  qiffTrans (qsym22_34 _ _ _) (qorCongr (qmemReferents _ _ _) (qmemRelata _ _ _))
/-- ✱96·31 `⊢ : R ∈ Cls → 1 . xR_✱y . ⊃ . R⃖_✱'x ⊂ R⃗_✱'y ∪ R⃖_✱'y` [✱96·302] The hint. ✱96·302, for the classes. The
    print numbers it ✱95·31 (p. 644), a slip that the second edition corrects. -/
theorem q96_31 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc
      (R✱ₖ⃗ₖ ʻₖ y) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ y) fun γ => α ⊂ₖ β ∪ₖ γ)) :=
  have a := QL.t3_27 (S := S) (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y)
  have g := qsyl a (qholdsRight _ _ _)
  qmprIff (q10_11_21 fun φ => qded
    (qsyl (qsyl (qcomp (qcomp (qweak (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (qiffMp (qmemRelata R✱ₖ x _))))
      (qweak a)) (q96_302 R x (Arg.app k φ) y)) (qiffMpr (qpostComparable R y _))))
    (qthreeUnder (qrelRelata R✱ₖ) (qrelReferents R✱ₖ) (qrelRelata R✱ₖ) (qsyl a (qholdsLeft _ _ _)) g g
      (G := fun α β γ => α ⊂ₖ β ∪ₖ γ) (fun _ _ => qextSubL _) (fun _ _ => (qmapUnionL _).ext (qextSubR _))
      fun _ _ => (qmapUnionR _).ext (qextSubR _))
/-- ✱96·311 `⊢ : R ∈ 1 → Cls . xR_✱y . ⊃ . R⃗_✱'y ⊂ R⃗_✱'x ∪ R⃖_✱'x` [✱92·31] ✱92·31, for the classes. PM asks for the
    proof of ✱96·31 again. -/
theorem q96_311 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x R✱ₖ y)) (symDesc (R✱ₖ⃗ₖ ʻₖ y) fun α => symDesc
      (R✱ₖ⃗ₖ ʻₖ x) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun γ => α ⊂ₖ β ∪ₖ γ)) :=
  have a := QL.t3_27 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x R✱ₖ y)
  have g := qsyl a (qholdsLeft _ _ _)
  qmprIff (q10_11_21 fun _ => qded (qsyl (qpostCompare (qweak (QL.t3_26 _ _))
    (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents R✱ₖ _ y))) (qweak a)) (qiffMpr (qpostComparable R x _))))
    (qthreeUnder (qrelReferents R✱ₖ) (qrelReferents R✱ₖ) (qrelRelata R✱ₖ) (qsyl a (qholdsRight _ _ _)) g g
      (G := fun α β γ => α ⊂ₖ β ∪ₖ γ) (fun _ _ => qextSubL _) (fun _ _ => (qmapUnionL _).ext (qextSubR _))
      fun _ _ => (qmapUnionR _).ext (qextSubR _))
/-- ✱96·32 `⊢ : R ∈ 1 → 1 . xR_✱y . ⊃ . R⃗_✱'x ∪ R⃖_✱'x = R⃗_✱'y ∪ R⃖_✱'y`. PM's Dem. By the lemmas of ✱96·301 and
    ✱96·31·311. -/
theorem q96_32 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y)) (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc
      (R✱ₖ⃖ₖ ʻₖ x) fun β => symDesc (R✱ₖ⃗ₖ ʻₖ y) fun γ => symDesc (R✱ₖ⃖ₖ ʻₖ y) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ)) :=
  let A := symRefCls R✱ₖ x
  let B := symRelCls R✱ₖ x
  let C := symRefCls R✱ₖ y
  let D := symRelCls R✱ₖ y
  have a := QL.t3_27 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y)
  have gx := qsyl a (qholdsLeft _ _ _)
  have gy := qsyl a (qholdsRight _ _ _)
  have e : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symHolds x R✱ₖ y)) (A ∪ₖ B =ₖ C ∪ₖ D)) :=
    qsymEqH (qgivenUnion _ _) (qgivenUnion _ _) fun φ =>
      let z := Arg.app k φ
      qiffIn (qjoinOut (QL.t3_27 _ _)
        (qjoinL (qsyl (qpostTrans (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents _ _ _))) (qweak (qweak a)))
          (qiffMpr (qmemReferents _ _ _))))
        (qsyl (qsyl (qcomp (qcomp (qoneR (qweak (qweak (QL.t3_26 _ _))))
          (qsyl (QL.t3_27 _ _) (qiffMp (qmemRelata _ _ _)))) (qweak (qweak a))) (q96_302 R x z y))
          (qiffMpr (qpostComparable R y z))))
        (qjoinOut (QL.t3_27 _ _)
          (qsyl (qpostCompare (qoneL (qweak (qweak (QL.t3_26 _ _))))
            (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents _ _ _))) (qweak (qweak a))) (qiffMpr (qpostComparable R x z)))
          (qjoinR (qsyl (qpostTrans (qweak (qweak a)) (qsyl (QL.t3_27 _ _) (qiffMp (qmemRelata _ _ _))))
            (qiffMpr (qmemRelata _ _ _)))))
  qmprIff e (qimpIffTrans ((qrelReferents R✱ₖ).atUnder gx
    (G := fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => symDesc (R✱ₖ⃗ₖ ʻₖ y) fun γ =>
      symDesc (R✱ₖ⃖ₖ ʻₖ y) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ)
    (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ =>
      (qmapUnionL _).ext (Kind.ext_eqL (Arg.isKind _) _)))
    (qthreeUnder (qrelRelata R✱ₖ) (qrelReferents R✱ₖ) (qrelRelata R✱ₖ) gx gy gy
      (G := fun β γ δ => A ∪ₖ β =ₖ γ ∪ₖ δ) (fun _ _ => (qmapUnionR _).ext (Kind.ext_eqL (Arg.isKind _) _))
      (fun _ _ => (qmapUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ _ => (qmapUnionR _).ext (Kind.ext_eqR (Arg.isKind _) _)))

/-! ## ✱96·33 to ✱96·352: many-one relations -/
/-- ✱96·33 `⊢ : R ∈ Cls → 1 . xRx . ⊃ . R⃖_✱'x = ι'x`. PM's Dem. By induction on R_✱ (`qancInd`). Line (2) of the Dem.
    (p. 645) has no Hp, as the lines about it have, and is false without: for R = x ↓ y it says that y is x. The second
    edition prints the same (p. 614). -/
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
/-- ✱96·331 `⊢ : R ∈ Cls → 1 . xRy . yRx . ⊃ . R⃖_✱'x = ι'x ∪ ι'y`. PM's Dem. ι'x ∪ ι'y is hereditary, shown by R ∈ Cls
    → 1 at a term. "This process of proof can obviously be extended to any finite cycle of terms" (p. 645). -/
theorem q96_331 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R y)) (symHolds y R x)) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)) :=
  let U := symUnit x ∪ₖ symUnit y
  have p := QL.t3_26 (S := S) (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R y)) (symHolds y R x)
  have m := qsyl p (QL.t3_26 _ _)
  have r := qsyl p (QL.t3_27 _ _)
  have s := QL.t3_27 (S := S) (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R y)) (symHolds y R x)
  have g := qsyl r (qholdsLeft _ _ _)
  have c : QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds x R y)) (symHolds y R x))
      (R̆ₖ ʻʻₖ U ⊂ₖ U)) :=
    qherMake fun _ θ =>
      let w := Arg.app k θ
      have t := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
      qjoinOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qjoinR (qsyl (qmanyOut (qweak (qweak m))
          (qextGet (G := fun z => symHolds z R w) (qextHoldsL _ _) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ x)))
            (qweak t))
          (qweak (qweak r))) (qiffMpr (qmemUnit w y))))
        (qjoinL (qsyl (qmanyOut (qweak (qweak m))
          (qextGet (G := fun z => symHolds z R w) (qextHoldsL _ _) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ y)))
            (qweak t))
          (qweak (qweak s))) (qiffMpr (qmemUnit w x))))
  qmprIff (qsymEqH ((qkfunRelata R✱ₖ).1 x) (qgivenUnion _ _) fun _ => qiffIn
    (qancTake (qsyl (QL.t3_27 _ _) (qiffMp (qmemRelata _ _ _))) (qweak c)
      (qjoinL (qsyl (qeqSelf (qweak g)) (qiffMpr (qmemUnit x x)))))
    (qsyl (qjoinOut (QL.t3_27 _ _)
      (qextPut (G := fun w => symHolds x R✱ₖ w) (qextHoldsR _ _) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ x)))
        (qweak (qweak (qancSelf (qfieldLeft r)))))
      (qextPut (G := fun w => symHolds x R✱ₖ w) (qextHoldsR _ _) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ y)))
        (qrSubTake (qput (q90_151 R)) (qweak (qweak r))))) (qiffMpr (qmemRelata _ _ _))))
    (qthreeUnder (qrelRelata R✱ₖ) qrelIota qrelIota g g (qsyl r (qholdsRight _ _ _))
      (G := fun α β γ => α =ₖ β ∪ₖ γ) (fun _ _ => Kind.ext_eqL (Arg.isKind _) _)
      (fun _ _ => (qmapUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ _ => (qmapUnionR _).ext (Kind.ext_eqR (Arg.isKind _) _))
/-- For any z and R, membership of z in the class of terms on cycles means zR_poz. -/
theorem qpostLoopAt [Reducibility S] (R : Sym V (.rel k k)) (z : Sym V k) :
    QThm S (iff (z ∈ₖ fun w => symHolds w R₍ₚₒ₎ₖ w) (symHolds z R₍ₚₒ₎ₖ z)) :=
  qsymMem (ψ := fun w => symHolds w R₍ₚₒ₎ₖ w) (qextLoop _) (qholdsLeft _ _ _)
/-- ✱96·34 `⊢ : R ∈ Cls → 1 . ⊃ . R̆_po''ẑ(zR_poz) ⊂ ẑ(zR_poz)`. PM's Dem. By ✱92·113 and one step. -/
theorem q96_34 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R₍ₚₒ₎ₖ̆ₖ ʻʻₖ (fun z => symHolds z R₍ₚₒ₎ₖ z : Sym V (.cls k)) ⊂ₖ fun z =>
      symHolds z R₍ₚₒ₎ₖ z)) :=
  let L : Sym V (.cls k) := fun z => symHolds z R₍ₚₒ₎ₖ z
  have e := qmpIff (q92_113 (S := S) R) (qrelCdom.atUnder (qmemGiven R _)
    ((qmapLeftRestriction R₍ₚₒ₎ₖ).ext (Kind.ext_eqR (Arg.isKind _) _)))
  have c : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R̆ₖ ʻʻₖ L ⊂ₖ L)) :=
    qherMake fun φ θ =>
      let z := Arg.app k φ
      let w := Arg.app k θ
      have r := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
      have l := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qpostLoopAt R z))
      have p := qrEqTake (qweak e) (qprodIn (qprodIn (qconvIn r) l) r)
      qsyl (qsyl (qsyl p (qiffMp (qsym35_1 _ _ w w))) (QL.t3_27 _ _)) (qiffMpr (qpostLoopAt R w))
  qherMake fun _ _ => qancTake (qrSubTake (qput (qrpoAnc R)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
    (qweak c) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
/-- ✱96·341 `⊢ : R ∈ Cls → 1 . ⊃ . R̆_po''I_R'x ⊂ I_R'x`. PM's Dem., by ✱96·34 for the class, along R_✱. -/
theorem q96_341 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R₍ₚₒ₎ₖ̆ₖ ʻʻₖ 𝐈₍R₎ʻx ⊂ₖ 𝐈₍R₎ʻx)) :=
  qherMake fun φ θ =>
    let z := Arg.app k φ
    let w := Arg.app k θ
    have h := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (q96_1 R x z))
    have r := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
    qsyl (qcomp (qpostTrans (qsyl h (QL.t3_26 _ _)) (qrSubTake (qput (qrpoAnc R)) r))
      (qsyl (qherTake (qweak (q96_34 R)) (qsyl (qsyl h (QL.t3_27 _ _)) (qiffMpr (qpostLoopAt R z))) r)
        (qiffMp (qpostLoopAt R w)))) (qiffMpr (q96_1 R x w))
/-- ✱96·342 `⊢ : R ∈ Cls → 1 . ⊃ . R̆_✱''I_R'x ⊂ I_R'x` [✱96·341 . ✱91·71] The hint. ✱96·341 along R_po, by ✱91·602. -/
theorem q96_342 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R✱ₖ̆ₖ ʻʻₖ 𝐈₍R₎ʻx ⊂ₖ 𝐈₍R₎ʻx)) :=
  qherMake fun _ _ => qancTake (qrEqTake (qput (qsymEqSymm (q91_602 R)))
    (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qweak (q96_341 R x)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
/-- ✱96·35 `⊢ :. R ∈ Cls → 1 . ⊃ : ∼(wR_pow) . zR_pow . ⊃ . ∼(zR_poz)` [✱96·34 . Transp] The hint. ✱96·34 by
    transposition. -/
theorem q96_35 [Reducibility S] (R : Sym V (.rel k k)) (w z : Sym V k) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (imp (QF.and (.neg (symHolds w R₍ₚₒ₎ₖ w)) (symHolds z R₍ₚₒ₎ₖ w))
      (.neg (symHolds z R₍ₚₒ₎ₖ z)))) :=
  qded (qrefute (qsyl (qherTake (qweak (qweak (q96_34 R)))
    (qsyl (QL.t3_27 _ _) (qiffMpr (qpostLoopAt R z))) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
    (qiffMp (qpostLoopAt R w))) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
/-- ✱96·351 `⊢ : R ∈ Cls → 1 . ⊃ . R_po''J_R'x ∩ R⃖_✱'x ⊂ J_R'x`. PM's Dem., by ✱96·35 by a power. x has the premise
    that some φ! gives it, which PM does not print (`not_qthm_star96_351_without_given`). -/
theorem q96_351 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => (R₍ₚₒ₎ₖ ʻʻₖ 𝐉₍R₎ʻx) ∩ₖ α ⊂ₖ 𝐉₍R₎ʻx)) :=
  let J := 𝐉₍R₎ʻx
  qsyl (q10_11_21 fun φ =>
    let z := Arg.app k φ
    qded (qexOut (qsyl (qmeetL (QL.t3_27 _ _)) (qiffMp (qsym37_1 R₍ₚₒ₎ₖ J z))) fun θ =>
      let w := Arg.app k θ
      have m := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (q96_101 R x w))
      have n := qimpMpH (qcomp (qsyl m (QL.t3_27 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
        (qweak (qweak (q96_35 R w z)))
      qsyl (qcomp (qweak (qsyl (qmeetR (QL.t3_27 _ _)) (qiffMp (qmemRelata R✱ₖ x z)))) n)
        (qiffMpr (q96_101 R x z))))
    (qiffMpr (((qrelRelata R✱ₖ).is hx).at (G := fun α => (R₍ₚₒ₎ₖ ʻʻₖ J) ∩ₖ α ⊂ₖ J)
      ((qmapInterR _).ext (qextSubL J))))
/-- ✱96·352 `⊢ : R ∈ Cls → 1 . ⊃ . R_✱''J_R'x ∩ R⃖_✱'x ⊂ J_R'x` [✱91·543 . ✱96·351] The hint. By ✱96·351, R_✱''α being α
    ∪ R_po''α (`qimgIdSum`), for ✱91·543. x has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star96_352_without_given`). -/
theorem q96_352 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => (R✱ₖ ʻʻₖ 𝐉₍R₎ʻx) ∩ₖ α ⊂ₖ 𝐉₍R₎ʻx)) :=
  let J := 𝐉₍R₎ʻx
  have a := (qrelRelata R✱ₖ).is hx
  have s := qsyl (q96_351 R hx) (qiffMp (a.at (G := fun α => (R₍ₚₒ₎ₖ ʻʻₖ J) ∩ₖ α ⊂ₖ J)
    ((qmapInterR _).ext (qextSubL J))))
  have e := qimgIdSum (S := S) J (qancRpo R)
  qsyl (q10_11_21 fun _ => qded (qjoinOut (qeqTake (qput e) (qmeetL (QL.t3_27 _ _)))
    (qmeetL (QL.t3_27 _ _)) (qsubTake (qweak (qweak s))
      (qmeetIn (QL.t3_27 _ _) (qweak (qmeetR (QL.t3_27 _ _)))))))
    (qiffMpr (a.at (G := fun α => (R✱ₖ ʻʻₖ J) ∩ₖ α ⊂ₖ J) ((qmapInterR _).ext (qextSubL J))))

/-! ## ✱96·4 to ✱96·442: two terms with one successor -/
/-- ✱96·4 `⊢ : R ∈ Cls → 1 . S, T ∈ Pot'R . ySy . yTz . ⊃ . zSz`. PM's Dem. By ✱92·133, R̆ being put at the end of both
    powers. -/
theorem q96_4 [Reducibility S] (R : Sym V (.rel k k)) (T U : Sym V (.rel k k)) (y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPot R fun lam => T ∈ₖ lam))
      (symPot R fun lam => U ∈ₖ lam)) (symHolds y T y)) (symHolds y U z)) (symHolds z T z)) :=
  have h := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have a := qsyl h (QL.t3_26 _ _)
  have s := qsyl (qcomp (qcomp (qsyl a (QL.t3_26 _ _)) (qpotLift (qsyl h (QL.t3_27 _ _))))
    (qpotLift (qsyl a (QL.t3_27 _ _)))) (q92_133 R U T)
  have u := QL.t3_27 _ _
  qrSubTake s (qprodIn (qprodIn (qconvIn u) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) u)
/-- ✱96·401 `⊢ : R ∈ Cls → 1 . S, T ∈ Pot'R . ySy . yTz . yRw . zRw . ⊃ . wSw . wTw`. PM's Dem. By ✱96·4 and ✱92·133. -/
theorem q96_401 [Reducibility S] (R : Sym V (.rel k k)) (T U : Sym V (.rel k k)) (w y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (symPot R fun lam => T ∈ₖ lam)) (symPot R fun lam => U ∈ₖ lam)) (symHolds y T y)) (symHolds y U z))
      (symHolds y R w)) (symHolds z R w)) (QF.and (symHolds w T w) (symHolds w U w))) :=
  have h := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have a := qsyl h (QL.t3_26 _ _)
  have b := qsyl a (QL.t3_26 _ _)
  have c := qsyl b (QL.t3_26 _ _)
  have m := qsyl c (QL.t3_26 _ _)
  have r := qpotSelfUnder (qsyl m (qmemGiven R _))
  have u := qsyl b (QL.t3_27 _ _)
  have v := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  qcomp (qsyl (qcomp (qcomp (qcomp c r) (qsyl a (QL.t3_27 _ _))) v) (q96_4 R T R y w))
    (qrSubTake (qsyl (qcomp (qcomp m (qpotLift r)) (qpotLift u)) (q92_133 R R U))
      (qprodIn (qprodIn (qconvIn v) (qsyl h (QL.t3_27 _ _))) (QL.t3_27 _ _)))
/-- ✱96·402 `⊢ : R ∈ Cls → 1 . T ∈ Pot'R . yRy . yTz . yRw . zRw . ⊃ . y = w . y = z`. PM's Dem. By ✱96·4 and R ∈ 1 →
    Cls at the two couples (`qmanyOut`), for ✱71·171. -/
theorem q96_402 [Reducibility S] (R : Sym V (.rel k k)) (U : Sym V (.rel k k)) (w y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPot R fun lam => U ∈ₖ lam))
      (symHolds y R y)) (symHolds y U z)) (symHolds y R w)) (symHolds z R w)) (QF.and (y =ₖ w) (y =ₖ z))) :=
  have h := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have a := qsyl h (QL.t3_26 _ _)
  have b := qsyl a (QL.t3_26 _ _)
  have m := qsyl b (QL.t3_26 _ _)
  have r := qsyl a (QL.t3_27 _ _)
  have e := qmanyOut m r (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
  have p := qpotSelfUnder (qsyl m (qmemGiven R _))
  have t := qsyl (qcomp (qcomp (qcomp (qcomp m p) (qsyl b (QL.t3_27 _ _))) r) (qsyl h (QL.t3_27 _ _)))
    (q96_4 R R U y z)
  qcomp e (qeqTransUnder e (qmanyOut m (QL.t3_27 _ _) t))
/-- ✱96·403 `⊢ : R ∈ Cls → 1 . S, T ∈ Pot'R . yS | Ry . yTz . yRw . zRw . ⊃ . wSy . wSz . y = z`. PM's Dem. By ✱92·133,
    ✱96·4 and ✱92·101. S | R is had by ✱91·282, for ✱91·343. -/
theorem q96_403 [Reducibility S] (R : Sym V (.rel k k)) (T U : Sym V (.rel k k)) (w y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (symPot R fun lam => T ∈ₖ lam)) (symPot R fun lam => U ∈ₖ lam)) (symHolds y (T ❘ₖ R) y))
      (symHolds y U z)) (symHolds y R w)) (symHolds z R w)) (QF.and (QF.and (symHolds w T y) (symHolds w T z))
      (y =ₖ z))) :=
  have h := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have a := qsyl h (QL.t3_26 _ _)
  have b := qsyl a (QL.t3_26 _ _)
  have c := qsyl b (QL.t3_26 _ _)
  have m := qsyl c (QL.t3_26 _ _)
  have t := qsyl c (QL.t3_27 _ _)
  have g := qsyl m (qmemGiven R _)
  have p := qsyl t (q91_282 R T)
  have r := qsyl (qcomp (qcomp m (qpotLift (qpotSelfUnder g))) (qpotLift t)) (q92_133 R R T)
  have f := fun {v : Sym V k} (s : QThm S (imp _ (symHolds v R w)))
      (l : QThm S (imp _ (symHolds v (T ❘ₖ R) v))) =>
    qrSubTake r (qrEqTake (qput (qsymEqSymm (qsym34_21 R̆ₖ T R))) (qprodIn (qconvIn s) l))
  have l := qsyl a (QL.t3_27 _ _)
  have d := qsyl (qcomp (qcomp (qcomp (qcomp m p) (qsyl b (QL.t3_27 _ _))) l) (qsyl h (QL.t3_27 _ _)))
    (q96_4 R (T ❘ₖ R) U y z)
  have i := f (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) l
  have j := f (QL.t3_27 _ _) d
  have one := qsubTake (qmpIff (qsyl m (q92_101 R)) (qpotidUnder g (qextSubL _)))
    (qmpIff (qpotLift t) (qpotidUnder g (qextMemCls T)))
  qcomp (qcomp i j) (qmanyOut one i j)
/-- ✱96·41 `⊢ : R ∈ Cls → 1 . S, T ∈ Pot'R . ySy . yTz . yRw . zRw . ⊃ . y = z`. PM's Dem. The induction is `qtsInd`,
    for ✱91·264·304, with ✱96·402·403. -/
theorem q96_41 [Reducibility S] (R : Sym V (.rel k k)) (T U : Sym V (.rel k k)) (w y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (symPot R fun lam => T ∈ₖ lam)) (symPot R fun lam => U ∈ₖ lam)) (symHolds y T y)) (symHolds y U z))
      (symHolds y R w)) (symHolds z R w)) (y =ₖ z)) :=
  have h := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have a := qsyl h (QL.t3_26 _ _)
  have b := qsyl a (QL.t3_26 _ _)
  have m := qsyl (qsyl b (QL.t3_26 _ _)) (QL.t3_26 _ _)
  have t := qsyl (qsyl b (QL.t3_26 _ _)) (QL.t3_27 _ _)
  have u := qsyl b (QL.t3_27 _ _)
  have d := qsyl h (QL.t3_27 _ _)
  have r := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have s := QL.t3_27 _ _
  have l := qtsInd (φ := fun P => QF.and (symPot R fun lam => P ∈ₖ lam) (imp (symHolds y P y) (y =ₖ z)))
    (Kind.ext_and (qextMemDesc _) (Kind.ext_imp (qextHoldsAny _ _) (Kind.ext_const _))) (qpotOut t)
    (fun τ =>
      have p := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
      have c := qcomp (qcomp (qweak m) p) (qweak u)
      qcomp (qsyl p (q91_282 R _)) (qded (qsyl (qsyl (qcomp (qcomp (qcomp (qcomp (qweak c) (QL.t3_27 _ _))
        (qweak (qweak d))) (qweak (qweak r))) (qweak (qweak s))) (q96_403 R (Arg.app (.rel k k) τ) U w y z))
        (QL.t3_27 _ _))))
    (qcomp (qpotSelfUnder (qsyl m (qmemGiven R _))) (qded (qsyl (qsyl (qcomp (qcomp (qcomp
      (qcomp (qweak (qcomp m u)) (QL.t3_27 _ _)) (qweak d)) (qweak r)) (qweak s)) (q96_402 R U w y z))
      (QL.t3_27 _ _))))
  qimpMpH (qsyl a (QL.t3_27 _ _)) (qsyl l (QL.t3_27 _ _))
/-- ✱96·42 `⊢ : R ∈ Cls → 1 . yRw . zRw . yR_poz . ⊃ . zR_poz`. PM's Dem. By ✱92·111 and the first step of R_po
    (`qrpoFirst`), for ✱92·11·1 and ✱91·52. -/
theorem q96_42 [Reducibility S] (R : Sym V (.rel k k)) (w y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symHolds y R w)) (symHolds z R w))
      (symHolds y R₍ₚₒ₎ₖ z)) (symHolds z R₍ₚₒ₎ₖ z)) :=
  have a := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have t := qsyl (qsyl (qsyl a (QL.t3_26 _ _)) (q92_111 R)) (QL.t3_26 _ _)
  qrEqTake (qput (qsymEqSymm (qrpoFirst R))) (qprodIn (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    (qrSubTake t (qprodIn (qconvIn (qsyl a (QL.t3_27 _ _))) (QL.t3_27 _ _))))
/-- For any x and y, y belongs to the posterity of x just when xR_✱y. -/
theorem qjunctionPost [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (iff (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => y ∈ₖ α) (symHolds x R✱ₖ y)) :=
  qiffOfBoth (qpostGiven R x _) (qholdsLeft _ _ _)
    (qimpIffTransR (qpostUnder R (QL.t2_08 _) (qextMemCls y)) (qmemRelata _ _ _))
/-- ✱96·421 `⊢ :. R ∈ Cls → 1 . y, z ∈ R⃖_✱'x . yRw . zRw . y ≠ z . ⊃ : yR_poy . ∨ . zR_poz`. PM's Dem., by ✱96·303·42,
    in the two orders. -/
theorem q96_421 [Reducibility S] (R : Sym V (.rel k k)) (w x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => y ∈ₖ α)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => z ∈ₖ α)) (symHolds y R w)) (symHolds z R w)) (y ≠ₖ z))
      (.or (symHolds y R₍ₚₒ₎ₖ y) (symHolds z R₍ₚₒ₎ₖ z))) :=
  have a := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have b := qsyl a (QL.t3_26 _ _)
  have c := qsyl b (QL.t3_26 _ _)
  have m := qsyl c (QL.t3_26 _ _)
  have p := qsyl (qsyl c (QL.t3_27 _ _)) (qiffMp (qjunctionPost R x y))
  have q := qsyl (qsyl b (QL.t3_27 _ _)) (qiffMp (qjunctionPost R x z))
  have r := qsyl a (QL.t3_27 _ _)
  have s := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  qorOut (qsyl (qcomp (qcomp (qcomp m p) q) (QL.t3_27 _ _)) (q96_303 R x y z))
    (qsyl (qsyl (qcomp (qweak (qcomp (qcomp m r) s)) (QL.t3_27 _ _)) (q96_42 R w y z)) (qorIn _ _))
    (qsyl (qsyl (qcomp (qweak (qcomp (qcomp m s) r)) (QL.t3_27 _ _)) (q96_42 R w z y)) (QL.t2_2 _ _))
/-- ✱96·431 `⊢ : R ∈ Cls → 1 . y ∈ J_R'x . z ∈ I_R'x . ⊃ . yR_poz`. PM's Dem. By ✱96·303 and ✱96·341. -/
theorem q96_431 [Reducibility S] (R : Sym V (.rel k k)) (x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ 𝐉₍R₎ʻx)) (z ∈ₖ 𝐈₍R₎ʻx)) (symHolds y R₍ₚₒ₎ₖ z)) :=
  have m := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have a := qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qiffMp (q96_101 R x y))
  have b := qsyl (QL.t3_27 _ _) (qiffMp (q96_1 R x z))
  have n := qsyl a (QL.t3_27 _ _)
  have d := qrefute (qextPut (G := fun v => symHolds v R₍ₚₒ₎ₖ v) (qextLoop _) (QL.t3_27 _ _)
    (qweak (qsyl b (QL.t3_27 _ _)))) (qweak n)
  qorOut (qsyl (qcomp (qcomp (qcomp m (qsyl a (QL.t3_26 _ _))) (qsyl b (QL.t3_26 _ _))) d) (q96_303 R x y z))
    (QL.t3_27 _ _)
    (qclash (qsyl (qsyl (qherTake (qweak (qsyl m (q96_341 R x))) (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _))
      (qiffMp (q96_1 R x y))) (QL.t3_27 _ _)) (qweak n))
/-- If under H R is many-one, yR_poy, yR_poz and both y and z precede w, then y = z under H. -/
theorem qjunctionLoop [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {w y z : Sym V k}
    (m : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (l : QThm S (imp H (symHolds y R₍ₚₒ₎ₖ y)))
    (p : QThm S (imp H (symHolds y R₍ₚₒ₎ₖ z))) (r : QThm S (imp H (symHolds y R w)))
    (s : QThm S (imp H (symHolds z R w))) : QThm S (imp H (y =ₖ z)) :=
  qexOut (qsyl l (qiffMp (qrpoAt R y y))) fun τ =>
    have a := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    have b := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
    qexOut (qweak (qsyl p (qiffMp (qrpoAt R y z)))) fun υ =>
      have c := qcomp (qweak (qcomp (qweak m) a)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      have d := qcomp (qcomp c (qweak b)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      qsyl (qcomp (qcomp d (qweak (qweak r))) (qweak (qweak s)))
        (q96_41 R (Arg.app (.rel k k) τ) (Arg.app (.rel k k) υ) w y z)
/-- ✱96·432 `⊢ : R ∈ Cls → 1 . y, z ∈ I_R'x . yRw . zRw . ⊃ . y = z`. PM's Dem. By ✱96·1 and ✱96·41. That a power leads
    from y to z or back is had from ✱96·302. -/
theorem q96_432 [Reducibility S] (R : Sym V (.rel k k)) (w x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ 𝐈₍R₎ʻx)) (z ∈ₖ 𝐈₍R₎ʻx))
      (symHolds y R w)) (symHolds z R w)) (y =ₖ z)) :=
  have h := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have a := qsyl h (QL.t3_26 _ _)
  have m := qsyl a (QL.t3_26 _ _)
  have p := qsyl (qsyl a (QL.t3_27 _ _)) (qiffMp (q96_1 R x y))
  have q := qsyl (qsyl h (QL.t3_27 _ _)) (qiffMp (q96_1 R x z))
  have r := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have s := QL.t3_27 _ _
  have c := qsyl (qcomp (qcomp m (qsyl p (QL.t3_26 _ _))) (qsyl q (QL.t3_26 _ _))) (q96_302 R x y z)
  qorOut c
    (qorOut (qpostCases (QL.t3_27 _ _)) (QL.t3_27 _ _)
      (qjunctionLoop (qweak (qweak m)) (qweak (qweak (qsyl p (QL.t3_27 _ _)))) (QL.t3_27 _ _)
        (qweak (qweak r)) (qweak (qweak s))))
    (qturnUnder (qorOut (qpostCases (QL.t3_27 _ _)) (QL.t3_27 _ _)
      (qjunctionLoop (qweak (qweak m)) (qweak (qweak (qsyl q (QL.t3_27 _ _)))) (QL.t3_27 _ _)
        (qweak (qweak s)) (qweak (qweak r)))))
/-- ✱96·44 `⊢ :. R ∈ Cls → 1 . y, z ∈ R⃖_✱'x . yRw . zRw . y ≠ z . ⊃ : y ∈ I_R'x . ∨ . z ∈ I_R'x` [✱96·421·1] The hint.
    ✱96·421. -/
theorem q96_44 [Reducibility S] (R : Sym V (.rel k k)) (w x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => y ∈ₖ α)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => z ∈ₖ α)) (symHolds y R w)) (symHolds z R w)) (y ≠ₖ z))
      (.or (y ∈ₖ 𝐈₍R₎ʻx) (z ∈ₖ 𝐈₍R₎ʻx))) :=
  have h := qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (QL.t3_26 _ _)
  have a := qsyl (qsyl (qsyl h (QL.t3_26 _ _)) (QL.t3_27 _ _)) (qiffMp (qjunctionPost R x y))
  have b := qsyl (qsyl h (QL.t3_27 _ _)) (qiffMp (qjunctionPost R x z))
  qorOut (q96_421 R w x y z)
    (qsyl (qsyl (qcomp (qweak a) (QL.t3_27 _ _)) (qiffMpr (q96_1 R x y))) (QL.t2_2 _ _))
    (qsyl (qsyl (qcomp (qweak b) (QL.t3_27 _ _)) (qiffMpr (q96_1 R x z))) (qorIn _ _))
/-- ✱96·441 `⊢ :. R ∈ Cls → 1 . y, z ∈ R⃖_✱'x . yRw . zRw . y ≠ z . ⊃ : w ∈ I_R'x : y ∈ J_R'x . z ∈ I_R'x . ∨ . y ∈
    I_R'x . z ∈ J_R'x`. PM's Dem. By ✱96·432·44 and ✱96·341. -/
theorem q96_441 [Reducibility S] (R : Sym V (.rel k k)) (w x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => y ∈ₖ α)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => z ∈ₖ α)) (symHolds y R w)) (symHolds z R w)) (y ≠ₖ z))
      (QF.and (w ∈ₖ 𝐈₍R₎ʻx) (.or (QF.and (y ∈ₖ 𝐉₍R₎ʻx) (z ∈ₖ 𝐈₍R₎ʻx)) (QF.and (y ∈ₖ 𝐈₍R₎ʻx) (z ∈ₖ 𝐉₍R₎ʻx))))) :=
  have a := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have b := qsyl a (QL.t3_26 _ _)
  have c := qsyl b (QL.t3_26 _ _)
  have m := qsyl c (QL.t3_26 _ _)
  have p := qsyl (qsyl c (QL.t3_27 _ _)) (qiffMp (qjunctionPost R x y))
  have q := qsyl (qsyl b (QL.t3_27 _ _)) (qiffMp (qjunctionPost R x z))
  have r := qsyl a (QL.t3_27 _ _)
  have s := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have n := QL.t3_27 _ _
  have t := qsyl m (q96_341 R x)
  qorOut (q96_44 R w x y z)
    (have i := QL.t3_27 _ _
     have j := qsyl (qcomp (qweak (qweak q)) (QL.t3_27 _ _)) (qiffMpr (q96_1 R x z))
     have d := qrefute (qsyl (qcomp (qcomp (qcomp (qweak (qcomp (qweak m) i)) j)
       (qweak (qweak r))) (qweak (qweak s))) (q96_432 R w x y z)) (qweak (qweak n))
     qcomp (qherTake (qweak t) i (qrSubTake (qput (q91_502 R)) (qweak r)))
       (qsyl (qcomp i (qsyl (qcomp (qweak q) d) (qiffMpr (q96_101 R x z)))) (qorIn _ _)))
    (have j := QL.t3_27 _ _
     have i := qsyl (qcomp (qweak (qweak p)) (QL.t3_27 _ _)) (qiffMpr (q96_1 R x y))
     have d := qrefute (qsyl (qcomp (qcomp (qcomp (qcomp (qweak (qweak m)) i) (qweak j))
       (qweak (qweak r))) (qweak (qweak s))) (q96_432 R w x y z)) (qweak (qweak n))
     qcomp (qherTake (qweak t) j (qrSubTake (qput (q91_502 R)) (qweak s)))
       (qsyl (qcomp (qsyl (qcomp (qweak p) d) (qiffMpr (q96_101 R x y))) j) (QL.t2_2 _ _)))
/-- ✱96·442 `⊢ : R ∈ Cls → 1 . y, z ∈ J_R'x . yRw . zRw . ⊃ . y = z` [✱96·44 . Transp] The hint. ✱96·421, for ✱96·44. -/
theorem q96_442 [Reducibility S] (R : Sym V (.rel k k)) (w x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ 𝐉₍R₎ʻx)) (z ∈ₖ 𝐉₍R₎ʻx))
      (symHolds y R w)) (symHolds z R w)) (y =ₖ z)) :=
  have h := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have a := qsyl h (QL.t3_26 _ _)
  have m := qsyl a (QL.t3_26 _ _)
  have p := qsyl (qsyl a (QL.t3_27 _ _)) (qiffMp (q96_101 R x y))
  have q := qsyl (qsyl h (QL.t3_27 _ _)) (qiffMp (q96_101 R x z))
  have i := qsyl (qsyl p (QL.t3_26 _ _)) (qiffMpr (qjunctionPost R x y))
  have j := qsyl (qsyl q (QL.t3_26 _ _)) (qiffMpr (qjunctionPost R x z))
  have c := qcomp (qcomp (qcomp (qcomp m i) j) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (QL.t3_27 _ _)
  qcases (y =ₖ z) (QL.t3_27 _ _) (qorOut (qsyl (qcomp (qweak c) (QL.t3_27 _ _)) (q96_421 R w x y z))
    (qclash (QL.t3_27 _ _) (qweak (qweak (qsyl p (QL.t3_27 _ _)))))
    (qclash (QL.t3_27 _ _) (qweak (qweak (qsyl q (QL.t3_27 _ _))))))

/-! ## ✱96·45 to ✱96·475: the last term of J_R'x -/
/-- ✱96·45 `⊢ : R ∈ Cls → 1 . ⊃ . (J_R'x) ↿ R, (I_R'x) ↿ R ∈ 1 → 1` [✱96·442·432] The hint. ✱96·442·432. "The following
    proposition (✱96·45) is important" (p. 648). -/
theorem q96_45 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and (𝐉₍R₎ʻx ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (𝐈₍R₎ʻx ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) :=
  have f := fun (α : Sym V (.cls k)) (h : ∀ w y z : Sym V k, QThm S (imp
      (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ α)) (z ∈ₖ α))
        (symHolds y R w)) (symHolds z R w)) (y =ₖ z))) =>
    have g := qgivenLimDom (S := S) α R
    have s := qsym35_44 (S := S) α R
    have o := qoneMake (H := R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) g fun φ ψ θ =>
      have a := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qsym35_1 α R _ _))
      have b := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qsym35_1 α R _ _))
      qsyl (qcomp (qcomp (qcomp (qcomp (QL.t3_26 _ _) (qsyl a (QL.t3_26 _ _))) (qsyl b (QL.t3_26 _ _)))
        (qsyl a (QL.t3_27 _ _))) (qsyl b (QL.t3_27 _ _))) (h (Arg.app k θ) (Arg.app k φ) (Arg.app k ψ))
    qsyl (qcomp o (qoneClsSubR (qput g) (QL.t2_08 _) (qput s))) (qiffMpr (q71_103 _))
  qcomp (f 𝐉₍R₎ʻx fun w y z => q96_442 R w x y z) (f 𝐈₍R₎ʻx fun w y z => q96_432 R w x y z)
/-- ✱96·451 `⊢ :. R ∈ Cls → 1 : J_R'x = Λ . ∨ . I_R'x = Λ : ⊃ . (R⃖_✱'x) ↿ R ∈ 1 → 1` [✱96·45·102] The hint. ✱96·45·102.
    x has the premise that some φ! gives it, which PM does not print (`not_qthm_star96_451_without_given`). -/
theorem q96_451 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (.or (𝐉₍R₎ʻx =ₖ Λₖ) (𝐈₍R₎ʻx =ₖ Λₖ))) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  have d := (qrelRelata R✱ₖ).is hx
  have u := QThm.mp (QThm.mp (q96_102 R hx) (QL.t3_26 _ _))
    (qiffMp (d.at (Kind.ext_eqL (Arg.isKind _) _)))
  have e := (qmapLeftRestriction (S := S) R).ext (qextMem (𝟏ₖ ⟶ₖ 𝟏ₖ))
  have a := qsyl (QL.t3_26 _ _) (q96_45 R x)
  qsyl (qorOut (QL.t3_27 _ _)
    (qextPut (G := fun α => α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) e
      (qeqTransUnder (qput u) (qsyl (QL.t3_27 _ _) (qunionNull _ (Arg.given_of_ext (qextIR R x)))))
      (qweak (qsyl a (QL.t3_27 _ _))))
    (qextPut (G := fun α => α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) e
      (qeqTransUnder (qput u) (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapUnionR _ _ _))
        (qput (qsym24_24 (Arg.given_of_ext (qextJR R x)))))) (qweak (qsyl a (QL.t3_26 _ _)))))
    (qiffMpr (d.at e))
/-- ✱96·452 `⊢ :. R ∈ Cls → 1 . ⊃ : ∃!J_R'x . ≡ . x ∈ J_R'x`. PM's Dem. By ✱96·342 and ✱96·101, x being a term of J_R'x.
    -/
theorem q96_452 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (∃!ₖ (𝐉₍R₎ʻx)) (x ∈ₖ 𝐉₍R₎ʻx))) :=
  qiffIn (qexOut (QL.t3_27 _ _) fun φ =>
    let y := Arg.app k φ
    have m := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
    have a := qsyl (QL.t3_27 _ _) (qiffMp (q96_101 R x y))
    have p := qsyl a (QL.t3_26 _ _)
    have e := qancSelf (qancLeft p)
    have n := qrefute (qsyl (qsyl (qherTake (qweak (qsyl m (q96_342 R x)))
      (qsyl (qcomp (qweak e) (QL.t3_27 _ _)) (qiffMpr (q96_1 R x x))) (qweak p))
      (qiffMp (q96_1 R x y))) (QL.t3_27 _ _)) (qweak (qsyl a (QL.t3_27 _ _)))
    qsyl (qcomp e n) (qiffMpr (q96_101 R x x))) (qsyl (QL.t3_27 _ _) (qexOfMem _ _))
/-- ✱96·453 `⊢ :. R ∈ Cls → 1 : xR_pox . ∨ . (R⃖_✱'x) ↿ R_po ⪽ J : ⊃ . (R⃖_✱'x) ↿ R ∈ 1 → 1`. PM's Dem., by
    ✱96·452·104·451. J is diversity. -/
theorem q96_453 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (.or (symHolds x R₍ₚₒ₎ₖ x) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ
      R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ))) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  have g := qorOut (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (qholdsLeft x R₍ₚₒ₎ₖ x))
    (qsyl (QL.t3_27 _ _) (qpostGiven R x (fun α => α ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ)))
  qimpMpH (QL.t2_08 _) (qsyl g (qgivenImp
    (G := fun v => imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (.or (symHolds v R₍ₚₒ₎ₖ v)
      (symDesc (R✱ₖ⃖ₖ ʻₖ v) fun α => α ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ))) (symDesc (R✱ₖ⃖ₖ ʻₖ v) fun α => α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
    (Kind.ext_imp (Kind.ext_and (Kind.ext_const _) (qextOr (qextLoop _) (qextValue _ _))) (qextValue _ _))
    (fun φ =>
      let v := Arg.app k φ
      have hv := (Arg.isKind k).red_p (S := S) φ
      have m := QL.t3_26 _ _
      have i := QThm.mp (q96_104 R hv) (QL.t3_26 _ _)
      have j := qmpIff (qrefute (qweak (QL.t3_27 _ _))
        (qsyl (qsyl (qmpIff (QL.t3_27 _ _) (qweak (qweak (qsyl m (q96_452 R v)))))
          (qiffMp (q96_101 R v v))) (QL.t3_27 _ _)))
        (qsym24_51Under (qput (Arg.given_of_ext (qextJR R v))))
      qsyl (qcomp m (qorOut (QL.t3_27 _ _) (qsyl j (QL.t2_2 _ _))
        (qsyl (qsyl (QL.t3_27 _ _) (qiffMpr i)) (qorIn _ _)))) (q96_451 R hv)) x))
/-- If under H R is many-one, R̆'y belongs to I_R'x and yR_poz, then z belongs to I_R'x under H. -/
theorem qjunctionAhead [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y z : Sym V k}
    (m : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (i : QThm S (imp H (symDesc (R̆ₖ ʻₖ y) fun v => v ∈ₖ 𝐈₍R₎ʻx)))
    (p : QThm S (imp H (symHolds y R₍ₚₒ₎ₖ z))) : QThm S (imp H (z ∈ₖ 𝐈₍R₎ʻx)) :=
  qexOut (qsyl (qmprIff i (qsyl m (q71_371 R y _))) (qiffMp (qsym37_1 R _ y))) fun _ =>
    have r := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
    have t := qsyl (qsyl m (q92_111 R)) (QL.t3_26 _ _)
    qherTake (qweak (qsyl m (q96_342 R x))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qrSubTake (qweak t) (qprodIn (qconvIn r) (qweak p)))
/-- ✱96·46 `⊢ : R ∈ Cls → 1 . y, y' ∈ J_R'x . R̆'y, R̆'y' ∈ I_R'x . ⊃ . y = y'`. PM's Dem. By ✱92·111, ✱96·342 and
    ✱96·303. -/
theorem q96_46 [Reducibility S] (R : Sym V (.rel k k)) (x y y' : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ 𝐉₍R₎ʻx)) (y' ∈ₖ 𝐉₍R₎ʻx))
      (symDesc (R̆ₖ ʻₖ y) fun v => v ∈ₖ 𝐈₍R₎ʻx)) (symDesc (R̆ₖ ʻₖ y') fun v => v ∈ₖ 𝐈₍R₎ʻx)) (y =ₖ y')) :=
  have h := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have a := qsyl h (QL.t3_26 _ _)
  have m := qsyl a (QL.t3_26 _ _)
  have p := qsyl (qsyl a (QL.t3_27 _ _)) (qiffMp (q96_101 R x y))
  have q := qsyl (qsyl h (QL.t3_27 _ _)) (qiffMp (q96_101 R x y'))
  have c := qcomp (qcomp m (qsyl p (QL.t3_26 _ _))) (qsyl q (QL.t3_26 _ _))
  have r := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have s := QL.t3_27 _ _
  qcases (y =ₖ y') (QL.t3_27 _ _) (qorOut (qsyl (qcomp (qweak c) (QL.t3_27 _ _)) (q96_303 R x y y'))
    (qclash (qsyl (qsyl (qjunctionAhead (qweak (qweak m)) (qweak (qweak r)) (QL.t3_27 _ _))
      (qiffMp (q96_1 R x y'))) (QL.t3_27 _ _)) (qweak (qweak (qsyl q (QL.t3_27 _ _)))))
    (qclash (qsyl (qsyl (qjunctionAhead (qweak (qweak m)) (qweak (qweak s)) (QL.t3_27 _ _))
      (qiffMp (q96_1 R x y))) (QL.t3_27 _ _)) (qweak (qweak (qsyl p (QL.t3_27 _ _))))))
/-- Given R under H, y is a maximum of J_R'x iff it is a member in the field with no successor in J_R'x. -/
theorem qjunctionMaxAt [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} (x y : Sym V k)
    (g : QThm S (imp H (symGiven R))) :
    QThm S (imp H (iff (symHolds y (𝐦𝐚𝐱ₖ R) 𝐉₍R₎ʻx)
      (QF.and (y ∈ₖ 𝐉₍R₎ʻx ∩ₖ symFldCls R) (y ∼∈ₖ R ʻʻₖ 𝐉₍R₎ʻx)))) :=
  qimpIffTransL (q93_115 y R _) (qimpIffTransR
    (qrelField.atUnder g (G := fun γ => y ∈ₖ (𝐉₍R₎ʻx ∩ₖ γ) −ₖ (R ʻʻₖ 𝐉₍R₎ʻx))
      ((qmapInterR _).ext ((qmapDiffL _).ext (qextMemCls y)))) (qsym22_32 _ _ _))
/-- If under H y is a maximum of J_R'x and yRw, then w belongs to I_R'x under H. -/
theorem qjunctionNext [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y w : Sym V k}
    (a : QThm S (imp H (symHolds y (𝐦𝐚𝐱ₖ R) 𝐉₍R₎ʻx))) (r : QThm S (imp H (symHolds y R w))) :
    QThm S (imp H (w ∈ₖ 𝐈₍R₎ʻx)) :=
  have h := qmpIff a (qjunctionMaxAt x y (qsyl r (qholdsGivenM _ _ _)))
  have j := qmeetL (qsyl h (QL.t3_26 _ _))
  have p := qancStep (qsyl (qsyl j (qiffMp (q96_101 R x y))) (QL.t3_26 _ _)) r
  qcases (symHolds w R₍ₚₒ₎ₖ w)
    (qsyl (qcomp (qweak p) (QL.t3_27 _ _)) (qiffMpr (q96_1 R x w)))
    (qclash (qsyl (qcomp (qsyl (qcomp (qweak p) (QL.t3_27 _ _)) (qiffMpr (q96_101 R x w))) (qweak r))
      (qimgHas R y w _)) (qweak (qsyl h (QL.t3_27 _ _))))
/-- ✱96·461 `⊢ : R ∈ Cls → 1 . y ∈ J_R'x . R̆'y ∈ I_R'x . ⊃ . y = max_R'J_R'x`. PM's Dem. The value of the maximum is
    put under the hypothesis (`qjunctionMaxAt`), by ✱93·115, ✱96·431 and ✱96·46, for PM's steps with descriptions. -/
theorem q96_461 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ 𝐉₍R₎ʻx)) (symDesc (R̆ₖ ʻₖ y) fun v => v ∈ₖ 𝐈₍R₎ʻx))
      (symDesc (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx) fun v => y =ₖ v)) :=
  have m := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have j := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have i := QL.t3_27 _ _
  have g := qsyl m (qmemGiven R _)
  have p := qsyl (qsyl j (qiffMp (q96_101 R x y))) (QL.t3_26 _ _)
  have n := qabsurd
    (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym37_1 R 𝐉₍R₎ʻx y))) fun φ =>
      have a := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
      have b := qjunctionAhead (qweak (qweak m)) (qweak (qweak i))
        (qrSubTake (qput (q91_502 R)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      qclash (qsyl (qsyl b (qiffMp (q96_1 R x (Arg.app k φ)))) (QL.t3_27 _ _))
        (qsyl (qsyl a (qiffMp (q96_101 R x _))) (QL.t3_27 _ _)))
  have a := qmprIff (qcomp (qmeetIn j (qancRight p)) n) (qjunctionMaxAt x y g)
  have gy := qsyl j (qmemGiven y _)
  qmprIff (qeqSelf gy) (qdescPutUnder (Kind.ext_eqR (Arg.isKind k) y) gy fun φ =>
    let v := Arg.app k φ
    have b := QL.t3_27 _ _
    have u := qmeetL (qsyl (qmpIff b (qjunctionMaxAt x v (qweak g))) (QL.t3_26 _ _))
    qiffIn (qexOut (qweak (qsyl (qmprIff i (qsyl m (q71_371 R y _))) (qiffMp (qsym37_1 R _ y)))) fun θ =>
      have t := qsyl (qcomp (qcomp (qweak (qweak m)) (qweak u)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
        (q96_431 R x v (Arg.app k θ))
      qprodOut (qrEqTake (qput (qrpoFirst R)) t) fun _ =>
        have r := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
        have c := qweak (qweak (qweak m))
        have d := qmpIff (qsyl (qcomp (qjunctionNext (qweak (qweak b)) r) r) (qimgHas R v _ _))
          (qsyl c (q71_371 R v _))
        qsyl (qcomp (qcomp (qcomp (qcomp c (qweak (qweak u))) (qweak (qweak (qweak j)))) d)
          (qweak (qweak (qweak i)))) (q96_46 R x v y))
      (qextPut (G := fun z => symHolds z (𝐦𝐚𝐱ₖ R) 𝐉₍R₎ʻx) (qextHoldsL _ _) (QL.t3_27 _ _) (qweak a)))
/-- ✱96·462 `⊢ : R ∈ Cls → 1 . y ∈ J_R'x . z ∈ I_R'x . yRw . zRw . ⊃ . y = max_R'J_R'x . w = R̆'max_R'J_R'x . z =
    {(I_R'x) ↿ R}'R̆'max_R'J_R'x`. PM's Dem. By ✱96·461 and ✱96·45; the predecessor is had with ✱96·341. -/
theorem q96_462 [Reducibility S] (R : Sym V (.rel k k)) (w x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ 𝐉₍R₎ʻx)) (z ∈ₖ 𝐈₍R₎ʻx))
      (symHolds y R w)) (symHolds z R w)) (QF.and (QF.and (symDesc (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx) fun v => y =ₖ v)
      (symDesc (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)) fun v => w =ₖ v))
      (symDesc (symFnVia (𝐈₍R₎ʻx ↿ₖ R) (fun v => v) (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)))
      fun v => z =ₖ v))) :=
  have h := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have a := qsyl h (QL.t3_26 _ _)
  have m := qsyl a (QL.t3_26 _ _)
  have i := qsyl h (QL.t3_27 _ _)
  have r := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have s := QL.t3_27 _ _
  have wi := qherTake (qsyl m (q96_341 R x)) i (qrSubTake (qput (q91_502 R)) s)
  have d := qmpIff (qsyl (qcomp wi r) (qimgHas R y w _)) (qsyl m (q71_371 R y _))
  have e := qsyl (qcomp a d) (q96_461 R x y)
  have f := qmprIff (qmprIff r (qsyl m (q71_361 R y w))) (qjunctionVia e R̆ₖ (fun v => w =ₖ v))
  have o := qoneL (qsyl (qsyl m (q96_45 R x)) (QL.t3_27 _ _))
  have t := qsyl (qcomp i s) (qiffMpr (qsym35_1 𝐈₍R₎ʻx R z w))
  qcomp (qcomp e f) (qmprIff (qmprIff t (qsyl o (q71_36 _ z w))) (qjunctionVia f _ (fun v => z =ₖ v)))
/-- ✱96·47 `⊢ :. R ∈ Cls → 1 . y, z ∈ R⃖_✱'x . yRw . zRw . y ≠ z . ⊃ : w = R̆'max_R'J_R'x : y = max_R'J_R'x . z =
    {(I_R'x) ↿ R}'R̆'max_R'J_R'x . ∨ . z = max_R'J_R'x . y = {(I_R'x) ↿ R}'R̆'max_R'J_R'x` [✱96·441·462] The hint. By
    ✱96·441·462, for each of the two orders. -/
theorem q96_47 [Reducibility S] (R : Sym V (.rel k k)) (w x y z : Sym V k) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun α => y ∈ₖ α)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => z ∈ₖ α)) (symHolds y R w)) (symHolds z R w)) (y ≠ₖ z))
      (QF.and (symDesc (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)) fun v => w =ₖ v)
      (.or (QF.and (symDesc (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx) fun v => y =ₖ v) (symDesc (symFnVia (𝐈₍R₎ʻx ↿ₖ R) (fun v => v)
      (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx))) fun v => z =ₖ v)) (QF.and (symDesc (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)
      fun v => z =ₖ v) (symDesc (symFnVia (𝐈₍R₎ʻx ↿ₖ R) (fun v => v) (symFnVia R̆ₖ (fun v => v)
      (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx))) fun v => y =ₖ v))))) :=
  have a := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have m := qsyl (qsyl (qsyl a (QL.t3_26 _ _)) (QL.t3_26 _ _)) (QL.t3_26 _ _)
  have r := qsyl a (QL.t3_27 _ _)
  have s := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have b := qcomp (qcomp (qweak m) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
  qorOut (qsyl (q96_441 R w x y z) (QL.t3_27 _ _))
    (have d := qsyl (qcomp (qcomp b (qweak r)) (qweak s)) (q96_462 R w x y z)
     have e := qsyl d (QL.t3_26 _ _)
     qcomp (qsyl e (QL.t3_27 _ _)) (qsyl (qcomp (qsyl e (QL.t3_26 _ _)) (qsyl d (QL.t3_27 _ _))) (QL.t2_2 _ _)))
    (have c := qcomp (qcomp (qweak m) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
     have d := qsyl (qcomp (qcomp c (qweak s)) (qweak r)) (q96_462 R w x z y)
     have e := qsyl d (QL.t3_26 _ _)
     qcomp (qsyl e (QL.t3_27 _ _)) (qsyl (qcomp (qsyl e (QL.t3_26 _ _)) (qsyl d (QL.t3_27 _ _))) (qorIn _ _)))
/-- If under H x is in J_R'x and I_R'x is nonempty, some member of J_R'x leads in one step into I_R'x. -/
theorem qjunctionEnter [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x : Sym V k}
    (j : QThm S (imp H (x ∈ₖ 𝐉₍R₎ʻx))) (i : QThm S (imp H (∃!ₖ (𝐈₍R₎ʻx)))) :
    QThm S (imp H (∃!ₖ (𝐉₍R₎ʻx ∩ₖ (R ʻʻₖ 𝐈₍R₎ʻx)))) :=
  let J := 𝐉₍R₎ʻx
  let I := 𝐈₍R₎ʻx
  let E := ∃!ₖ (J ∩ₖ (R ʻʻₖ I))
  have c : QThm S (imp (QF.and H (.neg E)) (R̆ₖ ʻʻₖ J ⊂ₖ J)) :=
    qherMake fun φ θ =>
      let y := Arg.app k φ
      let w := Arg.app k θ
      have a := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
      have r := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
      have p := qancStep (qsyl (qsyl a (qiffMp (q96_101 R x y))) (QL.t3_26 _ _)) r
      have n := qrefute (qsyl (qmeetIn (qweak a) (qsyl (qcomp
        (qsyl (qcomp (qweak p) (QL.t3_27 _ _)) (qiffMpr (q96_1 R x w))) (qweak r))
        (qimgHas R y w I))) (qexOfMem y _)) (qweak (qweak (QL.t3_27 _ _)))
      qsyl (qcomp p n) (qiffMpr (q96_101 R x w))
  qcases E (QL.t3_27 _ _) (qexOut (qweak i) fun φ =>
    have h := qsyl (QL.t3_27 _ _) (qiffMp (q96_1 R x (Arg.app k φ)))
    have u := qancTake (qsyl h (QL.t3_26 _ _)) (qweak c) (qweak (qweak j))
    qclash (qsyl h (QL.t3_27 _ _)) (qsyl (qsyl u (qiffMp (q96_101 R x _))) (QL.t3_27 _ _)))
/-- If under H R is many-one and w belongs to I_R'x, some member of I_R'x precedes w under H. -/
theorem qjunctionPrev [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x w : Sym V k}
    (m : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (i : QThm S (imp H (w ∈ₖ 𝐈₍R₎ʻx))) :
    QThm S (imp H (symEx fun z => QF.and (z ∈ₖ 𝐈₍R₎ʻx) (symHolds z R w))) :=
  have l := qsyl (qsyl i (qiffMp (q96_1 R x w))) (QL.t3_27 _ _)
  qprodOut (qrSubTake (qput (q91_512 R)) l) fun φ =>
    qjunctionEx φ (qcomp (qherTake (qweak (qsyl m (q96_342 R x))) (qweak i) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
      (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
/-- Without a number, after ✱96·47: `⊢ : R ∈ Cls → 1 . ∃!J_R'x . ∃!I_R'x . ⊃ . (∃y, z, w) . y, z ∈ R⃖_✱'x . yRw . zRw .
    y ≠ z`. PM leaves the proof to do ("It remains to prove"). An edge from J_R'x to I_R'x (`qjunctionEnter`) gives y
    and w, and the predecessor of w in I_R'x is z. "We still have to prove" it. "This is effected in the following
    propositions", ✱96·472 to ✱96·474. -/
theorem q96_47_a [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (∃!ₖ (𝐉₍R₎ʻx))) (∃!ₖ (𝐈₍R₎ʻx)))
      (symEx fun y => symEx fun z => symEx fun w => QF.and
      (QF.and (QF.and (QF.and (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => y ∈ₖ α) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => z ∈ₖ α))
      (symHolds y R w)) (symHolds z R w)) (y ≠ₖ z))) :=
  have m := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have j := qmpIff (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsyl m (q96_452 R x))
  qexOut (qjunctionEnter j (QL.t3_27 _ _)) fun φ =>
    have a := qmeetL (QL.t3_27 _ _)
    qexOut (qsyl (qmeetR (QL.t3_27 _ _)) (qiffMp (qsym37_1 R _ (Arg.app k φ)))) fun θ =>
      have r := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
      qexOut (qjunctionPrev (qweak (qweak m)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) fun ψ =>
        have b := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
        have s := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
        let y := Arg.app k φ
        let z := Arg.app k ψ
        have p := qsyl (qweak (qweak a)) (qiffMp (q96_101 R x y))
        have q := qsyl b (qiffMp (q96_1 R x z))
        have n := qrefute (qextPut (G := fun v => symHolds v R₍ₚₒ₎ₖ v) (qextLoop _) (QL.t3_27 _ _)
          (qweak (qsyl q (QL.t3_27 _ _)))) (qweak (qsyl p (QL.t3_27 _ _)))
        have u := qsyl (qsyl p (QL.t3_26 _ _)) (qiffMpr (qjunctionPost R x y))
        have v := qsyl (qsyl q (QL.t3_26 _ _)) (qiffMpr (qjunctionPost R x z))
        qjunctionEx φ (qjunctionEx ψ (qjunctionEx θ (qcomp (qcomp (qcomp (qcomp u v) (qweak r)) s) n)))
/-- Without a number, after ✱96·47: `⊢ : R ∈ Cls → 1 . ∃!J_R'x . ∃!I_R'x . ⊃ . (∃y, z, w) . y ∈ J_R'x . z ∈ I_R'x . yRw
    . zRw`. PM leaves the proof to do. The same two terms; ✱96·472·474, which PM has for it, come after it. It "comes to
    the same thing" as the formula before it, "because of ✱96·441". -/
theorem q96_47_b [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (∃!ₖ (𝐉₍R₎ʻx))) (∃!ₖ (𝐈₍R₎ʻx)))
      (symEx fun y => symEx fun z => symEx fun w => QF.and (QF.and (QF.and (y ∈ₖ 𝐉₍R₎ʻx) (z ∈ₖ 𝐈₍R₎ʻx))
      (symHolds y R w)) (symHolds z R w))) :=
  have m := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have j := qmpIff (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsyl m (q96_452 R x))
  qexOut (qjunctionEnter j (QL.t3_27 _ _)) fun φ =>
    have a := qmeetL (QL.t3_27 _ _)
    qexOut (qsyl (qmeetR (QL.t3_27 _ _)) (qiffMp (qsym37_1 R _ (Arg.app k φ)))) fun θ =>
      have r := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
      qexOut (qjunctionPrev (qweak (qweak m)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) fun ψ =>
        have b := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
        have s := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
        qjunctionEx φ (qjunctionEx ψ (qjunctionEx θ (qcomp (qcomp (qcomp (qweak (qweak a)) b) (qweak r)) s)))
/-- ✱96·472 `⊢ : R ∈ Cls → 1 . ∃!J_R'x . ∃!I_R'x . ⊃ . (∃y) . y ∈ J_R'x . R̆'y ∈ I_R'x`. PM's Dem. By ✱96·452: if J_R'x
    had no successor in I_R'x, it would be hereditary (`qjunctionEnter`). -/
theorem q96_472 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (∃!ₖ (𝐉₍R₎ʻx))) (∃!ₖ (𝐈₍R₎ʻx))) (symEx fun y => QF.and
      (y ∈ₖ 𝐉₍R₎ʻx) (symDesc (R̆ₖ ʻₖ y) fun v => v ∈ₖ 𝐈₍R₎ʻx))) :=
  have m := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have j := qmpIff (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsyl m (q96_452 R x))
  qexOut (qjunctionEnter j (QL.t3_27 _ _)) fun φ =>
    qjunctionEx φ (qcomp (qmeetL (QL.t3_27 _ _))
      (qmpIff (qmeetR (QL.t3_27 _ _)) (qweak (qsyl m (q71_371 R (Arg.app k φ) _)))))
/-- ✱96·473 `⊢ : R ∈ Cls → 1 . ∃!J_R'x . ∃!I_R'x . ⊃ . E!max_R'J_R'x . E!R̆'max_R'J_R'x` [✱96·461·472] The hint.
    ✱96·461·472. -/
theorem q96_473 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (∃!ₖ (𝐉₍R₎ʻx))) (∃!ₖ (𝐈₍R₎ʻx)))
      (QF.and (symE (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)) (symE (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx))))) :=
  qexOut (q96_472 R x) fun φ =>
    have m := qweak (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
    have i := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
    have e := qsyl (qcomp (qcomp m (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) i) (q96_461 R x (Arg.app k φ))
    qcomp (qsyl e (Kind.descE _)) (qsyl (qmprIff i (qjunctionVia e R̆ₖ (fun v => v ∈ₖ 𝐈₍R₎ʻx))) (Kind.descE _))
/-- ✱96·474 `⊢ : R ∈ Cls → 1 . w = R̆'max_R'J_R'x . ⊃ . E!{(I_R'x) ↿ R}'w . E!max_R'J_R'x . {(J_R'x) ↿ R}'w =
    max_R'J_R'x`. PM's Dem. By ✱93·115, ✱71·36 and ✱91·512, the descriptions being replaced by their values. The Dem.
    cites ✱93·11, on min, where ✱93·115, on max, is meant. -/
theorem q96_474 [Reducibility S] (R : Sym V (.rel k k)) (w x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx))
      fun v => w =ₖ v)) (QF.and (QF.and (symE ((𝐈₍R₎ʻx ↿ₖ R) ʻₖ w)) (symE (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)))
      (symDesc (((𝐉₍R₎ʻx ↿ₖ R)) ʻₖ w) fun u => symDesc (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx) fun v => u =ₖ v))) :=
  let M := 𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx
  let J := 𝐉₍R₎ʻx ↿ₖ R
  let I := 𝐈₍R₎ʻx ↿ₖ R
  have m := QL.t3_26 _ _
  have d := qsyl (QL.t3_27 _ _) (qeqDescTake (Φ := symFnVia R̆ₖ (fun v => v) M)
    (Kind.ext_desc (F := fun y v => symHolds v R̆ₖ y) M fun _ => qextHoldsL _ _)
    (qdescOut M fun _ => qholdsLeft _ _ _))
  have e := qsyl d (Kind.descE _)
  have o := qsyl m (q96_45 R x)
  qexOut (qsyl d (qdescTake M _)) fun φ =>
    let y := Arg.app k φ
    have a := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    have r := qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
    have j := qmeetL (qsyl (qmpIff a (qjunctionMaxAt x y (qsyl r (qholdsGivenM _ _ _)))) (QL.t3_26 _ _))
    have i := qjunctionNext a r
    have u := qexOut (qjunctionPrev (qweak m) i) fun ψ =>
      qimpMpH (qsyl (QL.t3_27 _ _) (qiffMpr (qsym35_1 𝐈₍R₎ʻx R _ w)))
        (qsyl (qweak (qweak (qoneL (qsyl o (QL.t3_27 _ _))))) (qholdsE I w (Arg.app k ψ)))
    have v := qmprIff (qsyl (qcomp j r) (qiffMpr (qsym35_1 𝐉₍R₎ʻx R y w)))
      (qweak (qsyl (qoneL (qsyl o (QL.t3_26 _ _))) (q71_36 J y w)))
    have f := qmprIff a (qweak (qsyl e (qsym30_4 (Φ := M) (qextHoldsL _ _) (qholdsLeft y _ _))))
    qcomp (qcomp u (qweak e)) (qmprIff f (qsyl v (qdescWhere _ (qextEqDesc M) y)))
/-- If under H R is many-one and w is the successor of the maximum of J_R'x, it has predecessors in J and I. -/
theorem qjunctionBoth [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x w : Sym V k}
    (m : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (e : QThm S (imp H (symDesc (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)) fun v => w =ₖ v))) :
    QThm S (imp H (QF.and (symEx fun y => QF.and (y ∈ₖ 𝐉₍R₎ʻx) (symHolds y R w))
      (symEx fun z => QF.and (z ∈ₖ 𝐈₍R₎ʻx) (symHolds z R w)))) :=
  have a := qsyl (qcomp m e) (q96_474 R w x)
  have j := qsyl (qsyl a (QL.t3_27 _ _)) (Kind.descE _)
  have i := qsyl (qsyl a (QL.t3_26 _ _)) (QL.t3_26 _ _)
  qcomp (qexOut (qsyl j (Arg.isKind k).exOf) fun φ =>
      qjunctionEx φ (qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 𝐉₍R₎ʻx R _ w))))
    (qexOut (qsyl i (Arg.isKind k).exOf) fun φ =>
      qjunctionEx φ (qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 𝐈₍R₎ʻx R _ w))))
/-- ✱96·475 `⊢ :. R ∈ Cls → 1 . ⊃ : E!R̆'max_R'J_R'x . ≡ . ∃!J_R'x . ∃!I_R'x` [✱96·473·474] The hint. ✱96·473·474. "This
    proposition and ✱96·45·47 embody the main results of this number" (p. 651). -/
theorem q96_475 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (symE (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)))
      (QF.and (∃!ₖ (𝐉₍R₎ʻx)) (∃!ₖ (𝐈₍R₎ʻx))))) :=
  qiffIn (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym14_204 _))) fun _ =>
    have h := qjunctionBoth (qweak (QL.t3_26 _ _)) (QL.t3_27 _ _)
    qcomp (qexOut (qsyl h (QL.t3_26 _ _)) fun _ =>
        qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qexOfMem _ _))
      (qexOut (qsyl h (QL.t3_27 _ _)) fun _ =>
        qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qexOfMem _ _)))
    (qsyl (qsyl (qcomp (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
      (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (q96_473 R x)) (QL.t3_27 _ _))

/-! ## ✱96·48 to ✱96·52: one-one relations -/
/-- The referents of w for R restricted to the posterity of x are the descendants of x that precede w. -/
theorem qjunctionRef [Reducibility S] (R : Sym V (.rel k k)) (x y w : Sym V k) :
    QThm S (iff (y ∈ₖ symRefCls (symRelCls R✱ₖ x ↿ₖ R) w) (QF.and (symHolds x R✱ₖ y) (symHolds y R w))) :=
  qiffTrans (qmemReferents _ y w) (qiffTrans (qsym35_1 _ R y w) (qandCongrL _ (qmemRelata R✱ₖ x y)))
/-- If under H R is many-one and w is the successor of the maximum of J_R'x, exactly two descendants of x precede w. -/
theorem qjunctionPair [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x w : Sym V k}
    (m : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (e : QThm S (imp H (symDesc (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)) fun v => w =ₖ v))) :
    QThm S (imp H (symRefCls (symRelCls R✱ₖ x ↿ₖ R) w ∈ₖ 𝟐ₖ)) :=
  let T := symRelCls R✱ₖ x ↿ₖ R
  let A := symRefCls T w
  have c := qjunctionBoth m e
  qexOut (qsyl c (QL.t3_26 _ _)) fun φ =>
    qexOut (qweak (qsyl c (QL.t3_27 _ _))) fun θ =>
      let y := Arg.app k φ
      let z := Arg.app k θ
      have a := qweak (QL.t3_27 _ _)
      have b := QL.t3_27 _ _
      have p := qsyl (qsyl a (QL.t3_26 _ _)) (qiffMp (q96_101 R x y))
      have q := qsyl (qsyl b (QL.t3_26 _ _)) (qiffMp (q96_1 R x z))
      have n := qrefute (qextPut (G := fun v => symHolds v R₍ₚₒ₎ₖ v) (qextLoop _) (QL.t3_27 _ _)
        (qweak (qsyl q (QL.t3_27 _ _)))) (qweak (qsyl p (QL.t3_27 _ _)))
      have i := qsyl (qcomp (qsyl p (QL.t3_26 _ _)) (qsyl a (QL.t3_27 _ _))) (qiffMpr (qjunctionRef R x y w))
      have j := qsyl (qcomp (qsyl q (QL.t3_26 _ _)) (qsyl b (QL.t3_27 _ _))) (qiffMpr (qjunctionRef R x z w))
      have o := qweak (qweak (qsyl m (q96_45 R x)))
      have d := qsymEqH ((qkfunReferents T).1 w) (qgivenUnion (symUnit y) (symUnit z)) fun ψ =>
        let v := Arg.app k ψ
        have h := qsyl (QL.t3_27 _ _) (qiffMp (qjunctionRef R x v w))
        have r := qweak (qsyl h (QL.t3_27 _ _))
        have u := qcomp (qweak (qsyl h (QL.t3_26 _ _))) (QL.t3_27 _ _)
        qiffIn (qcases (symHolds v R₍ₚₒ₎ₖ v)
          (qjoinR (qsyl (qoneOut (qweak (qweak (qoneL (qsyl o (QL.t3_27 _ _)))))
            (qsyl (qcomp (qsyl u (qiffMpr (q96_1 R x v))) r) (qiffMpr (qsym35_1 𝐈₍R₎ʻx R v w)))
            (qweak (qweak (qsyl b (qiffMpr (qsym35_1 𝐈₍R₎ʻx R z w)))))) (qiffMpr (qmemUnit v z))))
          (qjoinL (qsyl (qoneOut (qweak (qweak (qoneL (qsyl o (QL.t3_26 _ _)))))
            (qsyl (qcomp (qsyl (qcomp (qweak (qsyl h (QL.t3_26 _ _))) (QL.t3_27 _ _))
              (qiffMpr (q96_101 R x v))) (qweak (qsyl h (QL.t3_27 _ _)))) (qiffMpr (qsym35_1 𝐉₍R₎ʻx R v w)))
            (qweak (qweak (qsyl a (qiffMpr (qsym35_1 𝐉₍R₎ʻx R y w)))))) (qiffMpr (qmemUnit v y)))))
          (qjoinOut (QL.t3_27 _ _)
            (qextPut (G := fun v => v ∈ₖ A) (qextMem A) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit v y))) (qweak (qweak i)))
            (qextPut (G := fun v => v ∈ₖ A) (qextMem A) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit v z)))
              (qweak (qweak j))))
      qextPut (G := fun α => α ∈ₖ 𝟐ₖ) (qextMem 𝟐ₖ) d (qsyl n (qiffMpr (qcoupleTwo φ θ)))
/-- ✱96·48 `⊢ :. R ∈ Cls → 1 . S = (R⃖_✱'x) ↿ R . w ∈ R⃖_po'x . ⊃ : ∼(w = R̆'max_R'J_R'x) . ≡ . S⃗'w ∈ 1 : w =
    R̆'max_R'J_R'x . ≡ . S⃗'w ∈ 2`. PM's Dem. By ✱54·54 and ✱96·45 at the two predecessors. "we write ∼(w =
    R̆'max_R'J_R'x) rather than w ≠ R̆'max_R'J_R'x, because the latter implies the existence of R̆'max_R'J_R'x" (p.
    651). -/
theorem q96_48 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) (w x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => T =ₖ α ↿ₖ R))
      (symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun α => w ∈ₖ α))
      (QF.and (iff (.neg (symDesc (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)) fun v => w =ₖ v))
      (symDesc (T⃗ₖ ʻₖ w) fun α => α ∈ₖ 𝟏ₖ)) (iff (symDesc (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx))
      fun v => w =ₖ v) (symDesc (T⃗ₖ ʻₖ w) fun α => α ∈ₖ 𝟐ₖ)))) :=
  let U := symRelCls R✱ₖ x ↿ₖ R
  let A := symRefCls U w
  let E := symDesc (symFnVia R̆ₖ (fun v => v) (𝐦𝐚𝐱ₖ R ʻₖ 𝐉₍R₎ʻx)) fun v => w =ₖ v
  have m := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have d := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have g := qsyl d (qpostGiven R x (fun α => T =ₖ α ↿ₖ R))
  have p := qsyl (qmpIff (QL.t3_27 _ _) ((qrelRelata R₍ₚₒ₎ₖ).atUnder g (qextMemCls w)))
    (qiffMp (qmemRelata R₍ₚₒ₎ₖ x w))
  have gw := qsyl p (qholdsRight _ _ _)
  have e := qmpIff d (qpostUnder R g (G := fun α => T =ₖ α ↿ₖ R)
    ((qmapLeftRestriction R).ext (Kind.ext_eqR (Arg.isKind _) T)))
  have f := qsymEqH ((qkfunReferents (S := S) T).1 w) ((qkfunReferents U).1 w) fun _ =>
    qimpIffTransL (qmemReferents T _ w) (qimpIffTransR (qsyl e (qextHoldsAny _ w _ _))
      (qiffSymm (qmemReferents U _ w)))
  have b := qprodOut (qrSubTake (qput (q91_512 R)) p) fun _ =>
    qsyl (qsyl (QL.t3_27 _ _) (qiffMpr (qjunctionRef R x _ w))) (qexOfMem _ A)
  have l := qsyl (qsyl (qsyl (qiffMp (q54_54 (S := S) A)) (QL.t3_27 _ _)) (qiffMpr (q52_41 A))) (QL.t3_27 _ _)
  have two := qjunctionPair (qweak m) (QL.t3_27 _ E)
  have one := qiffIn (qsyl two l)
    (qexOut (qsyl (qcomp (qweak b) (QL.t3_27 _ _)) (qiffMp (q52_41 A))) fun φ =>
      qexOut (QL.t3_27 _ _) fun θ =>
        let y := Arg.app k φ
        let z := Arg.app k θ
        have h := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
        have i := qsyl (qsyl h (QL.t3_26 _ _)) (qiffMp (qjunctionRef R x y w))
        have j := qsyl (qsyl h (QL.t3_27 _ _)) (qiffMp (qjunctionRef R x z w))
        have u := qsyl (qsyl i (QL.t3_26 _ _)) (qiffMpr (qjunctionPost R x y))
        have v := qsyl (qsyl j (QL.t3_26 _ _)) (qiffMpr (qjunctionPost R x z))
        have c := qcomp (qcomp (qweak (qweak (qweak m))) u) v
        qsyl (qsyl (qcomp (qcomp (qcomp c (qsyl i (QL.t3_27 _ _))) (qsyl j (QL.t3_27 _ _)))
          (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (q96_47 R w x y z)) (QL.t3_26 _ _))
  have a := qimpIffTransR (qnegUnder one) (qiffSymm (QL.t4_13 _))
  have t := qiffIn two (qmprIff (qsyl (QL.t3_27 _ _) l) (qweak one))
  qcomp (qimpIffTrans a (qimpIffSymm (qimpIffTrans ((qrelReferents T).atUnder gw (qextMem 𝟏ₖ))
      (qsyl f (qextMem 𝟏ₖ _ _)))))
    (qimpIffTrans t (qimpIffSymm (qimpIffTrans ((qrelReferents T).atUnder gw (qextMem 𝟐ₖ))
      (qsyl f (qextMem 𝟐ₖ _ _)))))
/-- If under H R is many-one and its restriction to the posterity of x is one-many, I_R'x or J_R'x is null. -/
theorem qjunctionSingle [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x : Sym V k}
    (m : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (o : QThm S (imp H (symRelCls R✱ₖ x ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) :
    QThm S (imp H (.or (𝐈₍R₎ʻx =ₖ Λₖ) (𝐉₍R₎ʻx =ₖ Λₖ))) :=
  let A := symRelCls R✱ₖ x
  have n : QThm S (imp (QF.and H (∃!ₖ (𝐈₍R₎ʻx))) (.neg (∃!ₖ (𝐉₍R₎ʻx)))) :=
    qabsurd (qexOut (qsyl (qcomp (qcomp (qweak (qweak m)) (QL.t3_27 _ _)) (qweak (QL.t3_27 _ _)))
      (q96_47_a R x)) fun φ => qexOut (QL.t3_27 _ _) fun ψ => qexOut (QL.t3_27 _ _) fun θ =>
        let y := Arg.app k φ
        let z := Arg.app k ψ
        let w := Arg.app k θ
        have b := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
        have c := qsyl b (QL.t3_26 _ _)
        have d := qsyl c (QL.t3_26 _ _)
        have p := qsyl (qsyl (qsyl d (QL.t3_26 _ _)) (qiffMp (qjunctionPost R x y))) (qiffMpr (qmemRelata _ _ _))
        have q := qsyl (qsyl (qsyl d (QL.t3_27 _ _)) (qiffMp (qjunctionPost R x z))) (qiffMpr (qmemRelata _ _ _))
        have r := qsyl (qcomp p (qsyl c (QL.t3_27 _ _))) (qiffMpr (qsym35_1 A R y w))
        have s := qsyl (qcomp q (qsyl b (QL.t3_27 _ _))) (qiffMpr (qsym35_1 A R z w))
        qclash (qoneOut (qweak (qweak (qweak (qweak (qweak o))))) r s) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
  qcases (∃!ₖ (𝐈₍R₎ʻx))
    (qsyl (qmpIff n (qsym24_51Under (qput (Arg.given_of_ext (qextJR R x))))) (qorIn _ _))
    (qsyl (qmpIff (QL.t3_27 _ _) (qsym24_51Under (qput (Arg.given_of_ext (qextIR R x))))) (QL.t2_2 _ _))
/-- ✱96·49 `⊢ :: R ∈ Cls → 1 . x ∈ D'R . ⊃ :. (R⃖_✱'x) ↿ R ∈ 1 → 1 . ≡ : I_R'x = Λ . ∨ . J_R'x = Λ`. PM's Dem. By
    ✱96·475, and the first of the two propositions after ✱96·47 with ✱96·47 itself, for ✱96·48. The second edition has
    it without x ∈ D'R. -/
theorem q96_49 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α))
      (iff (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (.or (𝐈₍R₎ʻx =ₖ Λₖ) (𝐉₍R₎ʻx =ₖ Λₖ)))) :=
  let A := symRelCls R✱ₖ x
  have m := QL.t3_26 _ _
  have g := qsyl (QL.t3_27 _ _) (qdescOut _ fun _ => qmemGiven x _)
  have d := qpostUnder R g (G := fun α => α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) ((qmapLeftRestriction R).ext (qextMem _))
  qimpIffTrans d (qiffIn (qjunctionSingle (qweak m) (qoneL (QL.t3_27 _ _)))
    (have o := qoneMake (qgivenLimDom (S := S) A R) fun φ ψ θ =>
       let y := Arg.app k φ
       let z := Arg.app k ψ
       let w := Arg.app k θ
       have p := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qsym35_1 A R y w))
       have q := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qsym35_1 A R z w))
       have a := qsyl (qsyl (qsyl p (QL.t3_26 _ _)) (qiffMp (qmemRelata _ _ _))) (qiffMpr (qjunctionPost R x y))
       have b := qsyl (qsyl (qsyl q (QL.t3_26 _ _)) (qiffMp (qmemRelata _ _ _))) (qiffMpr (qjunctionPost R x z))
       have c := qcomp (qcomp (qweak (qweak m)) a) b
       have t := qcomp (qcomp c (qsyl p (QL.t3_27 _ _))) (qsyl q (QL.t3_27 _ _))
       have e := qsyl (qsyl (qsyl (qcomp (qweak t) (QL.t3_27 _ _)) (q96_47 R w x y z)) (QL.t3_26 _ _)) (Kind.descE _)
       have h := qmpIff e (qweak (qweak (qweak (qsyl m (q96_475 R x)))))
       qcases (y =ₖ z) (QL.t3_27 _ _) (qorOut (qweak (qweak (QL.t3_27 _ _)))
         (qclash (qweak (qsyl h (QL.t3_27 _ _))) (qsyl (QL.t3_27 _ _) (qsym24_51 _)))
         (qclash (qweak (qsyl h (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (qsym24_51 _))))
     qsyl (qcomp o (qweak (qsyl m (q71_261 A R)))) (qiffMpr (q71_103 _))))
/-- ✱96·491 `⊢ :. R ∈ 1 → 1 . ⊃ : I_R'x = Λ . ∨ . J_R'x = Λ`. If both classes were not null, R ∈ 1 → Cls would make the
    two predecessors one (`qjunctionSingle`). PM has ✱96·49. -/
theorem q96_491 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (.or (𝐈₍R₎ʻx =ₖ Λₖ) (𝐉₍R₎ʻx =ₖ Λₖ))) :=
  qjunctionSingle (qoneR (QL.t2_08 _)) (qoneClsSub (qput (qgivenLimDom _ R))
    (qoneL (QL.t2_08 _)) (qput (qsym35_44 (symRelCls R✱ₖ x) R)))
/-- ✱96·492 `⊢ :. R ∈ 1 → 1 . x ∈ D'R . ⊃ : ∼(xR_pox) . ≡ . I_R'x = Λ : xR_pox . ≡ . J_R'x = Λ`. PM's Dem. By ✱96·1·101
    and ✱96·491. -/
theorem q96_492 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α))
      (QF.and (iff (.neg (symHolds x R₍ₚₒ₎ₖ x)) (𝐈₍R₎ʻx =ₖ Λₖ)) (iff (symHolds x R₍ₚₒ₎ₖ x) (𝐉₍R₎ʻx =ₖ Λₖ)))) :=
  have p := qdomOut (qsyl (QL.t3_27 _ _) (qrelDom.imp R (qextMemCls x))) fun _ =>
    qancSelf (qfieldLeft (QL.t3_27 _ _))
  have d := qsyl (QL.t3_26 _ _) (q96_491 R x)
  have i := qsyl (qsyl (qcomp (qweak p) (QL.t3_27 _ _)) (qiffMpr (q96_1 R x x))) (qexOfMem _ _)
  have j := qsyl (qsyl (qcomp (qweak p) (QL.t3_27 _ _)) (qiffMpr (q96_101 R x x))) (qexOfMem _ _)
  qcomp (qiffIn (qorOut (qweak d) (QL.t3_27 _ _) (qclash (qweak j) (qsyl (QL.t3_27 _ _) (qsym24_51 _))))
      (qrefute (qsyl (qandMono (QL.t3_26 _ _) (QL.t2_08 _)) i) (qweak (qsyl (QL.t3_27 _ _) (qsym24_51 _)))))
    (qiffIn (qorOut (qweak d) (qclash (qweak i) (qsyl (QL.t3_27 _ _) (qsym24_51 _))) (QL.t3_27 _ _))
      (qsyl (qrefute (qsyl (qandMono (QL.t3_26 _ _) (QL.t2_08 _)) j)
        (qweak (qsyl (QL.t3_27 _ _) (qsym24_51 _)))) (qiffMpr (QL.t4_13 _))))
/-- If under H R is many-one and y and z belong to J_R'x and R''I_R'x, then y = z under H. -/
theorem qjunctionTailEq [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y z : Sym V k}
    (m : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (a : QThm S (imp H (y ∈ₖ 𝐉₍R₎ʻx ∩ₖ (R ʻʻₖ 𝐈₍R₎ʻx))))
    (b : QThm S (imp H (z ∈ₖ 𝐉₍R₎ʻx ∩ₖ (R ʻʻₖ 𝐈₍R₎ʻx)))) : QThm S (imp H (y =ₖ z)) :=
  have j := qcomp (qcomp m (qmeetL a)) (qmeetL b)
  qsyl (qcomp (qcomp j (qmpIff (qmeetR a) (qsyl m (q71_371 R y _))))
    (qmpIff (qmeetR b) (qsyl m (q71_371 R z _)))) (q96_46 R x y z)
/-- Without a number, after ✱96·492: `⊢ : R ∈ Cls → 1 . ∃!J_R'x . ∃!I_R'x . ⊃ . I_R'x ∩ R̆''J_R'x ∈ 1 . J_R'x ∩ R''I_R'x
    ∈ 1`. PM gives no proof. ✱52·16 and ✱96·46. The words before it: "not being needed in the sequel, are merely stated"
    (p. 652). -/
theorem q96_492_a [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (∃!ₖ (𝐉₍R₎ʻx))) (∃!ₖ (𝐈₍R₎ʻx)))
      (QF.and (𝐈₍R₎ʻx ∩ₖ (R̆ₖ ʻʻₖ 𝐉₍R₎ʻx) ∈ₖ 𝟏ₖ) (𝐉₍R₎ʻx ∩ₖ (R ʻʻₖ 𝐈₍R₎ʻx) ∈ₖ 𝟏ₖ))) :=
  let I := 𝐈₍R₎ʻx
  let J := 𝐉₍R₎ʻx
  have m := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have j := qmpIff (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsyl m (q96_452 R x))
  have a := qjunctionEnter j (QL.t3_27 _ _)
  have b := qexOut a fun φ =>
    have u := qmeetL (QL.t3_27 _ _)
    qexOut (qsyl (qmeetR (QL.t3_27 _ _)) (qiffMp (qsym37_1 R I (Arg.app k φ)))) fun _ =>
      have r := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
      qsyl (qmeetIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qforwardImage (qweak u) r)) (qexOfMem _ _)
  qcomp (qsyl (qcomp b (q10_11_21 fun φ => q10_11_21 fun ψ => qded
    (have p := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
     have q := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
     qexOut (qsyl (qmeetR p) (qiffMp (qsym37_105 R J (Arg.app k φ)))) fun ξ =>
       have r := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
       have u := qmeetIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
         (qsyl (qcomp (qweak (qmeetL p)) r) (qimgHas R (Arg.app k ξ) _ I))
       qexOut (qweak (qsyl (qmeetR q) (qiffMp (qsym37_105 R J (Arg.app k ψ))))) fun η =>
         have s := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
         have v := qmeetIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
           (qsyl (qcomp (qweak (qweak (qmeetL q))) s) (qimgHas R (Arg.app k η) _ I))
         have t := qweak (qweak (qweak m))
         qmanyOut t (qweak r) (qextPut (G := fun y => symHolds y R (Arg.app k ψ)) (qextHoldsL _ _)
           (qjunctionTailEq t (qweak u) v) s)))) (qiffMpr (q52_16 _)))
    (qsyl (qcomp a (q10_11_21 fun _ => q10_11_21 fun _ => qded (qjunctionTailEq (qweak m)
      (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))) (qiffMpr (q52_16 _)))
/-- If under H R is many-one and y and z are in I_R'x, then yR_poz under H. -/
theorem qjunctionReach [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y z : Sym V k}
    (m : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (i : QThm S (imp H (y ∈ₖ 𝐈₍R₎ʻx)))
    (j : QThm S (imp H (z ∈ₖ 𝐈₍R₎ʻx))) : QThm S (imp H (symHolds y R₍ₚₒ₎ₖ z)) :=
  have a := qsyl i (qiffMp (q96_1 R x y))
  have b := qsyl j (qiffMp (q96_1 R x z))
  have t := qsyl (qcomp (qcomp m (qsyl a (QL.t3_26 _ _))) (qsyl b (QL.t3_26 _ _))) (q96_302 R x y z)
  have l := qsyl b (QL.t3_27 _ _)
  have r := qsyl (qsyl m (q92_111 R)) (QL.t3_26 _ _)
  qorOut t
    (qorOut (qpostCases (QL.t3_27 _ _))
      (qextPut (G := fun v => symHolds v R₍ₚₒ₎ₖ z) (qextHoldsL _ _) (QL.t3_27 _ _) (qweak (qweak l)))
      (QL.t3_27 _ _))
    (qancInd (φ := fun v => symHolds v R₍ₚₒ₎ₖ z) (qextHoldsL _ _) (QL.t3_27 _ _)
      (fun _ _ =>
        have h := qrSubTake (qweak (qweak r)) (qprodIn (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
          (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
        qorOut (qpostCases h)
          (qextPut (G := fun v => symHolds v R₍ₚₒ₎ₖ z) (qextHoldsL _ _) (QL.t3_27 _ _) (qweak (qweak (qweak l))))
          (QL.t3_27 _ _))
      (qweak l))
/-- Without a number, after ✱96·492: `⊢ : R ∈ Cls → 1 . ⊃ . (∃S) . S ∈ Pot'R . (I_R'x) ↿ I ⪽ S`. PM gives no proof. The
    power is the one that leads from x round to x (`qjunctionReach`), or R itself if I_R'x is null. The print has
    (I_R'x) ↿ R_po for (I_R'x) ↿ I, and is false so, as for a cycle of two terms: `check_star96_492_b_as_printed`. The
    second edition strikes the line out (p. 621). The mended form is ours; the Summary says it in words (p. 637). -/
theorem q96_492_b [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symEx fun T => QF.and (symPot R fun lam => T ∈ₖ lam) (𝐈₍R₎ʻx ↿ₖ 𝐈ₖ ⪽ₖ T))) :=
  let I := 𝐈₍R₎ʻx
  have m := QL.t2_08 (S := S) (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
  qcases (∃!ₖ I)
    (qexOut (QL.t3_27 _ _) fun φ =>
      let z := Arg.app k φ
      have j := QL.t3_27 _ _
      have l := qsyl (qsyl j (qiffMp (q96_1 R x z))) (QL.t3_27 _ _)
      qexOut (qsyl l (qiffMp (qrpoAt R z z))) fun τ =>
        let T := Arg.app (.rel k k) τ
        have p := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
        have t := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
        qjunctionEx τ (qcomp p (qrSubOf fun ψ θ =>
          let y := Arg.app k ψ
          have h := qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 I 𝐈ₖ y (Arg.app k θ)))
          have i := qsyl h (QL.t3_26 _ _)
          have e := qsyl (qsyl h (QL.t3_27 _ _)) (qiffMp (q50_1 y _))
          have u := qweak (qweak (qweak (qweak m)))
          have b := qjunctionReach u (qweak (qweak j)) i
          qextGet (G := fun v => symHolds y T v) (qextHoldsR _ _) e
            (qexOut (qsyl b (qiffMp (qrpoAt R z y))) fun υ =>
              have c := qcomp (qweak (qcomp u (qweak p))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
              qsyl (qcomp (qcomp c (qweak (qweak t))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
                (q96_4 R T (Arg.app (.rel k k) υ) z y)))))
    (have g := qweak (qmemGiven R _)
     qexIn (G := fun T => QF.and (symPot R fun lam => T ∈ₖ lam) (I ↿ₖ 𝐈ₖ ⪽ₖ T))
       (Kind.ext_and (qextMemDesc _) (qextRSubR _)) g
       (qcomp (qpotSelfUnder g) (qrSubOf fun _ _ =>
         qclash (qsyl (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 I 𝐈ₖ _ _)))
           (QL.t3_26 _ _)) (qexOfMem _ _)) (qweak (QL.t3_27 _ _)))))
/-- If under H T is R restricted to the posterity of x and P is a power of R, P so restricted is a power of T. -/
theorem qjunctionPower [Reducibility S] {H : QF V} {R T P : Sym V (.rel k k)} {x : Sym V k}
    (e : QThm S (imp H (T =ₖ symRelCls R✱ₖ x ↿ₖ R))) (p : QThm S (imp H (symPot R fun lam => P ∈ₖ lam))) :
    QThm S (imp H (symPot T fun lam => symRelCls R✱ₖ x ↿ₖ P ∈ₖ lam)) :=
  let A := symRelCls R✱ₖ x
  let F := fun Q : Sym V (.rel k k) => symPot T fun lam => A ↿ₖ Q ∈ₖ lam
  have u := qpotSelfUnder (qsyl e (qeqGivenL _ _))
  have b := qextGet (G := fun Q => symPot T fun lam => Q ∈ₖ lam) (qextMemDesc _) e u
  have t := qtsInd (φ := fun Q => QF.and (Q ⪽ₖ R✱ₖ) (F Q))
    (Kind.ext_and (qextRSubL _) ((Double.symLimDom.left A).1.ext (qextMemDesc _))) (qpotOut p)
    (fun τ =>
      let Q := Arg.app (.rel k k) τ
      have s := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
      have f := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (q91_282 T (A ↿ₖ Q))
      have d := qsymEqRH (qgivenLimDom (S := S) A (Q ❘ₖ R)) (qgivenRProd (A ↿ₖ Q) (A ↿ₖ R)) fun _ _ =>
        have h := qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 A (Q ❘ₖ R) _ _))
        qiffIn (qprodOut (qsyl h (QL.t3_27 _ _)) fun _ =>
          have i := qweak (qsyl h (QL.t3_26 _ _))
          have r := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
          have j := qsyl (qpostTrans (qsyl i (qiffMp (qmemRelata _ _ _))) (qrSubTake (qweak (qweak s)) r))
            (qiffMpr (qmemRelata R✱ₖ x _))
          qprodIn (qsyl (qcomp i r) (qiffMpr (qsym35_1 A Q _ _)))
            (qsyl (qcomp j (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qiffMpr (qsym35_1 A R _ _))))
          (qprodOut (QL.t3_27 _ _) fun _ =>
            have i := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qsym35_1 A Q _ _))
            have j := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qsym35_1 A R _ _))
            qsyl (qcomp (qsyl i (QL.t3_26 _ _)) (qprodIn (qsyl i (QL.t3_27 _ _)) (qsyl j (QL.t3_27 _ _))))
              (qiffMpr (qsym35_1 A (Q ❘ₖ R) _ _)))
      have a := qeqTransUnder d (qsyl (qweak (qturnUnder e)) ((qrelProdL (A ↿ₖ Q)).1.2 _ _))
      qcomp (qsyl s (q90_161 R Q))
        (qextPut (G := fun U => symPot T fun lam => U ∈ₖ lam) (qextMemDesc _) a f))
    (qcomp (qput (q90_151 R)) b)
  qsyl t (QL.t3_27 _ _)
/-- Without a number, after ✱96·492: `⊢ : R ∈ Cls → 1 . J_R'x = Λ . ⊃ . (R⃖_✱'x) ↿ I ∈ Pot'{(R⃖_✱'x) ↿ R}`. PM gives no
    proof. The power of the second is restricted to R⃖_✱'x (`qjunctionPower`). The words before it: "not being needed in
    the sequel, are merely stated" (p. 652). x has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star96_492_c_without_given`). -/
theorem q96_492_c [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (𝐉₍R₎ʻx =ₖ Λₖ)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun β => symPot (β ↿ₖ R) fun lam => α ↿ₖ 𝐈ₖ ∈ₖ lam)) :=
  let A := symRelCls R✱ₖ x
  let I := 𝐈₍R₎ʻx
  have d := (qrelRelata R✱ₖ).is hx
  have u := QThm.mp (QThm.mp (q96_102 R hx) (QL.t3_26 _ _))
    (qiffMp (d.at (Kind.ext_eqL (Arg.isKind _) _)))
  have i := qeqTransUnder (qput u) (qsyl (QL.t3_27 _ _) (qunionNull _ (Arg.given_of_ext (qextIR R x))))
  have m := QL.t3_26 _ _
  have b := d.eqL (qmapLeftRestriction R) ((Arg.isKind _).reflX (qgivenLimDom A R))
  have a := d.eqL (qmapLeftRestriction (𝐈ₖ : Sym V (.rel k k))) ((Arg.isKind _).reflX (qgivenLimDom A 𝐈ₖ))
  qexOut (qsyl m (q96_492_b R x)) fun τ =>
    let P := Arg.app (.rel k k) τ
    have p := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    have s := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
    have o := qtsInd (φ := fun T => T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (qextMem _) (qpotOut p)
      (fun θ => qsyl (qcomp (QL.t3_27 _ _) (qweak (qweak m))) (q71_251 (Arg.app (.rel k k) θ) R)) (qweak m)
    have e := qsymEqRH (qgivenLimDom (S := S) A 𝐈ₖ) (qgivenLimDom A P) fun φ ψ =>
      let y := Arg.app k φ
      let z := Arg.app k ψ
      have h := qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 A 𝐈ₖ y z))
      have r := qsyl (QL.t3_27 _ _) (qiffMp (qsym35_1 A P y z))
      have j := qsyl r (QL.t3_26 _ _)
      have l := qsyl (qeqSelf (qput ((Arg.isKind k).red_p φ))) (qiffMpr (q50_1 y y))
      have t := qrSubTake (qweak s) (qsyl (qcomp (qeqTake (qweak (qweak i)) j) l) (qiffMpr (qsym35_1 I 𝐈ₖ y y)))
      qiffIn
        (have v := qsyl h (QL.t3_26 _ _)
         have w := qsyl (qcomp (qeqTake (qweak (qweak i)) v) (qsyl h (QL.t3_27 _ _))) (qiffMpr (qsym35_1 I 𝐈ₖ y z))
         qsyl (qcomp v (qrSubTake (qweak s) w)) (qiffMpr (qsym35_1 A P y z)))
        (qsyl (qcomp j (qsyl (qmanyOut (qweak o) t (qsyl r (QL.t3_27 _ _))) (qiffMpr (q50_1 y z))))
          (qiffMpr (qsym35_1 A 𝐈ₖ y z)))
    qimpMpH (qput a) (qdescMonoH _ fun _ => qded (qimpMpH (qput b) (qdescMonoH _ fun θ => qded
      (qextPut (G := fun T => symPot (Arg.app (.cls k) θ ↿ₖ R) fun lam => T ∈ₖ lam) (qextMemDesc _)
        (qeqTransUnder (qweak (QL.t3_27 _ _)) (qweak (qweak e)))
        (qjunctionPower (QL.t3_27 _ _) (qweak (qweak p)))))))
/-- If under H R is one-many and xRy, then the proper ancestors of y are the ancestors of x under H. -/
theorem qjunctionBefore [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y : Sym V k}
    (o : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) (r : QThm S (imp H (symHolds x R y))) :
    QThm S (imp H (symRefCls R₍ₚₒ₎ₖ y =ₖ symRefCls R✱ₖ x)) :=
  have s := qsyl (qsyl o (q92_11 R)) (QL.t3_26 _ _)
  qsymEqH ((qkfunReferents _).1 _) ((qkfunReferents _).1 _) fun _ =>
    qimpIffTransL (qmemReferents _ _ _) (qimpIffTransR (qiffIn
      (qrSubTake (qweak s) (qprodIn (QL.t3_27 _ _) (qconvIn (qweak r))))
      (qrSubTake (qput (q91_514 R)) (qprodIn (QL.t3_27 _ _) (qweak r)))) (qiffSymm (qmemReferents _ _ _)))
/-- If under H x belongs to the field of R, its ancestors are its proper ancestors together with x. -/
theorem qjunctionAncSplit [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x : Sym V k}
    (f : QThm S (imp H (x ∈ₖ symFldCls R))) :
    QThm S (imp H (symRefCls R✱ₖ x =ₖ symRefCls R₍ₚₒ₎ₖ x ∪ₖ symUnit x)) :=
  qsymEqH ((qkfunReferents _).1 _) (qgivenUnion _ _) fun φ =>
    let z := Arg.app k φ
    qiffIn (qorOut (qpostCases (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents R✱ₖ z x))))
      (qjoinR (qsyl (QL.t3_27 _ _) (qiffMpr (qmemUnit z x))))
      (qjoinL (qsyl (QL.t3_27 _ _) (qiffMpr (qmemReferents _ _ _)))))
      (qsyl (qjoinOut (QL.t3_27 _ _)
        (qrSubTake (qput (qrpoAnc R)) (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents _ _ _))))
        (qextPut (G := fun v => symHolds v R✱ₖ x) (qextHoldsL _ _) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit z x)))
          (qweak (qweak (qancSelf f))))) (qiffMpr (qmemReferents _ _ _)))
/-- ✱96·5 `⊢ : R ∈ 1 → 1 . x ∈ D'R . ⊃ . R⃗_po'R̆'x = R⃗_✱'x = R⃗_po'x ∪ ι'x`. PM's Dem. By ✱92·11 and ✱91·514, at
    values. -/
theorem q96_5 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α))
      (QF.and (symDesc (symFnVia R₍ₚₒ₎ₖ⃗ₖ (fun v => v) (R̆ₖ ʻₖ x)) fun α => symDesc (R✱ₖ⃗ₖ ʻₖ x)
      fun β => α =ₖ β) (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃗ₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ x)
      fun γ => α =ₖ β ∪ₖ γ))) :=
  qdomOut (qsyl (QL.t3_27 _ _) (qrelDom.imp R (qextMemCls x))) fun φ =>
    let y := Arg.app k φ
    have o := qweak (QL.t3_26 _ _)
    have r := QL.t3_27 _ _
    have g := qsyl r (qholdsLeft x R y)
    have h := qsyl r (qholdsRight x R y)
    have e := qmprIff r (qsyl (qoneR o) (q71_361 R x y))
    have a := qjunctionBefore (qoneL o) r
    qcomp (qmprIff a (qimpIffTrans (qjunctionVia e R₍ₚₒ₎ₖ⃗ₖ (fun α => symDesc (R✱ₖ⃗ₖ ʻₖ x) fun β => α =ₖ β))
        ((qrelReferents R₍ₚₒ₎ₖ).at2Under (qrelReferents R✱ₖ) h g (G := fun α β => α =ₖ β)
          (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)))
      (qmprIff (qjunctionAncSplit (qfieldLeft r))
        (qthreeUnder (qrelReferents R✱ₖ) (qrelReferents R₍ₚₒ₎ₖ) qrelIota g g g
          (G := fun α β γ => α =ₖ β ∪ₖ γ) (fun _ _ => Kind.ext_eqL (Arg.isKind _) _)
          (fun _ _ => (qmapUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _))
          fun _ _ => (qmapUnionR _).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱96·501 `⊢ : R ∈ 1 → 1 . x ∈ ᗡ'R . ⊃ . R⃖_po'R'x = R⃖_✱'x = R⃖_po'x ∪ ι'x`. PM prints no proof. By ✱92·111, ✱71·36
    and the first step of R_po, with ✱96·14. -/
theorem q96_501 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun α => x ∈ₖ α))
      (QF.and (symDesc (symFnVia R₍ₚₒ₎ₖ⃖ₖ (fun v => v) (R ʻₖ x)) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun β => α =ₖ β) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ x)
      fun γ => α =ₖ β ∪ₖ γ))) :=
  qcdomOut (qsyl (QL.t3_27 _ _) (qrelCdom.imp R (qextMemCls x))) fun φ =>
    let y := Arg.app k φ
    have o := qweak (QL.t3_26 _ _)
    have r := QL.t3_27 _ _
    have g := qsyl r (qholdsRight y R x)
    have h := qsyl r (qholdsLeft y R x)
    have e := qmprIff r (qsyl (qoneL o) (q71_36 R y x))
    have s := qsyl (qsyl (qoneR o) (q92_111 R)) (QL.t3_26 _ _)
    have a := qsymEqH ((qkfunRelata (S := S) R₍ₚₒ₎ₖ).1 y) ((qkfunRelata R✱ₖ).1 x) fun _ =>
      qimpIffTransL (qmemRelata _ _ _) (qimpIffTransR (qiffIn
        (qrSubTake (qweak s) (qprodIn (qconvIn (qweak r)) (QL.t3_27 _ _)))
        (qrEqTake (qput (qsymEqSymm (qrpoFirst R))) (qprodIn (qweak r) (QL.t3_27 _ _))))
        (qiffSymm (qmemRelata _ _ _)))
    have b := qmpIff (qsyl (qsyl (qfieldRight r) (qiffMpr (qinField R x))) (q96_14 R x))
      (qthreeUnder (qrelRelata R✱ₖ) qrelIota (qrelRelata R₍ₚₒ₎ₖ) g g g
        (G := fun α β γ => α =ₖ β ∪ₖ γ) (fun _ _ => Kind.ext_eqL (Arg.isKind _) _)
        (fun _ _ => (qmapUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _))
        fun _ _ => (qmapUnionR _).ext (Kind.ext_eqR (Arg.isKind _) _))
    qcomp (qmprIff a (qimpIffTrans (qjunctionVia e R₍ₚₒ₎ₖ⃖ₖ (fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => α =ₖ β))
        ((qrelRelata R₍ₚₒ₎ₖ).at2Under (qrelRelata R✱ₖ) h g (G := fun α β => α =ₖ β)
          (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)))
      (qmprIff (qeqTransUnder b (qput (qsym22_57 _ _)))
        (qthreeUnder (qrelRelata R✱ₖ) (qrelRelata R₍ₚₒ₎ₖ) qrelIota g g g
          (G := fun α β γ => α =ₖ β ∪ₖ γ) (fun _ _ => Kind.ext_eqL (Arg.isKind _) _)
          (fun _ _ => (qmapUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _))
          fun _ _ => (qmapUnionR _).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱96·502 `⊢ : R ∈ 1 → Cls . xRy . ⊃ . R⃗_✱'y = R⃗_✱'x ∪ ι'y`. PM's Dem. The ancestors of y are y and those of x, its
    one predecessor (`qjunctionBefore`, `qjunctionAncSplit`), for ✱90·31. -/
theorem q96_502 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x R y)) (symDesc (R✱ₖ⃗ₖ ʻₖ y) fun α => symDesc
      (R✱ₖ⃗ₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)) :=
  have r := QL.t3_27 _ _
  have g := qsyl r (qholdsLeft x R y)
  have h := qsyl r (qholdsRight x R y)
  have e := qjunctionBefore (QL.t3_26 _ _) r
  qmprIff (qeqTransUnder (qjunctionAncSplit (qfieldRight r)) (qsyl e (qmapUnionL _ _ _)))
    (qthreeUnder (qrelReferents R✱ₖ) (qrelReferents R✱ₖ) qrelIota h g h
      (G := fun α β γ => α =ₖ β ∪ₖ γ) (fun _ _ => Kind.ext_eqL (Arg.isKind _) _)
      (fun _ _ => (qmapUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ _ => (qmapUnionR _).ext (Kind.ext_eqR (Arg.isKind _) _))
/-- ✱96·51 `⊢ : R ∈ 1 → 1 . α ⊂ R̆_✱''B⃗'R . α ⊂ R̆_po''α . ⊃ . α = Λ`. PM's Dem. The class of the terms of which no
    ancestor is in α is hereditary, by ✱92·11. PM has it from ✱96·5·502. α has the premise that some φ! gives it, which
    PM does not print (`not_qthm_star96_51_without_given`). -/
theorem q96_51 [Reducibility S] (R : Sym V (.rel k k)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ β))
      (α ⊂ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α)) (α =ₖ Λₖ)) :=
  let A := R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α
  have o := qoneL (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
  have b := qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    (qrelBeg.imp R (G := fun β => α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ β) ((qmapImg _).ext (qextSubR α)))
  have s := QL.t3_27 _ _
  have c := qherMake (R := R) (μ := −ₖA) fun _ θ =>
    let y := Arg.app k θ
    have r := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
    have n := qoutTake (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
    have t := qsyl (qsyl (qweak o) (q92_11 R)) (QL.t3_26 _ _)
    qoutMake (qsyl r (qholdsRight _ _ _)) (qrefute
      (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym37_105 R₍ₚₒ₎ₖ α y))) fun _ =>
        have a := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
        have p := qrSubTake (qweak (qweak t))
          (qprodIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qconvIn (qweak (qweak r))))
        qorOut (qpostCases p)
          (qsubTake (qweak (qweak (qweak (qweak s)))) (qextGet (G := fun v => v ∈ₖ α)
            (qextMem α) (QL.t3_27 _ _) (qweak a)))
          (qforwardImage (qweak a) (QL.t3_27 _ _))) (qweak n))
  qsyl (q10_11_21 fun φ =>
    let y := Arg.app k φ
    qrefute (qsubTake (qweak s) (QL.t3_27 _ _))
      (qexOut (qsyl (qsubTake (qweak b) (QL.t3_27 _ _)) (qiffMp (qsym37_105 R✱ₖ _ y))) fun θ =>
        let x := Arg.app k θ
        have h := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMpr (qbegAt x R))
        have p := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
        have e := qsyl (qsyl (qsyl h (q93_104 x R)) (QL.t3_27 _ _))
          ((qrelReferents R₍ₚₒ₎ₖ).imp x (Kind.ext_eqL (Arg.isKind _) _))
        have n := qabsurd (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym37_105 R₍ₚₒ₎ₖ α x))) fun _ =>
          qclash (qeqTake (qweak (qweak e)) (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
            (qiffMpr (qmemReferents R₍ₚₒ₎ₖ _ x)))) (qput (qsym24_105 _)))
        qoutTake (qancTake p (qweak (qweak c)) (qoutMake (qsyl p (qholdsLeft _ _ _)) n)))) (qiffMp (qsym24_15 hα))
/-- ✱96·52 `⊢ : R ∈ 1 → 1 . α ⊂ R̆_✱''B⃗'R . ∃!α . ⊃ . ∃!min⃗(R_po)'α`. PM's Dem., by ✱96·51, the class α − R̆_po''α
    being the minimum of α for R_po. "The proposition is used in ✱122·23" (p. 653). -/
theorem q96_52 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ β)) (∃!ₖ α))
      (symDesc (((𝐦𝐢𝐧ₖ R₍ₚₒ₎ₖ)⃗ₖ) ʻₖ α) fun β => ∃!ₖ β)) :=
  let G := fun β : Sym V (.cls k) => imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun γ => β ⊂ₖ R✱ₖ̆ₖ ʻʻₖ γ)) (∃!ₖ β))
    (symDesc ((𝐦𝐢𝐧ₖ R₍ₚₒ₎ₖ)⃗ₖ ʻₖ β) fun γ => ∃!ₖ γ)
  have h : Kind.Ext S (Arg.el (.cls k)) G :=
    Kind.ext_imp (Kind.ext_and (Kind.ext_and (Kind.ext_const _)
      (Kind.ext_desc (F := fun γ β => β ⊂ₖ R✱ₖ̆ₖ ʻʻₖ γ) _ fun _ => qextSubL _)) qextNonempty)
      (qextValue _ _)
  qimpMpH (QL.t2_08 _) (qsyl (qsyl (QL.t3_27 _ _) (qnonemptyGiven α)) (qgivenImp h (fun φ =>
    let β := Arg.app (.cls k) φ
    have g := (Arg.isKind (.cls k)).red_p (S := S) φ
    have a := QL.t3_26 _ _
    have b := qsyl (qsyl a (QL.t3_27 _ _))
      (qrelBeg.imp R (G := fun γ => β ⊂ₖ R✱ₖ̆ₖ ʻʻₖ γ) ((qmapImg _).ext (qextSubR β)))
    have n := qrefute (qweak (QL.t3_27 _ _))
      (qsyl (qsyl (qcomp (qweak a) (QL.t3_27 _ _)) (q96_51 R g)) (qsym24_51 β))
    qsyl (qexOut (qsyl n (qiffMp (qsym24_55 β (R₍ₚₒ₎ₖ̆ₖ ʻʻₖ β)))) fun ψ =>
      let y := Arg.app k ψ
      have t := qsyl (QL.t3_27 _ _) (qiffMp (qsym22_32 _ _ y))
      have m := qsyl t (QL.t3_26 _ _)
      have f := qexOut (qsyl (qsubTake (qweak b) m) (qiffMp (qsym37_105 R✱ₖ _ y))) fun _ =>
        qancRight (qrEqTake (qput (qsymEqSymm (q91_602 R))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      qsyl (qsyl (qcomp (qmeetIn m f) (qsyl t (QL.t3_27 _ _))) (qiffMpr (qsym22_32 _ _ y)))
        (qexOfMem y (symMinCls R₍ₚₒ₎ₖ β))) (qiffMpr (((qrelMin R₍ₚₒ₎ₖ).is g).at qextNonempty))) α))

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
/-- For relations between terms, terms and classes of terms ✱96·102, ✱96·15 and ✱96·51 hold as printed: each premise on
    a letter is a theorem there. -/
theorem check_star96_terms [Reducibility S] {a : Ty} (R : Sym V (.rel (.ind a) (.ind a)))
    (x : Sym V (.ind a)) (α : Sym V (.cls (.ind a))) :
    QThm S (QF.and (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α =ₖ 𝐉₍R₎ʻx ∪ₖ 𝐈₍R₎ʻx) (𝐉₍R₎ʻx ∩ₖ 𝐈₍R₎ʻx =ₖ Λₖ)) ∧
    QThm S (QF.and (symDesc (symFnVia 𝐃ₖ (fun α => α ↿ₖ R) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
      fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => β =ₖ γ ∩ₖ δ) (symDesc (symFnVia ᗡₖ (fun α => α ↿ₖ R) (R✱ₖ⃖ₖ ʻₖ x))
      fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)) ∧
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ β))
      (α ⊂ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α)) (α =ₖ Λₖ)) :=
  ⟨q96_102 R (Arg.given_ind x),
    q96_15 (Arg.given_rel R) (Arg.given_ind x),
    q96_51 R (Arg.given_cls α)⟩
/-- x ∼∈ D'Λ̇, for any x, -/
theorem qnoneDomOff [Reducibility S] (x : Sym V k) : QThm S (x ∼∈ₖ symDomCls (Λ̇ₖ : Sym V (.rel k k))) :=
  QThm.mp (qdomOut (QL.t2_08 _) fun _ => qclash (QL.t3_27 _ _) (qput (qrnone _ _))) (QL.t2_01 _)
/-- and Λ̇_✱ holds between nothing, C'Λ̇ being null. -/
theorem qnoneAnc [Reducibility S] (x y : Sym V k) : QThm S (.neg (symHolds x (Λ̇ₖ : Sym V (.rel k k))✱ₖ y)) :=
  QThm.mp (qclash (qancLeft (QL.t2_08 _)) (qput (qfieldNone x))) (QL.t2_01 _)
/-- So I_Λ̇'x = Λ for any x, -/
theorem qnoneIR [Reducibility S] (x : Sym V k) : QThm S (𝐈₍(Λ̇ₖ : Sym V (.rel k k))₎ʻx =ₖ Λₖ) :=
  qsymEqI (Arg.given_of_ext (qextIR _ x)) qgivenNull fun _ => qiffI
    (qclash (qsyl (qiffMp (q96_1 _ x _)) (QL.t3_26 _ _)) (qput (qnoneAnc _ _)))
    (qclash (QL.t2_08 _) (qput (qsym24_105 _)))
/-- and J_Λ̇'x = Λ. -/
theorem qnoneJR [Reducibility S] (x : Sym V k) : QThm S (𝐉₍(Λ̇ₖ : Sym V (.rel k k))₎ʻx =ₖ Λₖ) :=
  qsymEqI (Arg.given_of_ext (qextJR _ x)) qgivenNull fun _ => qiffI
    (qclash (qsyl (qiffMp (q96_101 _ x _)) (QL.t3_26 _ _)) (qput (qnoneAnc _ _)))
    (qclash (QL.t2_08 _) (qput (qsym24_105 _)))
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱96·102 is not a theorem for every Lean function x of the type of a class of classes, in any system: it is about
    R⃖_✱'x, and so asserts that some φ! gives x. -/
theorem not_qthm_star96_102_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α =ₖ 𝐉₍R₎ʻx ∪ₖ 𝐈₍R₎ʻx) (𝐉₍R₎ʻx ∩ₖ 𝐈₍R₎ʻx =ₖ Λₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (QL.t3_26 _ _) (qassertsFn _ _ _)))
/-- ✱96·104 is not a theorem for every Lean function x of the type of a class of classes, in any system: at R = Λ̇ the
    first of its three members, I_R'x = Λ, holds, and the second, which is about R⃖_✱'x, asserts that some φ! gives x.
    -/
theorem not_qthm_star96_104_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (iff (𝐈₍R₎ʻx =ₖ Λₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ))
        (iff (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ R₍ₚₒ₎ₖ ⪽ₖ 𝐉ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => 𝐉₍R₎ʻx =ₖ α))) :=
        fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qnoneIR _) (QThm.mp (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls))
      (QL.t3_26 _ _)) (QL.t3_26 _ _))) (qassertsFn _ _ _))
/-- ✱96·13 is not a theorem for every Lean function x of the type of a class of classes, in any system: it is about
    R⃖_✱'x, and so asserts that some φ! gives x. -/
theorem not_qthm_star96_13_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => α ↿ₖ R₍ₚₒ₎ₖ =ₖ (β ↿ₖ R)₍ₚₒ₎ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qassertsFn _ _ _))
/-- ✱96·142 is not a theorem for every Lean function R of the type of a relation between classes, in any system: it is
    about D'R, and so asserts that some φ! gives R. -/
theorem not_qthm_star96_142_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ ((α ↿ₖ R₍ₚₒ₎ₖ))) fun β => symDesc (𝐃ₖ ʻₖ R) fun γ => β =ₖ α ∩ₖ γ ∪ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α) :=
        fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λₖ taggedRel)) (qdescOut _ fun _ => qassertsFn _ _ _))
/-- ✱96·143 is not a theorem for every Lean function R of the type of a relation between classes, in any system: it is
    about D'R, and so asserts that some φ! gives R. -/
theorem not_qthm_star96_143_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ ((α ↿ₖ R₍ₚₒ₎ₖ))) fun β => symDesc (𝐃ₖ ʻₖ R) fun γ => β =ₖ R✱ₖ̆ₖ ʻʻₖ (α ∩ₖ γ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λₖ taggedRel)) (qdescOut _ fun _ => qassertsFn _ _ _))
/-- ✱96·15 is not a theorem for every Lean function R of the type of a relation between classes, in any system: it is
    about D'R, and so asserts that some φ! gives R. -/
theorem not_qthm_star96_15_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (x : Sym tagModel.den cl),
      QThm S (QF.and (symDesc (symFnVia 𝐃ₖ (fun α => α ↿ₖ R) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
        fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => β =ₖ γ ∩ₖ δ) (symDesc (symFnVia ᗡₖ (fun α => α ↿ₖ R) (R✱ₖ⃖ₖ ʻₖ x))
        fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qsyl (QL.t3_26 _ _)
      (qdescOut _ fun _ => qdescOut _ fun _ => qassertsFn _ _ _)))
/-- ✱96·15 is not a theorem for every Lean function x of the type of a class of classes, in any system: it is about
    R⃖_✱'x, and so asserts that some φ! gives x. -/
theorem not_qthm_star96_15_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symDesc (symFnVia 𝐃ₖ (fun α => α ↿ₖ R) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
        fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => β =ₖ γ ∩ₖ δ) (symDesc (symFnVia ᗡₖ (fun α => α ↿ₖ R) (R✱ₖ⃖ₖ ʻₖ x))
        fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (QL.t3_26 _ _)
      (qassertsDesc fun _ => qassertsFn _ _ _)))
/-- ✱96·152 is not a theorem for every Lean function x of the type of a class of classes, in any system: it is about
    R⃖_✱'x, and so asserts that some φ! gives x. -/
theorem not_qthm_star96_152_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => R✱ₖ̆ₖ ʻʻₖ α =ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qassertsFn _ _ _))
/-- ✱96·153 is not a theorem for every Lean function x of the type of a class of classes, in any system: it is about
    R⃖_po'x, and so asserts that some φ! gives x. -/
theorem not_qthm_star96_153_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => R✱ₖ̆ₖ ʻʻₖ α =ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ β)
        (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun β => R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α =ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (QL.t3_26 _ _) (qassertsFn _ _ _)))
/-- ✱96·154 is not a theorem for every Lean function x of the type of a class of classes, in any system: it is about
    R⃖_✱'x, and so asserts that some φ! gives x. -/
theorem not_qthm_star96_154_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (symFnVia 𝐂ₖ (fun α => α ↿ₖ R✱ₖ) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ) :=
        fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qassertsDesc fun _ => qassertsFn _ _ _))
/-- ✱96·155 is not a theorem for every Lean function R of the type of a relation between classes, in any system: it is
    about D'R, and so asserts that some φ! gives R. -/
theorem not_qthm_star96_155_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (x : Sym tagModel.den cl),
      QThm S (QF.and (symDesc (symFnVia 𝐃ₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
        fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => β =ₖ γ ∩ₖ δ) (symDesc (symFnVia ᗡₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ) (R✱ₖ⃖ₖ ʻₖ x))
        fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qsyl (QL.t3_26 _ _)
      (qdescOut _ fun _ => qdescOut _ fun _ => qassertsFn _ _ _)))
/-- ✱96·155 is not a theorem for every Lean function x of the type of a class of classes, in any system: it is about
    R⃖_✱'x, and so asserts that some φ! gives x. -/
theorem not_qthm_star96_155_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symDesc (symFnVia 𝐃ₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (R✱ₖ⃖ₖ ʻₖ x)
        fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => β =ₖ γ ∩ₖ δ) (symDesc (symFnVia ᗡₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ) (R✱ₖ⃖ₖ ʻₖ x))
        fun β => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun γ => β =ₖ γ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (QL.t3_26 _ _)
      (qassertsDesc fun _ => qassertsFn _ _ _)))
/-- ✱96·156 is not a theorem for every Lean function R of the type of a relation between classes, in any system: it is
    about D'R, and so asserts that some φ! gives R. -/
theorem not_qthm_star96_156_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (x : Sym tagModel.den cl),
      QThm S (symDesc (symFnVia 𝐂ₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (ιₖ ʻₖ x) fun γ => symDesc
        (𝐃ₖ ʻₖ R) fun δ => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun ε => β =ₖ γ ∩ₖ δ ∪ₖ ε) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qdescOut _ fun _ => qdescOut _
      fun _ => qassertsFn _ _ _))
/-- ✱96·156 is not a theorem for every Lean function x of the type of a class of classes, in any system: it is about
    R⃖_✱'x, and so asserts that some φ! gives x. -/
theorem not_qthm_star96_156_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (symFnVia 𝐂ₖ (fun α => α ↿ₖ R₍ₚₒ₎ₖ) (R✱ₖ⃖ₖ ʻₖ x)) fun β => symDesc (ιₖ ʻₖ x) fun γ => symDesc
        (𝐃ₖ ʻₖ R) fun δ => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun ε => β =ₖ γ ∩ₖ δ ∪ₖ ε) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qassertsDesc fun _ => qassertsFn _ _ _))
/-- ✱96·158 is not a theorem for every Lean function x of the type of a class of classes, in any system: at R = Λ̇ the
    hypothesis holds, and the consequent, which is about R⃖_✱'x, asserts that some φ! gives x. -/
theorem not_qthm_star96_158_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun α => x ∼∈ₖ α) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ R₍ₚₒ₎ₖ =ₖ Λ̇ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (QThm.mp (qnoneDomOff _) (qiffMpr ((qrelDom.is qgivenRNull).at
      (G := fun α => _ ∼∈ₖ α) (qextNeg (qextMemCls _))))) (qthm_withRed (h Λ̇ₖ taggedCls))) (qassertsFn _ _ _))
/-- ✱96·16 is not a theorem for every Lean function x of the type of a class of classes, in any system: it is about
    R⃖_✱'x, and so asserts that some φ! gives x. -/
theorem not_qthm_star96_16_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => α ↿ₖ R =ₖ R ⥏ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qassertsFn _ _ _))
/-- ✱96·2 is not a theorem for every Lean function x of the type of a class of classes, in any system: at R = Λ̇ the
    hypothesis holds, and the consequent, which is about R⃖_✱'x, asserts that some φ! gives x. -/
theorem not_qthm_star96_2_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun β => α ↿ₖ R =ₖ R ↾ₖ
        β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp qnullOne.1 (qthm_withRed (h Λ̇ₖ taggedCls))) (qassertsFn _ _ _))
/-- ✱96·22 is not a theorem for every Lean function x of the type of a class of classes, in any system: at R = Λ̇ the
    hypothesis holds, and the consequent, which is about R⃖_✱'x, asserts that some φ! gives x. -/
theorem not_qthm_star96_22_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (.neg (symHolds x R x))) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ R ⪽ₖ 𝐉ₖ)) :=
        fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qandI qnullOne.1 (qrnone _ _)) (qthm_withRed (h Λ̇ₖ taggedCls)))
      (qassertsFn _ _ _))
/-- ✱96·351 is not a theorem for every Lean function x of the type of a class of classes, in any system: at R = Λ̇ the
    hypothesis holds, and the consequent, which is about R⃖_✱'x, asserts that some φ! gives x. -/
theorem not_qthm_star96_351_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => (R₍ₚₒ₎ₖ ʻʻₖ 𝐉₍R₎ʻx) ∩ₖ α ⊂ₖ 𝐉₍R₎ʻx)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp qnullOne.2.1 (qthm_withRed (h Λ̇ₖ taggedCls))) (qassertsFn _ _ _))
/-- ✱96·352 is not a theorem for every Lean function x of the type of a class of classes, in any system: at R = Λ̇ the
    hypothesis holds, and the consequent, which is about R⃖_✱'x, asserts that some φ! gives x. -/
theorem not_qthm_star96_352_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => (R✱ₖ ʻʻₖ 𝐉₍R₎ʻx) ∩ₖ α ⊂ₖ 𝐉₍R₎ʻx)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp qnullOne.2.1 (qthm_withRed (h Λ̇ₖ taggedCls))) (qassertsFn _ _ _))
/-- ✱96·451 is not a theorem for every Lean function x of the type of a class of classes, in any system: at R = Λ̇,
    where I_R'x = Λ, the hypothesis holds, and the consequent, which is about R⃖_✱'x, asserts that some φ! gives x. -/
theorem not_qthm_star96_451_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (.or (𝐉₍R₎ʻx =ₖ Λₖ) (𝐈₍R₎ʻx =ₖ Λₖ))) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => α ↿ₖ
        R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qandI qnullOne.2.1 (QThm.mp (qnoneIR _) (qorIn _ _))) (qthm_withRed
      (h Λ̇ₖ taggedCls))) (qassertsFn _ _ _))
/-- The third proposition after ✱96·492 is not a theorem for every Lean function x of the type of a class of classes, in
    any system: at R = Λ̇, where J_R'x = Λ, the hypothesis holds, and the consequent, which is about R⃖_✱'x, asserts
    that some φ! gives x. -/
theorem not_qthm_star96_492_c_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (𝐉₍R₎ʻx =ₖ Λₖ)) (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x)
        fun β => symPot (β ↿ₖ R) fun lam => α ↿ₖ 𝐈ₖ ∈ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qandI qnullOne.2.1 (qnoneJR _)) (qthm_withRed (h Λ̇ₖ taggedCls)))
      (qassertsFn _ _ _))
/-- ✱96·51 is not a theorem for every Lean function α of the type of a class of classes, in any system: at R = Λ̇, if no
    φ! gives α, then α has no member and the hypothesis holds, and the consequent, α = Λ, asserts that some φ! gives α.
    -/
theorem not_qthm_star96_51_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun β => α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ β))
        (α ⊂ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α)) (α =ₖ Λₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qeqGivenL _ _)
      (qcomp (qcomp (qput q72_1) (qsyl (q10_11_21 fun _ => qnotGiven (qmemGivenR _ _))
      (qiffMpr ((qrelBeg.is qgivenRNull).at (G := fun β => _ ⊂ₖ (Λ̇ₖ : Sym tagModel.den (.rel cl cl))✱ₖ̆ₖ ʻʻₖ β)
      ((qmapImg _).ext (qextSubR _)))))) (q10_11_21 fun _ => qnotGiven (qmemGivenR _ _))))
end CounterModels
end PM

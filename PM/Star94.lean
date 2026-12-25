import PM.Star93
import PM.KindPowerProducts
/-!
  ✱94: on powers of relative products (1910 print, pp. 617–625; summary pp. 617–620, numbered items pp. 620–625). The
  print has 27 numbered items, ✱94·12 to ✱94·64, and all are propositions.

  What the number is for: how the powers of R | S go with those of S | R, and that p'ᗡ''Pot'(R | S) and p'ᗡ''Pot'(S | R)
  are similar if one of the two is one-one and the other fits it (✱94·53·54). With ✱95·71 this is a second proof of the
  Schröder-Bernstein theorem (✱73·88). "The only proposition of this number which is ever subsequently referred to is
  the last, ✱94·64" (p. 618), in ✱95·23; but the two formulas without a number after ✱95·71 (p. 636) rest on ✱94·53 or
  ✱94·54.

  All 27 are proved here. PM's S is `T` in Lean, where S names the system, and PM's T is `U`.

  Types. In ✱94·12 to ✱94·54 R relates things of a kind k to things of a kind l, and S things of l to things of k; so R
  | S relates things of k, and S | R things of l. In ✱94·6 to ✱94·64 both relate things of one kind, since R | S = S |
  R.

  Conditions that PM does not print. There is none: R | S and S | R are given whatever R and S are, and in ✱94·6 and
  ✱94·61 the hypotheses M ∈ Pot'R and N ∈ Pot'S give R and S.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In every proposition here the descriptions are Pot'(R | S), Pot'(S | R), Potid'(R | S),
  domains and ι'I.

  Brackets. S | P | R is (S | P) | R, and | S''| R''Pot'(R | S) is | S''(| R''Pot'(R | S)). I is the identity of things
  of the kind that P relates.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. No difference in a statement was found. In lines (2) and (3) of the Dem. of ✱94·12
  the print has T' where the transcription has T. No slip of the print was found.
  Every line of the Dem.s was also read, once, for a line that is false or needs a hypothesis that is not printed.
  None was found. No program tried the lines.

  The ledger `data/star94_ledger.json` has a row for each proof of a numbered proposition, which compares its citations
  with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps.

  Names: `q94_1` is ✱94·1, and so on.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l m : Arg}

/-! ## ✱94·12 to ✱94·31: Pot'(R | S) and Pot'(S | R) -/
/-- (∃U) . GU . P | R = R | U is extensional in P. -/
theorem qextShift [Reducibility S] (R : Sym V (.rel k l)) (G : Sym V (.rel l l) → QF V) :
    Kind.Ext S (Arg.el (.rel k k)) fun P => symEx fun U => QF.and (G U) (P ❘ₖ R =ₖ R ❘ₖ U) :=
  Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) ((qmapProdR R).ext (Kind.ext_eqL (Arg.isKind _) _))
/-- {P | (R | T)} | R = R | {U | (T | R)}, if P | R = R | U. -/
theorem qshiftStep [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) (P : Sym V (.rel k k))
    (U : Sym V (.rel l l)) : QThm S (imp (P ❘ₖ R =ₖ R ❘ₖ U) ((P ❘ₖ (R ❘ₖ T)) ❘ₖ R =ₖ R ❘ₖ (U ❘ₖ (T ❘ₖ R)))) :=
  qeqTransUnder (qput (qsymEqTrans (qsym34_21 P (R ❘ₖ T) R) (qsymEqTrans ((qmapProdL P).put (qsym34_21 R T R))
      (qsymEqSymm (qsym34_21 P R (T ❘ₖ R)))))) (qeqTransUnder (qmapProdR (T ❘ₖ R) _ _) (qput (qsym34_21 R U (T ❘ₖ R))))
/-- ✱94·12 `⊢ : P ∈ Pot'(R | S) . ⊃ . (∃T) . T ∈ Pot'(S | R) . P | R = R | T`. PM's Dem. The induction is `qtsInd`. -/
theorem q94_12 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) (P : Sym V (.rel k k)) :
    QThm S (imp (symPot (R ❘ₖ T) fun lam => P ∈ₖ lam) (symEx fun U => QF.and (symPot (T ❘ₖ R)
      fun lam => U ∈ₖ lam) (P ❘ₖ R =ₖ R ❘ₖ U))) :=
  qtsInd (φ := fun P => symEx fun U => QF.and (symPot (T ❘ₖ R) fun lam => U ∈ₖ lam) (P ❘ₖ R =ₖ R ❘ₖ U))
    (qextShift R _) (qpotOut (QL.t2_08 _))
    (fun τ => qexOut (QL.t3_27 _ _) fun υ =>
      let W := Arg.app (V := V) (.rel k k) τ
      let U := Arg.app (V := V) (.rel l l) υ
      qexIn (G := fun U => QF.and (symPot (T ❘ₖ R) fun lam => U ∈ₖ lam) ((W ❘ₖ (R ❘ₖ T)) ❘ₖ R =ₖ R ❘ₖ U))
        (Kind.ext_and (qextMemDesc _) ((qmapProdL R).ext (Kind.ext_eqR (Arg.isKind _) _)))
        (qput (qgivenRProd _ _)) (qcomp (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q91_282 (T ❘ₖ R) U))
          (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qshiftStep R T W U))))
    (qput (QThm.mp (qandI (q91_351 (qgivenRProd T R)) (qsym34_21 R T R))
      (qexIn (H := QF.and (symPot (T ❘ₖ R) fun lam => T ❘ₖ R ∈ₖ lam) ((R ❘ₖ T) ❘ₖ R =ₖ R ❘ₖ (T ❘ₖ R)))
        (G := fun U => QF.and (symPot (T ❘ₖ R) fun lam => U ∈ₖ lam) ((R ❘ₖ T) ❘ₖ R =ₖ R ❘ₖ U))
        (Kind.ext_and (qextMemDesc _) ((qmapProdL R).ext (Kind.ext_eqR (Arg.isKind _) _)))
        (qput (qgivenRProd _ _)) (QL.t2_08 _))))
/-- ✱94·13 `⊢ : T ∈ Pot'(S | R) . ⊃ . (∃P) . P ∈ Pot'(R | S) . P | R = R | T` [Proof as in ✱94·12] The induction of
    ✱94·12 with the factors in the other order. -/
theorem q94_13 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) (U : Sym V (.rel l l)) :
    QThm S (imp (symPot (T ❘ₖ R) fun lam => U ∈ₖ lam) (symEx fun P => QF.and (symPot (R ❘ₖ T)
      fun lam => P ∈ₖ lam) (P ❘ₖ R =ₖ R ❘ₖ U))) :=
  qtsInd (φ := fun U => symEx fun P => QF.and (symPot (R ❘ₖ T) fun lam => P ∈ₖ lam) (P ❘ₖ R =ₖ R ❘ₖ U))
    (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) ((qmapProdL R).ext (Kind.ext_eqR (Arg.isKind _) _)))
    (qpotOut (QL.t2_08 _))
    (fun υ => qexOut (QL.t3_27 _ _) fun τ =>
      let W := Arg.app (V := V) (.rel k k) τ
      let U := Arg.app (V := V) (.rel l l) υ
      qexIn (G := fun P => QF.and (symPot (R ❘ₖ T) fun lam => P ∈ₖ lam) (P ❘ₖ R =ₖ R ❘ₖ (U ❘ₖ (T ❘ₖ R))))
        (Kind.ext_and (qextMemDesc _) ((qmapProdR R).ext (Kind.ext_eqL (Arg.isKind _) _)))
        (qput (qgivenRProd _ _)) (qcomp (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q91_282 (R ❘ₖ T) W))
          (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qshiftStep R T W U))))
    (qput (QThm.mp (qandI (q91_351 (qgivenRProd R T)) (qsym34_21 R T R))
      (qexIn (H := QF.and (symPot (R ❘ₖ T) fun lam => R ❘ₖ T ∈ₖ lam) ((R ❘ₖ T) ❘ₖ R =ₖ R ❘ₖ (T ❘ₖ R)))
        (G := fun P => QF.and (symPot (R ❘ₖ T) fun lam => P ∈ₖ lam) (P ❘ₖ R =ₖ R ❘ₖ (T ❘ₖ R)))
        (Kind.ext_and (qextMemDesc _) ((qmapProdR R).ext (Kind.ext_eqL (Arg.isKind _) _)))
        (qput (qgivenRProd _ _)) (QL.t2_08 _))))
/-- ✱94·14 `⊢ . | R''Pot'(R | S) = R |''Pot'(S | R)`. PM's Dem., by ✱94·12·13, read at a member of each class
    (`KRel.mem`). -/
theorem q94_14 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (symPot (R ❘ₖ T) fun lam => symPot (T ❘ₖ R) fun ρ => symProdR R ʻʻₖ lam =ₖ symProdL R ʻʻₖ ρ) :=
  have a := qpotIs (S := S) (qgivenRProd R T)
  have b := qpotIs (S := S) (qgivenRProd T R)
  a.eq b (qmapImg (symProdR R)) (qmapImg (symProdL R)) (qsymEqI (qsymGivenImg _ _) (qsymGivenImg _ _) fun μ =>
    let M := Arg.app (V := V) (.rel k l) μ
    qiffI
      (qexOut (qiffMp ((qrelProdR R).mem M _)) fun τ =>
        let P := Arg.app (V := V) (.rel k k) τ
        qextPut (X := M) (Y := P ❘ₖ R) (qextMem _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
          (qsyl (qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMpr (a.at (qextMemCls P))))
            (q94_12 R T P)) (qiffMpr (qiffTrans ((qrelProdL R).mem (P ❘ₖ R) _)
              (q10_11_281 fun _ => qandCongrL _ (qiffSymm (b.at (qextMemCls _))))))))
      (qexOut (qiffMp ((qrelProdL R).mem M _)) fun υ =>
        let U := Arg.app (V := V) (.rel l l) υ
        qextPut (X := M) (Y := R ❘ₖ U) (qextMem _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
          (qsyl (qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMpr (b.at (qextMemCls U))))
            (q94_13 R T U)) (qiffMpr (qiffTrans ((qrelProdR R).mem (R ❘ₖ U) _)
              (q10_11_281 fun _ => qiffTrans (qandCongrL _ (qiffSymm (a.at (qextMemCls _))))
                (qandCongrR _ (qsym13_16 _ _))))))))
/-- P ∈ Pot'(R | T) ∪ ι'I . ≡ : P(R | T)_ts(R | T) . ∨ . P = I, for any R, T and P. -/
theorem qpotOrIdent [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) (P : Sym V (.rel k k)) :
    QThm S (iff (symPot (R ❘ₖ T) fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => P ∈ₖ lam ∪ₖ κ)
      (.or (symHolds P (R ❘ₖ T)₍ₜₛ₎ₖ (R ❘ₖ T)) (P =ₖ 𝐈ₖ))) :=
  qiffTrans ((qpotIs (qgivenRProd R T)).at2 (qrelIota.is qgivenIdent) (G := fun lam κ => P ∈ₖ lam ∪ₖ κ)
      (fun κ => (qmapUnionL κ).ext (qextMemCls P)) fun lam => (qmapUnionR lam).ext (qextMemCls P))
    (qiffTrans (qsym22_34 _ _ P) (qorCongr (qmemReferents _ P _) (qmemUnit P 𝐈ₖ)))
/-- ✱94·2 `⊢ : P ∈ Pot'(R | S) ∪ ι'I . ⊃ . S | P | R ∈ Pot'(S | R)`. PM's Dem. The two cases of P ∈ Pot'(R | S) ∪ ι'I
    are `qpotOrIdent`. Line (3) of the Dem. puts R for S in one part of the function that ✱91·171 is applied to; S | X |
    R ∈ Pot'(S | R) is meant. -/
theorem q94_2 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) (P : Sym V (.rel k k)) :
    QThm S (imp (symPot (R ❘ₖ T) fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => P ∈ₖ lam ∪ₖ κ) (symPot (T ❘ₖ R)
      fun lam => T ❘ₖ P ❘ₖ R ∈ₖ lam)) :=
  let G := fun P : Sym V (.rel k k) => symPot (T ❘ₖ R) fun lam => T ❘ₖ P ❘ₖ R ∈ₖ lam
  have hG : Kind.Ext S (Arg.el (.rel k k)) G := (KMap.comp (qmapProdR R) (qmapProdL T)).ext (qextMemDesc _)
  have put : ∀ {X Y : Sym V (.rel l l)}, QThm S (X =ₖ Y) → QThm S (imp (symPot (T ❘ₖ R) fun lam => Y ∈ₖ lam)
      (symPot (T ❘ₖ R) fun lam => X ∈ₖ lam)) := fun e => qextPut (qextMemDesc _) (qput e) (QL.t2_08 _)
  have st : ∀ P : Sym V (.rel k k), QThm S (T ❘ₖ (P ❘ₖ (R ❘ₖ T)) ❘ₖ R =ₖ (T ❘ₖ P ❘ₖ R) ❘ₖ (T ❘ₖ R)) := fun P =>
    qsymEqTrans ((qmapProdR R).put (qsymEqTrans ((qmapProdL T).put (qsymEqSymm (qsym34_21 P R T)))
      (qsymEqSymm (qsym34_21 T (P ❘ₖ R) T)))) (qsymEqTrans (qsym34_21 (T ❘ₖ (P ❘ₖ R)) T R)
        ((qmapProdR (T ❘ₖ R)).put (qsymEqSymm (qsym34_21 T P R))))
  have one := q91_351 (S := S) (qgivenRProd T R)
  qsyl (qiffMp (qpotOrIdent R T P)) (qorOut (H := .or (symHolds P (R ❘ₖ T)₍ₜₛ₎ₖ (R ❘ₖ T)) (P =ₖ 𝐈ₖ)) (QL.t2_08 _)
    (qtsInd (φ := G) hG (QL.t3_27 _ _) (fun _ => qsyl (qsyl (QL.t3_27 _ _) (q91_282 (T ❘ₖ R) _)) (put (st _)))
      (qput (QThm.mp (QThm.mp one (q91_282 (T ❘ₖ R) _)) (put (qsymEqTrans ((qmapProdR R).put
        (qsymEqSymm (qsym34_21 T R T))) (qsym34_21 (T ❘ₖ R) T R))))))
    (qextPut hG (QL.t3_27 _ _) (qput (QThm.mp one (put (qprodIdentMid T R))))))
/-- ✱94·201 `⊢ : T ∈ Pot'(S | R) . ⊃ . (∃P) . P ∈ Pot'(R | S) ∪ ι'I . T = S | P | R`. PM's Dem. The induction is
    `qtsInd`; the first step is S | I | R = S | R, for any S and R (`qprodIdentMid`). In the Dem. the letters P and T of
    ✱91·171 stand in two senses. -/
theorem q94_201 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) (U : Sym V (.rel l l)) :
    QThm S (imp (symPot (T ❘ₖ R) fun lam => U ∈ₖ lam) (symEx fun P => QF.and (symPot (R ❘ₖ T)
      fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => P ∈ₖ lam ∪ₖ κ) (U =ₖ T ❘ₖ P ❘ₖ R))) :=
  let A := fun P : Sym V (.rel k k) => symPot (R ❘ₖ T) fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => P ∈ₖ lam ∪ₖ κ
  let G := fun U : Sym V (.rel l l) => fun P : Sym V (.rel k k) => QF.and (A P) (U =ₖ T ❘ₖ P ❘ₖ R)
  have e : ∀ U, Kind.Ext S (Arg.el (.rel k k)) (G U) := fun U =>
    Kind.ext_and (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _)
      (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (qextMem _)))
      ((qrelPar T R).1.ext (Kind.ext_eqR (Arg.isKind _) U))
  have next : ∀ P, QThm S (imp (A P) (A (P ❘ₖ (R ❘ₖ T)))) := fun P =>
    qsyl (qorOut (qiffMp (qpotOrIdent R T P))
      (qsyl (QL.t3_27 _ _) (q91_2 (R ❘ₖ T) _ _))
      (qextPut (G := fun X => symHolds X (R ❘ₖ T)₍ₜₛ₎ₖ (R ❘ₖ T)) (qextHoldsL _ _)
        (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapProdR (R ❘ₖ T) _ _))
          (qput (QThm.mp (q50_4 (qgivenRProd R T)) (QL.t3_27 _ _))))
        (qput (QThm.mp (q91_351 (qgivenRProd R T)) (qiffMp (q91_12 _ _))))))
      (qsyl (QL.t2_2 _ _) (qiffMpr (qpotOrIdent R T _)))
  have st : ∀ P, QThm S ((T ❘ₖ P ❘ₖ R) ❘ₖ (T ❘ₖ R) =ₖ T ❘ₖ (P ❘ₖ (R ❘ₖ T)) ❘ₖ R) := fun P =>
    qsymEqTrans (qsymEqSymm (qsym34_21 (T ❘ₖ P ❘ₖ R) T R)) ((qmapProdR R).put
      (qsymEqTrans (qsym34_21 (T ❘ₖ P) R T) (qsym34_21 T P (R ❘ₖ T))))
  qtsInd (φ := fun U => symEx (G U))
    (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (Kind.ext_eqL (Arg.isKind _) _))
    (qpotOut (QL.t2_08 _)) (fun υ => qexOut (QL.t3_27 _ _) fun τ =>
      let P := Arg.app (V := V) (.rel k k) τ
      let W := Arg.app (V := V) (.rel l l) υ
      qexIn (e (W ❘ₖ (T ❘ₖ R))) (qput (qgivenRProd P (R ❘ₖ T))) (qcomp
        (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (next P))
        (qeqTransUnder (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qmapProdR (T ❘ₖ R) _ _)) (qput (st P)))))
    (qexIn (e (T ❘ₖ R)) (qput qgivenIdent) (qcomp
      (qsyl (qsyl (qput ((Arg.isKind _).reflX qgivenIdent)) (qorIn _ _)) (qiffMpr (qpotOrIdent R T _)))
      (qput (qsymEqSymm (qprodIdentMid T R)))))
/-- ✱94·21 `⊢ . Pot'(S | R) = (S ‖ R)''{Pot'(R | S) ∪ ι'I}`. PM's Dem., by ✱94·2·201, read at a member. -/
theorem q94_21 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (symPot (T ❘ₖ R) fun ρ => symPot (R ❘ₖ T) fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ)
      fun κ => ρ =ₖ (T ‖ₖ R) ʻʻₖ (lam ∪ₖ κ)) :=
  have a := qpotIs (S := S) (qgivenRProd T R)
  have b := qpotIs (S := S) (qgivenRProd R T)
  have c := qrelIota.is (S := S) (qgivenIdent (V := V) (k := k))
  have e := a.at3 b c (G := fun ρ lam κ => ρ =ₖ (T ‖ₖ R) ʻʻₖ (lam ∪ₖ κ))
    (fun _ _ => Kind.ext_eqL (Arg.isKind _) _)
    (fun _ κ => (KMap.comp (qmapImg _) (qmapUnionL κ)).ext (Kind.ext_eqR (Arg.isKind _) _))
    fun _ lam => (KMap.comp (qmapImg _) (qmapUnionR lam)).ext (Kind.ext_eqR (Arg.isKind _) _)
  have d := fun P : Sym V (.rel k k) => b.at2 c (G := fun lam κ => P ∈ₖ lam ∪ₖ κ)
    (fun κ => (qmapUnionL κ).ext (qextMemCls P)) fun lam => (qmapUnionR lam).ext (qextMemCls P)
  QThm.mp (qsymEqI a.given (qsymGivenImg _ _) fun υ =>
    let U := Arg.app (V := V) (.rel l l) υ
    qiffTrans (qiffSymm (a.at (qextMemCls U))) (qiffTrans
      (qiffI (q94_201 R T U) (qexOut (QL.t2_08 _) fun τ =>
        let P := Arg.app (V := V) (.rel k k) τ
        qextPut (X := U) (Y := T ❘ₖ P ❘ₖ R) (qextMemDesc _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
          (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q94_2 R T P))))
      (qiffSymm (qiffTrans ((qrelPar T R).mem U _)
        (q10_11_281 fun _ => qandCongrL _ (qiffSymm (d _))))))) (qiffMpr e)
/-- ✱94·22 `⊢ :. ᗡ'R ⊂ D'S . ∨ . D'S ⊂ ᗡ'R : ⊃ . Pot'(S | R) = (S ‖ R)''Potid'(R | S)`. PM's Dem. From ✱94·21, ✱91·23
    and ✱53·31. S | {I ↾ C'(R | S)} | R is S | R, had at values from ✱50·62·63. -/
theorem q94_22 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (.or (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ T)
      fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β)) (symPot (T ❘ₖ R) fun ρ => symPotid (R ❘ₖ T)
      fun lam => ρ =ₖ (T ‖ₖ R) ʻʻₖ lam)) :=
  let A := symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β
  let B := symDesc (𝐃ₖ ʻₖ T) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β
  let C := symFldCls (R ❘ₖ T)
  let J := 𝐈ₖ ↾ₖ C
  have d : QThm S (imp A (symDomCls R ⊂ₖ C)) := q10_11_21 fun _ => qded
    (qdomOut (QL.t3_27 _ _) fun _ => qdomOut
      (qsubTake (qweak (qweak (qsubBoth qrelCdom qrelDom R T))) (qcdomHas (QL.t3_27 _ _))) fun _ =>
        qfieldLeft (qprodIn (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _)))
  have c : QThm S (imp B (symCdomCls T ⊂ₖ C)) := q10_11_21 fun _ => qded
    (qcdomOut (QL.t3_27 _ _) fun _ => qcdomOut
      (qsubTake (qweak (qweak (qsubBoth qrelDom qrelCdom T R))) (qdomHas (QL.t3_27 _ _))) fun _ =>
        qfieldRight (qprodIn (QL.t3_27 _ _) (qweak (QL.t3_27 _ _))))
  have da : QThm S (imp A (J ❘ₖ R =ₖ R)) := qsyl (qdomPut (qcdomGiven R _) (qextSubL C) d) (q50_63 R C)
  have cb : QThm S (imp B (T ❘ₖ J =ₖ T)) := qsyl (qcdomPut (qdomGiven T _) (qextSubL C) c) (q50_62 T C)
  have j : QThm S (imp (.or A B) (T ❘ₖ J ❘ₖ R =ₖ T ❘ₖ R)) := qorOut (QL.t2_08 _)
    (qsyl (QL.t3_27 _ _) (qeqTransUnder (qput (qsym34_21 T J R)) (qsyl da (qmapProdL T _ _))))
    (qsyl (QL.t3_27 _ _) (qsyl cb (qmapProdR R _ _)))
  have g := qgivenRProd (S := S) R T
  have a := qpotIs (S := S) (qgivenRProd T R)
  have b := qpotIs g
  have f := qpotidIs g
  have u := QThm.mp (q91_23 g)
    (qiffMp (qdescUnionAt f (qrelIota.via qkfunLimIdent (qrelField.is g)) b KMap.id))
  have e := QThm.mp (q94_21 R T) (qiffMp (a.at3 b (qrelIota.is qgivenIdent)
    (G := fun ρ lam κ => ρ =ₖ (T ‖ₖ R) ʻʻₖ (lam ∪ₖ κ)) (fun _ _ => Kind.ext_eqL (Arg.isKind _) _)
    (fun _ κ => (KMap.comp (qmapImg _) (qmapUnionL κ)).ext (Kind.ext_eqR (Arg.isKind _) _))
    fun _ lam => (KMap.comp (qmapImg _) (qmapUnionR lam)).ext (Kind.ext_eqR (Arg.isKind _) _)))
  have unit : ∀ {P : Sym V (.rel k k)}, QThm S (symGiven P) →
      QThm S ((T ‖ₖ R) ʻʻₖ symUnit P =ₖ symUnit (T ❘ₖ P ❘ₖ R)) := fun {P} h =>
    have p := (qrelPar T R).is h
    (qrelIota.is h).out (qrelIota.via1 p) (qmapImg _) KMap.id
      (QThm.mp (QThm.mp p.exists1 (q53_31 (T ‖ₖ R) P)) (QL.t3_26 _ _))
  have left := qsymEqTrans e (qsymEqTrans (qsym37_22 _ _ _) (qsymEqTrans (qsym22_57 _ _)
    ((qmapUnionL _).put (qsymEqTrans (unit qgivenIdent) (KMap.put qkfunUnit.2 (qprodIdentMid T R))))))
  have right := qsymEqTrans ((qmapImg (T ‖ₖ R)).put u) (qsymEqTrans (qsym37_22 _ _ _)
    ((qmapUnionL _).put (unit (qkfunLimIdent.1 _))))
  qsyl (qeqTransUnder (qput left) (qsyl (qeqTransUnder (qput right)
    (qsyl (qsyl j (qkfunUnit.2 _ _)) (qmapUnionL _ _ _))) ((Arg.isKind _).symm _ _)))
    (qiffMpr (a.at2 f (G := fun ρ lam => ρ =ₖ (T ‖ₖ R) ʻʻₖ lam)
      (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => (qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱94·3 `⊢ :. R ∈ 1 → Cls . ᗡ'(R | S) ⊂ D'R . ⊃ : P ∈ Pot'(R | S) . ≡ . (∃T) . T ∈ Pot'(S | R) . P = R | T | R̆`. PM's
    Dem. By ✱94·12·13; that R | R̆ may be left out is ✱72·6 for the class (`qprodReturnAll`). -/
theorem q94_3 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) (P : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (𝐃ₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (iff (symPot (R ❘ₖ T) fun lam => P ∈ₖ lam) (symEx fun U => QF.and (symPot (T ❘ₖ R)
      fun lam => U ∈ₖ lam) (P =ₖ R ❘ₖ U ❘ₖ R̆ₖ)))) :=
  let H := QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β)
  let A := fun W => symPot (R ❘ₖ T) fun lam => W ∈ₖ lam
  let B := fun U => symPot (T ❘ₖ R) fun lam => U ∈ₖ lam
  have back : ∀ {K : QF V} {W : Sym V (.rel k k)} {U : Sym V (.rel l l)}, QThm S (imp K H) →
      QThm S (imp K (A W)) → QThm S (imp K (W ❘ₖ R =ₖ R ❘ₖ U)) → QThm S (imp K (W =ₖ R ❘ₖ U ❘ₖ R̆ₖ)) :=
    fun {_ W _} h w e =>
      have c := qsyl (qsyl (qsyl w (q91_271 (R ❘ₖ T) W)) (QL.t3_27 _ _)) (qsubBoth qrelCdom qrelCdom _ _)
      have d := qsyl (qsyl h (QL.t3_27 _ _)) (qsubBoth qrelCdom qrelDom _ _)
      have r := qprodReturnAll (qsyl h (QL.t3_26 _ _)) (qprodDom R) (qsyl (qpotOut w) (qholdsLeft _ _ _))
        (qsubTrans c d)
      qeqTransUnder (qsyl r ((Arg.isKind _).symm _ _)) (qsyl e (qmapProdR R̆ₖ _ _))
  qiffIn
    (qexOut (qsyl (QL.t3_27 _ _) (q94_12 R T P)) fun υ =>
      qexIn (G := fun U => QF.and (B U) (P =ₖ R ❘ₖ U ❘ₖ R̆ₖ))
        (Kind.ext_and (qextMemDesc _) ((qrelPar R R̆ₖ).1.ext (Kind.ext_eqR (Arg.isKind _) P)))
        (qput ((Arg.isKind (.rel l l)).red_p υ)) (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
          (back (qweak (QL.t3_26 _ _)) (qweak (QL.t3_27 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))
    (qexOut (QL.t3_27 _ _) fun υ =>
      let U := Arg.app (V := V) (.rel l l) υ
      qexOut (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q94_13 R T U)) fun τ =>
        let W := Arg.app (V := V) (.rel k k) τ
        qextPut (G := A) (Y := R ❘ₖ U ❘ₖ R̆ₖ) (qextMemDesc _) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
          (qextGet (G := A) (X := W) (qextMemDesc _)
            (back (qweak (qweak (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
              (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
/-- ✱94·31 `⊢ : R ∈ 1 → Cls . ᗡ'(R | S) ⊂ D'R . ⊃ . Pot'(R | S) = (R ‖ R̆)''Pot'(S | R)` [✱94·3] The hint. ✱94·3, read
    at a member. -/
theorem q94_31 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (𝐃ₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (symPot (R ❘ₖ T) fun lam => symPot (T ❘ₖ R) fun ρ => lam =ₖ (R ‖ₖ R̆ₖ) ʻʻₖ ρ)) :=
  have a := qpotIs (S := S) (qgivenRProd R T)
  have b := qpotIs (S := S) (qgivenRProd T R)
  qsyl (qsymEqH a.given (qsymGivenImg _ _) fun τ =>
    let P := Arg.app (V := V) (.rel k k) τ
    qimpIffTransL (qiffSymm (a.at (qextMemCls P))) (qimpIffTransR (q94_3 R T P)
      (qiffTrans (q10_11_281 fun _ => qandCongrL _ (b.at (qextMemCls _))) (qiffSymm ((qrelPar R R̆ₖ).mem P _)))))
    (qiffMpr (a.at2 b (G := fun lam ρ => lam =ₖ (R ‖ₖ R̆ₖ) ʻʻₖ ρ) (fun _ => Kind.ext_eqL (Arg.isKind _) _)
      fun _ => (qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _)))

/-! ## ✱94·4 to ✱94·54: p'ᗡ''Pot'(R | S) and p'ᗡ''Pot'(S | R) -/
/-- ✱94·4 `⊢ . p'ᗡ''Pot'(R | S) = p'ᗡ''| S''| R''Pot'(R | S) = p'S̆'''ᗡ''| R''Pot'(R | S) = p'S̆'''R̆'''ᗡ''Pot'(R | S)`.
    PM's Dem. p'ᗡ'' of identical classes is identical (`qmapCdomProduct`). -/
theorem q94_4 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (QF.and (QF.and (symPot (R ❘ₖ T) fun lam => symPot (R ❘ₖ T)
      fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdR T ʻʻₖ symProdR R ʻʻₖ ρ) (symPot (R ❘ₖ T) fun lam => symPot
      (R ❘ₖ T) fun ρ => pʻᗡₖ ʻʻₖ symProdR T ʻʻₖ symProdR R ʻʻₖ lam =ₖ pʻT̆ₖ ʻʻʻₖ ᗡₖ ʻʻₖ symProdR R ʻʻₖ ρ))
      (symPot (R ❘ₖ T) fun lam => symPot (R ❘ₖ T) fun ρ => pʻT̆ₖ ʻʻʻₖ ᗡₖ ʻʻₖ symProdR R ʻʻₖ lam =ₖ pʻT̆ₖ ʻʻʻₖ
      R̆ₖ ʻʻʻₖ ᗡₖ ʻʻₖ ρ)) :=
  let L := symPotCls (R ❘ₖ T)
  have g := qgivenRProd (S := S) R T
  have a := qpotIs g
  have u := a.out a qmapCdomProduct (KMap.comp qmapCdomProduct (qmapImg _)) (q93_431 g)
  have e := qsymEqTrans ((qmapImgRel L).put (qsymEqSymm (q43_201 T R))) (qsym37_33 _ _ _)
  have f := KMap.comp (S := S) qmapCdomProduct (KMap.comp (qmapImg (symProdR T)) (qmapImg (symProdR (k := k) R)))
  have h := KMap.comp (S := S) qproductCongr (qmapImg (symEps T̆ₖ))
  have i := KMap.comp h (qmapImg (ᗡₖ : Sym V (.rel (.cls l) (.rel k l))))
  have m := KMap.comp i (qmapImg (symProdR R))
  have n := KMap.comp h (KMap.comp (qmapImg (symEps R̆ₖ)) (qmapImg (ᗡₖ : Sym V (.rel (.cls k) (.rel k k)))))
  qandI (qandI (a.eq a qmapCdomProduct f (qsymEqTrans u (qmapCdomProduct.put e)))
    (a.eq a f m
      (QThm.mp (qsymEqSymm (q43_411 T (symProdR R ʻʻₖ L))) (qproductCongr _ _))))
    (a.eq a m n
      (h.put (qsymEqSymm (q43_411 R L))))
/-- ✱94·401 `⊢ . p'ᗡ''Pot'(R | S) = p'ᗡ''R |''S |''Pot'(R | S)`. PM's Dem. As ✱94·4. -/
theorem q94_401 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (symPot (R ❘ₖ T) fun lam => symPot (R ❘ₖ T) fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdL
      R ʻʻₖ symProdL T ʻʻₖ ρ) :=
  let L := symPotCls (R ❘ₖ T)
  have g := qgivenRProd (S := S) R T
  have a := qpotIs g
  have u := a.out a qmapCdomProduct (KMap.comp qmapCdomProduct (qmapImg _)) (q93_431 g)
  have v := a.out a (qmapImg _) (qmapImg _) (q91_304 g)
  have e := qsymEqTrans ((qmapImgRel L).put (qsymEqSymm (q43_2 R T))) (qsym37_33 _ _ _)
  have f := KMap.comp (S := S) qmapCdomProduct (KMap.comp (qmapImg (symProdL R)) (qmapImg (symProdL (m := k) T)))
  a.eq a qmapCdomProduct f
    (qsymEqTrans u (qmapCdomProduct.put (qsymEqTrans v e)))
/-- ✱94·402 `⊢ . p'ᗡ''R |''λ ⊂ p'ᗡ''λ`. PM's Dem. At values. -/
theorem q94_402 [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel l m))) :
    QThm S (pʻᗡₖ ʻʻₖ symProdL R ʻʻₖ lam ⊂ₖ pʻᗡₖ ʻʻₖ lam) :=
  q10_11 fun φ => qsyl (qsyl (qiffMp (qrelCdom.productAt _ φ)) (qiffMp ((qrelProdL R).allImg lam
      (G := fun P => Arg.app m φ ∈ₖ symCdomCls P) (qkfunCdom.ext (qextMemCls _)))))
    (qsyl (q10_11_27 fun _ => QThm.mp (qcdomOut (QL.t2_08 _) fun _ => qprodOut (QL.t3_27 _ _) fun _ =>
      qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (QL.t2_05 _ _ _)) (qiffMpr (qrelCdom.productAt lam φ)))
/-- ✱94·41 `⊢ : S ∈ 1 → Cls . ᗡ'(S | R) ⊂ D'S . ⊃ . S''p'ᗡ''Pot'(R | S) = p'ᗡ''| R''Pot'(R | S)`. PM's Dem. By ✱94·4,
    ✱40·12, ✱91·351 and ✱72·34. R̆''R''α = α is had for the class (`qimgReturnSub`), for ✱72·502. -/
theorem q94_41 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ (T ❘ₖ R)) fun α => symDesc (𝐃ₖ ʻₖ T)
      fun β => α ⊂ₖ β)) (symPot (R ❘ₖ T) fun lam => symPot (R ❘ₖ T)
      fun ρ => T ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdR R ʻʻₖ ρ)) :=
  let H := QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ (T ❘ₖ R)) fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)
  let L := symPotCls (R ❘ₖ T)
  let M := symProdR R ʻʻₖ L
  let K := ᗡₖ ʻʻₖ M
  have g := qgivenRProd (S := S) R T
  have a := qpotIs g
  have p := QThm.mp (q91_351 g) (qiffMp (a.at (qextMemCls _)))
  have m : QThm S (imp H (R ❘ₖ (T ❘ₖ R) ∈ₖ M)) :=
    qextGet (X := R ❘ₖ T ❘ₖ R) (qextMem M) (qput (qsym34_21 R T R))
      (qfunImgIn (x := R ❘ₖ T) (qrelProdR R) (qput p))
  have c := qfunImgIn qrelCdom m
  have s := qsubTrans (qsyl c (q40_12 K _)) (qprodSubCdom R
    (qsyl (QL.t3_27 _ _) (qsubBoth qrelCdom qrelDom (T ❘ₖ R) T)))
  have f := KMap.comp (S := S) qmapCdomProduct (qmapImg (symProdR (k := k) R))
  have h := KMap.comp (S := S) qmapCdomProduct (KMap.comp (qmapImg (symProdR T)) (qmapImg (symProdR (k := k) R)))
  have i := KMap.comp (S := S) qproductCongr (KMap.comp (qmapImg (symEps T̆ₖ))
    (KMap.comp (qmapImg ᗡₖ) (qmapImg (symProdR (k := k) R))))
  have links := QThm.mp (q94_4 (S := S) R T) (QL.t3_26 _ _)
  have e := qsymEqTrans (a.out a qmapCdomProduct h (QThm.mp links (QL.t3_26 _ _)))
    (a.out a h i (QThm.mp links (QL.t3_27 _ _)))
  have r := qeqTransUnder (qput e) (qsyl (qcomp (QL.t3_26 _ _) (qsyl c (qexOfMem _ _))) (q72_34 T K))
  qsyl (qeqTransUnder (qsyl r (qmapImg T _ _))
      (qimgReturnSub (QL.t3_26 _ _) (qprodDom T) (qput (qgivenProduct K)) s))
    (qiffMpr (qmapDescEq a a (KMap.comp (qmapImg T) qmapCdomProduct) f))
/-- ✱94·42 `⊢ : R ∈ 1 → Cls . ⊃ . R̆''p'ᗡ''Pot'(R | S) = p'ᗡ''| R''Pot'(R | S)`. PM's Dem. By ✱72·34 and ✱43·411 at the
    class Pot'(R | S), which is not null by ✱91·351. -/
theorem q94_42 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPot (R ❘ₖ T) fun lam => symPot (R ❘ₖ T)
      fun ρ => R̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdR R ʻʻₖ ρ)) :=
  let L := symPotCls (R ❘ₖ T)
  have g := qgivenRProd (S := S) R T
  have a := qpotIs g
  have p := QThm.mp (q91_351 g) (qiffMp (a.at (qextMemCls _)))
  have c := QThm.mp p (qfunImgIn qrelCdom (QL.t2_08 _))
  have e := qsyl (qcomp (QL.t2_08 _) (qput (QThm.mp c (qexOfMem _ _)))) (q72_34 R (ᗡₖ ʻʻₖ L))
  have f := KMap.comp (S := S) qmapCdomProduct (qmapImg (symProdR (k := k) R))
  qsyl (qeqTransUnder (qsyl e ((Arg.isKind _).symm _ _)) (qput (QThm.mp (q43_411 R L) (qproductCongr _ _))))
    (qiffMpr (qmapDescEq a a (KMap.comp (qmapImg R̆ₖ) qmapCdomProduct) f))
/-- ✱94·43 `⊢ : R, S ∈ 1 → Cls . ᗡ'(S | R) ⊂ D'S . ⊃ . S''p'ᗡ''Pot'(R | S) = R̆''p'ᗡ''Pot'(R | S)` [✱94·41·42] The hint.
    ✱94·41·42. -/
theorem q94_43 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (ᗡₖ ʻₖ (T ❘ₖ R))
      fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symPot (R ❘ₖ T) fun lam => symPot (R ❘ₖ T)
      fun ρ => T ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ R̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ ρ)) :=
  have a := qpotIs (S := S) (qgivenRProd R T)
  have f := KMap.comp (S := S) qmapCdomProduct (qmapImg (symProdR (k := k) R))
  have t := KMap.comp (S := S) (qmapImg T) (qmapCdomProduct (k := k))
  have r := KMap.comp (S := S) (qmapImg R̆ₖ) (qmapCdomProduct (k := k))
  have e := qsyl (q94_41 R T) (qiffMp (qmapDescEq a a t f))
  have d := qsyl (q94_42 R T) (qiffMp (qmapDescEq a a r f))
  qsyl (qeqTransUnder (qsyl (qcomp (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _)) e)
    (qsyl (qweak (qsyl (QL.t3_26 _ _) d)) ((Arg.isKind _).symm _ _))) (qiffMpr (qmapDescEq a a t r))
/-- ✱94·441 `⊢ : S ∈ 1 → Cls . ᗡ'(S | R) ⊂ D'S . ⊃ . S''p'ᗡ''Pot'(R | S) = p'ᗡ''R |''Pot'(S | R)` [✱94·14·41] The hint.
    ✱94·14 and ✱94·41. -/
theorem q94_441 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ (T ❘ₖ R)) fun α => symDesc (𝐃ₖ ʻₖ T)
      fun β => α ⊂ₖ β)) (symPot (R ❘ₖ T) fun lam => symPot (T ❘ₖ R)
      fun ρ => T ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdL R ʻʻₖ ρ)) :=
  have a := qpotIs (S := S) (qgivenRProd R T)
  have b := qpotIs (S := S) (qgivenRProd T R)
  have t := KMap.comp (S := S) (qmapImg T) (qmapCdomProduct (k := k))
  have f := KMap.comp (S := S) qmapCdomProduct (qmapImg (symProdR (k := k) R))
  have h := KMap.comp (S := S) qmapCdomProduct (qmapImg (symProdL (m := l) R))
  have e := a.out b (qmapImg _) (qmapImg _) (q94_14 R T)
  qsyl (qeqTransUnder (qsyl (q94_41 R T) (qiffMp (qmapDescEq a a t f))) (qput (qmapCdomProduct.put e)))
    (qiffMpr (qmapDescEq a b t h))
/-- ✱94·442 `⊢ : R ∈ 1 → Cls . ⊃ . R̆''p'ᗡ''Pot'(R | S) = p'ᗡ''R |''Pot'(S | R)` [✱94·14·42] The hint. ✱94·14 and
    ✱94·42. -/
theorem q94_442 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPot (R ❘ₖ T) fun lam => symPot (T ❘ₖ R)
      fun ρ => R̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdL R ʻʻₖ ρ)) :=
  have a := qpotIs (S := S) (qgivenRProd R T)
  have b := qpotIs (S := S) (qgivenRProd T R)
  have r := KMap.comp (S := S) (qmapImg R̆ₖ) (qmapCdomProduct (k := k))
  have f := KMap.comp (S := S) qmapCdomProduct (qmapImg (symProdR (k := k) R))
  have h := KMap.comp (S := S) qmapCdomProduct (qmapImg (symProdL (m := l) R))
  have e := a.out b (qmapImg _) (qmapImg _) (q94_14 R T)
  qsyl (qeqTransUnder (qsyl (q94_42 R T) (qiffMp (qmapDescEq a a r f))) (qput (qmapCdomProduct.put e)))
    (qiffMpr (qmapDescEq a b r h))
/-- ✱94·5 `⊢ . p'ᗡ''Pot'(S | R) = p'ᗡ''R |''Pot'(S | R)`. PM's Dem., by ✱94·402 twice and ✱94·401 with the letters
    exchanged. -/
theorem q94_5 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (symPot (T ❘ₖ R) fun lam => symPot (T ❘ₖ R) fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdL R ʻʻₖ ρ) :=
  let L := symPotCls (T ❘ₖ R)
  have b := qpotIs (S := S) (qgivenRProd T R)
  have f := KMap.comp (S := S) qmapCdomProduct (qmapImg (symProdL (m := l) R))
  have h := KMap.comp (S := S) qmapCdomProduct (qmapImg (symProdL (m := l) T))
  have e := b.out b qmapCdomProduct (KMap.comp h (qmapImg (symProdL R))) (q94_401 T R)
  have u := QThm.mp (q94_402 T (symProdL R ʻʻₖ L)) (qiffMpr (QThm.mp e (qextSubL _ _ _)))
  b.eq b qmapCdomProduct f (QThm.mp (qandI u (q94_402 R L))
    (qmpIff (QL.t2_08 _) (qsym22_41 (qput (qgivenProduct _)) (qput (qgivenProduct _)))))
/-- ✱94·51 `⊢ : R ∈ 1 → Cls . ⊃ . p'ᗡ''Pot'(S | R) = R̆''p'ᗡ''Pot'(R | S)` [✱94·5·442] The hint. ✱94·5 and ✱94·442. -/
theorem q94_51 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPot (T ❘ₖ R) fun ρ => symPot (R ❘ₖ T)
      fun lam => pʻᗡₖ ʻʻₖ ρ =ₖ R̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ lam)) :=
  have a := qpotIs (S := S) (qgivenRProd R T)
  have b := qpotIs (S := S) (qgivenRProd T R)
  have r := KMap.comp (S := S) (qmapImg R̆ₖ) (qmapCdomProduct (k := k))
  have h := KMap.comp (S := S) qmapCdomProduct (qmapImg (symProdL (m := l) R))
  have e := b.out b qmapCdomProduct h (q94_5 R T)
  qsyl (qeqTransUnder (qput e) (qturnUnder (qsyl (q94_442 R T) (qiffMp (qmapDescEq a b r h)))))
    (qiffMpr (qmapDescEq b a qmapCdomProduct r))
/-- ✱94·52 `⊢ : S ∈ 1 → Cls . ᗡ'(S | R) ⊂ D'S . ⊃ . p'ᗡ''Pot'(S | R) = S''p'ᗡ''Pot'(R | S)` [✱94·5·441] The hint. ✱94·5
    and ✱94·441. -/
theorem q94_52 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ (T ❘ₖ R)) fun α => symDesc (𝐃ₖ ʻₖ T)
      fun β => α ⊂ₖ β)) (symPot (T ❘ₖ R) fun ρ => symPot (R ❘ₖ T)
      fun lam => pʻᗡₖ ʻʻₖ ρ =ₖ T ʻʻₖ pʻᗡₖ ʻʻₖ lam)) :=
  have a := qpotIs (S := S) (qgivenRProd R T)
  have b := qpotIs (S := S) (qgivenRProd T R)
  have t := KMap.comp (S := S) (qmapImg T) (qmapCdomProduct (k := k))
  have h := KMap.comp (S := S) qmapCdomProduct (qmapImg (symProdL (m := l) R))
  have e := b.out b qmapCdomProduct h (q94_5 R T)
  qsyl (qeqTransUnder (qput e) (qturnUnder (qsyl (q94_441 R T) (qiffMp (qmapDescEq a b t h)))))
    (qiffMpr (qmapDescEq b a qmapCdomProduct t))
/-- ✱94·53 `⊢ : R ∈ 1 → 1 . ᗡ'(R | S) ⊂ D'R . ⊃ . p'ᗡ''Pot'(R | S) sm p'ᗡ''Pot'(S | R)`. PM's Dem. By ✱94·51, ✱93·261
    and ✱73·21, with their descriptions put as classes. -/
theorem q94_53 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
      (symPot (R ❘ₖ T) fun lam => symPot (T ❘ₖ R) fun ρ => symHolds (pʻᗡₖ ʻʻₖ lam) 𝐬𝐦ₖ (pʻᗡₖ ʻʻₖ ρ))) :=
  let A := pʻᗡₖ ʻʻₖ symPotCls (R ❘ₖ T)
  let B := pʻᗡₖ ʻʻₖ symPotCls (T ❘ₖ R)
  let H := QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β)
  have g := qgivenRProd (S := S) R T
  have a := qpotIs g
  have b := qpotIs (S := S) (qgivenRProd T R)
  have c := QThm.mp (QThm.mp (q93_261 g) (QL.t3_27 _ _)) (qiffMp (a.at2 (qrelCdom.is g)
    (G := fun lam α => pʻᗡₖ ʻʻₖ lam ⊂ₖ α) (fun _ => qmapCdomProduct.ext (qextSubL _)) fun _ => qextSubR _))
  have s : QThm S (imp H (A ⊂ₖ symDomCls R)) :=
    qsubTrans (qput c) (qsyl (QL.t3_27 _ _) (qsubBoth qrelCdom qrelDom _ _))
  have d := qdomPut (qsyl (QL.t3_26 _ _) (qmemGiven R _)) (qextSubR A) s
  have r := KMap.comp (S := S) (qmapImg R̆ₖ) (qmapCdomProduct (k := k))
  have e : QThm S (imp H (B =ₖ R̆ₖ ʻʻₖ A)) := qsyl (qoneL (QL.t3_26 _ _))
    (qsyl (q94_51 R T) (qiffMp (qmapDescEq b a qmapCdomProduct r)))
  qsyl (qextPut (qextHoldsR 𝐬𝐦ₖ A) e
    (qsyl (qsyl (qcomp (QL.t3_26 _ _) d) (q73_21 R (qgivenProduct _))) (QL.t3_26 _ _)))
    (qiffMpr (a.at2 b (G := fun lam ρ => symHolds (pʻᗡₖ ʻʻₖ lam) 𝐬𝐦ₖ (pʻᗡₖ ʻʻₖ ρ))
      (fun _ => qmapCdomProduct.ext (qextHoldsL _ _)) fun _ => qmapCdomProduct.ext (qextHoldsR _ _)))
/-- ✱94·54 `⊢ : S ∈ 1 → 1 . ᗡ'(S | R) ⊂ D'S . ⊃ . p'ᗡ''Pot'(R | S) sm p'ᗡ''Pot'(S | R)` [✱94·53 S, R/R, S] The hint. The
    first of PM's two ways: ✱94·53 with the letters exchanged, and the lemma of ✱73·31 (`qsimTurn`). PM adds another
    proof: "Or, ✱94·52.✱93·261.✱73·22". -/
theorem q94_54 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ (T ❘ₖ R)) fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β))
      (symPot (R ❘ₖ T) fun lam => symPot (T ❘ₖ R) fun ρ => symHolds (pʻᗡₖ ʻʻₖ lam) 𝐬𝐦ₖ (pʻᗡₖ ʻʻₖ ρ))) :=
  have a := qpotIs (S := S) (qgivenRProd R T)
  have b := qpotIs (S := S) (qgivenRProd T R)
  have e := b.at2 a (G := fun ρ lam => symHolds (pʻᗡₖ ʻʻₖ ρ) 𝐬𝐦ₖ (pʻᗡₖ ʻʻₖ lam))
    (fun _ => qmapCdomProduct.ext (qextHoldsL _ _)) fun _ => qmapCdomProduct.ext (qextHoldsR _ _)
  qsyl (qsyl (qsyl (q94_53 T R) (qiffMp e)) (qsimTurn _ _))
    (qiffMpr (a.at2 b (G := fun lam ρ => symHolds (pʻᗡₖ ʻʻₖ lam) 𝐬𝐦ₖ (pʻᗡₖ ʻʻₖ ρ))
      (fun _ => qmapCdomProduct.ext (qextHoldsL _ _)) fun _ => qmapCdomProduct.ext (qextHoldsR _ _)))

/-! ## ✱94·6 to ✱94·64: relations whose products are one either way -/
/-- ✱94·6 `⊢ :. R | S = S | R . ⊃ : M ∈ Pot'R . N ∈ Pot'S . ⊃ . M | N = N | M`. PM's Dem. Two inductions, one in the
    other. -/
theorem q94_6 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) (M N : Sym V (.rel k k)) :
    QThm S (imp (R ❘ₖ T =ₖ T ❘ₖ R) (imp (QF.and (symPot R fun lam => M ∈ₖ lam) (symPot T fun lam => N ∈ₖ lam))
      (M ❘ₖ N =ₖ N ❘ₖ M))) :=
  let H := QF.and (R ❘ₖ T =ₖ T ❘ₖ R) (QF.and (symPot R fun lam => M ∈ₖ lam) (symPot T fun lam => N ∈ₖ lam))
  have c : QThm S (imp H (R ❘ₖ T =ₖ T ❘ₖ R)) := QL.t3_26 _ _
  have s : ∀ (A B C : Sym V (.rel k k)), QThm S (A ❘ₖ (B ❘ₖ C) =ₖ (A ❘ₖ B) ❘ₖ C) := fun A B C =>
    qsymEqSymm (qsym34_21 A B C)
  have a : QThm S (imp H (M ❘ₖ T =ₖ T ❘ₖ M)) := qtsInd (φ := fun M => M ❘ₖ T =ₖ T ❘ₖ M)
    (KMap.extEq (qmapProdR T) (qmapProdL T))
    (qpotOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (fun τ =>
      let W := Arg.app (V := V) (.rel k k) τ
      qeqTransUnder (qput (qsym34_21 W R T)) (qeqTransUnder (qweak (qsyl c (qmapProdL W _ _)))
        (qeqTransUnder (qput (s W T R)) (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapProdR R _ _))
          (qput (qsym34_21 T W R)))))) c
  qded (qtsInd (φ := fun N => M ❘ₖ N =ₖ N ❘ₖ M) (KMap.extEq (qmapProdL M) (qmapProdR M))
    (qpotOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (fun τ =>
      let W := Arg.app (V := V) (.rel k k) τ
      qeqTransUnder (qput (s M W T)) (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapProdR T _ _))
        (qeqTransUnder (qput (qsym34_21 W M T)) (qeqTransUnder (qweak (qsyl a (qmapProdL W _ _)))
          (qput (s W T M)))))) a)
/-- If M commutes with each power of T under H, then M commutes with T_po under H. -/
theorem qcommuteRpo [Reducibility S] {H : QF V} (M T : Sym V (.rel k k))
    (h : ∀ P, QThm S (imp (QF.and H (symPot T fun lam => P ∈ₖ lam)) (M ❘ₖ P =ₖ P ❘ₖ M))) :
    QThm S (imp H (M ❘ₖ T₍ₚₒ₎ₖ =ₖ T₍ₚₒ₎ₖ ❘ₖ M)) :=
  qsymEqRH (qgivenRProd _ _) (qgivenRProd _ _) fun _ _ => qiffIn
    (qprodOut (QL.t3_27 _ _) fun _ =>
      qexOut (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qrpoAt T _ _))) fun τ =>
        let P := Arg.app (V := V) (.rel k k) τ
        have p := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
        have e := qsyl (qcomp (qweak (qweak (QL.t3_26 _ _))) p) (h P)
        qprodOut (qrEqTake e (qprodIn (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
            (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) fun _ =>
          qprodIn (qrpoIn (qweak p) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
    (qprodOut (QL.t3_27 _ _) fun _ =>
      qexOut (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qrpoAt T _ _))) fun τ =>
        let P := Arg.app (V := V) (.rel k k) τ
        have p := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
        have e := qsyl (qcomp (qweak (qweak (QL.t3_26 _ _))) p) (h P)
        qprodOut (qrEqTake (qturnUnder e) (qprodIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
            (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))) fun _ =>
          qprodIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qrpoIn (qweak p) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
/-- ✱94·61 `⊢ :. R | S = S | R . ⊃ : M ∈ Pot'R . ⊃ . M | S_po = S_po | M : N ∈ Pot'S . ⊃ . N | R_po = R_po | N`. PM's
    Dem. A relation that commutes with every power commutes with their sum (`qcommuteRpo`), for ✱43·42·421. -/
theorem q94_61 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) (M N : Sym V (.rel k k)) :
    QThm S (imp (R ❘ₖ T =ₖ T ❘ₖ R) (QF.and (imp (symPot R fun lam => M ∈ₖ lam) (M ❘ₖ T₍ₚₒ₎ₖ =ₖ T₍ₚₒ₎ₖ ❘ₖ M))
      (imp (symPot T fun lam => N ∈ₖ lam) (N ❘ₖ R₍ₚₒ₎ₖ =ₖ R₍ₚₒ₎ₖ ❘ₖ N)))) :=
  qcomp (qded (qcommuteRpo M T fun P =>
    qimpMpH (qcomp (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _)) (qweak (qweak (q94_6 R T M P)))))
    (qded (qcommuteRpo N R fun P =>
      qturnUnder (qimpMpH (qcomp (QL.t3_27 _ _) (qweak (QL.t3_27 _ _))) (qweak (qweak (q94_6 R T P N))))))
/-- ✱94·62 `⊢ : R | S = S | R . ⊃ . R_po | S_po = S_po | R_po`. PM's Dem., by ✱94·61 twice (`qcommuteRpo`). -/
theorem q94_62 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (R ❘ₖ T =ₖ T ❘ₖ R) (R₍ₚₒ₎ₖ ❘ₖ T₍ₚₒ₎ₖ =ₖ T₍ₚₒ₎ₖ ❘ₖ R₍ₚₒ₎ₖ)) :=
  qturnUnder (qcommuteRpo T₍ₚₒ₎ₖ R fun P => qturnUnder
    (qimpMpH (QL.t3_27 _ _) (qweak (qsyl (q94_61 R T P T) (QL.t3_26 _ _)))))
/-- ✱94·63 `⊢ : R | S = S | R . ⊃ . (R | S)_po ⪽ R_po | S_po`. PM's Dem. The induction is on R_po | S_po, by ✱91·511;
    the first step is ✱91·502 for each factor. -/
theorem q94_63 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (R ❘ₖ T =ₖ T ❘ₖ R) ((R ❘ₖ T)₍ₚₒ₎ₖ ⪽ₖ R₍ₚₒ₎ₖ ❘ₖ T₍ₚₒ₎ₖ)) :=
  let H := R ❘ₖ T =ₖ T ❘ₖ R
  let C := R₍ₚₒ₎ₖ ❘ₖ T₍ₚₒ₎ₖ
  have comm := qsyl (q94_61 (S := S) R T R T) (QL.t3_26 _ _)
  have step : QThm S (imp H (C ❘ₖ (R ❘ₖ T) ⪽ₖ C)) := qrSubOf fun _ _ =>
    qprodOut (QL.t3_27 _ _) fun _ =>
      qprodOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) fun _ =>
        have r := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
        have e := qimpMpH (qpotSelfUnder (qsyl r (qholdsGivenM _ _ _))) (qweak (qweak (qweak comm)))
        qprodOut (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) fun _ =>
          qprodOut (qrEqTake (qweak (qturnUnder e))
            (qprodIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak r))) fun _ =>
              qprodIn (qrSubTake (qput (q91_511 R)) (qprodIn (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
                  (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
                (qrSubTake (qput (q91_511 T)) (qprodIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
                  (qweak (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))))
  qrSubOf fun _ _ => qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qrpoAt (R ❘ₖ T) _ _))) fun _ =>
    qrSubTake (qtsInd (φ := fun M => M ⪽ₖ C) (qextRSubL C) (qpotOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
      (fun _ => qrSubTrans (qprodMono (QL.t3_27 _ _) (qput (qsym23_42 _))) (qweak (qweak (qweak step))))
      (qprodMono (qput (q91_502 R)) (qput (q91_502 T)))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
/-- ✱94·64 `⊢ : R | S = S | R . ⊃ . (R | S)_✱ ⪽ R_✱ | S_✱`. PM's Dem. By ✱94·63 and ✱91·54 for the class (`qancRpo`),
    the four cases at a middle term. -/
theorem q94_64 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (R ❘ₖ T =ₖ T ❘ₖ R) ((R ❘ₖ T)✱ₖ ⪽ₖ R✱ₖ ❘ₖ T✱ₖ)) :=
  let H := R ❘ₖ T =ₖ T ❘ₖ R
  have fields : ∀ x : Sym V k, QThm S (imp (QF.and H (x ∈ₖ symFldCls (R ❘ₖ T)))
      (QF.and (x ∈ₖ symFldCls R) (x ∈ₖ symFldCls T))) := fun x =>
    qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym33_132 _ x))) fun _ =>
      qorOut (QL.t3_27 _ _)
        (qcomp (qprodOut (QL.t3_27 _ _) fun _ => qfieldLeft (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
          (qprodOut (qrEqTake (qweak (qweak (QL.t3_26 _ _))) (QL.t3_27 _ _)) fun _ =>
            qfieldLeft (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
        (qcomp (qprodOut (qrEqTake (qweak (qweak (QL.t3_26 _ _))) (QL.t3_27 _ _)) fun _ =>
            qfieldRight (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
          (qprodOut (QL.t3_27 _ _) fun _ => qfieldRight (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
  have pos := qrSubTrans (q94_63 (S := S) R T) (qprodMono (qput (qrpoAnc R)) (qput (qrpoAnc T)))
  qrSubOf fun _ θ => qrJoinOut (qrEqTake (qput (qancRpo (R ❘ₖ T))) (QL.t3_27 _ _))
    (let y := Arg.app (V := V) k θ
     have f := qsyl (qcomp (qweak (QL.t3_26 _ _)) (qlimR (QL.t3_27 _ _))) (fields y)
     qextPut (G := fun x => symHolds x (R✱ₖ ❘ₖ T✱ₖ) y) (qextHoldsL _ _)
       (qsyl (qlimL (QL.t3_27 _ _)) (qiffMp (q50_1 _ _)))
       (qprodIn (qancSelf (qsyl f (QL.t3_26 _ _))) (qancSelf (qsyl f (QL.t3_27 _ _)))))
    (qrSubTake (qweak (qweak pos)) (QL.t3_27 _ _))
end PM

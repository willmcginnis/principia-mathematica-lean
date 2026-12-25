import PM.Star93
import PM.KindPowerProducts
/-!
  ✱94: on powers of relative products (1910 print, pp. 617–625; summary pp. 617–620, numbered items pp. 620–625). The
  print has 27 numbered items, ✱94·12 to ✱94·64, and all are propositions.

  What the number is for: how the powers of R | S go with those of S | R, and that p'ᗡ''Pot'(R | S) and p'ᗡ''Pot'(S | R)
  are similar if one of the two is one-one and the other fits it (✱94·53·54). With ✱95·71 this is a second proof of the
  Schröder-Bernstein theorem (✱73·88). Only ✱94·64 is used later, in ✱95·23.

  State of the file: a draft. All 27 are stated; a proof that is still to be written is `sorry`. PM's S is `T` in Lean,
  where S names the system, and PM's T is `U`.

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
/-- ✱94·12 `⊢ : P ∈ Pot'(R | S) . ⊃ . (∃T) . T ∈ Pot'(S | R) . P | R = R | T` -/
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
/-- ✱94·13 `⊢ : T ∈ Pot'(S | R) . ⊃ . (∃P) . P ∈ Pot'(R | S) . P | R = R | T` [Proof as in ✱94·12] -/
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
/-- ✱94·14 `⊢ . | R''Pot'(R | S) = R |''Pot'(S | R)` -/
theorem q94_14 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (symPot (R ❘ₖ T) fun lam => symPot (T ❘ₖ R) fun ρ => symProdR R ʻʻₖ lam =ₖ symProdL R ʻʻₖ ρ) := sorry
/-- P ∈ Pot'(R | T) ∪ ι'I . ≡ : P(R | T)_ts(R | T) . ∨ . P = I, for any R, T and P. -/
theorem qpotOrIdent [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) (P : Sym V (.rel k k)) :
    QThm S (iff (symPot (R ❘ₖ T) fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => P ∈ₖ lam ∪ₖ κ)
      (.or (symHolds P (R ❘ₖ T)₍ₜₛ₎ₖ (R ❘ₖ T)) (P =ₖ 𝐈ₖ))) :=
  qiffTrans ((qpotIs (qgivenRProd R T)).at2 (qrelIota.is qgivenIdent) (G := fun lam κ => P ∈ₖ lam ∪ₖ κ)
      (fun κ => (qmapUnionL κ).ext (qextMemCls P)) fun lam => (qmapUnionR lam).ext (qextMemCls P))
    (qiffTrans (qsym22_34 _ _ P) (qorCongr (qmemReferents _ P _) (qmemUnit P 𝐈ₖ)))
/-- ✱94·2 `⊢ : P ∈ Pot'(R | S) ∪ ι'I . ⊃ . S | P | R ∈ Pot'(S | R)` -/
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
/-- ✱94·201 `⊢ : T ∈ Pot'(S | R) . ⊃ . (∃P) . P ∈ Pot'(R | S) ∪ ι'I . T = S | P | R` -/
theorem q94_201 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) (U : Sym V (.rel l l)) :
    QThm S (imp (symPot (T ❘ₖ R) fun lam => U ∈ₖ lam) (symEx fun P => QF.and (symPot (R ❘ₖ T)
      fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => P ∈ₖ lam ∪ₖ κ) (U =ₖ T ❘ₖ P ❘ₖ R))) := sorry
/-- ✱94·21 `⊢ . Pot'(S | R) = (S ‖ R)''{Pot'(R | S) ∪ ι'I}` -/
theorem q94_21 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (symPot (T ❘ₖ R) fun ρ => symPot (R ❘ₖ T) fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ)
      fun κ => ρ =ₖ (T ‖ₖ R) ʻʻₖ (lam ∪ₖ κ)) := sorry
/-- ✱94·22 `⊢ :. ᗡ'R ⊂ D'S . ∨ . D'S ⊂ ᗡ'R : ⊃ . Pot'(S | R) = (S ‖ R)''Potid'(R | S)` -/
theorem q94_22 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (.or (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ T)
      fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β)) (symPot (T ❘ₖ R) fun ρ => symPotid (R ❘ₖ T)
      fun lam => ρ =ₖ (T ‖ₖ R) ʻʻₖ lam)) := sorry
/-- ✱94·3 `⊢ :. R ∈ 1 → Cls . ᗡ'(R | S) ⊂ D'R . ⊃ : P ∈ Pot'(R | S) . ≡ . (∃T) . T ∈ Pot'(S | R) . P = R | T | R̆` -/
theorem q94_3 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) (P : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (𝐃ₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (iff (symPot (R ❘ₖ T) fun lam => P ∈ₖ lam) (symEx fun U => QF.and (symPot (T ❘ₖ R)
      fun lam => U ∈ₖ lam) (P =ₖ R ❘ₖ U ❘ₖ R̆ₖ)))) := sorry
/-- ✱94·31 `⊢ : R ∈ 1 → Cls . ᗡ'(R | S) ⊂ D'R . ⊃ . Pot'(R | S) = (R ‖ R̆)''Pot'(S | R)` [✱94·3] -/
theorem q94_31 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (𝐃ₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (symPot (R ❘ₖ T) fun lam => symPot (T ❘ₖ R) fun ρ => lam =ₖ (R ‖ₖ R̆ₖ) ʻʻₖ ρ)) := sorry

/-! ## ✱94·4 to ✱94·54: p'ᗡ''Pot'(R | S) and p'ᗡ''Pot'(S | R) -/
/-- ✱94·4 `⊢ . p'ᗡ''Pot'(R | S) = p'ᗡ''| S''| R''Pot'(R | S) = p'S̆'''ᗡ''| R''Pot'(R | S) = p'S̆'''R̆'''ᗡ''Pot'(R | S)`
    -/
theorem q94_4 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (QF.and (QF.and (symPot (R ❘ₖ T) fun lam => symPot (R ❘ₖ T)
      fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdR T ʻʻₖ symProdR R ʻʻₖ ρ) (symPot (R ❘ₖ T) fun lam => symPot
      (R ❘ₖ T) fun ρ => pʻᗡₖ ʻʻₖ symProdR T ʻʻₖ symProdR R ʻʻₖ lam =ₖ pʻT̆ₖ ʻʻʻₖ ᗡₖ ʻʻₖ symProdR R ʻʻₖ ρ))
      (symPot (R ❘ₖ T) fun lam => symPot (R ❘ₖ T) fun ρ => pʻT̆ₖ ʻʻʻₖ ᗡₖ ʻʻₖ symProdR R ʻʻₖ lam =ₖ pʻT̆ₖ ʻʻʻₖ
      R̆ₖ ʻʻʻₖ ᗡₖ ʻʻₖ ρ)) := sorry
/-- ✱94·401 `⊢ . p'ᗡ''Pot'(R | S) = p'ᗡ''R |''S |''Pot'(R | S)` -/
theorem q94_401 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (symPot (R ❘ₖ T) fun lam => symPot (R ❘ₖ T) fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdL
      R ʻʻₖ symProdL T ʻʻₖ ρ) := sorry
/-- ✱94·402 `⊢ . p'ᗡ''R |''λ ⊂ p'ᗡ''λ` -/
theorem q94_402 [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel l m))) :
    QThm S (pʻᗡₖ ʻʻₖ symProdL R ʻʻₖ lam ⊂ₖ pʻᗡₖ ʻʻₖ lam) :=
  q10_11 fun φ => qsyl (qsyl (qiffMp (qrelCdom.productAt _ φ)) (qiffMp ((qrelProdL R).allImg lam
      (G := fun P => Arg.app m φ ∈ₖ symCdomCls P) (qkfunCdom.ext (qextMemCls _)))))
    (qsyl (q10_11_27 fun _ => QThm.mp (qcdomOut (QL.t2_08 _) fun _ => qprodOut (QL.t3_27 _ _) fun _ =>
      qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (QL.t2_05 _ _ _)) (qiffMpr (qrelCdom.productAt lam φ)))
/-- ✱94·41 `⊢ : S ∈ 1 → Cls . ᗡ'(S | R) ⊂ D'S . ⊃ . S''p'ᗡ''Pot'(R | S) = p'ᗡ''| R''Pot'(R | S)` -/
theorem q94_41 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ (T ❘ₖ R)) fun α => symDesc (𝐃ₖ ʻₖ T)
      fun β => α ⊂ₖ β)) (symPot (R ❘ₖ T) fun lam => symPot (R ❘ₖ T)
      fun ρ => T ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdR R ʻʻₖ ρ)) := sorry
/-- ✱94·42 `⊢ : R ∈ 1 → Cls . ⊃ . R̆''p'ᗡ''Pot'(R | S) = p'ᗡ''| R''Pot'(R | S)` -/
theorem q94_42 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPot (R ❘ₖ T) fun lam => symPot (R ❘ₖ T)
      fun ρ => R̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdR R ʻʻₖ ρ)) := sorry
/-- ✱94·43 `⊢ : R, S ∈ 1 → Cls . ᗡ'(S | R) ⊂ D'S . ⊃ . S''p'ᗡ''Pot'(R | S) = R̆''p'ᗡ''Pot'(R | S)` [✱94·41·42] -/
theorem q94_43 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (ᗡₖ ʻₖ (T ❘ₖ R))
      fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symPot (R ❘ₖ T) fun lam => symPot (R ❘ₖ T)
      fun ρ => T ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ R̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ ρ)) := sorry
/-- ✱94·441 `⊢ : S ∈ 1 → Cls . ᗡ'(S | R) ⊂ D'S . ⊃ . S''p'ᗡ''Pot'(R | S) = p'ᗡ''R |''Pot'(S | R)` [✱94·14·41] -/
theorem q94_441 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ (T ❘ₖ R)) fun α => symDesc (𝐃ₖ ʻₖ T)
      fun β => α ⊂ₖ β)) (symPot (R ❘ₖ T) fun lam => symPot (T ❘ₖ R)
      fun ρ => T ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdL R ʻʻₖ ρ)) := sorry
/-- ✱94·442 `⊢ : R ∈ 1 → Cls . ⊃ . R̆''p'ᗡ''Pot'(R | S) = p'ᗡ''R |''Pot'(S | R)` [✱94·14·42] -/
theorem q94_442 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPot (R ❘ₖ T) fun lam => symPot (T ❘ₖ R)
      fun ρ => R̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdL R ʻʻₖ ρ)) := sorry
/-- ✱94·5 `⊢ . p'ᗡ''Pot'(S | R) = p'ᗡ''R |''Pot'(S | R)` -/
theorem q94_5 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (symPot (T ❘ₖ R) fun lam => symPot (T ❘ₖ R) fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdL R ʻʻₖ ρ) := sorry
/-- ✱94·51 `⊢ : R ∈ 1 → Cls . ⊃ . p'ᗡ''Pot'(S | R) = R̆''p'ᗡ''Pot'(R | S)` [✱94·5·442] -/
theorem q94_51 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPot (T ❘ₖ R) fun ρ => symPot (R ❘ₖ T)
      fun lam => pʻᗡₖ ʻʻₖ ρ =ₖ R̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ lam)) := sorry
/-- ✱94·52 `⊢ : S ∈ 1 → Cls . ᗡ'(S | R) ⊂ D'S . ⊃ . p'ᗡ''Pot'(S | R) = S''p'ᗡ''Pot'(R | S)` [✱94·5·441] -/
theorem q94_52 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ (T ❘ₖ R)) fun α => symDesc (𝐃ₖ ʻₖ T)
      fun β => α ⊂ₖ β)) (symPot (T ❘ₖ R) fun ρ => symPot (R ❘ₖ T)
      fun lam => pʻᗡₖ ʻʻₖ ρ =ₖ T ʻʻₖ pʻᗡₖ ʻʻₖ lam)) := sorry
/-- ✱94·53 `⊢ : R ∈ 1 → 1 . ᗡ'(R | S) ⊂ D'R . ⊃ . p'ᗡ''Pot'(R | S) sm p'ᗡ''Pot'(S | R)` -/
theorem q94_53 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
      (symPot (R ❘ₖ T) fun lam => symPot (T ❘ₖ R) fun ρ => symHolds (pʻᗡₖ ʻʻₖ lam) 𝐬𝐦ₖ (pʻᗡₖ ʻʻₖ ρ))) := sorry
/-- ✱94·54 `⊢ : S ∈ 1 → 1 . ᗡ'(S | R) ⊂ D'S . ⊃ . p'ᗡ''Pot'(R | S) sm p'ᗡ''Pot'(S | R)` [✱94·53 S, R/R, S] PM adds
    another proof: "Or, ✱94·52.✱93·261.✱73·22". -/
theorem q94_54 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ (T ❘ₖ R)) fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β))
      (symPot (R ❘ₖ T) fun lam => symPot (T ❘ₖ R) fun ρ => symHolds (pʻᗡₖ ʻʻₖ lam) 𝐬𝐦ₖ (pʻᗡₖ ʻʻₖ ρ))) := sorry

/-! ## ✱94·6 to ✱94·64: relations whose products are one either way -/
/-- ✱94·6 `⊢ :. R | S = S | R . ⊃ : M ∈ Pot'R . N ∈ Pot'S . ⊃ . M | N = N | M` -/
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
/-- ✱94·61 `⊢ :. R | S = S | R . ⊃ : M ∈ Pot'R . ⊃ . M | S_po = S_po | M : N ∈ Pot'S . ⊃ . N | R_po = R_po | N` -/
theorem q94_61 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) (M N : Sym V (.rel k k)) :
    QThm S (imp (R ❘ₖ T =ₖ T ❘ₖ R) (QF.and (imp (symPot R fun lam => M ∈ₖ lam) (M ❘ₖ T₍ₚₒ₎ₖ =ₖ T₍ₚₒ₎ₖ ❘ₖ M))
      (imp (symPot T fun lam => N ∈ₖ lam) (N ❘ₖ R₍ₚₒ₎ₖ =ₖ R₍ₚₒ₎ₖ ❘ₖ N)))) := sorry
/-- ✱94·62 `⊢ : R | S = S | R . ⊃ . R_po | S_po = S_po | R_po` -/
theorem q94_62 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (R ❘ₖ T =ₖ T ❘ₖ R) (R₍ₚₒ₎ₖ ❘ₖ T₍ₚₒ₎ₖ =ₖ T₍ₚₒ₎ₖ ❘ₖ R₍ₚₒ₎ₖ)) := sorry
/-- ✱94·63 `⊢ : R | S = S | R . ⊃ . (R | S)_po ⪽ R_po | S_po` -/
theorem q94_63 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (R ❘ₖ T =ₖ T ❘ₖ R) ((R ❘ₖ T)₍ₚₒ₎ₖ ⪽ₖ R₍ₚₒ₎ₖ ❘ₖ T₍ₚₒ₎ₖ)) := sorry
/-- ✱94·64 `⊢ : R | S = S | R . ⊃ . (R | S)_✱ ⪽ R_✱ | S_✱` -/
theorem q94_64 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (R ❘ₖ T =ₖ T ❘ₖ R) ((R ❘ₖ T)✱ₖ ⪽ₖ R✱ₖ ❘ₖ T✱ₖ)) := sorry
end PM

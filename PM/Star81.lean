import PM.Star80
/-!
  ✱81: selections from many-one relations (1910 print, pp. 519–523; summary p. 519, numbered items pp. 519–523). The
  print has 18 numbered items, ✱81·1 to ✱81·31, and all are propositions. PM's S is `T` in Lean, where S names the
  system, and λ is `lam`.

  State of the file: a draft. All 18 are stated; a proof that is still to be written is `sorry`.

  What the number is for: when P ↾ κ is a many-one relation, P_Δ'κ consists of one-one relations (✱81·1), a member R of
  it is determinate when D'R is given (✱81·14, ·2), and so D''P_Δ'κ is similar to P_Δ'κ (✱81·21). PM says that "the
  propositions of this number are chiefly useful on account of their application to the case of ∈. This application is
  made in ✱84" (p. 519).

  Types. P relates things of any kind to things of any kind, and κ is a class of things of the second, as in ✱80; μ is a
  class of things of the first. The λ of ✱81·3 is a class of classes, of the type of P⃗''κ.

  ✱81·23 is corrected here, as the authors correct it in a list of errata in Vol. II (for p. 522, "enunciation and 2nd
  line of Dem."): the print has ι'R⃗'y for ι'R'y. R⃗'y is a class, so that D'R − ι'R⃗'y would not be significant. The
  second edition (p. 499) has ι'R'y.

  Conditions that PM does not print. Eight of the 18 have a premise, on 18 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151). They are ✱81·1, ·21, ·211, ·22, ·221 and ·3
  on P and κ, ✱81·212 on P, κ and μ, and ✱81·31 on P, Q and κ. In each the proposition implies, for some values of the
  other letters, that some φ! gives the letter. In the other ten R ∈ P_Δ'κ,
  μ ∈ D''P_Δ'κ, μ ∈ D''P_Δ'(κ − ι'y) or μ ∩ P⃗'y ∈ 1 stands in the hypothesis, and nothing is asked of the letters.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed P_Δ'κ, D'R, R̆'x, P⃗'y, ι'x, (ιy)(y ∈ κ . xPy) and (κ ↿
  P̆)'x has the smallest printed proposition around it as its scope, and the description written first has the larger
  scope. In μ̂{…} that is the proposition μ ∩ P⃗'y ∈ 1. In ι'R'y and P_Δ'(κ − ι'y) the inner description has the scope
  of ✱30·02. A chain of = is the product of its links. s'λ is the class that ✱40·02 defines, and no description.

  Brackets. (D'R) ↿ P ↾ κ is α ↿ P ↾ κ (✱35·03) with D'R for α, P ∩̇ D'R ↑ κ is P ∩̇ {(D'R) ↑ κ}, and ↿(P ↾ κ)''D''P_Δ'κ
  is {↿(P ↾ κ)}''D''P_Δ'κ.

  The print. The statements, hints and Dem.s were read from the page images of a scan of the 1910 print and compared
  with the Gutenberg #78050 transcription. Beside ✱81·23 no slip was found in the print. The transcription differs from
  it in two references: it has "✱3·11" for the ✱31·11 of ✱81·11, Dem., and (2) for the number (3) of a line of ✱81·26,
  Dem.

  Names: `q81_1` is ✱81·1, and so on.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l : Arg}

section ManyOne
variable (P Q R T : Sym V (.rel k l)) (κ : Sym V (.cls l)) (μ : Sym V (.cls k)) (x : Sym V k) (y : Sym V l)

/-! ## ✱81·1 to ✱81·15 -/
/-- ✱81·1 `⊢ : P ↾ κ ∈ Cls → 1 . ⊃ . P_Δ'κ ⊂ 1 → 1`. P and κ have the premise that some φ! gives each, which PM does not
    print. -/
theorem q81_1 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) :
    QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => ν ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qmprIff (q10_11_21 fun φ => QThm.mp (
      have h := qsyl (QL.t3_27 (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) _) (qiffMpr
        (((qrelSels hP).is hκ).at (qextMemCls (Arg.app (.rel k l) φ))))
      qoneBoth (qselsOne h) (qsyl (qcomp (QL.t3_26 _ _) (qselsLim h))
        (q71_221 _ ((Arg.isKind (.rel k l)).red_p φ)))) (QL.t3_3 _ _ _))
    (qput (((qrelSels hP).is hκ).at (qextSubL _)))
/-- ✱81·11 `⊢ : P ↾ κ ∈ Cls → 1 . R ∈ P_Δ'κ . x ∈ D'R . ⊃ . E!R̆'x . x(P ↾ κ)R̆'x`. -/
theorem q81_11 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
    (QF.and (symE (R̆ₖ ʻₖ x)) (symDesc (R̆ₖ ʻₖ x) fun y => symHolds x (P ↾ₖ κ) y))) := sorry
/-- ✱81·12 `⊢ : P ↾ κ ∈ Cls → 1 . R ∈ P_Δ'κ . x ∈ D'R . ⊃ . R̆'x = (ιy)(y ∈ κ . xPy) = (κ ↿ P̆)'x`. -/
theorem q81_12 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
    (QF.and
      (symDesc (R̆ₖ ʻₖ x) fun u => symDesc (fun y => QF.and (y ∈ₖ κ) (symHolds x P y)) fun v => u =ₖ v)
      (symDesc (fun y => QF.and (y ∈ₖ κ) (symHolds x P y)) fun u => symDesc ((κ ↿ₖ P̆ₖ) ʻₖ x) fun v => u =ₖ v))) :=
  sorry
/-- ✱81·13 `⊢ :. P ↾ κ ∈ Cls → 1 . R ∈ P_Δ'κ . ⊃ : xRy . ≡ . x ∈ D'R . xPy . y ∈ κ`. -/
theorem q81_13 [Reducibility S] : QThm S (imp
    (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))
    (iff (symHolds x R y) (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symHolds x P y)) (y ∈ₖ κ)))) := sorry
/-- ✱81·14 `⊢ : P ↾ κ ∈ Cls → 1 . R ∈ P_Δ'κ . ⊃ . R = (D'R) ↿ P ↾ κ = P ∩̇ D'R ↑ κ` [✱81·13 . ✱35·102·822] "This
    proposition, by exhibiting R as a function of D'R, shows that a member of P_Δ'κ is determinate when its domain is
    given, provided P ↾ κ ∈ Cls → 1" (p. 520). -/
theorem q81_14 [Reducibility S] : QThm S (imp
    (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))
    (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => R =ₖ symLimBoth γ P κ)
      (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => symLimBoth γ P κ =ₖ P ∩̇ₖ (δ ⇡ₖ κ)))) := sorry
/-- ✱81·15 `⊢ : P ↾ κ ∈ Cls → 1 . R ∈ P_Δ'κ . y ∈ κ . ⊃ . ι'R'y = D'R ∩ P⃗'y`. -/
theorem q81_15 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (y ∈ₖ κ))
    (symDesc (symFnVia ιₖ (fun x => x) (R ʻₖ y)) fun α => symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (P⃗ₖ ʻₖ y) fun β =>
      α =ₖ γ ∩ₖ β)) := sorry

/-! ## ✱81·2 to ✱81·26 -/
/-- ✱81·2 `⊢ :. P ↾ κ ∈ Cls → 1 . R, S ∈ P_Δ'κ . ⊃ : D'R = D'S . ≡ . R = S`. -/
theorem q81_2 [Reducibility S] : QThm S (imp
    (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => T ∈ₖ ν)))
    (iff (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ =ₖ δ) (R =ₖ T))) := sorry
/-- ✱81·21 `⊢ : P ↾ κ ∈ Cls → 1 . ⊃ . D ↾ P_Δ'κ ∈ 1 → 1 . D''P_Δ'κ sm P_Δ'κ` [✱81·2 . ✱71·59 . ✱73·28] "This is the
    principal proposition of this number" (p. 519). P and κ have the premise that some φ! gives each, which PM does not
    print. -/
theorem q81_21 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) : QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ↾ₖ ν ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
        (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symDesc (P𝚫ₖ ʻₖ κ) fun ρ => symHolds (𝐃ₖ ʻʻₖ ν) 𝐬𝐦ₖ ρ))) := sorry
/-- ✱81·211 `⊢ : P ↾ κ ∈ Cls → 1 . ⊃ . D''P_Δ'κ ⊂ μ̂{y ∈ κ . ⊃_y . μ ∩ P⃗'y ∈ 1 : μ ⊂ P''κ}`. P and κ have the premise
    that some φ! gives each, which PM does not print. -/
theorem q81_211 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) : QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ ν ⊂ₖ fun μ =>
      QF.and (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ))) := sorry
/-- ✱81·212 `⊢ :. y ∈ κ . ⊃_y . μ ∩ P⃗'y ∈ 1 : μ ⊂ P''κ : ⊃ . μ ∈ D''P_Δ'κ . μ ↿ P ↾ κ ∈ P_Δ'κ`. P, κ and μ have the
    premise that some φ! gives each, which PM does not print. -/
theorem q81_212 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) {μ : Sym V (.cls k)} (hμ : QThm S (symGiven μ)) : QThm S (imp
      (QF.and (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ))
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symLimBoth μ P κ ∈ₖ ν))) :=
  let H := QF.and (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ)
  let R := symLimBoth μ P κ
  have gR : QThm S (symGiven R) := qgivenLimBoth μ P κ
  -- μ ∩ P⃗'y ∈ 1 for the class P⃗'y, if y ∈ κ
  have a : ∀ θ, QThm S (imp H (imp (Arg.app l θ ∈ₖ κ) (μ ∩ₖ symRefCls P (Arg.app l θ) ∈ₖ 𝟏ₖ))) := fun θ =>
    qsyl (qsyl (QL.t3_26 _ _) (q10_1 (fun θ => imp (Arg.app l θ ∈ₖ κ)
      (symDesc (P⃗ₖ ʻₖ Arg.app l θ) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) θ)) (qimpCongr (QL.t2_08 _) (qiffMp
        (((qrelReferents P).is ((Arg.isKind l).red_p θ)).at ((qmapInterR μ).ext (qextMem 𝟏ₖ)))))
  -- x ∈ μ ∩ P⃗'y . ≡ . x ∈ μ . xPy
  have m : ∀ φ θ, QThm S (iff (Arg.app k φ ∈ₖ μ ∩ₖ symRefCls P (Arg.app l θ))
      (QF.and (Arg.app k φ ∈ₖ μ) (symHolds (Arg.app k φ) P (Arg.app l θ)))) := fun _ _ =>
    qiffTrans (qsym22_33 _ _ _) (qandCongrR _ (qmemReferents P _ _))
  have r := fun φ θ => qsym35_102 (S := S) μ P κ (Arg.app k φ) (Arg.app l θ)
  -- R ∈ 1 → Cls
  have one : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qmprIff (q10_11_21 fun φ => q10_11_21 fun ψ => q10_11_21 fun θ =>
      QThm.mp (
        let K := QF.and H (QF.and (symHolds (Arg.app k φ) R (Arg.app l θ)) (symHolds (Arg.app k ψ) R (Arg.app l θ)))
        have p := qsyl (qsyl (QL.t3_27 H _) (QL.t3_26 _ _)) (qiffMp (r φ θ))
        have q := qsyl (qsyl (QL.t3_27 H _) (QL.t3_27 _ _)) (qiffMp (r ψ θ))
        have u : QThm S (imp K (μ ∩ₖ symRefCls P (Arg.app l θ) ∈ₖ 𝟏ₖ)) :=
          qimpMpH (qsyl p (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (a θ))
        qimpMpH (qcomp (qsyl (qsyl p (QL.t3_26 _ _)) (qiffMpr (m φ θ)))
            (qsyl (qsyl q (QL.t3_26 _ _)) (qiffMpr (m ψ θ))))
          (qsyl (qsyl u (qiffMp (q52_16 _))) (qsyl (QL.t3_27 _ _) (q11_1 (fun φ ψ => imp (QF.and
            (Arg.app k φ ∈ₖ μ ∩ₖ symRefCls P (Arg.app l θ)) (Arg.app k ψ ∈ₖ μ ∩ₖ symRefCls P (Arg.app l θ)))
              (Arg.app k φ =ₖ Arg.app k ψ)) φ ψ)))) (QL.t3_3 _ _ _)) (qput (q71_17 gR))
  -- ᗡ'R = κ
  have cd : QThm S (imp H (symCdomCls R =ₖ κ)) := qclsEqUnder (qput (qkfunCdom.1 R)) (qput hκ) fun θ =>
    qimpIffTransL (qiffTrans (qsym33_131 R _) (q10_11_281 fun φ => r φ θ)) (qiffUnder
      (qput (QThm.mp (q10_11 fun _ => QL.t3_27 _ _) (qiffMp (q10_23 _ _))))
      (QThm.mp (qsyl (qcomp (QL.t3_27 H (Arg.app l θ ∈ₖ κ)) (qimpMpH (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (a θ)
        (qimpCongr (QL.t2_08 _) (qsyl (qiffMp (q52_16 _)) (qsyl (QL.t3_26 _ _)
          (qiffMp (q10_11_281 fun φ => m φ θ)))))))))
          (qsyl (qiffMpr (q10_35 _ _)) (q10_11_28 fun _ => QL.t3_22 _ _))) (QL.t3_3 _ _ _)))
  -- D'R = μ
  have d : QThm S (imp H (μ =ₖ symDomCls R)) := qclsEqUnder (qput hμ) (qput (qkfunDom.1 R)) fun φ =>
    qimpIffTransR (qiffUnder (QThm.mp (qsyl (qcomp (QL.t3_27 H (Arg.app k φ ∈ₖ μ)) (qimpMpH (QL.t3_27 _ _)
        (qsyl (QL.t3_26 _ _) (qsyl (qsyl (QL.t3_27 _ _) (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ μ)
          (Arg.app k φ ∈ₖ P ʻʻₖ κ)) φ)) (qimpCongr (QL.t2_08 _) (qiffMp (qsym37_1 P κ _)))))))
      (qsyl (qiffMpr (q10_35 _ _)) (q10_11_28 fun _ =>
        qcomp (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
        (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))) (QL.t3_3 _ _ _))
      (qput (QThm.mp (q10_11 fun _ => qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
      (qiffMp (q10_23 _ _))))) (qiffSymm (qiffTrans (qsym33_13 R _) (q10_11_281 fun θ => r φ θ)))
  have s := qselsMake (qput hP) one (qput (qsym35_442 μ P κ)) cd
  qcomp (qmprIff (qimpMpH (qcomp s d) (qexUnder (G := fun T => QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => T ∈ₖ ν)
    (μ =ₖ symDomCls T)) (Kind.ext_and (Kind.ext_desc (F := fun ν T => T ∈ₖ ν) _ fun _ => qextMem _)
      (qkfunDom.ext (Kind.ext_eqR (Arg.isKind _) μ))) (qput gR))) (qput (qdescDoms _ μ))) s
/-- ✱81·22 `⊢ : P ↾ κ ∈ Cls → 1 . ⊃ . D''P_Δ'κ = μ̂{y ∈ κ . ⊃_y . μ ∩ P⃗'y ∈ 1 : μ ⊂ P''κ}` [✱81·211·212] P and κ have
    the premise that some φ! gives each, which PM does not print. -/
theorem q81_22 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) : QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ ν =ₖ fun μ =>
      QF.and (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ))) := sorry
/-- ✱81·221 `⊢ : P ↾ κ ∈ Cls → 1 . ⊃ . P_Δ'κ = ↿(P ↾ κ)''D''P_Δ'κ`. P and κ have the premise that some φ! gives each,
    which PM does not print. -/
theorem q81_221 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) : QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν =>
      symDesc (P𝚫ₖ ʻₖ κ) fun ρ => ν =ₖ symLimDomR (P ↾ₖ κ) ʻʻₖ 𝐃ₖ ʻʻₖ ρ)) := sorry
/-- ✱81·23 `⊢ : P ↾ κ ∈ Cls → 1 . R ∈ P_Δ'κ . y ∈ κ . ⊃ . D'R − P⃗'y = D'R − ι'R'y`, as the authors correct it; the
    print has ι'R⃗'y. -/
theorem q81_23 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (y ∈ₖ κ))
    (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (P⃗ₖ ʻₖ y) fun α => symDesc (𝐃ₖ ʻₖ R) fun δ =>
      symDesc (symFnVia ιₖ (fun x => x) (R ʻₖ y)) fun β => γ −ₖ α =ₖ δ −ₖ β)) := sorry
/-- ✱81·24 `⊢ : P ↾ κ ∈ Cls → 1 . μ ∈ D''P_Δ'κ . y ∈ κ . ⊃ . μ − P⃗'y ∈ D''P_Δ'(κ − ι'y)`. -/
theorem q81_24 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)) (y ∈ₖ κ))
    (symDesc (P⃗ₖ ʻₖ y) fun α => symDesc (symFnVia P𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ y)) fun ν =>
      μ −ₖ α ∈ₖ 𝐃ₖ ʻʻₖ ν)) := sorry
/-- ✱81·25 `⊢ : y ∈ κ . xPy . μ ∈ D''P_Δ'(κ − ι'y) . ⊃ . μ ∪ ι'x ∈ D''P_Δ'κ`. -/
theorem q81_25 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (y ∈ₖ κ) (symHolds x P y))
      (symDesc (symFnVia P𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ y)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))
    (symDesc (ιₖ ʻₖ x) fun α => symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ ∪ₖ α ∈ₖ 𝐃ₖ ʻʻₖ ν)) := sorry
/-- ✱81·26 `⊢ :. P ↾ κ ∈ Cls → 1 . y ∈ κ . μ ∩ P⃗'y ∈ 1 . ⊃ : μ − P⃗'y ∈ D''P_Δ'(κ − ι'y) . ≡ . μ ∈ D''P_Δ'κ`. -/
theorem q81_26 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ κ)) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ))
    (iff (symDesc (P⃗ₖ ʻₖ y) fun α => symDesc (symFnVia P𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ y)) fun ν => μ −ₖ α ∈ₖ 𝐃ₖ ʻʻₖ ν)
      (symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))) := sorry

/-! ## ✱81·3 and ✱81·31 -/
/-- ✱81·3 `⊢ : P ↾ κ ∈ Cls → 1 . λ = P⃗''κ . ⊃ . D''P_Δ'κ = μ̂{α ∈ λ . ⊃_α . μ ∩ α ∈ 1 : μ ⊂ s'λ}`. P and κ have the
    premise that some φ! gives each, which PM does not print. -/
theorem q81_3 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) (lam : Sym V (.cls (.cls k))) : QThm S (imp
      (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (lam =ₖ P⃗ₖ ʻʻₖ κ)) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ ν =ₖ fun μ =>
        QF.and (symAll fun α => imp (α ∈ₖ lam) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻlam))) := sorry
/-- ✱81·31 `⊢ : P ↾ κ, Q ↾ κ ∈ Cls → 1 . P⃗''κ = Q⃗''κ . ⊃ . D''P_Δ'κ = D''Q_Δ'κ`. P, Q and κ have the premise that some
    φ! gives each, which PM does not print. -/
theorem q81_31 [Reducibility S] {P Q : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (hQ : QThm S (symGiven Q))
    {κ : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) : QThm S (imp
      (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (P⃗ₖ ʻʻₖ κ =ₖ Q⃗ₖ ʻʻₖ κ))
      (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symDesc (Q𝚫ₖ ʻₖ κ) fun ρ => 𝐃ₖ ʻʻₖ ν =ₖ 𝐃ₖ ʻʻₖ ρ)) := sorry
end ManyOne
end PM

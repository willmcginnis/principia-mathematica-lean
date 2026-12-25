import PM.Star80
/-!
  ✱81: selections from many-one relations (1910 print, pp. 519–523; summary p. 519, numbered items pp. 519–523). The
  print has 18 numbered items, ✱81·1 to ✱81·31. All are propositions, and all are proved here. PM's S is `T` in Lean,
  where S names the system, and λ is `lam`.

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
  Without the premises on any of its letters none of the eight is a theorem for every Lean function in their place (the
  counter-models at the end, one for each of the 18 letters). For relations between terms and classes of terms each of
  the premises is a theorem; two such cases are in `check_star81_terms`.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed P_Δ'κ, D'R, R̆'x, P⃗'y, ι'x, (ιy)(y ∈ κ . xPy) and (κ ↿
  P̆)'x has the smallest printed proposition around it as its scope, and the description written first has the larger
  scope. In μ̂{…} that is the proposition μ ∩ P⃗'y ∈ 1. In ι'R'y and P_Δ'(κ − ι'y) the inner description has the scope
  of ✱30·02. A chain of = is the product of its links. s'λ is the class that ✱40·02 defines, and no description.

  Brackets. (D'R) ↿ P ↾ κ is α ↿ P ↾ κ (✱35·03) with D'R for α, P ∩̇ D'R ↑ κ is P ∩̇ {(D'R) ↑ κ}, and ↿(P ↾ κ)''D''P_Δ'κ
  is {↿(P ↾ κ)}''D''P_Δ'κ.

  The print. The statements, hints and Dem.s were read from the page images of a scan of the 1910 print and compared
  with the Gutenberg #78050 transcription. Beside ✱81·23, whose Dem. has the slip in its line (2) too, none was found.
  In reading the 15 Dem.s no other line was found to be false or to lack a hypothesis. The transcription has the
  correction in the Dem. of ✱81·23 and not in the statement; it has "✱3·11" for the ✱31·11 of ✱81·11, Dem.; and (2) for
  the number (3) of a line of ✱81·26, Dem.

  The ledger `data/star81_ledger.json` has a row for each proof of a numbered proposition, which compares its citations
  with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps.

  Names: `q81_1` is ✱81·1, and so on.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l : Arg}

section ManyOne
variable (P Q R T : Sym V (.rel k l)) (κ : Sym V (.cls l)) (μ : Sym V (.cls k)) (x : Sym V k) (y : Sym V l)

/-! ## ✱81·1 to ✱81·15 -/
/-- ✱81·1 `⊢ : P ↾ κ ∈ Cls → 1 . ⊃ . P_Δ'κ ⊂ 1 → 1`. PM's Dem. P and κ have the premise that some φ! gives each, which
    PM does not print (`not_qthm_star81_1_without_given_P`, `not_qthm_star81_1_without_given_κ`). -/
theorem q81_1 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) :
    QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => ν ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qmprIff (q10_11_21 fun φ => QThm.mp (
      have h := qsyl (QL.t3_27 (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) _) (qiffMpr
        (((qrelSels hP).is hκ).at (qextMemCls (Arg.app (.rel k l) φ))))
      qoneBoth (qselsOne h) (qsyl (qcomp (QL.t3_26 _ _) (qselsLim h))
        (q71_221 _ ((Arg.isKind (.rel k l)).red_p φ)))) (QL.t3_3 _ _ _))
    (qput (((qrelSels hP).is hκ).at (qextSubL _)))
/-- From P ↾ κ ∈ Cls → 1 and R ∈ P_Δ'κ under H: R ∈ Cls → 1 under H, by the lines of ✱80·291 and ✱71·221. With
    ✱80·14 this is ✱81·1 for one R. -/
theorem qselsMany [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (m : QThm S (imp H (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))) :
    QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) := qoneClsSubR (qsyl (qselsOne h) (qmemGiven R _)) m (qselsLim h)
/-- From the same: xRy . ≡ . x ∈ D'R . xPy . y ∈ κ under H, for the class that D'R is and any x and y: ✱81·13. -/
theorem qselsAtDom [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (m : QThm S (imp H (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)))
    (x : Sym V k) (y : Sym V l) : QThm S (imp H (iff (symHolds x R y)
      (QF.and (QF.and (x ∈ₖ symDomCls R) (symHolds x P y)) (y ∈ₖ κ)))) :=
  have c := QL.t3_27 (S := S) H (QF.and (QF.and (x ∈ₖ symDomCls R) (symHolds x P y)) (y ∈ₖ κ))
  qiffIn (qcomp (qcomp (qdomHas (QL.t3_27 _ _)) (qrSubTake (qweak (qselsSub h)) (QL.t3_27 _ _)))
      (qmpIff (qcdomHas (QL.t3_27 _ _)) (qweak (qselsArg h y))))
    (qdomOut (qsyl c (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) fun _ => qextGet (G := fun y => symHolds x R y)
      (qextHoldsR R x)
      (qmanyOut (qweak (qweak m)) (qrSubTake (qweak (qweak (qselsLim h))) (QL.t3_27 _ _))
        (qweak (qlimIn (qsyl c (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qsyl c (QL.t3_27 _ _))))) (QL.t3_27 _ _))
/-- ✱81·11 `⊢ : P ↾ κ ∈ Cls → 1 . R ∈ P_Δ'κ . x ∈ D'R . ⊃ . E!R̆'x . x(P ↾ κ)R̆'x`. PM's Dem., with R ∈ Cls → 1 by the
    lines of ✱80·291 and ✱71·221 (`qselsMany`) in the place of ✱81·1, which has premises. -/
theorem q81_11 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
    (QF.and (symE (R̆ₖ ʻₖ x)) (symDesc (R̆ₖ ʻₖ x) fun y => symHolds x (P ↾ₖ κ) y))) :=
  let A := QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)
  have a := QL.t3_26 (S := S) A (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ)
  have h := qsyl a (QL.t3_27 _ _)
  have o := qcomp (qsyl (qselsMany (qsyl a (QL.t3_26 _ _)) h) (qconvMany R))
      (qsyl (QL.t3_27 _ _) (qiffMp (qinDomConv R x)))
  qcomp (qsyl o (qoneE R̆ₖ x)) (qimpMpH (qsyl o (qoneHas R̆ₖ x)) (qdescMonoH _ fun _ => qded
    (qrSubTake (qweak (qselsLim h)) (qsyl (QL.t3_27 _ _) (qiffMp (qsym31_11 R x _))))))
/-- ✱81·12 `⊢ : P ↾ κ ∈ Cls → 1 . R ∈ P_Δ'κ . x ∈ D'R . ⊃ . R̆'x = (ιy)(y ∈ κ . xPy) = (κ ↿ P̆)'x`. The three
    conditions on y, yR̆x, y ∈ κ . xPy and y(κ ↿ P̆)x, are equivalent at each y, by ✱81·13's lines (`qselsAtDom`), and
    the first is satisfied by one y (✱81·11). PM goes by ✱71·361. -/
theorem q81_12 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
    (QF.and
      (symDesc (R̆ₖ ʻₖ x) fun u => symDesc (fun y => QF.and (y ∈ₖ κ) (symHolds x P y)) fun v => u =ₖ v)
      (symDesc (fun y => QF.and (y ∈ₖ κ) (symHolds x P y)) fun u => symDesc ((κ ↿ₖ P̆ₖ) ʻₖ x) fun v => u =ₖ v))) :=
  let A := QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)
  let B := symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ
  have a := QL.t3_26 (S := S) A B
  have d := qsyl (QL.t3_27 (S := S) A B) (qiffMp (qinDom R x))
  -- the three conditions on y are equivalent at each value
  have e : ∀ θ, QThm S (imp (QF.and A B) (iff (symHolds (Arg.app l θ) R̆ₖ x)
      (QF.and (Arg.app l θ ∈ₖ κ) (symHolds x P (Arg.app l θ))))) := fun θ =>
    have t := qselsAtDom (qsyl a (QL.t3_26 _ _)) (qsyl a (QL.t3_27 _ _)) x (Arg.app l θ)
    qimpIffTransL (qsym31_11 R x _) (qiffIn
      (have u := qmpIff (QL.t3_27 _ _) (qweak t)
       qcomp (qsyl u (QL.t3_27 _ _)) (qsyl u (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))))
      (qmprIff (qcomp (qcomp (qweak d) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
        (qweak t)))
  have f : ∀ θ, QThm S (iff (symHolds (Arg.app l θ) (κ ↿ₖ P̆ₖ) x)
      (QF.and (Arg.app l θ ∈ₖ κ) (symHolds x P (Arg.app l θ)))) := fun _ =>
    qiffTrans (qsym35_1 κ P̆ₖ _ x) (qandCongrR _ (qsym31_11 P x _))
  have s := qsyl (qsyl (q81_11 P R κ x) (QL.t3_26 _ _)) (qiffMpr (qdescSameEq (Φ := (R̆ₖ ʻₖ x)) (Φ' := (R̆ₖ ʻₖ x))
    fun _ => QL.t4_2 _))
  have r := qmpIff s (qdescIffUnder _ fun _ => qdescCongrUnder _ e)
  qcomp r (qmpIff (qmpIff r (qdescCongrUnder _ e)) (qdescIffUnder _ fun _ => qdescCongrUnder _ fun θ =>
    qput (qiffSymm (f θ))))
/-- ✱81·13 `⊢ :. P ↾ κ ∈ Cls → 1 . R ∈ P_Δ'κ . ⊃ : xRy . ≡ . x ∈ D'R . xPy . y ∈ κ`. Not from ✱81·12. If x ∈ D'R . xPy
    . y ∈ κ, then xRw for some w, so x(P ↾ κ)w and x(P ↾ κ)y, and w = y since P ↾ κ ∈ Cls → 1 (`qselsAtDom`). -/
theorem q81_13 [Reducibility S] : QThm S (imp
    (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))
    (iff (symHolds x R y) (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symHolds x P y)) (y ∈ₖ κ)))) :=
  qimpIffTransR (qselsAtDom (QL.t3_26 _ _) (QL.t3_27 _ _) x y)
    (qandCongrL _ (qandCongrL _ (qiffSymm (qinDom R x))))
/-- From P ↾ κ ∈ Cls → 1 and R ∈ P_Δ'κ under H: R = (D'R) ↿ P ↾ κ under H, for the class that D'R is. -/
theorem qselsIsLim [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (m : QThm S (imp H (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))) :
    QThm S (imp H (R =ₖ symLimBoth (symDomCls R) P κ)) :=
  qrelEqUnder (qsyl (qselsOne h) (qmemGiven R _)) (qput (qgivenLimBoth _ P κ)) fun _ _ =>
    qimpIffTransR (qselsAtDom m h _ _) (qiffSymm (qsym35_102 _ P κ _ _))
/-- ✱81·14 `⊢ : P ↾ κ ∈ Cls → 1 . R ∈ P_Δ'κ . ⊃ . R = (D'R) ↿ P ↾ κ = P ∩̇ D'R ↑ κ` [✱81·13 . ✱35·102·822] The hint.
    "This proposition, by exhibiting R as a function of D'R, shows that a member of P_Δ'κ is determinate when its
    domain is given, provided P ↾ κ ∈ Cls → 1" (p. 520). -/
theorem q81_14 [Reducibility S] : QThm S (imp
    (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))
    (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => R =ₖ symLimBoth γ P κ)
      (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => symLimBoth γ P κ =ₖ P ∩̇ₖ (δ ⇡ₖ κ)))) :=
  have h := QL.t3_27 (S := S) (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)
  have gR := qsyl (qselsOne h) (qmemGiven R _)
  qcomp (qdomPut gR ((qLimBothPutL P κ).ext (Kind.ext_eqR (Arg.isKind _) R)) (qselsIsLim (QL.t3_26 _ _) h))
    (qmprIff (qput (qsymEqRI (qgivenLimBoth _ P κ) (qgivenRInter _ _) fun _ _ => qiffTrans (qsym35_102 _ P κ _ _)
        (qiffTrans (qiffI (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
          (QL.t3_27 _ _)))
          (qcomp (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
          (qiffSymm (qiffTrans (qsym23_33 _ _ _ _) (qandCongrR _ (qsym35_103 _ κ _ _)))))))
      (qrelDom.at2Under qrelDom gR gR (G := fun γ δ => symLimBoth γ P κ =ₖ P ∩̇ₖ (δ ⇡ₖ κ))
        (fun _ => (qLimBothPutL P κ).ext (Kind.ext_eqL (Arg.isKind _) _))
        fun _ => (KMap.comp (qmapRInterR P) (F := fun T => P ∩̇ₖ T) (G := fun δ => δ ⇡ₖ κ)
          fun γ δ => Double.symArrow.2.1 γ δ κ).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- From P ↾ κ ∈ Cls → 1, R ∈ P_Δ'κ and y ∈ κ under H: R⃗'y = D'R ∩ P⃗'y under H, for the classes that these are. -/
theorem qselsValue [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)} {y : Sym V l}
    (m : QThm S (imp H (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)))
    (hy : QThm S (imp H (y ∈ₖ κ))) : QThm S (imp H (symRefCls R y =ₖ symDomCls R ∩ₖ symRefCls P y)) :=
  qclsEqUnder (qput ((qkfunReferents R).1 y)) (qput (qgivenInter _ _)) fun _ => qimpIffTransL (qmemReferents R _ y)
    (qimpIffTrans (qselsAtDom m h _ y) (qiffIn (qmeetIn (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
        (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qiffMpr (qmemReferents P _ y))))))
      (qcomp (qcomp (qmeetL (QL.t3_27 _ _)) (qsyl (qmeetR (QL.t3_27 _ _)) (qiffMp (qmemReferents P _ y)))) (qweak hy))))
/-- E!R'y under H, from R ∈ P_Δ'κ and y ∈ κ under H: ✱80·3. -/
theorem qselsValueIs [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)} {y : Sym V l}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))) (hy : QThm S (imp H (y ∈ₖ κ))) :
    QThm S (imp H (symE (R ʻₖ y))) := qsyl (qcomp h hy) (q80_3 P R κ y)
/-- ✱81·15 `⊢ : P ↾ κ ∈ Cls → 1 . R ∈ P_Δ'κ . y ∈ κ . ⊃ . ι'R'y = D'R ∩ P⃗'y`. PM's Dem. -/
theorem q81_15 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (y ∈ₖ κ))
    (symDesc (symFnVia ιₖ (fun x => x) (R ʻₖ y)) fun α => symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (P⃗ₖ ʻₖ y) fun β =>
      α =ₖ γ ∩ₖ β)) :=
  have a := QL.t3_26 (S := S) (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (y ∈ₖ κ)
  have h := qsyl a (QL.t3_27 _ _)
  have hy := QL.t3_27 (S := S) (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (y ∈ₖ κ)
  qmprIff (qdomPut (qsyl (qselsOne h) (qmemGiven R _)) (G := fun γ => symDesc (P⃗ₖ ʻₖ y)
      fun β => symRefCls R y =ₖ γ ∩ₖ β)
      (Kind.ext_desc (F := fun β γ => symRefCls R y =ₖ γ ∩ₖ β) _ fun _ => (qmapInterL _).ext
        (Kind.ext_eqR (Arg.isKind _) _))
      (qmprIff (qselsValue (qsyl a (QL.t3_26 _ _)) h hy) ((qrelReferents P).atUnder (qsyl hy (qmemGiven y κ))
        ((qmapInterR _).ext (Kind.ext_eqR (Arg.isKind _) _)))))
    (qvalueUnder R (qselsValueIs h hy) (G := fun α => symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (P⃗ₖ ʻₖ y)
      fun β => α =ₖ γ ∩ₖ β)
      (Kind.ext_desc (F := fun γ α => symDesc (P⃗ₖ ʻₖ y) fun β => α =ₖ γ ∩ₖ β) _ fun _ => Kind.ext_desc
        (F := fun β α => α =ₖ _ ∩ₖ β) _ fun _ => Kind.ext_eqL (Arg.isKind _) _))

/-! ## ✱81·2 to ✱81·26 -/
/-- From P ↾ κ ∈ Cls → 1 and R, S ∈ P_Δ'κ under H: D'R = D'S . ≡ . R = S under H, for the classes that D'R and D'S are.
    -/
theorem qselsDomEq [Reducibility S] {H : QF V} {P R T : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (m : QThm S (imp H (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (a : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)))
    (b : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => T ∈ₖ ν))) :
    QThm S (imp H (iff (symDomCls R =ₖ symDomCls T) (R =ₖ T))) :=
  qiffIn (qeqTransUnder (qweak (qselsIsLim m a)) (qeqTransUnder (qsyl (QL.t3_27 _ _) (qLimBothPutL P κ _ _))
    (qturnUnder (qweak (qselsIsLim m b))))) (qsyl (QL.t3_27 _ _) (qkfunDom.2 _ _))
/-- ✱81·2 `⊢ :. P ↾ κ ∈ Cls → 1 . R, S ∈ P_Δ'κ . ⊃ : D'R = D'S . ≡ . R = S`. PM's Dem., with the first link of ✱81·14,
    R = (D'R) ↿ P ↾ κ (`qselsIsLim`), in the place of the second. -/
theorem q81_2 [Reducibility S] : QThm S (imp
    (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => T ∈ₖ ν)))
    (iff (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ =ₖ δ) (R =ₖ T))) :=
  have m := QL.t3_26 (S := S) (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => T ∈ₖ ν))
  have h := QL.t3_27 (S := S) (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => T ∈ₖ ν))
  have a := qsyl h (QL.t3_26 _ _)
  have b := qsyl h (QL.t3_27 _ _)
  qimpIffTrans (qrelDom.at2Under qrelDom (qsyl (qselsOne a) (qmemGiven R _)) (qsyl (qselsOne b) (qmemGiven T _))
      (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
    (qselsDomEq m a b)
/-- ✱81·21 `⊢ : P ↾ κ ∈ Cls → 1 . ⊃ . D ↾ P_Δ'κ ∈ 1 → 1 . D''P_Δ'κ sm P_Δ'κ` [✱81·2 . ✱71·59 . ✱73·28] The hint
    (`qsameCorr`), D ↾ P_Δ'κ being shown to be the correlator first. "This is the principal proposition of this
    number" (p. 519). P and κ have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star81_21_without_given_P`, `not_qthm_star81_21_without_given_κ`). -/
theorem q81_21 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) : QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ↾ₖ ν ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
        (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symDesc (P𝚫ₖ ʻₖ κ) fun ρ => symHolds (𝐃ₖ ʻʻₖ ν) 𝐬𝐦ₖ ρ))) :=
  have c := qsameCorr (H := P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (qrelDom (S := S)) ((qkfunSels P).1 κ) fun φ θ => qded (
    let B := QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and (Arg.app _ φ ∈ₖ symSelectionCls P κ)
        (Arg.app _ θ ∈ₖ symSelectionCls P κ))
    have b := QL.t3_27 (S := S) (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (QF.and (Arg.app _ φ ∈ₖ symSelectionCls P κ) (Arg.app _ θ ∈ₖ symSelectionCls P κ))
    have r := qselsOfCls (qput hP) (qsyl b (QL.t3_26 _ _))
    have t := qselsOfCls (qput hP) (qsyl b (QL.t3_27 _ _))
    qselsDomEq (H := B) (QL.t3_26 _ _) r t)
  qcomp (qmprIff (qcorrOne c) (qput (((qrelSels hP).is hκ).at ((qkfunLimCdom 𝐃ₖ).ext (qextMem _)))))
    (qmprIff (qsimOf c) (qput (((qrelSels hP).is hκ).at2 ((qrelSels hP).is hκ)
      (fun _ => (qmapImg 𝐃ₖ).ext (qextHoldsL 𝐬𝐦ₖ _)) fun _ => qextHoldsR 𝐬𝐦ₖ _)))
/-- The condition of ✱81·211 to ✱81·22, `y ∈ κ . ⊃_y . μ ∩ P⃗'y ∈ 1 : μ ⊂ P''κ`, is extensional in μ. -/
theorem qextMeets [Reducibility S] (P : Sym V (.rel k l)) (κ : Sym V (.cls l)) : Kind.Ext S (Arg.el (.cls k))
    fun μ => QF.and (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ) :=
  Kind.ext_and (Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_const _) (Kind.ext_desc (F := fun α μ => μ ∩ₖ α ∈ₖ 𝟏ₖ) _
    fun _ => (qmapInterL _).ext (qextMem 𝟏ₖ))) (qextSubL _)
/-- From P ↾ κ ∈ Cls → 1, R ∈ P_Δ'κ and a y that is a κ at a value of the variable, under H: D'R ∩ P⃗'y ∈ 1 under H, for
    the classes that D'R and P⃗'y are. -/
theorem qselsMeetOne [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)} {θ : V l.ty}
    (m : QThm S (imp H (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)))
    (hy : QThm S (imp H (Arg.app l θ ∈ₖ κ))) : QThm S (imp H (symDomCls R ∩ₖ symRefCls P (Arg.app l θ) ∈ₖ 𝟏ₖ)) :=
  qselsTake h hy fun φ => qextGet (G := fun α => α ∈ₖ 𝟏ₖ) (qextMem 𝟏ₖ) (qweak (qselsValue m h hy))
    (qextPut (G := fun α => α ∈ₖ 𝟏ₖ) (qextMem 𝟏ₖ) (qimpMpH (QL.t3_27 _ _)
      (qweak (qsyl (qselsOne h) (qoneReferents R φ θ))))
      (qput (qunitOne ((Arg.isKind k).red_p φ))))
/-- ✱81·211 `⊢ : P ↾ κ ∈ Cls → 1 . ⊃ . D''P_Δ'κ ⊂ μ̂{y ∈ κ . ⊃_y . μ ∩ P⃗'y ∈ 1 : μ ⊂ P''κ}`. PM's Dem. P and κ have
    the premise that some φ! gives each, which PM does not print (`not_qthm_star81_211_without_given_P`,
    `not_qthm_star81_211_without_given_κ`). -/
theorem q81_211 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) : QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ ν ⊂ₖ fun μ =>
      QF.and (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ))) :=
  qmprIff (q10_11_21 fun χ => qded (
      let μ := Arg.app (.cls k) χ
      let C := symSelectionCls P κ
      have g := (Arg.isKind (S := S) (V := V) (.cls k)).red_p χ
      qsyl (qexOut (qsyl (QL.t3_27 (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (μ ∈ₖ 𝐃ₖ ʻʻₖ C)) (qiffMp (qrelDom.mem μ C))) fun ρ =>
        have f := QL.t3_27 (S := S) (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (μ ∈ₖ 𝐃ₖ ʻʻₖ C))
          (QF.and (Arg.app (.rel k l) ρ ∈ₖ C) (μ =ₖ symDomCls (Arg.app (.rel k l) ρ)))
        have h := qselsOfCls (qput hP) (qsyl f (QL.t3_26 _ _))
        qextPut (qextMeets P κ) (qsyl f (QL.t3_27 _ _)) (qcomp (q10_11_21 fun θ => qded (qmprIff
            (qselsMeetOne (qweak (qweak (QL.t3_26 _ _))) (qweak h) (QL.t3_27 _ _))
            (qput (((qrelReferents P).is ((Arg.isKind l).red_p θ)).at ((qmapInterR _).ext (qextMem 𝟏ₖ))))))
          (qsyl (qsyl h (q80_33 P _ κ)) (qrelDom.imp _ (qextSubL _)))))
        (qiffMpr (qsym20_3 (qextMeets P κ) g))))
    (qput (((qrelSels hP).is hκ).at ((qmapImg 𝐃ₖ).ext (qextSubL _))))
/-- ✱81·212 `⊢ :. y ∈ κ . ⊃_y . μ ∩ P⃗'y ∈ 1 : μ ⊂ P''κ : ⊃ . μ ∈ D''P_Δ'κ . μ ↿ P ↾ κ ∈ P_Δ'κ`. At values, by ✱71·17
    for R ∈ 1 → Cls in the place of ✱71·1: two members of μ ∩ P⃗'y are identical. The other lines are PM's. P, κ and μ
    have the premise that some φ! gives each, which PM does not print (`not_qthm_star81_212_without_given_P`,
    `not_qthm_star81_212_without_given_κ`, `not_qthm_star81_212_without_given_μ`). -/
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
/-- ✱81·22 `⊢ : P ↾ κ ∈ Cls → 1 . ⊃ . D''P_Δ'κ = μ̂{y ∈ κ . ⊃_y . μ ∩ P⃗'y ∈ 1 : μ ⊂ P''κ}` [✱81·211·212] The hint. P
    and κ have the premise that some φ! gives each, which PM does not print (`not_qthm_star81_22_without_given_P`,
    `not_qthm_star81_22_without_given_κ`). -/
theorem q81_22 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) : QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ ν =ₖ fun μ =>
      QF.and (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ))) :=
  let G := fun μ : Sym V (.cls k) => QF.and (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ))
    (μ ⊂ₖ P ʻʻₖ κ)
  have s := (qrelSels (S := S) hP).is hκ
  have a := qmpIff (q81_211 hP hκ) (qput (s.at ((qmapImg 𝐃ₖ).ext (qextSubL _))))
  qmprIff (qsymEqMemH (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (qextHoldsL 𝐃ₖ _)) fun χ =>
      have g := (Arg.isKind (S := S) (V := V) (.cls k)).red_p χ
      qiffIn (qsyl (qsubTake (qweak a) (QL.t3_27 _ _)) (qiffMp (qsym20_3 (qextMeets P κ) g)))
        (qmpIff (qsyl (QL.t3_27 _ (G (Arg.app _ χ))) (qsyl (q81_212 hP hκ g) (QL.t3_26 _ _)))
          (qput (s.at ((qmapImg 𝐃ₖ).ext (qextMemCls _))))))
    (qput (s.at ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))))
/-- From P ↾ κ ∈ Cls → 1 and R ∈ P_Δ'κ under H: R = α ↿ (P ↾ κ) under H, if H implies α = D'R, for the class that D'R
    is. -/
theorem qselsFromDom [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)} {α : Sym V (.cls k)}
    (m : QThm S (imp H (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)))
    (e : QThm S (imp H (α =ₖ symDomCls R))) : QThm S (imp H (R =ₖ α ↿ₖ (P ↾ₖ κ))) :=
  qeqTransUnder (qselsIsLim m h) (qeqTransUnder (qsyl (qturnUnder e) (qLimBothPutL P κ _ _)) (qput (qsym35_21 α P κ)))
/-- ✱81·221 `⊢ : P ↾ κ ∈ Cls → 1 . ⊃ . P_Δ'κ = ↿(P ↾ κ)''D''P_Δ'κ`. PM's Dem. for the half from left to right. The
    other half from ✱81·14 alone: if μ = D'R, then μ ↿ (P ↾ κ) = R. PM uses ✱81·22·212. P and κ have the premise that
    some φ! gives each, which PM does not print (`not_qthm_star81_221_without_given_P`,
    `not_qthm_star81_221_without_given_κ`). -/
theorem q81_221 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) : QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν =>
      symDesc (P𝚫ₖ ʻₖ κ) fun ρ => ν =ₖ symLimDomR (P ↾ₖ κ) ʻʻₖ 𝐃ₖ ʻʻₖ ρ)) :=
  let C := symSelectionCls P κ
  let D := (𝐃ₖ : Sym V (.rel (.cls k) (.rel k l)))
  let T := P ↾ₖ κ
  have t := (Double.symLimDom (S := S)).right T
  have s := (qrelSels (S := S) hP).is hκ
  qmprIff (qsymEqH ((qkfunSels P).1 κ) ((qkfunImg _).1 _) fun φ =>
      let R := Arg.app (V := V) (.rel k l) φ
      qiffIn (
        have h := qselsOfCls (qput hP) (QL.t3_27 (S := S) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ∈ₖ C))
        have g := QThm.mp ((Arg.isKind (S := S) (V := V) (.cls k)).reflX (qkfunDom.1 R)) (QL.t2_02 _ _)
        qsyl (qexIn (G := fun α => QF.and (α ∈ₖ D ʻʻₖ C) (R =ₖ α ↿ₖ T)) (X := symDomCls R)
            (Kind.ext_and (qextMem _) (t.1.ext (Kind.ext_eqR (Arg.isKind _) R))) (qput (qkfunDom.1 R))
            (qcomp (qsyl (qsyl (qcomp (QL.t3_27 _ _) g) (q10_24 (fun φ => QF.and (Arg.app (.rel k l) φ ∈ₖ C)
              (symDomCls R =ₖ symDomCls (Arg.app (.rel k l) φ))) φ)) (qiffMpr (qrelDom.mem _ C)))
              (qselsFromDom (QL.t3_26 _ _) h g)))
          (qiffMpr (t.mem R (D ʻʻₖ C))))
        (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (t.mem R (D ʻʻₖ C)))) fun α => qexOut (qsyl (QL.t3_27 _ _)
          (qsyl (QL.t3_26 _ _) (qiffMp (qrelDom.mem _ C)))) fun ρ =>
            have f := QL.t3_27 (S := S) _ (QF.and (Arg.app (.rel k l) ρ ∈ₖ C)
              (Arg.app (.cls k) α =ₖ symDomCls (Arg.app (.rel k l) ρ)))
            have c := qsyl f (QL.t3_26 _ _)
            qextPut (G := fun R => R ∈ₖ C) (qextMem C) (qeqTransUnder (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
              (qturnUnder (qselsFromDom (qweak (qweak (qweak (QL.t2_08 _)))) (qselsOfCls (qput hP) c)
                (qsyl f (QL.t3_27 _ _))))) c))
    (qput (s.at2 s (G := fun ν ρ => ν =ₖ symLimDomR T ʻʻₖ D ʻʻₖ ρ) (fun _ => Kind.ext_eqL (Arg.isKind _) _)
      fun _ => (KMap.comp (qmapImg (symLimDomR T)) (qmapImg D)).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- From P ↾ κ ∈ Cls → 1, R ∈ P_Δ'κ and y ∈ κ under H: D'R − P⃗'y = D'R − R⃗'y under H, for the classes that these are.
    -/
theorem qselsLessValue [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)} {y : Sym V l}
    (m : QThm S (imp H (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)))
    (hy : QThm S (imp H (y ∈ₖ κ))) :
    QThm S (imp H ((symDomCls R) −ₖ symRefCls P y =ₖ (symDomCls R) −ₖ symRefCls R y)) :=
  have v := qselsValue m h hy
  qclsEqUnder (qput (qgivenInter _ _)) (qput (qgivenInter _ _)) fun _ => qiffIn
    (qlessIn (qmeetL (QL.t3_27 _ _)) (qrefute (qmeetR (qeqTake (qweak (qweak v)) (QL.t3_27 _ _)))
      (qweak (qlessNot (QL.t3_27 _ _)))))
    (qlessIn (qmeetL (QL.t3_27 _ _)) (qrefute (qeqTakeR (qweak (qweak v)) (qmeetIn (qweak (qmeetL (QL.t3_27 _ _)))
      (QL.t3_27 _ _))) (qweak (qlessNot (QL.t3_27 _ _)))))
/-- ✱81·23 `⊢ : P ↾ κ ∈ Cls → 1 . R ∈ P_Δ'κ . y ∈ κ . ⊃ . D'R − P⃗'y = D'R − ι'R'y`, as the authors correct it; the
    print has ι'R⃗'y. PM's Dem., with R⃗'y for ι'R'y (`qselsLessValue`). -/
theorem q81_23 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (y ∈ₖ κ))
    (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (P⃗ₖ ʻₖ y) fun α => symDesc (𝐃ₖ ʻₖ R) fun δ =>
      symDesc (symFnVia ιₖ (fun x => x) (R ʻₖ y)) fun β => γ −ₖ α =ₖ δ −ₖ β)) :=
  let A := QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)
  have a := QL.t3_26 (S := S) A (y ∈ₖ κ)
  have h := qsyl a (QL.t3_27 _ _)
  have hy := QL.t3_27 (S := S) A (y ∈ₖ κ)
  have gR := qsyl (qselsOne h) (qmemGiven R _)
  have d : ∀ {G : Sym V (.cls k) → QF V}, Kind.Ext S (Arg.el (.cls k)) G →
      QThm S (imp (QF.and A (y ∈ₖ κ)) (iff (symDesc (𝐃ₖ ʻₖ R) G) (G (symDomCls R)))) := qrelDom.atUnder gR
  qmprIff (qselsLessValue (qsyl a (QL.t3_26 _ _)) h hy) (qdescLess d
    ((qrelReferents P).atUnder (qsyl hy (qmemGiven y κ))) d (qvalueUnder R (qselsValueIs h hy)))
/-- R⃗'y = ι'x under H, for the classes that the two are, from R ∈ P_Δ'κ and xRy under H. -/
theorem qselsOnly [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)} {x : Sym V k} {y : Sym V l}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν))) (hx : QThm S (imp H (symHolds x R y))) :
    QThm S (imp H (symRefCls R y =ₖ symUnit x)) :=
  qclsEqUnder (qput ((qkfunReferents R).1 y)) (qput (qkfunUnit.1 x)) fun _ => qiffIn
    (qsyl (qoneOut (qweak (qselsOne h)) (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents R _ y))) (qweak hx))
      (qiffMpr (qmemUnit _ x)))
    (qsyl (qextPut (G := fun x => symHolds x R y) (qextHoldsL R y) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ x)))
      (qweak hx)) (qiffMpr (qmemReferents R _ y)))
/-- ✱81·24 `⊢ : P ↾ κ ∈ Cls → 1 . μ ∈ D''P_Δ'κ . y ∈ κ . ⊃ . μ − P⃗'y ∈ D''P_Δ'(κ − ι'y)`. PM's Dem., for the x that
    R'y is. -/
theorem q81_24 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)) (y ∈ₖ κ))
    (symDesc (P⃗ₖ ʻₖ y) fun α => symDesc (symFnVia P𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ y)) fun ν =>
      μ −ₖ α ∈ₖ 𝐃ₖ ʻʻₖ ν)) :=
  let A := QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)
  have a := QL.t3_26 (S := S) A (y ∈ₖ κ)
  have hy := QL.t3_27 (S := S) A (y ∈ₖ κ)
  have gy := qsyl hy (qmemGiven y κ)
  qdomsOut (qsyl a (QL.t3_27 _ _)) fun ρ =>
    let R := Arg.app (V := V) (.rel k l) ρ
    have f := QL.t3_27 (S := S) (QF.and A (y ∈ₖ κ)) (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (μ =ₖ symDomCls R))
    have h := qsyl f (QL.t3_26 _ _)
    have m := qweak (A := QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (μ =ₖ symDomCls R)) (qsyl a (QL.t3_26 _ _))
    qselsTake h (qweak hy) fun φ =>
      let x := Arg.app (V := V) k φ
      have hx := QL.t3_27 (S := S) _ (symHolds x R y)
      have h' := qweak (A := symHolds x R y) h
      have m' := qweak (A := symHolds x R y) m
      have gy' := qweak (A := symHolds x R y) (qweak (A := QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)
        (μ =ₖ symDomCls R)) gy)
      have gx := qput ((Arg.isKind (S := S) k).red_p φ)
      have s := qmprIff hx (qpairSub gx gy' R)
      qmprIff (qdomsIn (qselsViaIn ⟨fun _ => qgivenInter _ _, qmapDiffR κ⟩ gy' (qselsDrop h' hx))
          -- μ − P⃗'y = D'R − P⃗'y = D'R − R⃗'y = D'R − ι'x = D'(R ∸ x ↓ y)
          (qeqTransUnder (qsyl (qweak (qsyl f (QL.t3_27 _ _))) (qmapDiffL _ _ _)) (qeqTransUnder
            (qselsLessValue m' h' (qweak (qweak hy))) (qeqTransUnder (qsyl (qselsOnly h' hx) (qmapDiffR _ _ _))
              (qturnUnder (qeqTransUnder (qsyl (qcomp (qselsMany m' h') s) (qdomDiff _ _))
                (qsyl (qpairDom x gy') (qmapDiffR _ _ _))))))))
        ((qrelReferents P).atUnder gy' (Kind.ext_desc (F := fun ν α => μ −ₖ α ∈ₖ 𝐃ₖ ʻʻₖ ν) _ fun _ =>
          (qmapDiffR μ).ext (qextMem _)))
/-- D'(R ⊍ x ↓ y) = D'R ∪ ι'x under H, for the relation and classes that these are, if H implies that a predicative
    function gives y (✱33·26, ✱55·15). -/
theorem qdomAdd [Reducibility S] {H : QF V} (R : Sym V (.rel k l)) (x : Sym V k) {y : Sym V l}
    (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (symDomCls (R ⊍ₖ symPair x y) =ₖ symDomCls R ∪ₖ symUnit x)) :=
  qeqTransUnder (qput (qsym33_26 _ _)) (qsyl (qpairDom x hy) (qmapUnionR _ _ _))
/-- μ ∈ D''P_Δ'κ under H, from y ∈ κ, xPy, ν ∈ D''P_Δ'(κ − ι'y) and μ = ν ∪ ι'x under H, for the class that ι'x is. -/
theorem qselsAdd [Reducibility S] {H : QF V} {P : Sym V (.rel k l)} {κ : Sym V (.cls l)} {μ ν : Sym V (.cls k)}
    {x : Sym V k} {y : Sym V l} (hy : QThm S (imp H (y ∈ₖ κ))) (hx : QThm S (imp H (symHolds x P y)))
    (hν : QThm S (imp H (symDesc (symFnVia P𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ y)) fun ρ => ν ∈ₖ 𝐃ₖ ʻʻₖ ρ)))
    (e : QThm S (imp H (μ =ₖ ν ∪ₖ symUnit x))) : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ρ => μ ∈ₖ 𝐃ₖ ʻʻₖ ρ)) :=
  qdomsOut hν fun ρ =>
    have f := QL.t3_27 (S := S) H (QF.and (symDesc (symFnVia P𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ y)) fun ν =>
      Arg.app (.rel k l) ρ ∈ₖ ν) (ν =ₖ symDomCls (Arg.app (.rel k l) ρ)))
    have r := qselsViaOut ⟨fun _ => qgivenInter _ _, qmapDiffR κ⟩ (qsyl f (QL.t3_26 _ _))
    have q := qselsPair (qweak hx)
    have hy' := qweak hy
    qdomsIn (qselsMove (qselsSum (qselsGivenRel r) r q (qremApart κ (symUnit y)) (qselsSub r) (qselsSub q))
        (qlessBack (qsyl hy' (qmemGivenR y κ)) (qiotaSubUnder hy')))
      (qeqTransUnder (qweak e) (qeqTransUnder (qsyl (qsyl f (QL.t3_27 _ _)) (qmapUnionL _ _ _))
        (qturnUnder (qdomAdd _ x (qsyl hy' (qmemGiven y κ))))))
/-- ✱81·25 `⊢ : y ∈ κ . xPy . μ ∈ D''P_Δ'(κ − ι'y) . ⊃ . μ ∪ ι'x ∈ D''P_Δ'κ`. PM's Dem. (`qselsAdd`). -/
theorem q81_25 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (y ∈ₖ κ) (symHolds x P y))
      (symDesc (symFnVia P𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ y)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))
    (symDesc (ιₖ ʻₖ x) fun α => symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ ∪ₖ α ∈ₖ 𝐃ₖ ʻʻₖ ν)) :=
  have a := QL.t3_26 (S := S) (QF.and (y ∈ₖ κ) (symHolds x P y))
    (symDesc (symFnVia P𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ y)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)
  have hx := qsyl a (QL.t3_27 _ _)
  qmprIff (qselsAdd (qsyl a (QL.t3_26 _ _)) hx (QL.t3_27 _ _) (qput ((Arg.isKind _).reflX (qgivenUnion _ _))))
    (qiotaUnder (qsyl hx (qholdsLeft x P y)) (Kind.ext_desc (F := fun ν α => μ ∪ₖ α ∈ₖ 𝐃ₖ ʻʻₖ ν) _ fun _ =>
      (qmapUnionR μ).ext (qextMem _)))
/-- ✱81·26 `⊢ :. P ↾ κ ∈ Cls → 1 . y ∈ κ . μ ∩ P⃗'y ∈ 1 . ⊃ : μ − P⃗'y ∈ D''P_Δ'(κ − ι'y) . ≡ . μ ∈ D''P_Δ'κ`. PM's
    Dem. -/
theorem q81_26 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ κ)) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ))
    (iff (symDesc (P⃗ₖ ʻₖ y) fun α => symDesc (symFnVia P𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ y)) fun ν => μ −ₖ α ∈ₖ 𝐃ₖ ʻʻₖ ν)
      (symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))) :=
  let K := QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ κ)
  let O := symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ
  let B := symDesc (P⃗ₖ ʻₖ y) fun α => symDesc (symFnVia P𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ y)) fun ν => μ −ₖ α ∈ₖ 𝐃ₖ ʻʻₖ ν
  have k1 := QL.t3_26 (S := S) K O
  have hy := qsyl k1 (QL.t3_27 _ _)
  have o := qsyl (QL.t3_27 (S := S) K O) ((qrelReferents P).imp y ((qmapInterR μ).ext (qextMem 𝟏ₖ)))
  have b := qsyl (QL.t3_27 (S := S) (QF.and K O) B) ((qrelReferents P).imp y
    (Kind.ext_desc (F := fun ν α => μ −ₖ α ∈ₖ 𝐃ₖ ʻʻₖ ν) _ fun _ => (qmapDiffR μ).ext (qextMem _)))
  qiffIn (qexOut (qsyl (qweak o) (qiffMp (q52_1 _))) fun φ =>
      let x := Arg.app (V := V) k φ
      let Z := QF.and (QF.and K O) B
      let X := symDesc (ιₖ ʻₖ x) fun β => μ ∩ₖ symRefCls P y =ₖ β
      have e : QThm S (imp (QF.and Z X) (μ ∩ₖ symRefCls P y =ₖ symUnit x)) :=
        qsyl (QL.t3_27 _ _) (qrelIota.imp x (Kind.ext_eqR (Arg.isKind _) _))
      have i := qeqTakeR e (qunitHas (qput ((Arg.isKind (S := S) k).red_p φ)))
      qselsAdd (qweak (qweak hy)) (qsyl (qmeetR i) (qiffMp (qmemReferents P x y))) (qweak b)
        -- μ = (μ − P⃗'y) ∪ (μ ∩ P⃗'y) = (μ − P⃗'y) ∪ ι'x
        (qturnUnder (qeqTransUnder (qsyl (qturnUnder e) (qmapUnionR _ _ _)) (qeqTransUnder (qput (qsym22_57 _ _))
          (qsym24_41 (qsyl (qmeetL i) (qmemGivenR x μ)) _)))))
    (qsyl (qcomp (qcomp (qweak (qsyl k1 (QL.t3_26 _ _))) (QL.t3_27 _ _)) (qweak hy)) (q81_24 P κ μ y))

/-! ## ✱81·3 and ✱81·31 -/
/-- ✱81·3 `⊢ : P ↾ κ ∈ Cls → 1 . λ = P⃗''κ . ⊃ . D''P_Δ'κ = μ̂{α ∈ λ . ⊃_α . μ ∩ α ∈ 1 : μ ⊂ s'λ}`. PM's Dem. P and κ
    have the premise that some φ! gives each, which PM does not print (`not_qthm_star81_3_without_given_P`,
    `not_qthm_star81_3_without_given_κ`). -/
theorem q81_3 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) (lam : Sym V (.cls (.cls k))) : QThm S (imp
      (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (lam =ₖ P⃗ₖ ʻʻₖ κ)) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ ν =ₖ fun μ =>
        QF.and (symAll fun α => imp (α ∈ₖ lam) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻlam))) :=
  let G := fun (lam : Sym V (.cls (.cls k))) (μ : Sym V (.cls k)) =>
    QF.and (symAll fun α => imp (α ∈ₖ lam) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻlam)
  have s := (qrelSels (S := S) hP).is hκ
  have a := qmpIff (q81_22 hP hκ) (qput (s.at ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))))
  have gl : ∀ μ, Kind.Ext S (Arg.el (.cls (.cls k))) fun lam => G lam μ := fun μ => Kind.ext_and
    (Kind.ext_all fun _ => Kind.ext_imp (qextMemCls _) (Kind.ext_const _)) (qmapSum.ext (qextSubR μ))
  qmprIff (qsymEqMemH (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (qextHoldsL 𝐃ₖ _)) fun χ =>
      have g := (Arg.isKind (S := S) (V := V) (.cls k)).red_p χ
      qimpIffTrans (qsyl (qsyl (QL.t3_26 _ _) a) (qextMemCls (Arg.app (.cls k) χ) _ _)) (qimpIffTransL
        (qsym20_3 (qextMeets P κ) g) (qimpIffTransL
          (qandIffCongr (qiffSymm (QThm.mp ((qrelReferents P).imgE κ) (qsym37_63 P⃗ₖ κ
              (ψ := fun α => Arg.app (.cls k) χ ∩ₖ α ∈ₖ 𝟏ₖ) ((qmapInterR _).ext (qextMem 𝟏ₖ)))))
            (QThm.mp (qsymEqSymm (q40_5 P κ)) (qextSubR _ _ _)))
          (qimpIffSymm (qsyl (QL.t3_27 _ _) (gl _ _ _))))))
    (qput (s.at ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))))
/-- ✱81·31 `⊢ : P ↾ κ, Q ↾ κ ∈ Cls → 1 . P⃗''κ = Q⃗''κ . ⊃ . D''P_Δ'κ = D''Q_Δ'κ`. PM's Dem. P, Q and κ have the
    premise that some φ! gives each, which PM does not print (`not_qthm_star81_31_without_given_P`,
    `not_qthm_star81_31_without_given_Q`, `not_qthm_star81_31_without_given_κ`). -/
theorem q81_31 [Reducibility S] {P Q : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (hQ : QThm S (symGiven Q))
    {κ : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) : QThm S (imp
      (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (P⃗ₖ ʻʻₖ κ =ₖ Q⃗ₖ ʻʻₖ κ))
      (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symDesc (Q𝚫ₖ ʻₖ κ) fun ρ => 𝐃ₖ ʻʻₖ ν =ₖ 𝐃ₖ ʻʻₖ ρ)) :=
  let H := QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (P⃗ₖ ʻʻₖ κ =ₖ Q⃗ₖ ʻʻₖ κ)
  have p := (qrelSels (S := S) hP).is hκ
  have q := (qrelSels (S := S) hQ).is hκ
  have a := qmpIff (qsyl (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qturnUnder (QL.t3_27 _ _)))
    (q81_3 hP hκ (Q⃗ₖ ʻʻₖ κ))) (qput (H := H) (p.at ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))))
  have b := qmpIff (qsyl (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qput ((Arg.isKind _).reflX ((qkfunImg Q⃗ₖ).1 κ))))
    (q81_3 hQ hκ (Q⃗ₖ ʻʻₖ κ))) (qput (H := H) (q.at ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))))
  qmprIff (qeqTransUnder a (qturnUnder b)) (qput (p.at2 q (G := fun ν ρ => 𝐃ₖ ʻʻₖ ν =ₖ 𝐃ₖ ʻʻₖ ρ)
    (fun _ => (qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _)) fun _ => (qmapImg 𝐃ₖ).ext
      (Kind.ext_eqR (Arg.isKind _) _)))
end ManyOne
/-! ## Checks -/
/-- For a relation between terms and a class of terms ✱81·21 and ✱81·22 hold as printed: each premise on a letter is a
    theorem there. -/
theorem check_star81_terms [Reducibility S] {a b : Ty} (P : Sym V (.rel (.ind a) (.ind b)))
    (κ : Sym V (.cls (.ind b))) :
    QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ↾ₖ ν ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symDesc (P𝚫ₖ ʻₖ κ) fun ρ => symHolds (𝐃ₖ ʻʻₖ ν) 𝐬𝐦ₖ ρ))) ∧
    QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ ν =ₖ fun μ =>
      QF.and (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ))) :=
  ⟨q81_21 (Arg.given_rel P) (Arg.given_cls κ), q81_22 (Arg.given_rel P) (Arg.given_cls κ)⟩

/-! ## What the premises are for -/
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱81·1 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ = Λ
    the hypothesis holds, P ↾ Λ being Λ̇, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star81_1_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => ν ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp (qlimNull taggedRel) (qoneR (QL.t2_08 _)))
      (qthm_withRed (h taggedRel Λₖ))) (qselsNeedsRel _ _ _))
/-- ✱81·1 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇ the
    hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star81_1_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => ν ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qnullLimMany _) (qthm_withRed (h Λ̇ₖ taggedCls))) (qselsNeedsCls _ _ _))
/-- ✱81·21 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ = Λ
    the hypothesis holds, P ↾ Λ being Λ̇, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star81_21_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ↾ₖ ν ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
          (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symDesc (P𝚫ₖ ʻₖ κ) fun ρ => symHolds (𝐃ₖ ʻʻₖ ν) 𝐬𝐦ₖ ρ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp (qlimNull taggedRel) (qoneR (QL.t2_08 _)))
      (qthm_withRed (h taggedRel Λₖ))) (qsyl (QL.t3_26 _ _) (qselsNeedsRel _ _ _)))
/-- ✱81·21 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇ the
    hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star81_21_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ↾ₖ ν ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
          (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symDesc (P𝚫ₖ ʻₖ κ) fun ρ => symHolds (𝐃ₖ ʻʻₖ ν) 𝐬𝐦ₖ ρ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qnullLimMany _) (qthm_withRed (h Λ̇ₖ taggedCls)))
      (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)))
/-- ✱81·211 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ =
    Λ the hypothesis holds, P ↾ Λ being Λ̇, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star81_211_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ ν ⊂ₖ fun μ => QF.and
          (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp (qlimNull taggedRel) (qoneR (QL.t2_08 _)))
      (qthm_withRed (h taggedRel Λₖ))) (qselsNeedsRel _ _ _))
/-- ✱81·211 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇ the
    hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star81_211_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ ν ⊂ₖ fun μ => QF.and
          (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qnullLimMany _) (qthm_withRed (h Λ̇ₖ taggedCls))) (qselsNeedsCls _ _ _))
/-- ✱81·212 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ =
    μ = Λ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star81_212_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (μ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ))
          (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symLimBoth μ P κ ∈ₖ ν)))
            := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qandI (q10_11 fun φ => QThm.mp (qsym24_105 (Arg.app cl φ))
      (QL.t2_21 _ _)) (qsym24_12 _)) (qthm_withRed (h taggedRel Λₖ Λₖ)))
      (qsyl (QL.t3_26 _ _) (qselsNeedsRel _ _ _)))
/-- ✱81·212 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇ and μ
    = Λ, if no φ! gives κ, then the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ!
    gives κ. -/
theorem not_qthm_star81_212_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (μ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ))
          (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symLimBoth μ P κ ∈ₖ ν)))
            := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls Λₖ)) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _))
      (qcomp (q10_11_21 fun _ => qnotGiven (qmemGivenR _ _))
      (qput (qsym24_12 _))))
/-- ✱81·212 is not a theorem for every Lean function μ of the type of a class of classes, in any system: at P = Λ̇ and κ
    = Λ, if no φ! gives μ, then the hypothesis holds, and the consequent, μ ∈ D''P_Δ'κ, asserts that some φ! gives μ. -/
theorem not_qthm_star81_212_without_given_μ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (μ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ))
          (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symLimBoth μ P κ ∈ₖ ν)))
            := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedCls))
      (qsyl (QL.t3_26 _ _) (qdescOut _ fun _ => qmemGiven _ _)) (qcomp (qput (q10_11 fun φ =>
      QThm.mp (qsym24_105 (Arg.app cl φ)) (QL.t2_21 _ _))) (qnoMembers _ _)))
/-- ✱81·22 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ = Λ
    the hypothesis holds, P ↾ Λ being Λ̇, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star81_22_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ ν =ₖ fun μ => QF.and
          (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp (qlimNull taggedRel) (qoneR (QL.t2_08 _)))
      (qthm_withRed (h taggedRel Λₖ))) (qselsNeedsRel _ _ _))
/-- ✱81·22 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇ the
    hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star81_22_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ ν =ₖ fun μ => QF.and
          (symAll fun y => imp (y ∈ₖ κ) (symDesc (P⃗ₖ ʻₖ y) fun α => μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qnullLimMany _) (qthm_withRed (h Λ̇ₖ taggedCls))) (qselsNeedsCls _ _ _))
/-- ✱81·221 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ =
    Λ the hypothesis holds, P ↾ Λ being Λ̇, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star81_221_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symDesc (P𝚫ₖ ʻₖ κ) fun ρ => ν =ₖ symLimDomR
          (P ↾ₖ κ) ʻʻₖ 𝐃ₖ ʻʻₖ ρ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp (qlimNull taggedRel) (qoneR (QL.t2_08 _)))
      (qthm_withRed (h taggedRel Λₖ))) (qselsNeedsRel _ _ _))
/-- ✱81·221 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇ the
    hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star81_221_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symDesc (P𝚫ₖ ʻₖ κ) fun ρ => ν =ₖ symLimDomR
          (P ↾ₖ κ) ʻʻₖ 𝐃ₖ ʻʻₖ ρ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qnullLimMany _) (qthm_withRed (h Λ̇ₖ taggedCls))) (qselsNeedsCls _ _ _))
/-- ✱81·3 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ = Λ
    and λ = P⃗''κ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star81_3_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls (.cls cl))),
      QThm S (imp (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (lam =ₖ P⃗ₖ ʻʻₖ κ)) (symDesc (P𝚫ₖ ʻₖ κ)
          fun ν => 𝐃ₖ ʻʻₖ ν =ₖ fun μ => QF.and (symAll fun α => imp (α ∈ₖ lam) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻlam)))
              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qandI (QThm.mp (qlimNull taggedRel) (qoneR (QL.t2_08 _)))
      ((Arg.isKind _).reflX (qsymGivenImg _ _))) (qthm_withRed (h taggedRel Λₖ (taggedRel⃗ₖ ʻʻₖ Λₖ))))
        (qselsNeedsRel _ _ _))
/-- ✱81·3 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇ and λ =
    P⃗''κ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star81_3_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls (.cls cl))),
      QThm S (imp (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (lam =ₖ P⃗ₖ ʻʻₖ κ)) (symDesc (P𝚫ₖ ʻₖ κ)
          fun ν => 𝐃ₖ ʻʻₖ ν =ₖ fun μ => QF.and (symAll fun α => imp (α ∈ₖ lam) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻlam)))
              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qandI (qnullLimMany _) ((Arg.isKind _).reflX (qsymGivenImg _ _)))
      (qthm_withRed (h Λ̇ₖ taggedCls (Λ̇ₖ⃗ₖ ʻʻₖ taggedCls)))) (qselsNeedsCls _ _ _))
/-- ✱81·31 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ and κ = Λ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star81_31_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (P⃗ₖ ʻʻₖ κ =ₖ Q⃗ₖ ʻʻₖ κ))
          (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symDesc (Q𝚫ₖ ʻₖ κ) fun ρ => 𝐃ₖ ʻʻₖ ν =ₖ 𝐃ₖ ʻʻₖ ρ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qandI (qandI (QThm.mp (qlimNull taggedRel) (qoneR (QL.t2_08 _)))
      (qnullLimMany _))
      (qsymEqTrans (qsym37_29 _) (qsymEqSymm (qsym37_29 _)))) (qthm_withRed (h taggedRel Λ̇ₖ Λₖ)))
        (qselsNeedsRel _ _ _))
/-- ✱81·31 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at P =
    Λ̇ and κ = Λ the hypothesis holds, and the consequent, which is about Q_Δ'κ, asserts that some φ! gives Q. -/
theorem not_qthm_star81_31_without_given_Q (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (P⃗ₖ ʻʻₖ κ =ₖ Q⃗ₖ ʻʻₖ κ))
          (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symDesc (Q𝚫ₖ ʻₖ κ) fun ρ => 𝐃ₖ ʻʻₖ ν =ₖ 𝐃ₖ ʻʻₖ ρ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qandI (qandI (qnullLimMany _)
      (QThm.mp (qlimNull taggedRel) (qoneR (QL.t2_08 _)))) (qsymEqTrans (qsym37_29 _) (qsymEqSymm (qsym37_29 _))))
        (qthm_withRed (h Λ̇ₖ taggedRel Λₖ))) (qdescOut _ fun _ => (qselsNeedsRel _ _ _)))
/-- ✱81·31 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Q = Λ̇
    the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star81_31_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (P⃗ₖ ʻʻₖ κ =ₖ Q⃗ₖ ʻʻₖ κ))
          (symDesc (P𝚫ₖ ʻₖ κ) fun ν => symDesc (Q𝚫ₖ ʻₖ κ) fun ρ => 𝐃ₖ ʻʻₖ ν =ₖ 𝐃ₖ ʻʻₖ ρ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qandI (qandI (qnullLimMany _)
      (qnullLimMany _)) ((Arg.isKind _).reflX (qsymGivenImg _ _))) (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls)))
        (qselsNeedsCls _ _ _))
end CounterModels
end PM

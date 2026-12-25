import PM.KindImages
/-!
  ✱72: miscellaneous propositions concerning one-many, many-one and one-one relations (1910 print, pp. 462–475;
  summary pp. 462–464, numbered items pp. 464–475). The print has 114 numbered items, ✱72·1 to ✱72·94. All are
  propositions, and all 114 are proved here. PM's S is `T` in Lean, where S names the system, and λ is `lam`.

  Types. R relates things of any kind to things of any kind (`Arg`, PM/Star38.lean), as in ✱71.
  - Where the letters require it the types are one: the P and Q of ✱72·323 relate things of one kind, because of C'P,
    and so does the S of ✱72·62 to ✱72·66, because of S² and S = S̆.
  - ✱72·14 prints one x in `x ♀, ♀ x`, ✱72·184 one x in `x ↓, ↓ x`, and ✱72·242 one z and one φ for its two parts.
    Lean has two letters in each case, so that the parts may be of different types. The printed formula is the case in
    which the two are one.
  - In ✱72·65 and ✱72·66, `(∃R) . R ∈ Cls → 1 . S = R | R̆`, PM leaves the type of R open. Here R relates things to
    classes of things of the same type, as the R = Cnv'(S⃖ ↾ D'S) of ✱72·64 does.

  The many-one propositions. PM gives neither proof nor hint for 31 of the 114. But for ✱72·72, which is ✱72·71 and
  ✱72·7 together, each is the like of one before it, with R̆ for R, or with Cls → 1 or 1 → 1 for 1 → Cls, or both.
  They are proved from it, or by the same lines; several of these are a lemma about a relation A and the function
  U''γ, with `y ∈ U''γ . ≡ . A'y ∈ γ` as a hypothesis, A and U being R and R̆ or R̆ and R (`qproductImg` to
  `qimgReturnSub`).

  ✱72·23 is corrected here. The print has R'S'γ for R'S'z, in the statement and in the Dem., and so has the second
  edition. As printed, z would stand in z ∈ γ alone, and S would relate things to the class γ and also to its members.

  Two lines of PM's Dem.s are false if they are read with only the hypotheses that are printed on them. Each stands as
  an assertion of its own, without "Hp", PM's abbreviation for the hypothesis of the proposition to be proved. Under
  that hypothesis both hold, and both Dem.s go through.
  - ✱72·57, line (4) (`check_star72_57_line_4`): ✱72·5, which it cites, gives μ ∩ D'(Q ↾ λ), and the line has μ ∩ D'Q.
    The two are one class if λ = Q̆''μ, as the proposition supposes. The proof here goes another way.
  - ✱72·7, line (2) (`check_star72_7_line_2`): ✱71·18, which it cites, has R ∈ 1 → Cls, and so has the proposition.
    The proof here has it in the line too.

  Conditions that PM does not print. 23 of the 114 have one: 22 a premise on a letter, on 29 letters in all, and
  ✱72·14 the condition on ♀ of ✱38 (`Double`), of which PM prints a part (p. 311).
  - 20 of the 22, on 25 letters, ask that some φ! give the letter (`symGiven`), as PM proves of every class and
    relation (✱20·151, ✱21·151): x and y in ✱72·182, x in ✱72·185; a class in ✱72·44, ·441, ·52 and ·53 (α and β),
    ·502, ·503 and ·51 (α), ·511 (β) and ·504 (λ); a relation in ✱72·49 (P), ·491 and ·57 (Q), ·91, ·911, ·92 and ·921
    (S), ·93 and ·931 (R). In each the proposition implies, for some values of the other letters, that some φ! gives
    the letter: always, or because its hypothesis, or one member of its equivalence, holds if none does.
  - ✱72·242 and ✱72·243 ask that identical things have equivalent φ, and equivalent ψ, which for terms is ✱13·12.
  Without a premise none of the 22 is a theorem for every Lean function in the place of the letter, nor is ✱72·14 for
  every ♀ of which the printed part holds (the counter-models at the end, one for each letter and one for ♀). In
  ✱72·242 both counter-models take one function for φ and for ψ, and each uses one part of the conclusion. For
  relations between terms, classes of terms and functions of terms each of the premises is a theorem; three such cases
  are `check_star72_terms`. The λ of ✱72·504 is a class of classes at every type. The other 91 ask nothing of their
  letters.

  Scope, as in PM/Star51.lean: each printed R'y, D'R, ᗡ'R, C'R, Cl'D'R, D'R_∈, x ↓ y and Cnv'R has the smallest
  printed proposition around it as its scope, and the description written first has the larger scope. In R'S'z the
  inner description has the scope of ✱30·02. So the two D'R of ✱72·43 are two descriptions. A chain of ≡ or of = is
  the product of its links.

  The print. The statements, hints and Dem.s were read from the page images of a scan of the 1910 print and compared
  with the Gutenberg #78050 transcription. Beside ✱72·23 these slips were found in the print:
  - ✱72·132 (p. 464): "⊢ :" for "⊢ .";
  - ✱72·16, Dem. (p. 465): "κ ∈ α" for "x ∈ α", which the authors correct in a list of errata in Vol. II;
  - ✱72·243, Dem., line (2) (p. 467): ψ(R'w) for φ(R'w), so that the line, which has "Hp", does not hold for every φ
    and ψ;
  - ✱72·4, Dem. (p. 469): "≡ R'y" for "≡ . R'y";
  - ✱72·43, Dem. (p. 470): no ⊢ before Hp in the first line;
  - ✱72·47, Dem. (p. 470): "⊂ α :" for "⊂ α :.".
  The second edition (1925, pp. 441–454, read on one scan) has the corrected Dem. of ✱72·16 and the dot in the Dem. of
  ✱72·4, and has the others and the two lines as they were. Its statements are those of 1910, but that ✱72·921 has no
  dot before ⊃ in that scan. In the statements, the transcription has lost parts of ✱72·25, and has ∈·ᗡ for ∈ | ᗡ in
  ✱72·27 and ᗡ'S' for ᗡ'S in ✱72·61.

  The ledger `data/star72_ledger.json` has a row for each proof of a numbered proposition, which compares its citations with those
  of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps. Names: `q72_1` is ✱72·1,
  and so on.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m n : Arg}

/-! ## ✱72·1 to ✱72·193 -/
/-- If a relation A belongs to a function F, then A ∈ 1 → Cls (✱71·166). -/
theorem KRel.one [Reducibility S] {A : Sym V (.rel m l)} {F : Sym V l → Sym V m} (h : KRel S A F) :
    QThm S (A ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) :=
  QThm.mp (q10_11 fun θ => (h.is ((Arg.isKind l).red_p θ)).exists1) (q71_166 A)
/-- If a relation A belongs to F, and FY = FZ implies Y = Z at every value of the apparent variables Y and Z, then A ∈
    1 → 1 (✱71·54). -/
theorem KRel.oneOne [Reducibility S] {A : Sym V (.rel m l)} {F : Sym V l → Sym V m} (h : KRel S A F)
    (i : ∀ φ θ, QThm S (QF.imp (F (Arg.app l φ) =ₖ F (Arg.app l θ)) (Arg.app l φ =ₖ Arg.app l θ))) :
    QThm S (A ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  have g := (Arg.isKind (S := S) (V := V) l).red_p
  have hK := Arg.isKind (S := S) (V := V) m
  QThm.mp (q10_11 fun φ => q10_11 fun θ => qsyl (qiffMp ((h.is (g φ)).at2 (h.is (g θ)) (fun _ => Kind.ext_eqL hK _)
    fun _ => Kind.ext_eqR hK _)) (i φ θ)) (qiffMpr (QThm.mp h.one (q71_54 A)))
/-- A ∈ 1 → 1, if A'Y = A'Z and Y = Z agree at every value of the apparent variables Y and Z (✱71·57). -/
theorem qoneOfSame [Reducibility S] {A : Sym V (.rel m l)} (h : ∀ φ θ, QThm S (iff
    (symDesc (A ʻₖ Arg.app l φ) fun u => symDesc (A ʻₖ Arg.app l θ) fun v => u =ₖ v) (Arg.app l φ =ₖ Arg.app l θ))) :
    QThm S (A ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  QThm.mp (QThm.mp (q10_11 fun φ => q10_11 fun θ => h φ θ) (qiffMp (q71_57 A))) (QL.t3_26 _ _)

/-- ✱72·1 `⊢ . Λ̇ ∈ 1 → 1`. `qnullOne` of ✱71: as PM, from ✱25·105, but both halves at once by ✱71·172, where PM has
    ✱71·17, a like line, and ✱71·103. -/
theorem q72_1 [Reducibility S] : QThm S ((Λ̇ₖ : Sym V (.rel k l)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) := qnullOne.2.2
/-- ✱72·11 `⊢ . Cnv ∈ 1 → 1`. PM's lines, Cnv being a relation that belongs to P̆ as a function of P (`KRel.oneOne`).
    -/
theorem q72_11 [Reducibility S] : QThm S ((𝐂𝐧𝐯ₖ : Sym V (.rel (.rel l k) (.rel k l))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  have g := (Arg.isKind (S := S) (V := V) (.rel k l)).red_p
  qrelCnv.oneOne fun φ θ => qiffMp (QThm.mp (g φ) (qconvEq _ _ (QL.t2_08 _) (g θ)))
/-- ✱72·12 `⊢ . R⃗, R⃖ ∈ 1 → Cls` [✱32·12·121 . ✱71·166] The hint, R⃗ and R⃖ being relations that belong to x̂(xRy)
    and ŷ(xRy) as functions of y and of x (`KRel.one`). -/
theorem q72_12 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (QF.and (R⃗ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R⃖ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qandI (qrelReferents R).one (qrelRelata R).one
/-- ✱72·121 `⊢ . sg, gs ∈ 1 → 1`. PM's lines, sg and gs being relations that belong to R⃗ and to R⃖ as functions of R
    (`KRel.oneOne`). -/
theorem q72_121 [Reducibility S] : QThm S (QF.and ((𝐬𝐠ₖ : Sym V (.rel (.rel (.cls k) l) (.rel k l))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    ((𝐠𝐬ₖ : Sym V (.rel (.rel (.cls l) k) (.rel k l))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qandI (qrelSagitta.oneOne qsym32_14) (qrelRelataOf.oneOne qsym32_15)
/-- ✱72·13 `⊢ . D ∈ 1 → Cls` [✱33·12 . ✱71·166] The hint (`KRel.one`). -/
theorem q72_13 [Reducibility S] : QThm S ((𝐃ₖ : Sym V (.rel (.cls k) (.rel k l))) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) := qrelDom.one
/-- ✱72·131 `⊢ . ᗡ ∈ 1 → Cls` [✱33·121 . ✱71·166] The hint (`KRel.one`). -/
theorem q72_131 [Reducibility S] : QThm S ((ᗡₖ : Sym V (.rel (.cls l) (.rel k l))) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) := qrelCdom.one
/-- ✱72·132 `⊢ . C ∈ 1 → Cls` [✱33·122 . ✱71·166] The hint (`KRel.one`). The print has "⊢ :" for "⊢ .". -/
theorem q72_132 [Reducibility S] : QThm S ((𝐂ₖ : Sym V (.rel (.cls k) (.rel k k))) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) := qrelField.one
/-- ✱72·14 `⊢ . x ♀, ♀ x ∈ 1 → Cls` [✱38·12 . ✱71·166] The hint (`KRel.one`), for a sign ♀ with the condition on ♀ of
    ✱38 (`Double`), of which PM prints a part, E!(x ♀ y) (p. 311). PM's part alone is not enough for every Lean
    function (`not_qthm_star72_14_tagged`). Lean has two letters, x for x ♀ and y for ♀ x, which need not be of one
    type. -/
theorem q72_14 [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (h : Double S op) (x : Sym V k) (y : Sym V l) :
    QThm S (QF.and (opLeft op x ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (opRight op y ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qandI (h.left x).one (h.right y).one
/-- ✱72·15 `⊢ . P_∈ ∈ 1 → Cls` [✱37·111 . ✱71·166] The hint (`KRel.one`). -/
theorem q72_15 [Reducibility S] (P : Sym V (.rel k l)) : QThm S (symEps P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) := (qrelEps P).one
/-- ✱72·16 `⊢ . p ∈ 1 → Cls`. PM's Dem.; its line (1), E!p'κ, is had as p belonging to p'κ as a function of κ
    (`KRel.one`). -/
theorem q72_16 [Reducibility S] : QThm S ((𝐩ₖ : Sym V (.rel (.cls k) (.cls (.cls k)))) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) :=
  qrelProduct.one
/-- ✱72·161 `⊢ . s ∈ 1 → Cls` [Proof as in ✱72·16] So it is here. -/
theorem q72_161 [Reducibility S] : QThm S ((𝐬ₖ : Sym V (.rel (.cls k) (.cls (.cls k)))) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) := qrelSum.one
/-- ✱72·162 `⊢ . ṗ ∈ 1 → Cls` [Proof as in ✱72·16] So it is here. -/
theorem q72_162 [Reducibility S] : QThm S ((𝐩̇ₖ : Sym V (.rel (.rel k l) (.cls (.rel k l)))) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) :=
  qrelRProduct.one
/-- ✱72·163 `⊢ . ṡ ∈ 1 → Cls` [Proof as in ✱72·16] So it is here. -/
theorem q72_163 [Reducibility S] : QThm S ((𝐬̇ₖ : Sym V (.rel (.rel k l) (.cls (.rel k l)))) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) :=
  qrelRSum.one
/-- ✱72·17 `⊢ . I ∈ 1 → 1`. PM's line (2). For line (1), I ∈ 1 → Cls, ✱71·17 is used (`qidentOne` of ✱71), where PM
    has ✱52·22 and ✱71·12. -/
theorem q72_17 [Reducibility S] : QThm S ((𝐈ₖ : Sym V (.rel k k)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  QThm.mp (qandI qidentOne.1 (QThm.mp (QThm.mp qidentOne.1 (qiffMp (q71_21 qgivenIdent)))
    (qiffMpr (QThm.mp q50_2 (qextMem _ _ _))))) (qiffMpr (q71_103 _))
/-- ✱72·18 `⊢ . ι ∈ 1 → 1` [✱51·23 . ✱71·57] The hint (`qoneOfSame`). -/
theorem q72_18 [Reducibility S] : QThm S ((ιₖ : Sym V (.rel (.cls k) k)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) := qoneOfSame fun _ _ => qiotaEq
    _ _
/-- ✱72·181 `⊢ . ῐ ∈ 1 → 1` [✱72·18 . ✱71·212] The hint. -/
theorem q72_181 [Reducibility S] : QThm S ((ιₖ : Sym V (.rel (.cls k) k))̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  QThm.mp q72_18 (qiffMp (q71_212 qgivenIota))
/-- ✱72·182 for the relation x ↓ y, with nothing asked of x and y. -/
theorem qpairOne [Reducibility S] (x : Sym V k) (y : Sym V l) : QThm S (symPair x y ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  have one := fun z w => qiffMp (qpairAt (S := S) (Arg.app k z) x (Arg.app l w) y)
  QThm.mp (qandI
    (q10_11 fun φ => q10_11 fun θ => q10_11 fun ζ =>
      qsyl (qandMono (qsyl (one φ ζ) (QL.t3_26 _ _)) (qsyl (one θ ζ) (QL.t3_26 _ _))) (qsym13_172 _ _ _))
    (q10_11 fun φ => q10_11 fun θ => q10_11 fun ζ =>
      qsyl (qandMono (qsyl (one φ θ) (QL.t3_27 _ _)) (qsyl (one φ ζ) (QL.t3_27 _ _))) (qsym13_172 _ _ _)))
    (qiffMpr (q71_172 (qgivenPair x y)))
/-- ✱72·182 `⊢ . x ↓ y ∈ 1 → 1`. PM's Dem. for the relation (`qpairOne`), which asks nothing of x and y. The
    proposition is about the description x ↓ y. x and y have the premise that some φ! gives each, which PM does not
    print (`not_qthm_star72_182_without_given_x`, `not_qthm_star72_182_without_given_y`). -/
theorem q72_182 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (symCouple x y fun P => P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  QThm.mp (qpairOne x y) (qiffMpr (qcouple hx hy (qextMem _)))
/-- A ∈ 1 → 1, for a relation A that a predicative function gives, if XAY implies p and X = FY, and p implies `FY = FZ
    . ⊃ . Y = Z`, at every value of the apparent variables X, Y and Z (✱71·172). In ✱72·184 p says that a predicative
    function gives the x of x ↓. -/
theorem qoneIfGiven [Reducibility S] {A : Sym V (.rel m l)} {F : Sym V l → Sym V m} {p : QF V}
    (gA : QThm S (symGiven A))
    (h : ∀ φ θ, QThm S (imp (symHolds (Arg.app m φ) A (Arg.app l θ)) (QF.and p (Arg.app m φ =ₖ F (Arg.app l θ)))))
    (i : ∀ φ θ, QThm S (imp p (imp (F (Arg.app l φ) =ₖ F (Arg.app l θ)) (Arg.app l φ =ₖ Arg.app l θ)))) :
    QThm S (A ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  have hK := Arg.isKind (S := S) (V := V) m
  QThm.mp (qandI
    (q10_11 fun φ => q10_11 fun θ => q10_11 fun ζ => qsyl (qandMono (qsyl (h φ ζ) (QL.t3_27 _ _))
      (qsyl (qsyl (h θ ζ) (QL.t3_27 _ _)) (hK.symm _ _))) (hK.trans _ _ _))
    (q10_11 fun φ => q10_11 fun θ => q10_11 fun ζ => qimpMpH
      (qsyl (qandMono (qsyl (qsyl (h φ θ) (QL.t3_27 _ _)) (hK.symm _ _)) (qsyl (h φ ζ) (QL.t3_27 _ _)))
          (hK.trans _ _ _))
      (qsyl (qsyl (QL.t3_26 _ _) (qsyl (h φ θ) (QL.t3_26 _ _))) (i θ ζ)))) (qiffMpr (q71_172 gA))
/-- `R(x ↓)y` implies that a predicative function gives x, and that R is the relation x ↓ y, for any R, x and y; -/
theorem qdownLPair [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (symHolds R (x ↓ₖ) y) (QF.and (symGiven x) (R =ₖ symPair x y))) :=
  qsyl (qiffMp (qdownLAt R x y)) (qcomp (qsyl (qcoupleGiven x y _) (QL.t3_26 _ _))
    (qmpIff (QL.t2_08 _) (qeqCoupleUnder R (qsyl (qcoupleGiven x y _) (QL.t3_26 _ _))
      (qsyl (qcoupleGiven x y _) (QL.t3_27 _ _)))))
/-- `R(↓ y)x` implies that a predicative function gives y, and that R is the relation x ↓ y, for any R, x and y. -/
theorem qdownRPair [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (symHolds R (↓ₖ y) x) (QF.and (symGiven y) (R =ₖ symPair x y))) :=
  qsyl (qiffMp (qdownRAt R x y)) (qcomp (qsyl (qcoupleGiven x y _) (QL.t3_27 _ _))
    (qmpIff (QL.t2_08 _) (qeqCoupleUnder R (qsyl (qcoupleGiven x y _) (QL.t3_26 _ _))
      (qsyl (qcoupleGiven x y _) (QL.t3_27 _ _)))))
/-- ✱72·184 `⊢ . x ↓, ↓ x ∈ 1 → 1` [✱55·2 . ✱71·57] From ✱71·172: R(x ↓)y implies that some φ! gives x and that R is
    the relation x ↓ y, and x ↓ y = x ↓ z gives y = z (`qoneIfGiven`). So nothing is asked of x. By the hint, E!x ↓ y
    would have to be asserted. Lean has two letters, x for x ↓ and y for ↓ x, which need not be of one type. -/
theorem q72_184 [Reducibility S] (x : Sym V k) (y : Sym V l) : QThm S (QF.and
    (((x ↓ₖ) : Sym V (.rel (.rel k m) m)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (((↓ₖ y) : Sym V (.rel (.rel n l) n)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qandI
    (qoneIfGiven (F := symPair x) (qgivenDownL x) (fun _ _ => qdownLPair _ x _) fun φ θ =>
      QThm.mp (qsyl (qmpIff (QL.t3_27 _ _) (qpairEq (QL.t3_26 _ _) (qput ((Arg.isKind _).red_p φ))
        (qput ((Arg.isKind _).red_p θ)))) (QL.t3_27 _ _)) (QL.t3_3 _ _ _))
    (qoneIfGiven (F := fun x => symPair x y) (qgivenDownR y) (fun _ _ => qdownRPair _ _ y) fun φ _ =>
      QThm.mp (qsyl (qmpIff (QL.t3_27 _ _) (qpairEq (qput ((Arg.isKind _).red_p φ)) (QL.t3_26 _ _) (QL.t3_26 _ _)))
        (QL.t3_26 _ _)) (QL.t3_3 _ _ _))
/-- ✱72·185 `⊢ . (↓ x)_∈ ∈ 1 → 1` [✱55·262 . ✱37·11 . ✱72·15 . ✱71·54] The hint. x has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star72_185_without_given`). -/
theorem q72_185 [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)) :
    QThm S (symEps ((↓ₖ x) : Sym V (.rel (.rel k l) k)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  (qrelEps _).oneOne fun φ θ => q55_262 hx hx ((Arg.isKind (.cls k)).red_p φ) ((Arg.isKind (.cls k)).red_p θ)
/-- ✱72·19 `⊢ . Cl ∈ 1 → 1` [✱60·55 . ✱71·57] The hint (`qoneOfSame`). -/
theorem q72_19 [Reducibility S] : QThm S ((𝐂𝐥ₖ : Sym V (.rel (.cls (.cls k)) (.cls k))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  qoneOfSame fun _ _ => q60_55 _ _
/-- ✱72·191 `⊢ . Rl ∈ 1 → 1` [✱61·55 . ✱71·57] The hint (`qoneOfSame`). -/
theorem q72_191 [Reducibility S] : QThm S ((𝐑𝐥ₖ : Sym V (.rel (.cls (.rel k l)) (.rel k l))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  qoneOfSame fun _ _ => q61_55 _ _
/-- ✱72·192 `⊢ . Cl ex ∈ 1 → 1` [✱60·56 . ✱71·57] The hint (`qoneOfSame`). -/
theorem q72_192 [Reducibility S] : QThm S ((𝐂𝐥𝐞𝐱ₖ : Sym V (.rel (.cls (.cls k)) (.cls k))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  qoneOfSame fun _ _ => q60_56 _ _
/-- ✱72·193 `⊢ . Rl ex ∈ 1 → 1` [✱61·56 . ✱71·57] The hint (`qoneOfSame`). -/
theorem q72_193 [Reducibility S] : QThm S ((𝐑𝐥𝐞𝐱ₖ : Sym V (.rel (.cls (.rel k l)) (.rel k l))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  qoneOfSame fun _ _ => q61_56 _ _

/-! ## ✱72·2 to ✱72·27 -/
section Via
variable (R : Sym V (.rel k l)) (T : Sym V (.rel l m))
/-- `S ∈ 1 → Cls . ⊃ : G(R'S'z) . ≡ . G{(R | S)'z}`, for any R, z and G (✱71·7), -/
theorem qviaProd [Reducibility S] (z : Sym V m) (G : Sym V k → QF V) : QThm S (imp (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (iff (symDesc (symFnVia R (fun y => y) (T ʻₖ z)) G) (symDesc ((R ❘ₖ T) ʻₖ z) G))) :=
  qdescCongrUnder G fun _ => qimpIffSymm (q71_7 T R _ z)
/-- `S ∈ 1 → Cls . ⊃ : E!R'S'z . ≡ . E!(R | S)'z`, for any R and z. -/
theorem qviaE [Reducibility S] (z : Sym V m) : QThm S (imp (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (iff (symE (symFnVia R (fun y => y) (T ʻₖ z))) (symE ((R ❘ₖ T) ʻₖ z)))) :=
  qexistsUnder fun _ => qimpIffSymm (q71_7 T R _ z)
/-- ✱72·2 `⊢ :. R, S ∈ 1 → Cls . ⊃ : x = R'S'z . ≡ . x(R | S)z . ≡ . x = (R | S)'z`. PM's line (2). For the first
    link, `x = R'S'z . ≡ . x = (R | S)'z` is had from ✱71·7 (`qviaProd`), and then line (2) is used; PM has ✱71·36,
    with S'z for y, and ✱71·7. -/
theorem q72_2 [Reducibility S] (x : Sym V k) (z : Sym V m) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (QF.and
      (iff (symDesc (symFnVia R (fun y => y) (T ʻₖ z)) fun u => x =ₖ u) (symHolds x (R ❘ₖ T) z))
      (iff (symHolds x (R ❘ₖ T) z) (symDesc ((R ❘ₖ T) ʻₖ z) fun u => x =ₖ u)))) :=
  have two := qsyl (q71_25 R T) (q71_36 (R ❘ₖ T) x z)
  qcomp (qimpIffTrans (qsyl (QL.t3_27 _ _) (qviaProd R T z _)) two) (qimpIffSymm two)
/-- ✱72·201 `⊢ :. R, S ∈ Cls → 1 . ⊃ : z = S̆'R̆'x . ≡ . x(R | S)z . ≡ . z = (S̆ | R̆)'x`. ✱72·2 for S̆ and R̆, with
    `z(S̆ | R̆)x . ≡ . x(R | S)z` (✱34·2). -/
theorem q72_201 [Reducibility S] (x : Sym V k) (z : Sym V m) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (QF.and
      (iff (symDesc (symFnVia T̆ₖ (fun y => y) (R̆ₖ ʻₖ x)) fun u => z =ₖ u) (symHolds x (R ❘ₖ T) z))
      (iff (symHolds x (R ❘ₖ T) z) (symDesc ((T̆ₖ ❘ₖ R̆ₖ) ʻₖ x) fun u => z =ₖ u)))) :=
  qlinks (qsyl (qsyl (QL.t3_22 _ _) (qandMono (qconvMany T) (qconvMany R))) (q72_2 T̆ₖ R̆ₖ z x)) (QL.t4_2 _)
    (qprodConv R T x z) (QL.t4_2 _)
/-- ✱72·202 `⊢ :. R, S ∈ 1 → 1 . ⊃ : x = R'S'z . ≡ . x(R | S)z . ≡ . z = S̆'R̆'x` [✱72·2·201] The hint. -/
theorem q72_202 [Reducibility S] (x : Sym V k) (z : Sym V m) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (QF.and
      (iff (symDesc (symFnVia R (fun y => y) (T ʻₖ z)) fun u => x =ₖ u) (symHolds x (R ❘ₖ T) z))
      (iff (symHolds x (R ❘ₖ T) z) (symDesc (symFnVia T̆ₖ (fun y => y) (R̆ₖ ʻₖ x)) fun u => z =ₖ u)))) :=
  qcomp (qsyl (qandMono (qoneL (QL.t2_08 _)) (qoneL (QL.t2_08 _))) (qsyl (q72_2 R T x z) (QL.t3_26 _ _)))
    (qimpIffSymm (qsyl (qandMono (qoneR (QL.t2_08 _)) (qoneR (QL.t2_08 _))) (qsyl (q72_201 R T x z) (QL.t3_26 _ _))))
/-- ✱72·21 with the class that ᗡ'R is. -/
theorem qviaExists [Reducibility S] (z : Sym V m) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (QF.and
      (iff (z ∈ₖ T̆ₖ ʻʻₖ symCdomCls R) (symE (symFnVia R (fun y => y) (T ʻₖ z))))
      (iff (symE (symFnVia R (fun y => y) (T ʻₖ z))) (symE ((R ❘ₖ T) ʻₖ z))))) :=
  have three := qsyl (QL.t3_27 (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) _) (qviaE R T z)
  qcomp (qimpIffTrans (qimpIffTransL (QThm.mp (qsymEqSymm (qsym37_32c R T)) (qextMemCls z _ _))
    (qsyl (q71_25 R T) (qoneExists (R ❘ₖ T) z))) (qimpIffSymm three)) three
/-- ✱72·21 `⊢ :. R, S ∈ 1 → Cls . ⊃ : z ∈ S̆''ᗡ'R . ≡ . E!R'S'z . ≡ . E!(R | S)'z`. PM's lines (1) and (2). Line (3)
    is from ✱71·7 (`qviaE`), where PM has ✱72·2 and ✱14·204. -/
theorem q72_21 [Reducibility S] (z : Sym V m) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (QF.and
      (iff (symDesc (ᗡₖ ʻₖ R) fun γ => z ∈ₖ T̆ₖ ʻʻₖ γ) (symE (symFnVia R (fun y => y) (T ʻₖ z))))
      (iff (symE (symFnVia R (fun y => y) (T ʻₖ z))) (symE ((R ❘ₖ T) ʻₖ z))))) :=
  qcomp (qimpIffTrans (qrelCdom.atUnder (qsyl (QL.t3_26 _ _) (qmemGiven R _)) ((qmapImg T̆ₖ).ext (qextMemCls z)))
    (qsyl (qviaExists R T z) (QL.t3_26 _ _))) (qsyl (qviaExists R T z) (QL.t3_27 _ _))
end Via
/-- `x ∈ R''D'S . ≡ . x ∈ R̆̆''ᗡ'S̆` under H, D'S being the description and ᗡ'S̆ the class, if H implies that a
    predicative function gives S. -/
theorem qimgDomConv [Reducibility S] {H : QF V} (R : Sym V (.rel k l)) (T : Sym V (.rel l m))
    (gT : QThm S (imp H (symGiven T))) (x : Sym V k) :
    QThm S (imp H (iff (symDesc (𝐃ₖ ʻₖ T) fun γ => x ∈ₖ R ʻʻₖ γ) (x ∈ₖ R̆ₖ̆ₖ ʻʻₖ symCdomCls T̆ₖ))) :=
  qimpIffTransR (qrelDom.atUnder gT ((qmapImg R).ext (qextMemCls x))) (QThm.mp (qsymEqTrans
    ((qmapImg R).put (qsym33_21 T)) (qsymEqSymm (qimgConvTwice R _))) (qextMemCls x _ _))
section Via2
variable (R : Sym V (.rel k l)) (T : Sym V (.rel l m))
/-- ✱72·211 `⊢ :. R, S ∈ Cls → 1 . ⊃ : x ∈ R''D'S . ≡ . E!S̆'R̆'x . ≡ . E!(S̆ | R̆)'x`. ✱72·21 for S̆ and R̆; D'S is
    ᗡ'S̆ (✱33·21). -/
theorem q72_211 [Reducibility S] (x : Sym V k) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (QF.and
      (iff (symDesc (𝐃ₖ ʻₖ T) fun γ => x ∈ₖ R ʻʻₖ γ) (symE (symFnVia T̆ₖ (fun y => y) (R̆ₖ ʻₖ x))))
      (iff (symE (symFnVia T̆ₖ (fun y => y) (R̆ₖ ʻₖ x))) (symE ((T̆ₖ ❘ₖ R̆ₖ) ʻₖ x))))) :=
  have h := qsyl (qsyl (QL.t3_22 _ _) (qandMono (qconvMany T) (qconvMany R))) (qviaExists T̆ₖ R̆ₖ x)
  qcomp (qimpIffTrans (qimgDomConv R T (qsyl (QL.t3_27 _ _) (qmemGiven T _)) x) (qsyl h (QL.t3_26 _ _)))
    (qsyl h (QL.t3_27 _ _))
/-- `S ∈ 1 → Cls . ⊃ : E!(R | S)'z . ≡ . R'S'z = (R | S)'z`, for any R and z. -/
theorem qviaSame [Reducibility S] (z : Sym V m) : QThm S (imp (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (symE ((R ❘ₖ T) ʻₖ z))
    (symDesc (symFnVia R (fun y => y) (T ʻₖ z)) fun u => symDesc ((R ❘ₖ T) ʻₖ z) fun v => u =ₖ v))) :=
  qimpIffSymm (qimpIffTransR (qviaProd R T z _) (qdescSameEq fun _ => QL.t4_2 _))
/-- ✱72·22 `⊢ : R, S ∈ 1 → Cls . z ∈ S̆''ᗡ'R . ⊃ . R'S'z = (R | S)'z`. E!(R | S)'z by ✱72·21, where PM takes E!R'S'z
    from it; the identity is then had from ✱71·7 (`qviaSame`), where PM has ✱34·41. -/
theorem q72_22 [Reducibility S] (z : Sym V m) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (ᗡₖ ʻₖ R) fun γ => z ∈ₖ T̆ₖ ʻʻₖ γ))
      (symDesc (symFnVia R (fun y => y) (T ʻₖ z)) fun u => symDesc ((R ❘ₖ T) ʻₖ z) fun v => u =ₖ v)) :=
  have h := qsyl (QL.t3_26 _ (symDesc (ᗡₖ ʻₖ R) fun γ => z ∈ₖ T̆ₖ ʻʻₖ γ)) (q72_21 R T z)
  qmpIff (qmpIff (qmpIff (QL.t3_27 _ _) (qsyl h (QL.t3_26 _ _))) (qsyl h (QL.t3_27 _ _)))
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qviaSame R T z)))
/-- ✱72·221 `⊢ : R, S ∈ Cls → 1 . x ∈ R''D'S . ⊃ . S̆'R̆'x = (S̆ | R̆)'x`. The lines of ✱72·22 for S̆ and R̆, with
    ✱72·211. -/
theorem q72_221 [Reducibility S] (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (symDesc (𝐃ₖ ʻₖ T) fun γ => x ∈ₖ R ʻʻₖ γ))
      (symDesc (symFnVia T̆ₖ (fun y => y) (R̆ₖ ʻₖ x)) fun u => symDesc ((T̆ₖ ❘ₖ R̆ₖ) ʻₖ x) fun v => u =ₖ v)) :=
  have h := qsyl (QL.t3_26 _ (symDesc (𝐃ₖ ʻₖ T) fun γ => x ∈ₖ R ʻʻₖ γ)) (q72_211 R T x)
  qmpIff (qmpIff (qmpIff (QL.t3_27 _ _) (qsyl h (QL.t3_26 _ _))) (qsyl h (QL.t3_27 _ _)))
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (qconvMany R) (qviaSame T̆ₖ R̆ₖ x))))
/-- ✱72·23 `⊢ : R, S ∈ 1 → Cls . ⊃ . R''S''γ = x̂{(∃z) . z ∈ γ . x = R'S'z}`. The print has R'S'γ for R'S'z, and in
    the Dem. (R | S)'γ and R'S'γ for (R | S)'z and R'S'z. With γ there, the apparent variable z would stand in z ∈ γ
    alone, and S would relate things both to the class γ and to its members, which the theory of types forbids. The
    statement is corrected here. PM's lines, with ✱37·1 and ✱72·2 for ✱71·25·4 and ✱72·2. -/
theorem q72_23 [Reducibility S] (γ : Sym V (.cls m)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (R ʻʻₖ T ʻʻₖ γ =ₖ fun x => symEx fun z =>
      QF.and (z ∈ₖ γ) (symDesc (symFnVia R (fun y => y) (T ʻₖ z)) fun u => x =ₖ u))) :=
  qsymEqMemH (qsymExtImg _ _) fun φ => qimpIffTransL (qiffTrans (QThm.mp (qsymEqSymm (qsym37_33 R T γ))
      (qextMemCls (Arg.app k φ) _ _)) (qsym37_1 _ γ _)) (Kind.qimpEx fun θ =>
    qsyl (qimpIffSymm (qsyl (q72_2 R T (Arg.app k φ) (Arg.app m θ)) (QL.t3_26 _ _))) (qandCongrRImp _ _ _))
end Via2
/-- `R ∈ 1 → Cls . ⊃ :. xRy . ⊃ : ψ(R'y) . ≡ . ψx`, for any x and y and an extensional ψ. -/
theorem qoneAt [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) {ψ : Sym V k → QF V}
    (hψ : Kind.Ext S (Arg.el k) ψ) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (imp (symHolds x R y) (iff (symDesc (R ʻₖ y) ψ) (ψ x)))) :=
  qimpImpTransR (qsyl (q71_36 R x y) (QL.t3_27 _ _)) (qdescWhere _ hψ x)
section Inverse
variable {H : QF V} {A : Sym V (.rel k l)} {B : Sym V (.rel l k)} {D : Sym V (.cls k)}
/-- If A | B = I ↾ D under H, then `x(A | B)z . ≡ . x = z . z ∈ D` under H, for any x and z. -/
theorem qidentAt [Reducibility S] (hP : QThm S (imp H (A ❘ₖ B =ₖ 𝐈ₖ ↾ₖ D))) (x z : Sym V k) :
    QThm S (imp H (iff (symHolds x (A ❘ₖ B) z) (QF.and (x =ₖ z) (z ∈ₖ D)))) :=
  qimpIffTransR (qsyl hP (qextHoldsAny x z _ _)) (qiffTrans (qsym35_101 𝐈ₖ D x z) (qandCongrL _ (q50_1 x z)))
/-- `x ∈ D . ≡ . x = A'B'x` under H, from A, B ∈ 1 → Cls and A | B = I ↾ D under H, for any x: ✱72·24, with A for R, B
    for R̆ and D for D'R. -/
theorem qbackAt [Reducibility S] (hA : QThm S (imp H (A ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) (hB : QThm S (imp H (B ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (hP : QThm S (imp H (A ❘ₖ B =ₖ 𝐈ₖ ↾ₖ D))) (x : Sym V k) : QThm S (imp H (iff (x ∈ₖ D)
      (symDesc (symFnVia A (fun y => y) (B ʻₖ x)) fun u => x =ₖ u))) :=
  qimpIffSymm (qimpIffTransR (qimpIffTrans (qsyl (qsyl (qcomp hA hB) (q72_2 A B x x)) (QL.t3_26 _ _))
      (qidentAt hP x x))
    (qiffI (QL.t3_27 _ _) (qcomp (qreflUnder (qmemGiven x D)) (QL.t2_08 _))))
/-- `φ(A'B'z) . ≡ . z ∈ D . φz` under H, from A, B ∈ 1 → Cls and A | B = I ↾ D under H, for an extensional φ and any
    z: PM's line (2) of ✱72·242. -/
theorem qbackFn [Reducibility S] (hA : QThm S (imp H (A ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) (hB : QThm S (imp H (B ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (hP : QThm S (imp H (A ❘ₖ B =ₖ 𝐈ₖ ↾ₖ D))) {φ : Sym V k → QF V} (hφ : Kind.Ext S (Arg.el k) φ) (z : Sym V k) :
    QThm S (imp H (iff (symDesc (symFnVia A (fun y => y) (B ʻₖ z)) φ) (QF.and (z ∈ₖ D) (φ z)))) :=
  qimpIffTrans (qimpIffTrans (qsyl hB (qviaProd A B z φ)) (qsyl (qsyl (qcomp hA hB) (q71_25 A B)) (qoneSome _ z φ)))
    (qimpIffTransR (Kind.qimpEx fun θ => qsyl (qidentAt hP (Arg.app k θ) z) (QL.t4_36 _ _ _))
      (qiffTrans (q10_11_281 fun _ => QL.t4_32 _ _ _) (qiffOfBoth (r := symGiven z)
        (qsyl (q10_5 _ _) (qsyl (QL.t3_27 _ _) (QThm.mp (q10_11 fun _ => qsyl (QL.t3_26 _ _) (qmemGiven z D))
          (qiffMp (q10_23 _ _))))) (qsyl (QL.t3_26 _ _) (qmemGiven z D))
        (qsym13_195Under (Kind.ext_and (Kind.ext_const _) hφ) (QL.t2_08 _)))))
end Inverse
section OneOne
variable (R : Sym V (.rel k l))
/-- ✱71·19 from left to right, with the class that D'R is: `R ∈ 1 → Cls . ⊃ . R | R̆ = I ↾ D'R`, for any R, -/
theorem qprodDom [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ❘ₖ R̆ₖ =ₖ 𝐈ₖ ↾ₖ symDomCls R)) :=
  qsyl (qiffMp (q71_19 R)) (qrelDom.imp R (qextProdIdent _))
/-- and ✱71·191 likewise: `R ∈ Cls → 1 . ⊃ . R̆ | R = I ↾ ᗡ'R`, for any R. -/
theorem qprodCdom [Reducibility S] : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R̆ₖ ❘ₖ R =ₖ 𝐈ₖ ↾ₖ symCdomCls R)) :=
  qsyl (qiffMp (q71_191 R)) (qrelCdom.imp R (qextProdIdent _))
/-- `R ∈ 1 → 1 . ⊃ . R̆ ∈ 1 → Cls`, for any R. -/
theorem qoneConvL [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qsyl (qoneR (QL.t2_08 _))
    (qconvMany R)
/-- ✱72·24 `⊢ :. R ∈ 1 → 1 . ⊃ : x ∈ D'R . ≡ . x = R'R̆'x`. PM's lines, with ✱72·2 for ✱72·202, since R and R̆ are in
    1 → Cls, and ✱71·19 for ✱71·192 (`qbackAt`). -/
theorem q72_24 [Reducibility S] (x : Sym V k) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ)
    (symDesc (symFnVia R (fun y => y) (R̆ₖ ʻₖ x)) fun u => x =ₖ u))) :=
  qimpIffTransL (qinDom R x) (qbackAt (qoneL (QL.t2_08 _)) (qoneConvL R) (qsyl (qoneL (QL.t2_08 _)) (qprodDom R)) x)
/-- ✱72·241 `⊢ :. R ∈ 1 → 1 . ⊃ : y ∈ ᗡ'R . ≡ . y = R̆'R'y`. The lines of ✱72·24 for R̆ and R, with ✱71·191
    (`qbackAt`). -/
theorem q72_241 [Reducibility S] (y : Sym V l) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ)
    (symDesc (symFnVia R̆ₖ (fun x => x) (R ʻₖ y)) fun u => y =ₖ u))) :=
  qimpIffTransL (qinCdom R y) (qbackAt (qoneConvL R) (qoneL (QL.t2_08 _)) (qsyl (qoneR (QL.t2_08 _)) (qprodCdom R)) y)
/-- ✱72·242 `⊢ :. R ∈ 1 → 1 . ⊃ : φ(R'R̆'z) . ≡ . z ∈ D'R . φz : φ(R̆'R'z) . ≡ . z ∈ ᗡ'R . φz`. PM's lines from line
    (2) on, for R and then for R̆; `φ(R'R̆'z) . ≡ . (∃x) . x(R | R̆)z . φx` is had from ✱71·7·25·33 (`qbackFn`), where
    PM has ✱30·501·51 and ✱72·2. The print has one z and one φ for both parts, which makes R a relation between things
    of one type. Lean has w and ψ in the second part; the printed formula is the case in which they are z and φ. φ and
    ψ have the premise that identical things have equivalent φ, and equivalent ψ, which PM does not print
    (`not_qthm_star72_242_without_ext_φ`, `not_qthm_star72_242_without_ext_ψ`). -/
theorem q72_242 [Reducibility S] {φ : Sym V k → QF V} (hφ : Kind.Ext S (Arg.el k) φ) {ψ : Sym V l → QF V}
    (hψ : Kind.Ext S (Arg.el l) ψ) (z : Sym V k) (w : Sym V l) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and
      (iff (symDesc (symFnVia R (fun y => y) (R̆ₖ ʻₖ z)) φ) (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => z ∈ₖ γ) (φ z)))
      (iff (symDesc (symFnVia R̆ₖ (fun x => x) (R ʻₖ w)) ψ) (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => w ∈ₖ γ) (ψ w))))) :=
  qcomp (qimpIffTransR (qbackFn (qoneL (QL.t2_08 _)) (qoneConvL R) (qsyl (qoneL (QL.t2_08 _)) (qprodDom R)) hφ z)
      (qandCongrL _ (qiffSymm (qinDom R z))))
    (qimpIffTransR (qbackFn (qoneConvL R) (qoneL (QL.t2_08 _)) (qsyl (qoneR (QL.t2_08 _)) (qprodCdom R)) hψ w)
      (qandCongrL _ (qiffSymm (qinCdom R w))))
end OneOne
/-- ✱72·243 from left to right under A, B ∈ 1 → Cls, for A in the place of R and B in that of R̆, if wBz and zAw agree
    at every value of the apparent variables, and so do Fz and (∃w) . zAw, and Ew and (∃z) . zAw. Here ψ is
    extensional, and φ any function. -/
theorem qcarryOver [Reducibility S] {A : Sym V (.rel k l)} {B : Sym V (.rel l k)}
    (hB : ∀ φ θ, QThm S (iff (symHolds (Arg.app l θ) B (Arg.app k φ)) (symHolds (Arg.app k φ) A (Arg.app l θ))))
    {F : Sym V k → QF V} {E : Sym V l → QF V}
    (hF : ∀ φ, QThm S (iff (F (Arg.app k φ)) (symEx fun w => symHolds (Arg.app k φ) A w)))
    (hE : ∀ θ, QThm S (iff (E (Arg.app l θ)) (symEx fun z => symHolds z A (Arg.app l θ))))
    (φ : Sym V k → QF V) {ψ : Sym V l → QF V} (hψ : Kind.Ext S (Arg.el l) ψ) :
    QThm S (imp (QF.and (A ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (B ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (imp
      (symAll fun z => iff (QF.and (F z) (φ z)) (symDesc (B ʻₖ z) ψ))
      (symAll fun w => iff (symDesc (A ʻₖ w) φ) (QF.and (E w) (ψ w))))) :=
  QThm.mp (q10_11_21 fun η => qimpIffTrans (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qoneSome A _ φ)))
    (qimpIffTransR (Kind.qimpEx fun ξ =>
      let z := Arg.app (V := V) k ξ
      let w := Arg.app (V := V) l η
      have at1 : QThm S (imp (QF.and (QF.and (A ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (B ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
          (symAll fun z => iff (QF.and (F z) (φ z)) (symDesc (B ʻₖ z) ψ)))
          (imp (symHolds z A w) (iff (φ z) (ψ w)))) :=
        QThm.mp (qimpIffTrans (qimpIffTransR (qsyl (qsyl (QL.t3_27 _ _) (qsyl (q10_24 (fun w =>
            symHolds z A (Arg.app l w)) η) (qiffMpr (hF ξ)))) (QL.t4_73 (φ z) _)) (QL.t4_3 _ _))
          (qimpIffTrans (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (q10_1 _ ξ)))
            (qimpMpH (qsyl (QL.t3_27 _ _) (qiffMpr (hB ξ η))) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
              (qsyl (QL.t3_27 _ _) (qoneAt B w z hψ))))))) (QL.t3_3 _ _ _)
      qsyl at1 (qiffMp (QL.t5_32 _ _ _)))
      (qiffTrans (qex_and_perm _ _) (qandCongrL _ (qiffSymm (hE η)))))) (QL.t3_3 _ _ _)
section OneOne2
variable (R : Sym V (.rel k l))
/-- ✱72·243 `⊢ :: R ∈ 1 → 1 . ⊃ :. z ∈ D'R . φz . ≡_z . ψ(R̆'z) : ≡ : φ(R'w) . ≡_w . w ∈ ᗡ'R . ψw`. PM's Dem. goes by
    ✱72·242. Here the implication from left to right is had at each w from `φ(R'w) . ≡ . (∃z) . zRw . φz` (✱71·33):
    where zRw, z ∈ D'R and R̆'z = w, so that φz and ψw are equivalent (`qcarryOver`). The other implication is the
    same for R̆, as in PM. φ and ψ need not take arguments of one type. In line (2) of its Dem. the print has ψ(R'w)
    for φ(R'w), and with ψ the line does not hold for every φ and ψ (`check_star72_243_line_2`). φ and ψ have the premise that identical things
    have equivalent φ, and equivalent ψ, which PM does not print (`not_qthm_star72_243_without_ext_φ`,
    `not_qthm_star72_243_without_ext_ψ`). -/
theorem q72_243 [Reducibility S] {φ : Sym V k → QF V} (hφ : Kind.Ext S (Arg.el k) φ) {ψ : Sym V l → QF V}
    (hψ : Kind.Ext S (Arg.el l) ψ) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff
      (symAll fun z => iff (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => z ∈ₖ γ) (φ z)) (symDesc (R̆ₖ ʻₖ z) ψ))
      (symAll fun w => iff (symDesc (R ʻₖ w) φ) (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => w ∈ₖ γ) (ψ w))))) :=
  have c := fun φ θ => qsym31_11 (S := S) R (Arg.app k φ) (Arg.app l θ)
  have d := fun φ => qiffTrans (qinDom (S := S) R (Arg.app k φ)) (qsym33_13 R _)
  have e := fun θ => qiffTrans (qinCdom (S := S) R (Arg.app l θ)) (qsym33_131 R _)
  qiffUnder (qsyl (qcomp (qoneL (QL.t2_08 _)) (qoneConvL R)) (qcarryOver c d e φ hψ))
    (qimpImpTrans (qimpImpTrans (qput (q10_11_27 fun _ => qiffMp (QL.t4_21 _ _)))
      (qsyl (qcomp (qoneConvL R) (qoneL (QL.t2_08 _))) (qcarryOver (F := fun w => symDesc (ᗡₖ ʻₖ R) fun γ => w ∈ₖ γ)
        (E := fun z => symDesc (𝐃ₖ ʻₖ R) fun γ => z ∈ₖ γ) (fun φ θ => qiffSymm (c θ φ))
        (fun θ => qiffTrans (e θ) (q10_11_281 fun φ => qiffSymm (c φ θ)))
        (fun φ => qiffTrans (d φ) (q10_11_281 fun θ => qiffSymm (c φ θ))) ψ hφ)))
      (qput (q10_11_27 fun _ => qiffMp (QL.t4_21 _ _))))
/-- ✱72·25 `⊢ :. R ∈ 1 → 1 : (y) . E!R'y : ⊃ . (y) . y = R̆'R'y`. PM's lines at each y, with ✱33·43 for ✱71·165. -/
theorem q72_25 [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symAll fun y => symE (R ʻₖ y)))
    (symAll fun y => symDesc (symFnVia R̆ₖ (fun x => x) (R ʻₖ y)) fun u => y =ₖ u)) :=
  q10_11_21 fun θ => qmpIff (qsyl (qsyl (QL.t3_27 _ _) (q10_1 _ θ)) (qsyl (qsym33_43 R _) (qiffMpr (qinCdom R _))))
    (qsyl (QL.t3_26 _ _) (q72_241 R (Arg.app l θ)))
end OneOne2
/-- ✱72·26 `⊢ : (y) . E!R'y . ⊃ . R = (∈ | R)⃗`. PM's lines taken at a value y, with w for R'y: w = s'ι'w (✱53·02),
    ι'w = R⃗'y (`qunitReferents`, the second link of ✱53·31), s'R⃗'y = ∈''R⃗'y (✱62·3, for ✱62·32) and ∈''R⃗'y = (∈ |
    R)⃗'y (✱37·3, for ✱37·31). ✱34·42 is not needed on this way. -/
theorem q72_26 [Reducibility S] (R : Sym V (.rel (.cls k) l)) :
    QThm S (imp (symAll fun y => symE (R ʻₖ y)) (R =ₖ (ϵₖ ❘ₖ R)⃗ₖ)) :=
  qrelEqUnder (qgivenAll R fun _ θ => qsyl (q10_1 _ θ) (qvalueGivenRel R _)) (qput (qkfunReferents _).given)
    fun φ θ =>
      let y := Arg.app (V := V) l θ
      have hK := Arg.isKind (S := S) (V := V) (.cls k)
      qsyl (q10_1 _ θ) (QThm.mp (q10_11 fun η =>
        let w := Arg.app (V := V) (.cls k) η
        -- w = s'ι'w = s'R⃗'y = ε''R⃗'y = the class of (ε | R)⃗'y
        have e : QThm S (imp (symAll fun α => iff (symHolds α R y) (α =ₖ w)) (w =ₖ symRefCls (ϵₖ ❘ₖ R) y)) :=
          qeqTransUnder (qput (qsymEqSymm (qsumUnit (hK.red_p η)))) (qeqTransUnder
            (qsyl (qunitReferents R y η) (qsumCongr _ _)) (qput (qsymEqTrans (qsymEqSymm (q62_3 _))
              (qsymEqSymm (qsym37_3 ϵₖ R y)))))
        qimpIffTrans (q10_1 _ φ) (qimpIffTransR (qsyl e (hK.congrR _ _ (Arg.app (.cls k) φ)))
          (qiffSymm ((qrelReferents (ϵₖ ❘ₖ R)).2 φ θ)))) (qiffMp (q10_23 _ _)))
/-- ✱72·27 `⊢ . D = (∈ | D)⃗ . ᗡ = (∈ | ᗡ)⃗` [✱72·26 . ✱33·12·121] The hint. -/
theorem q72_27 [Reducibility S] : QThm S (QF.and
    ((𝐃ₖ : Sym V (.rel (.cls k) (.rel k l))) =ₖ (ϵₖ ❘ₖ 𝐃ₖ)⃗ₖ)
        ((ᗡₖ : Sym V (.rel (.cls l) (.rel k l))) =ₖ (ϵₖ ❘ₖ ᗡₖ)⃗ₖ)) :=
  have g := (Arg.isKind (S := S) (V := V) (.rel k l)).red_p
  qandI (QThm.mp (q10_11 fun θ => (qrelDom.is (g θ)).exists1) (q72_26 𝐃ₖ))
    (QThm.mp (q10_11 fun θ => (qrelCdom.is (g θ)).exists1) (q72_26 ᗡₖ))
/-! ## ✱72·3 to ✱72·323: products and sums of classes of relations -/
section Families
variable (lam : Sym V (.cls (.rel k l)))
/-- `∃!λ ∩ κ . ⊃ . ṗ'λ ∈ κ`, if `R ∈ κ . ṗ'λ ⪽ R . ⊃ . ṗ'λ ∈ κ` is proved at every value of the apparent variable R:
    PM's lines of ✱72·3. -/
theorem qproductIn [Reducibility S] (κ : Sym V (.cls (.rel k l)))
    (h : ∀ φ, QThm S (imp (QF.and (Arg.app _ φ ∈ₖ κ) (ṗʻlam ⪽ₖ Arg.app _ φ)) (ṗʻlam ∈ₖ κ))) :
    QThm S (imp (∃!ₖ lam ∩ₖ κ) (ṗʻlam ∈ₖ κ)) :=
  QThm.mp (q10_11 fun φ => qsyl (qsyl (qsyl (qiffMp (qsym22_33 lam κ _)) (QL.t3_22 _ _))
    (qandR (q41_12 lam (Arg.app _ φ)))) (h φ)) (qiffMp (q10_23 _ _))
/-- ✱72·3 `⊢ : ∃!λ ∩ (1 → Cls) . ⊃ . ṗ'λ ∈ 1 → Cls`. PM's Dem. (`qproductIn`). -/
theorem q72_3 [Reducibility S] : QThm S (imp (∃!ₖ lam ∩ₖ (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (ṗʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qproductIn lam _ fun _ => q71_22 _ (qgivenRProduct lam)
/-- ✱72·301 `⊢ : ∃!λ ∩ (Cls → 1) . ⊃ . ṗ'λ ∈ Cls → 1`. The lines of ✱72·3, with ✱71·221 for ✱71·22. -/
theorem q72_301 [Reducibility S] : QThm S (imp (∃!ₖ lam ∩ₖ (𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (ṗʻlam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qproductIn lam _ fun _ => q71_221 _ (qgivenRProduct lam)
/-- ✱72·302 `⊢ : ∃!λ ∩ (1 → 1) . ⊃ . ṗ'λ ∈ 1 → 1`. The lines of ✱72·3, with ✱71·222 for ✱71·22. -/
theorem q72_302 [Reducibility S] : QThm S (imp (∃!ₖ lam ∩ₖ (𝟏ₖ ⟶ₖ 𝟏ₖ)) (ṗʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qproductIn lam _ fun _ => q71_222 _ (qgivenRProduct lam)
/-- ✱72·303 `⊢ : ∃!λ ∩ (1 → Cls) . ∃!λ ∩ (Cls → 1) . ⊃ . ṗ'λ ∈ 1 → 1` [✱72·3·301] The hint, with ✱71·103 (`qoneBoth`).
    -/
theorem q72_303 [Reducibility S] : QThm S (imp (QF.and (∃!ₖ lam ∩ₖ (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (∃!ₖ lam ∩ₖ (𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (ṗʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qoneBoth (qsyl (QL.t3_26 _ _) (q72_3 lam)) (qsyl (QL.t3_27 _ _) (q72_301 lam))
/-- `ṡ'λ ∈ κ . ⊃ . λ ⊂ κ`, if `ṡ'λ ∈ κ . P ⪽ ṡ'λ . ⊃ . P ∈ κ` is proved at every value of the apparent variable P:
    PM's lines of ✱72·31. -/
theorem qsumIn [Reducibility S] (κ : Sym V (.cls (.rel k l)))
    (h : ∀ φ, QThm S (imp (QF.and (ṡʻlam ∈ₖ κ) (Arg.app _ φ ⪽ₖ ṡʻlam)) (Arg.app _ φ ∈ₖ κ))) :
    QThm S (imp (ṡʻlam ∈ₖ κ) (lam ⊂ₖ κ)) :=
  q10_11_21 fun φ => QThm.mp (qsyl (qandR (q41_13 lam (Arg.app _ φ))) (h φ)) (QL.t3_3 _ _ _)
/-- ✱72·31 `⊢ : ṡ'λ ∈ 1 → Cls . ⊃ . λ ⊂ 1 → Cls`. PM's Dem. (`qsumIn`). -/
theorem q72_31 [Reducibility S] : QThm S (imp (ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qsumIn lam _ fun _ => q71_22 _ ((Arg.isKind _).red_p _)
/-- ✱72·311 `⊢ : ṡ'λ ∈ Cls → 1 . ⊃ . λ ⊂ Cls → 1`. The lines of ✱72·31, with ✱71·221 for ✱71·22. -/
theorem q72_311 [Reducibility S] : QThm S (imp (ṡʻlam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (lam ⊂ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qsumIn lam _ fun _ => q71_221 _ ((Arg.isKind _).red_p _)
/-- ✱72·312 `⊢ : ṡ'λ ∈ 1 → 1 . ⊃ . λ ⊂ 1 → 1`. The lines of ✱72·31, with ✱71·222 for ✱71·22. -/
theorem q72_312 [Reducibility S] : QThm S (imp (ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qsumIn lam _ fun _ => q71_222 _ ((Arg.isKind _).red_p _)
/-- The second condition of ✱72·32: `P, Q ∈ λ . ∃!A'P ∩ A'Q . ⊃_{P,Q} . P = Q`, for any relation A in the place of ᗡ.
    -/
@[reducible] def QF.symApart (A : Sym V (.rel (.cls m) (.rel k l))) (lam : Sym V (.cls (.rel k l))) : QF V :=
  symAll fun P => symAll fun Q => imp (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ lam))
    (symDesc (A ʻₖ P) fun γ => symDesc (A ʻₖ Q) fun δ => ∃!ₖ γ ∩ₖ δ)) (P =ₖ Q)
/-- The lines of ✱72·32. Under λ ⊂ κ and `P, Q ∈ λ . ∃!A'P ∩ A'Q . ⊃_{P,Q} . P = Q`, for a relation A that belongs to
    F, `a(ṡ'λ)b . c(ṡ'λ)d` implies g, if aPb implies e ∈ FP, cPd implies e ∈ FP, and `P ∈ κ . aPb . cPd` implies g, at
    every value of the apparent variable P. Here e, the z of ✱72·32, is a value of an apparent variable. -/
theorem qsumPairs [Reducibility S] {A : Sym V (.rel (.cls m) (.rel k l))} {F : Sym V (.rel k l) → Sym V (.cls m)}
    (hA : KRel S A F) {κ : Sym V (.cls (.rel k l))} {a c : Sym V k} {b d : Sym V l} {e : V m.ty} {g : QF V}
    (h1 : ∀ φ, QThm S (imp (symHolds a (Arg.app _ φ) b) (Arg.app m e ∈ₖ F (Arg.app _ φ))))
    (h2 : ∀ φ, QThm S (imp (symHolds c (Arg.app _ φ) d) (Arg.app m e ∈ₖ F (Arg.app _ φ))))
    (h : ∀ φ, QThm S (imp (QF.and (Arg.app _ φ ∈ₖ κ)
        (QF.and (symHolds a (Arg.app _ φ) b) (symHolds c (Arg.app _ φ) d)))
      g)) :
    QThm S (imp (QF.and (lam ⊂ₖ κ) (symApart A lam))
      (imp (QF.and (symHolds a (ṡʻlam) b) (symHolds c (ṡʻlam) d)) g)) :=
  have gk := (Arg.isKind (S := S) (V := V) (.rel k l)).red_p
  qimpImpTrans (qput (qsyl (qandMono (qiffMp (q41_11 lam a b)) (qiffMp (q41_11 lam c d))) (qiffMpr (q11_54 _ _))))
    (qsyl (q10_11_21 fun φ => q10_11_21 fun θ =>
      let P := Arg.app (V := V) (.rel k l) φ
      let Q := Arg.app (V := V) (.rel k l) θ
      let K := QF.and (QF.and (lam ⊂ₖ κ) (symApart A lam))
        (QF.and (QF.and (P ∈ₖ lam) (symHolds a P b)) (QF.and (Q ∈ₖ lam) (symHolds c Q d)))
      have pl : QThm S (imp K (P ∈ₖ lam)) := qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
      have pa : QThm S (imp K (symHolds a P b)) := qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
      have ql : QThm S (imp K (Q ∈ₖ lam)) := qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      have qc : QThm S (imp K (symHolds c Q d)) := qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      have meet : QThm S (imp K (symDesc (A ʻₖ P) fun γ => symDesc (A ʻₖ Q) fun δ => ∃!ₖ γ ∩ₖ δ)) :=
        qsyl (qsyl (qsyl (qcomp (qsyl pa (h1 φ)) (qsyl qc (h2 θ))) (qiffMpr (qsym22_33 _ _ _)))
          (q10_24 (fun η => Arg.app m η ∈ₖ F P ∩ₖ F Q) e)) (qiffMpr ((hA.is (gk φ)).at2 (hA.is (gk θ))
            (fun δ => (qmapInterL δ).ext qextNonempty) qextNonemptyInter))
      have eq : QThm S (imp K (P =ₖ Q)) := qimpMpH (qcomp (qcomp pl ql) meet)
        (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsyl (q10_1 _ φ) (q10_1 _ θ))))
      have pc : QThm S (imp K (symHolds c P d)) := qmprIff qc (qsyl eq (qextHoldsAny c d _ _))
      QThm.mp (qsyl (qcomp (qimpMpH pl (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (q10_1 _ φ)))) (qcomp pa pc)) (h φ))
        (QL.t3_3 _ _ _)) (qiffMp (q11_35 _ _)))
/-- ✱72·32 `⊢ :. λ ⊂ 1 → Cls : P, Q ∈ λ . ∃!ᗡ'P ∩ ᗡ'Q . ⊃_{P,Q} . P = Q : ⊃ . ṡ'λ ∈ 1 → Cls`. PM's Dem.; its line (1)
    and the first links of line (2) are `qsumPairs`. -/
theorem q72_32 [Reducibility S] : QThm S (imp (QF.and (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symAll fun P => symAll fun Q =>
      imp (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ lam)) (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => ∃!ₖ γ ∩ₖ δ))
        (P =ₖ Q))) (ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qmprIff (q10_11_21 fun φ => q10_11_21 fun θ => q10_11_21 fun ζ => qsumPairs lam qrelCdom (e := ζ)
    (fun _ => qsyl (qsym33_14 _ φ ζ) (QL.t3_27 _ _)) (fun _ => qsyl (qsym33_14 _ θ ζ) (QL.t3_27 _ _))
    fun _ => QThm.mp (qsyl (qoneGives (QL.t2_08 _)) (quniqAny _ _ _ _)) (QL.t3_31 _ _ _))
    (qoneUnder (qput (qgivenRSum lam)))
/-- ✱72·321 `⊢ :. λ ⊂ Cls → 1 : P, Q ∈ λ . ∃!D'P ∩ D'Q . ⊃_{P,Q} . P = Q : ⊃ . ṡ'λ ∈ Cls → 1` [Proof as in ✱72·32] So
    it is here, with ✱71·171 for ✱71·17. -/
theorem q72_321 [Reducibility S] : QThm S (imp (QF.and (lam ⊂ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symAll fun P => symAll fun Q =>
      imp (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ lam)) (symDesc (𝐃ₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => ∃!ₖ γ ∩ₖ δ))
        (P =ₖ Q))) (ṡʻlam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qmprIff (q10_11_21 fun ζ => q10_11_21 fun φ => q10_11_21 fun θ => qsumPairs lam qrelDom (e := ζ)
    (fun _ => qsyl (qsym33_14 _ ζ φ) (QL.t3_26 _ _)) (fun _ => qsyl (qsym33_14 _ ζ θ) (QL.t3_26 _ _))
    fun _ => QThm.mp (qsyl (qoneGivesR (QL.t2_08 _)) (qsyl (q10_1 _ ζ) (qsyl (q10_1 _ φ) (q10_1 _ θ))))
        (QL.t3_31 _ _ _))
    (qoneUnderR (qput (qgivenRSum lam)))
/-- `λ ⊂ 1 → 1 . ⊃ . λ ⊂ 1 → Cls . λ ⊂ Cls → 1`. -/
theorem qsubOne [Reducibility S] : QThm S (imp (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (lam ⊂ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) :=
  qcomp (q10_11_27 fun _ => QThm.mp (qoneL (QL.t2_08 _)) (QL.t2_05 _ _ _))
    (q10_11_27 fun _ => QThm.mp (qoneR (QL.t2_08 _)) (QL.t2_05 _ _ _))
/-- ✱72·322 `⊢ :. λ ⊂ 1 → 1 : P, Q ∈ λ . ∃!ᗡ'P ∩ ᗡ'Q . ⊃_{P,Q} . P = Q : P, Q ∈ λ . ∃!D'P ∩ D'Q . ⊃_{P,Q} . P = Q : ⊃
    . ṡ'λ ∈ 1 → 1` [✱72·32·321] The hint, with ✱71·103. -/
theorem q72_322 [Reducibility S] : QThm S (imp (QF.and (QF.and (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symAll fun P => symAll fun Q =>
      imp (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ lam)) (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => ∃!ₖ γ ∩ₖ δ))
        (P =ₖ Q))) (symAll fun P => symAll fun Q =>
      imp (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ lam)) (symDesc (𝐃ₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => ∃!ₖ γ ∩ₖ δ))
        (P =ₖ Q))) (ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  have a := fun {p q : QF V} => qsyl (qsyl (QL.t3_26 (QF.and (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) p) q) (QL.t3_26 _ _))
      (qsubOne (S := S) lam)
  qoneBoth (qsyl (qcomp (qsyl a (QL.t3_26 _ _)) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (q72_32 lam))
    (qsyl (qcomp (qsyl a (QL.t3_27 _ _)) (QL.t3_27 _ _)) (q72_321 lam))
end Families
/-- The condition `P, Q ∈ λ . ∃!B'P ∩ B'Q . ⊃_{P,Q} . P = Q` implies the like for A, for relations A and B that belong
    to F and E, if FP ⊂ EP at every value of the apparent variable P (✱72·323, line (2)). -/
theorem qapartMono [Reducibility S] {A B : Sym V (.rel (.cls m) (.rel k l))} {F E : Sym V (.rel k l) → Sym V (.cls m)}
    (hA : KRel S A F) (hB : KRel S B E) (h : ∀ φ, QThm S (F (Arg.app _ φ) ⊂ₖ E (Arg.app _ φ)))
    (lam : Sym V (.cls (.rel k l))) : QThm S (imp (symApart B lam) (symApart A lam)) :=
  have g := (Arg.isKind (S := S) (V := V) (.rel k l)).red_p
  q10_11_27 fun φ => q10_11_27 fun θ => QThm.mp (qandR (qsyl (qiffMp ((hA.is (g φ)).at2 (hA.is (g θ))
      (fun δ => (qmapInterL δ).ext qextNonempty) qextNonemptyInter)) (qsyl (q10_11_28 fun ξ =>
        qsyl (qiffMp (qsym22_33 _ _ _)) (qsyl (qandMono (QThm.mp (h φ) (q10_1 _ ξ)) (QThm.mp (h θ) (q10_1 _ ξ)))
          (qiffMpr (qsym22_33 _ _ _)))) (qiffMpr ((hB.is (g φ)).at2 (hB.is (g θ))
      (fun δ => (qmapInterL δ).ext qextNonempty) qextNonemptyInter))))) (QL.t2_06 _ _ _)
/-- ✱72·323 `⊢ :. λ ⊂ 1 → 1 : P, Q ∈ λ . ∃!C'P ∩ C'Q . ⊃_{P,Q} . P = Q : ⊃ . ṡ'λ ∈ 1 → 1`. PM's Dem.; `∃!ᗡ'P ∩ ᗡ'Q . ⊃
    . ∃!C'P ∩ C'Q` is had from ✱33·161 for a common member (`qapartMono`), without ✱22·49 and ✱24·58. Here P and Q
    relate things of one type, because of C'P. -/
theorem q72_323 [Reducibility S] (lam : Sym V (.cls (.rel k k))) : QThm S (imp (QF.and (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (symAll fun P => symAll fun Q => imp (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ lam))
        (symDesc (𝐂ₖ ʻₖ P) fun γ => symDesc (𝐂ₖ ʻₖ Q) fun δ => ∃!ₖ γ ∩ₖ δ)) (P =ₖ Q))) (ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  have sub := fun φ => qsym33_161 (S := S) (Arg.app (V := V) (.rel k k) φ)
  qsyl (qcomp (qandR (qapartMono qrelCdom qrelField (fun φ => QThm.mp (sub φ) (QL.t3_27 _ _)) lam))
    (qsyl (QL.t3_27 _ _) (qapartMono qrelDom qrelField (fun φ => QThm.mp (sub φ) (QL.t3_26 _ _)) lam))) (q72_322 lam)

/-! ## ✱72·34 to ✱72·57: R''α and R̆''α -/
section ImgOf
variable {H : QF V} {U : Sym V (.rel j m)} {A : Sym V (.rel m j)}
  (h : ∀ φ γ, QThm S (imp H (iff (Arg.app j φ ∈ₖ U ʻʻₖ γ) (symDesc (A ʻₖ Arg.app j φ) fun x => x ∈ₖ γ))))
include h
/-- The lines of ✱72·34: `p'U'''κ = U''p'κ` under H and ∃!κ, if H implies that y ∈ U''γ and A'y ∈ γ agree for every γ,
    at every value of the apparent variable y. In ✱72·34 U is R̆ and A is R; in ✱72·341 U is R and A is R̆. -/
theorem qproductImg [Reducibility S] (κ : Sym V (.cls (.cls m))) :
    QThm S (imp (QF.and H (∃!ₖ κ)) (pʻU ʻʻʻₖ κ =ₖ U ʻʻₖ pʻκ)) :=
  qsymEqH (qgivenProduct _) (qsymGivenImg _ _) fun φ =>
    let y := Arg.app (V := V) j φ
    let L := symAll fun β => imp (β ∈ₖ κ) (symDesc (A ʻₖ y) fun x => x ∈ₖ β)
    let F := fun η => imp (Arg.app (.cls m) η ∈ₖ κ) (symDesc (A ʻₖ y) fun x => x ∈ₖ Arg.app (.cls m) η)
    -- (3): E!A'y
    have three : QThm S (imp (QF.and (∃!ₖ κ) L) (symE (A ʻₖ y))) := qsyl (QL.t3_22 _ _) (qexR fun η =>
      qsyl (qimpMpH (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (q10_1 F η))) (Kind.descE _))
    have fwd : QThm S (imp (QF.and (∃!ₖ κ) L) (symDesc (A ʻₖ y) fun x => x ∈ₖ pʻκ)) :=
      qEOut three fun θ => qmprIff (qmprIff (q10_11_21 fun η => qimpImpTrans
          (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
          (q10_1 F η)) (qsyl (QL.t3_27 _ _) (qsyl ((Arg.isKind m).descUnder (qextMem _) θ) (QL.t3_26 _ _))))
        (qput (qproductAt κ θ))) (qsyl (QL.t3_27 _ _) ((Arg.isKind m).descUnder (qextMem _) θ))
    have back : QThm S (imp (symDesc (A ʻₖ y) fun x => x ∈ₖ pʻκ) L) := q10_11_21 fun η =>
      QThm.mp (qdescMonoH _ fun ξ => QThm.mp (qsyl (qiffMp (qproductAt κ ξ)) (q10_1 _ η)) (QL.t2_04 _ _ _))
          (QL.t2_04 _ _ _)
    qimpIffTransL (qproductEpsAt U κ φ) (qimpIffTrans (Kind.qimpAll fun η => qsyl (qsyl (QL.t3_26 _ _)
      (h φ (Arg.app (.cls m) η))) (QL.t4_85 _ _ _))
          (qimpIffTrans (qiffUnder (qsyl (QL.t3_27 _ _) (QThm.mp fwd (QL.t3_3 _ _ _)))
        (qput back)) (qimpIffSymm (qsyl (QL.t3_26 _ _) (h φ (pʻκ))))))
/-- The lines of ✱72·4: `U''α ∩ U''β = U''(α ∩ β)` under H, if H implies that y ∈ U''γ and A'y ∈ γ agree for every γ,
    at every value of the apparent variable y. -/
theorem qinterImg [Reducibility S] (α β : Sym V (.cls m)) :
    QThm S (imp H (U ʻʻₖ α ∩ₖ U ʻʻₖ β =ₖ U ʻʻₖ (α ∩ₖ β))) :=
  qsymEqH (qgivenInter _ _) (qsymGivenImg _ _) fun φ => qimpIffTransL (qsym22_33 _ _ _) (qimpIffTrans
    (Kind.qimpAndIffCongr (h φ α) (h φ β)) (qimpIffTransL (qiffSymm (qdescBoth _ _ (qextMem β)))
      (qimpIffTransL (qdescIff _ fun _ => qiffSymm (qsym22_33 α β _)) (qimpIffSymm (h φ (α ∩ₖ β))))))
/-- The lines of ✱72·41: U''α ∩ U''β = Λ under H and α ∩ β = Λ, if H implies that y ∈ U''γ and A'y ∈ γ agree for every
    γ, at every value of the apparent variable y. -/
theorem qnullImg [Reducibility S] (α β : Sym V (.cls m)) :
    QThm S (imp (QF.and H (α ∩ₖ β =ₖ Λₖ)) (U ʻʻₖ α ∩ₖ U ʻʻₖ β =ₖ Λₖ)) :=
  qeqTransUnder (qsyl (QL.t3_26 _ _) (qinterImg h α β)) (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapImg U _ _))
    (qput (qsym37_29 U)))
/-- The lines of ✱72·42: ∃!α ∩ β under H and ∃!U''α ∩ U''β, if H implies that y ∈ U''γ and A'y ∈ γ agree for every γ,
    at every value of the apparent variable y. -/
theorem qmeetImg [Reducibility S] (α β : Sym V (.cls m)) :
    QThm S (imp (QF.and H (∃!ₖ U ʻʻₖ α ∩ₖ U ʻʻₖ β)) (∃!ₖ α ∩ₖ β)) :=
  qsyl (qsyl (qandR (QL.t2_12 _)) (QThm.mp (qsyl
      (qsyl (qandR (qiffMp (qsym24_51n (qgivenInter α β)))) (qnullImg h α β)) (qsym24_51 _)) (QL.t3_37 _ _ _)))
    (QL.t2_14 _)
end ImgOf
section Imgs
variable (R : Sym V (.rel k l))
/-- ✱72·34 `⊢ : R ∈ 1 → Cls . ∃!κ . ⊃ . p'R̆'''κ = R̆''p'κ`. PM's Dem. (`qproductImg`). -/
theorem q72_34 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (∃!ₖ κ)) (pʻR̆ₖ ʻʻʻₖ κ =ₖ R̆ₖ ʻʻₖ pʻκ)) := qproductImg
        (fun _ γ => q71_37 R _ γ) κ
/-- ✱72·341 `⊢ : R ∈ Cls → 1 . ∃!κ . ⊃ . p'R'''κ = R''p'κ`. The lines of ✱72·34, with ✱71·371 for ✱71·37. -/
theorem q72_341 [Reducibility S] (κ : Sym V (.cls (.cls l))) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (∃!ₖ κ)) (pʻR ʻʻʻₖ κ =ₖ R ʻʻₖ pʻκ)) := qproductImg
        (fun _ γ => q71_371 R _ γ) κ
/-- ✱72·4 `⊢ : R ∈ 1 → Cls . ⊃ . R̆''α ∩ R̆''β = R̆''(α ∩ β)`. PM's Dem. (`qinterImg`). -/
theorem q72_4 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R̆ₖ ʻʻₖ α ∩ₖ R̆ₖ ʻʻₖ β =ₖ R̆ₖ ʻʻₖ (α ∩ₖ β))) := qinterImg (fun _ γ => q71_37 R _ γ)
        α β
/-- ✱72·401 `⊢ : R ∈ Cls → 1 . ⊃ . R''α ∩ R''β = R''(α ∩ β)`. The lines of ✱72·4, with ✱71·371 for ✱71·37. -/
theorem q72_401 [Reducibility S] (α β : Sym V (.cls l)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ʻʻₖ α ∩ₖ R ʻʻₖ β =ₖ R ʻʻₖ (α ∩ₖ β))) := qinterImg (fun _ γ => q71_371 R _ γ) α β
/-- ✱72·41 `⊢ : R ∈ 1 → Cls . α ∩ β = Λ . ⊃ . R̆''α ∩ R̆''β = Λ` [✱72·4 . ✱37·29] The hint (`qnullImg`). -/
theorem q72_41 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (α ∩ₖ β =ₖ Λₖ)) (R̆ₖ ʻʻₖ α ∩ₖ R̆ₖ ʻʻₖ β =ₖ Λₖ)) :=
  qnullImg (fun _ γ => q71_37 R _ γ) α β
/-- ✱72·411 `⊢ : R ∈ Cls → 1 . α ∩ β = Λ . ⊃ . R''α ∩ R''β = Λ`. As ✱72·41, from the lines of ✱72·401. -/
theorem q72_411 [Reducibility S] (α β : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (α ∩ₖ β =ₖ Λₖ)) (R ʻʻₖ α ∩ₖ R ʻʻₖ β =ₖ Λₖ)) :=
  qnullImg (fun _ γ => q71_371 R _ γ) α β
/-- ✱72·42 `⊢ : R ∈ 1 → Cls . ∃!R̆''α ∩ R̆''β . ⊃ . ∃!α ∩ β` [✱72·41 . Transp] The hint (`qmeetImg`). -/
theorem q72_42 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (∃!ₖ R̆ₖ ʻʻₖ α ∩ₖ R̆ₖ ʻʻₖ β)) (∃!ₖ α ∩ₖ β)) :=
  qmeetImg (fun _ γ => q71_37 R _ γ) α β
/-- ✱72·421 `⊢ : R ∈ Cls → 1 . ∃!R''α ∩ R''β . ⊃ . ∃!α ∩ β`. As ✱72·42, from the lines of ✱72·411. -/
theorem q72_421 [Reducibility S] (α β : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (∃!ₖ R ʻʻₖ α ∩ₖ R ʻʻₖ β)) (∃!ₖ α ∩ₖ β)) :=
  qmeetImg (fun _ γ => q71_371 R _ γ) α β
end Imgs
/-- G(Cl'D'R) is equivalent under H to G of the class of the parts of the class that D'R is, if H implies that a
    predicative function gives R, for an extensional G, -/
theorem qclDomPut [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} (gR : QThm S (imp H (symGiven R)))
    {G : Sym V (.cls (.cls k)) → QF V} (hG : Kind.Ext S (Arg.el _) G) :
    QThm S (imp H (iff (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) G)
      (G (symParts (fun β α => β ⊂ₖ α) (symDomCls R))))) :=
  qviaUnder qrelCl (qdomPut gR (Kind.ext_eqL (Arg.isKind _) _) (qput ((Arg.isKind _).reflX (qkfunDom.1 R)))) hG
/-- and G(Cl'ᗡ'R) is equivalent under H to G of the class of the parts of the class that ᗡ'R is, if H implies that a
    predicative function gives R, for an extensional G. -/
theorem qclCdomPut [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} (gR : QThm S (imp H (symGiven R)))
    {G : Sym V (.cls (.cls l)) → QF V} (hG : Kind.Ext S (Arg.el _) G) :
    QThm S (imp H (iff (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) G)
      (G (symParts (fun β α => β ⊂ₖ α) (symCdomCls R))))) :=
  qviaUnder qrelCl (qcdomPut gR (Kind.ext_eqL (Arg.isKind _) _) (qput ((Arg.isKind _).reflX (qkfunCdom.1 R)))) hG
section Across
variable {H : QF V} {U : Sym V (.rel j m)} {A : Sym V (.rel m j)} {D : Sym V (.cls m)} {C : Sym V (.cls j)}
  (hU : ∀ φ θ, QThm S (iff (symHolds (Arg.app j φ) U (Arg.app m θ)) (symHolds (Arg.app m θ) A (Arg.app j φ))))
  (hD : ∀ θ, QThm S (iff (Arg.app m θ ∈ₖ D) (symEx fun y => symHolds (Arg.app m θ) A y)))
  (hC : ∀ φ, QThm S (iff (Arg.app j φ ∈ₖ C) (symEx fun x => symHolds x A (Arg.app j φ))))
  (h : ∀ φ γ, QThm S (imp H (iff (Arg.app j φ ∈ₖ U ʻʻₖ γ) (symDesc (A ʻₖ Arg.app j φ) fun x => x ∈ₖ γ))))
  (hA : QThm S (imp H (A ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
include h hA in
/-- `xAy . ⊃ : x ∈ α . ≡ . y ∈ U''α` under H, for values of the apparent variables x and y, if H implies A ∈ 1 → Cls,
    and that y ∈ U''γ and A'y ∈ γ agree for every γ, at every such value y. -/
theorem qacrossAt [Reducibility S] (α : Sym V (.cls m)) (θ : V m.ty) (φ : V j.ty) : QThm S (imp H
    (imp (symHolds (Arg.app m θ) A (Arg.app j φ)) (iff (Arg.app m θ ∈ₖ α) (Arg.app j φ ∈ₖ U ʻʻₖ α)))) :=
  QThm.mp (qimpIffSymm (qimpIffTrans (qsyl (QL.t3_26 _ _) (h φ α)) (qsyl (QThm.mp (qsyl hA (qoneAt A (Arg.app m θ)
    (Arg.app j φ) (qextMem α))) (QL.t3_31 _ _ _)) (QL.t2_08 _)))) (QL.t3_3 _ _ _)
include hD h hA in
/-- The lines of ✱72·43: `U''α = U''β . ⊃ . α ∩ D = β ∩ D` under H, if x ∈ D and (∃y) . xAy agree at every value of
    the apparent variable x, and H implies A ∈ 1 → Cls, and that y ∈ U''γ and A'y ∈ γ agree for every γ, at every
    value of the apparent variable y. -/
theorem qsameImg [Reducibility S] (α β : Sym V (.cls m)) :
    QThm S (imp H (imp (U ʻʻₖ α =ₖ U ʻʻₖ β) (α ∩ₖ D =ₖ β ∩ₖ D))) :=
  QThm.mp (qsymEqH (qgivenInter _ _) (qgivenInter _ _) fun θ => qimpIffTransL
      (qiffTrans (qsym22_33 _ _ _) (QL.t4_3 _ _))
    (qimpIffTransR (qsyl (qsyl (q10_11_21 fun φ => QThm.mp (qimpIffTrans (QThm.mp (qsyl (QL.t3_26 H _)
        (qacrossAt h hA α θ φ)) (QL.t3_31 _ _ _)) (qimpIffTrans (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _)
          (qextMemCls (Arg.app j φ) _ _))) (qimpIffSymm (QThm.mp (qsyl (QL.t3_26 H _) (qacrossAt h hA β θ φ))
            (QL.t3_31 _ _ _))))) (QL.t3_3 _ _ _)) (qiffMp (q10_23 _ _)))
        (qsyl (QThm.mp (qiffMp (hD θ)) (QL.t2_06 _ _ _)) (qiffMp (QL.t5_32 _ _ _))))
      (qiffSymm (qiffTrans (qsym22_33 _ _ _) (QL.t4_3 _ _))))) (QL.t3_3 _ _ _)
include hU hD in
/-- `U''(γ ∩ D) = U''γ`, if yUx and xAy agree, and x ∈ D and (∃y) . xAy, at every value of the apparent variables x
    and y (✱37·26). -/
theorem qimgWithin [Reducibility S] (γ : Sym V (.cls m)) : QThm S (U ʻʻₖ (γ ∩ₖ D) =ₖ U ʻʻₖ γ) :=
  qsymEqI (qsymGivenImg _ _) (qsymGivenImg _ _) fun φ => qiffTrans (qsym37_1 U _ _) (qiffTrans (q10_11_281 fun θ =>
    qiffTrans (qandCongrL _ (qsym22_33 _ _ _)) (qiffTrans (QL.t4_32 _ _ _) (qandCongrR _ (qiffTrans (QL.t4_3 _ _)
      (qiffSymm (QThm.mp (qsyl (qiffMp (hU φ θ)) (qsyl (q10_24 (fun φ => symHolds (Arg.app m θ) A (Arg.app j φ)) φ)
        (qiffMpr (hD θ)))) (qiffMp (QL.t4_71 _ _)))))))) (qiffSymm (qsym37_1 U _ _)))
include hU hD h hA in
/-- The lines of ✱72·46: `U''α = U''β . ≡ . α ∩ D = β ∩ D` under H, if yUx and xAy agree, and x ∈ D and (∃y) . xAy, at
    every value of the apparent variables x and y, and H implies A ∈ 1 → Cls, and that y ∈ U''γ and A'y ∈ γ agree for
    every γ, at every such value y. -/
theorem qsameImgIff [Reducibility S] (α β : Sym V (.cls m)) :
    QThm S (imp H (iff (U ʻʻₖ α =ₖ U ʻʻₖ β) (α ∩ₖ D =ₖ β ∩ₖ D))) :=
  qiffUnder (qsameImg hD h hA α β) (qput (qsyl (qmapImg U _ _) (qiffMp (qiffTrans
    (QThm.mp (qimgWithin hU hD α) ((Arg.isKind _).congrL _ _ _))
        (QThm.mp (qimgWithin hU hD β) ((Arg.isKind _).congrR _ _ _))))))
include hD h hA in
/-- The lines of ✱72·44: α = β under K, if K implies H, that predicative functions give α and β, α ⊂ D, β ⊂ D and U''α
    = U''β, if x ∈ D and (∃y) . xAy agree at every value of the apparent variable x, and if H implies A ∈ 1 → Cls, and
    that y ∈ U''γ and A'y ∈ γ agree for every γ, at every value of the apparent variable y. -/
theorem qsameSub [Reducibility S] {α β : Sym V (.cls m)} {K : QF V} (hK : QThm S (imp K H))
    (gα : QThm S (imp K (symGiven α))) (gβ : QThm S (imp K (symGiven β))) (sα : QThm S (imp K (α ⊂ₖ D)))
    (sβ : QThm S (imp K (β ⊂ₖ D))) (e : QThm S (imp K (U ʻʻₖ α =ₖ U ʻʻₖ β))) : QThm S (imp K (α =ₖ β)) :=
  qeqTransUnder (qsyl (qmpIff sα (qsym22_621 D gα)) ((Arg.isKind _).symm _ _)) (qeqTransUnder
    (qimpMpH e (qsyl hK (qsameImg hD h hA α β))) (qmpIff sβ (qsym22_621 D gβ)))
include hD h hA in
/-- The lines of ✱72·45: under H, U_∈ limited to the class of the parts of D is in 1 → 1, if x ∈ D and (∃y) . xAy
    agree at every value of the apparent variable x, and H implies A ∈ 1 → Cls, and that y ∈ U''γ and A'y ∈ γ agree
    for every γ, at every value of the apparent variable y. -/
theorem qepsOne [Reducibility S] :
    QThm S (imp H (symEps U ↾ₖ symParts (fun β α => β ⊂ₖ α) D ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  have g := (Arg.isKind (S := S) (V := V) (.cls m)).red_p
  have hK := Arg.isKind (S := S) (V := V) (.cls j)
  QThm.mp (qmprIff (q10_11_21 fun φ => q10_11_21 fun θ => QThm.mp (qsameSub hD h hA (QL.t3_26 _ _) (qput (g φ))
      (qput (g θ)) (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qiffMp (qrelCl.partAt D φ)))))
      (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qiffMp (qrelCl.partAt D θ)))))
      (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (qiffMp (((qrelEps U).is (g φ)).at2 ((qrelEps U).is (g θ))
        (fun _ => Kind.ext_eqL hK _) fun _ => Kind.ext_eqR hK _))))) (QL.t3_3 _ _ _))
    (qput (QThm.mp (qrelEps U).one (q71_55 (symEps U) _)))) (QL.t2_08 _)
include hU hD hC in
/-- U''D = C, for a class C that a predicative function gives, if yUx and xAy agree, and x ∈ D and (∃y) . xAy, at
    every value of the apparent variables x and y, and y ∈ C and (∃x) . xAy likewise (✱37·25). -/
theorem qimgAll [Reducibility S] (gC : QThm S (symGiven C)) : QThm S (U ʻʻₖ D =ₖ C) :=
  qsymEqI (qsymGivenImg _ _) gC fun φ => qiffTrans (qsym37_1 U _ _) (qiffTrans (q10_11_281 fun θ =>
    qiffTrans (qandCongrR _ (hU φ θ)) (qiffTrans (QL.t4_3 _ _) (qiffSymm (QThm.mp (qsyl
      (q10_24 (fun φ => symHolds (Arg.app m θ) A (Arg.app j φ)) φ) (qiffMpr (hD θ))) (qiffMp (QL.t4_71 _ _))))))
      (qiffSymm (hC φ)))
include hU hD hC h hA in
/-- The lines of ✱72·47: `U''α = C . ≡ . D ⊂ α` under H, for classes C and D that predicative functions give, if yUx
    and xAy agree, and x ∈ D and (∃y) . xAy, at every value of the apparent variables x and y, y ∈ C and (∃x) . xAy
    likewise, and H implies A ∈ 1 → Cls, and that y ∈ U''γ and A'y ∈ γ agree for every γ, at every such value y. -/
theorem qimgWhole [Reducibility S] (gC : QThm S (symGiven C)) (gD : QThm S (symGiven D)) (α : Sym V (.cls m)) :
    QThm S (imp H (iff (U ʻʻₖ α =ₖ C) (D ⊂ₖ α))) :=
  have hK := Arg.isKind (S := S) (V := V) (.cls m)
  qimpIffTransL (QThm.mp (qsymEqSymm (qimgAll hU hD hC gC)) ((Arg.isKind _).congrR _ _ _)) (qimpIffTransR
    (qsameImgIff hU hD h hA α D) (qiffTrans (qiffTrans (QThm.mp (qsym22_51 α D) (hK.congrL _ _ _)) (QThm.mp
      (QThm.mp (qsym22_42 D) (qiffMp (QThm.mp gD (qsym22_621 D (QL.t2_08 _))))) (hK.congrR _ _ _)))
        (qiffSymm (QThm.mp gD (qsym22_621 α (QL.t2_08 _))))))
/-- The lines of ✱72·5: A''U''α = α ∩ D under H, from A | U = I ↾ D under H, for any α. -/
theorem qimgReturn [Reducibility S] (hP : QThm S (imp H (A ❘ₖ U =ₖ 𝐈ₖ ↾ₖ D))) (α : Sym V (.cls m)) :
    QThm S (imp H (A ʻʻₖ U ʻʻₖ α =ₖ α ∩ₖ D)) :=
  qeqTransUnder (qput (qsymEqSymm (qsym37_33 A U α))) (qeqTransUnder (qsyl hP (qmapImgRel α _ _))
    (qput (qsymEqTrans (q50_59 D α) (qsym22_51 D α))))
/-- The lines of ✱72·502: A''U''α = α under K, if K implies H, that a predicative function gives α, and α ⊂ D, and H
    implies A | U = I ↾ D. -/
theorem qimgReturnSub [Reducibility S] {K : QF V} (hK : QThm S (imp K H)) (hP : QThm S (imp H (A ❘ₖ U =ₖ 𝐈ₖ ↾ₖ D)))
    {α : Sym V (.cls m)} (gα : QThm S (imp K (symGiven α))) (sα : QThm S (imp K (α ⊂ₖ D))) :
    QThm S (imp K (A ʻʻₖ U ʻʻₖ α =ₖ α)) :=
  qeqTransUnder (qsyl hK (qimgReturn hP α)) (qmpIff sα (qsym22_621 D gα))
end Across
section Imgs2
variable (R : Sym V (.rel k l))
/-- x ∈ D'R and (∃y) . yR̆x are equivalent, for the class that D'R is and a value of the apparent variable x (✱33·13),
    -/
theorem qdomAt [Reducibility S] (φ : V k.ty) : QThm S (iff (Arg.app k φ ∈ₖ symDomCls R)
    (symEx fun y => symHolds y R̆ₖ (Arg.app k φ))) :=
  qiffTrans (qsym33_13 R _) (q10_11_281 fun _ => qiffSymm (qsym31_11 R _ _))
/-- y ∈ ᗡ'R and (∃x) . yR̆x are equivalent, for the class that ᗡ'R is and a value of the apparent variable y
    (✱33·131). -/
theorem qcdomAt [Reducibility S] (θ : V l.ty) : QThm S (iff (Arg.app l θ ∈ₖ symCdomCls R)
    (symEx fun x => symHolds (Arg.app l θ) R̆ₖ x)) :=
  qiffTrans (qsym33_131 R _) (q10_11_281 fun _ => qiffSymm (qsym31_11 R _ _))
/-- ✱72·43 `⊢ : R ∈ 1 → Cls . R̆''α = R̆''β . ⊃ . α ∩ D'R = β ∩ D'R`. PM's lines with xRy for x = R'y: where xRy, x ∈
    α is equivalent to y ∈ R̆''α (`qacrossAt`), and x ∈ D'R is (∃y) . xRy (✱33·13, for ✱71·41). The two D'R are two
    descriptions. -/
theorem q72_43 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R̆ₖ ʻʻₖ α =ₖ R̆ₖ ʻʻₖ β))
      (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => α ∩ₖ γ =ₖ β ∩ₖ δ)) :=
  have g := qsyl (QL.t3_26 _ (R̆ₖ ʻʻₖ α =ₖ R̆ₖ ʻʻₖ β)) (qmemGiven (S := S) R (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
  qmprIff (QThm.mp (qsameImg (fun _ => qsym33_13 R _) (fun _ γ => q71_37 R _ γ) (QL.t2_08 _) α β) (QL.t3_31 _ _ _))
    (qrelDom.at2Under qrelDom g g (fun _ => (qmapInterR α).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun _ => (qmapInterR β).ext (Kind.ext_eqR (Arg.isKind _) _))
/-- ✱72·431 `⊢ : R ∈ Cls → 1 . R''α = R''β . ⊃ . α ∩ ᗡ'R = β ∩ ᗡ'R`. The lines of ✱72·43 for R̆, with ✱71·371 for
    ✱71·37 (`qsameImg`). -/
theorem q72_431 [Reducibility S] (α β : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ʻʻₖ α =ₖ R ʻʻₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (ᗡₖ ʻₖ R) fun δ => α ∩ₖ γ =ₖ β ∩ₖ δ)) :=
  have g := qsyl (QL.t3_26 _ (R ʻʻₖ α =ₖ R ʻʻₖ β)) (qmemGiven (S := S) R (𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
  qmprIff (QThm.mp (qsameImg (qcdomAt R) (fun _ γ => q71_371 R _ γ) (qconvMany R) α β) (QL.t3_31 _ _ _))
    (qrelCdom.at2Under qrelCdom g g (fun _ => (qmapInterR α).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun _ => (qmapInterR β).ext (Kind.ext_eqR (Arg.isKind _) _))
/-- ✱72·44 `⊢ : R ∈ 1 → Cls . α ⊂ D'R . β ⊂ D'R . R̆''α = R̆''β . ⊃ . α = β` [✱72·43 . ✱22·621] The hint, with ✱72·43
    for the class that D'R is (`qsameSub`). α and β have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star72_44_without_given_α`, `not_qthm_star72_44_without_given_β`). -/
theorem q72_44 [Reducibility S] {α β : Sym V (.cls k)} (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ))
      (symDesc (𝐃ₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (R̆ₖ ʻʻₖ α =ₖ R̆ₖ ʻʻₖ β)) (α =ₖ β)) :=
  qsameSub (fun _ => qsym33_13 R _) (fun _ γ => q71_37 R _ γ) (QL.t2_08 _)
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (qput hα) (qput hβ)
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qrelDom.imp R (qextSubR α)))))
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qrelDom.imp R (qextSubR β)))) (QL.t3_27 _ _)
/-- ✱72·441 `⊢ : R ∈ Cls → 1 . α ⊂ ᗡ'R . β ⊂ ᗡ'R . R''α = R''β . ⊃ . α = β`. The lines of ✱72·44 for R̆ (`qsameSub`).
    α and β have the premise that some φ! gives each, which PM does not print (`not_qthm_star72_441_without_given_α`,
    `not_qthm_star72_441_without_given_β`). -/
theorem q72_441 [Reducibility S] {α β : Sym V (.cls l)} (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => α ⊂ₖ γ))
      (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (R ʻʻₖ α =ₖ R ʻʻₖ β)) (α =ₖ β)) :=
  qsameSub (qcdomAt R) (fun _ γ => q71_371 R _ γ) (qconvMany R)
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (qput hα) (qput hβ)
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsubCdom R α))))
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsubCdom R β))) (QL.t3_27 _ _)
/-- R ↾ γ ∈ κ is extensional in γ. -/
theorem qextLimMem [Reducibility S] (T : Sym V (.rel k l)) (κ : Sym V (.cls (.rel k l))) :
    Kind.Ext S (Arg.el (.cls l)) fun γ => T ↾ₖ γ ∈ₖ κ :=
  KMap.ext (F := fun γ => T ↾ₖ γ) ((Double.symLimCdom (S := S)).2.2 T) (qextMem κ)
/-- ✱72·45 `⊢ : R ∈ 1 → Cls . ⊃ . (R̆)_∈ ↾ Cl'D'R ∈ 1 → 1`. PM's Dem. for the classes that D'R and Cl'D'R are
    (`qepsOne`). -/
theorem q72_45 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) fun μ => symEps R̆ₖ ↾ₖ μ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qmprIff (qepsOne (fun _ => qsym33_13 R _) (fun _ γ => q71_37 R _ γ) (QL.t2_08 _))
    (qclDomPut (qmemGiven R _) (qextLimMem _ _))
/-- ✱72·451 `⊢ : R ∈ Cls → 1 . ⊃ . R_∈ ↾ Cl'ᗡ'R ∈ 1 → 1`. The lines of ✱72·45 for R̆ (`qepsOne`). -/
theorem q72_451 [Reducibility S] : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => symEps R ↾ₖ μ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qmprIff (qepsOne (qcdomAt R) (fun _ γ => q71_371 R _ γ) (qconvMany R))
    (qclCdomPut (qmemGiven R _) (qextLimMem _ _))
/-- ✱72·46 `⊢ :. R ∈ 1 → Cls . ⊃ : R̆''α = R̆''β . ≡ . α ∩ D'R = β ∩ D'R` [✱72·43 . ✱37·263] The hint, with ✱37·26,
    used for α and for β, in the place of ✱37·263 (`qsameImgIff`). -/
theorem q72_46 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (R̆ₖ ʻʻₖ α =ₖ R̆ₖ ʻʻₖ β)
      (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => α ∩ₖ γ =ₖ β ∩ₖ δ))) :=
  qimpIffTrans (qsameImgIff (fun _ _ => qsym31_11 R _ _) (fun _ => qsym33_13 R _) (fun _ γ => q71_37 R _ γ)
      (QL.t2_08 _) α β)
    (qimpIffSymm (qrelDom.at2Under qrelDom (qmemGiven R _) (qmemGiven R _)
      (fun _ => (qmapInterR α).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun _ => (qmapInterR β).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱72·461 `⊢ :. R ∈ Cls → 1 . ⊃ : R''α = R''β . ≡ . α ∩ ᗡ'R = β ∩ ᗡ'R`. The lines of ✱72·46 for R̆ (`qsameImgIff`).
    -/
theorem q72_461 [Reducibility S] (α β : Sym V (.cls l)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (R ʻʻₖ α =ₖ R ʻʻₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (ᗡₖ ʻₖ R) fun δ => α ∩ₖ γ =ₖ β ∩ₖ δ))) :=
  qimpIffTrans (qsameImgIff (fun _ _ => qiffSymm (qsym31_11 R _ _)) (qcdomAt R) (fun _ γ => q71_371 R _ γ)
      (qconvMany R) α β)
    (qimpIffSymm (qrelCdom.at2Under qrelCdom (qmemGiven R _) (qmemGiven R _)
      (fun _ => (qmapInterR α).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun _ => (qmapInterR β).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱72·47 with the classes that D'R and ᗡ'R are, -/
theorem qconvWhole [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (R̆ₖ ʻʻₖ α =ₖ symCdomCls R) (symDomCls R ⊂ₖ α))) :=
  qimgWhole (fun _ _ => qsym31_11 R _ _) (fun _ => qsym33_13 R _) (fun _ => qsym33_131 R _) (fun _ γ => q71_37 R _ γ)
    (QL.t2_08 _) (qkfunCdom.1 R) (qkfunDom.1 R) α
/-- ✱72·471 with the classes that D'R and ᗡ'R are. -/
theorem qmanyWhole [Reducibility S] (α : Sym V (.cls l)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (R ʻʻₖ α =ₖ symDomCls R) (symCdomCls R ⊂ₖ α))) :=
  qimgWhole (fun _ _ => qiffSymm (qsym31_11 R _ _)) (qcdomAt R) (qdomAt R) (fun _ γ => q71_371 R _ γ)
    (qconvMany R) (qkfunDom.1 R) (qkfunCdom.1 R) α
/-- ✱72·47 `⊢ :. R ∈ 1 → Cls . ⊃ : R̆''α = ᗡ'R . ≡ . D'R ⊂ α`. PM's Dem. for the classes that D'R and ᗡ'R are
    (`qimgWhole`). -/
theorem q72_47 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (symDesc (ᗡₖ ʻₖ R) fun γ => R̆ₖ ʻʻₖ α =ₖ γ)
        (symDesc (𝐃ₖ ʻₖ R) fun γ => γ ⊂ₖ α))) :=
  qimpIffTrans (qrelCdom.atUnder (qmemGiven R _) (Kind.ext_eqR (Arg.isKind _) _)) (qimpIffTrans (qconvWhole R α)
    (qimpIffSymm (qrelDom.atUnder (qmemGiven R _) (qextSubL α))))
/-- ✱72·471 `⊢ :. R ∈ Cls → 1 . ⊃ : R''α = D'R . ≡ . ᗡ'R ⊂ α`. The lines of ✱72·47 for R̆ (`qimgWhole`). -/
theorem q72_471 [Reducibility S] (α : Sym V (.cls l)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (symDesc (𝐃ₖ ʻₖ R) fun γ => R ʻʻₖ α =ₖ γ)
        (symDesc (ᗡₖ ʻₖ R) fun γ => γ ⊂ₖ α))) :=
  qimpIffTrans (qrelDom.atUnder (qmemGiven R _) (Kind.ext_eqR (Arg.isKind _) _)) (qimpIffTrans (qmanyWhole R α)
    (qimpIffSymm (qrelCdom.atUnder (qmemGiven R _) (qextSubL α))))
/-- α ⊂ γ under K, if K implies that α is a member of the class of the parts of γ (✱60·2), for any α. -/
theorem qpartMemUnder [Reducibility S] {K : QF V} {α γ : Sym V (.cls k)}
    (h : QThm S (imp K (α ∈ₖ symParts (fun β α => β ⊂ₖ α) γ))) : QThm S (imp K (α ⊂ₖ γ)) :=
  qsyl h (qofMem (G := fun α => α ⊂ₖ γ) (qextSubL γ) _ (fun φ => qiffMp (qrelCl.partAt γ φ)) α)
/-- ✱72·48 `⊢ :. R ∈ 1 → Cls . α, β ∈ Cl'D'R . ⊃ : R̆''α = R̆''β . ≡ . α = β`. From left to right by the lines of
    ✱72·44 (`qsameSub`), with α ⊂ D'R and β ⊂ D'R by ✱60·2; from right to left because identical classes have
    identical R̆''α. PM has ✱22·621 and ✱72·46. Nothing is asked of α and β: the hypothesis α, β ∈ Cl'D'R implies that
    some φ! gives each. -/
theorem q72_48 [Reducibility S] (α β : Sym V (.cls k)) : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
      (QF.and (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) fun μ => α ∈ₖ μ)
        (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) fun μ => β ∈ₖ μ)))
    (iff (R̆ₖ ʻʻₖ α =ₖ R̆ₖ ʻʻₖ β) (α =ₖ β))) :=
  have g := qsyl (QL.t3_26 _ (QF.and (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) fun μ => α ∈ₖ μ)
        (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) fun μ => β ∈ₖ μ))) (qmemGiven (S := S) R (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
  have a := qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qclDomPut g (qextMemCls α))
  have b := qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qclDomPut g (qextMemCls β))
  qiffUnder (QThm.mp (qsameSub (fun _ => qsym33_13 R _) (fun _ γ => q71_37 R _ γ) (QL.t2_08 _)
      (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_26 _ _) (qsyl a (qmemGiven α _)))
      (qsyl (QL.t3_26 _ _) (qsyl b (qmemGiven β _))) (qsyl (QL.t3_26 _ _) (qpartMemUnder a))
      (qsyl (QL.t3_26 _ _) (qpartMemUnder b)) (QL.t3_27 _ _)) (QL.t3_3 _ _ _)) (qput (qmapImg _ _ _))
/-- ✱72·481 `⊢ :. R ∈ Cls → 1 . α, β ∈ Cl'ᗡ'R . ⊃ : R''α = R''β . ≡ . α = β`. The lines of ✱72·48 for R̆. -/
theorem q72_481 [Reducibility S] (α β : Sym V (.cls l)) : QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (QF.and (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => α ∈ₖ μ)
        (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => β ∈ₖ μ)))
    (iff (R ʻʻₖ α =ₖ R ʻʻₖ β) (α =ₖ β))) :=
  have g := qsyl (QL.t3_26 _ (QF.and (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => α ∈ₖ μ)
        (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => β ∈ₖ μ))) (qmemGiven (S := S) R (𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
  have a := qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qclCdomPut g (qextMemCls α))
  have b := qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qclCdomPut g (qextMemCls β))
  qiffUnder (QThm.mp (qsameSub (qcdomAt R) (fun _ γ => q71_371 R _ γ) (qconvMany R)
      (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_26 _ _) (qsyl a (qmemGiven α _)))
      (qsyl (QL.t3_26 _ _) (qsyl b (qmemGiven β _))) (qsyl (QL.t3_26 _ _) (qpartMemUnder a))
      (qsyl (QL.t3_26 _ _) (qpartMemUnder b)) (QL.t3_27 _ _)) (QL.t3_3 _ _ _)) (qput (qmapImg _ _ _))
end Imgs2
section Prod
/-- ✱72·49 `⊢ :. Q ∈ 1 → Cls . ⊃ : ᗡ'(P | Q) = ᗡ'Q . ≡ . D'Q ⊂ ᗡ'P`. PM's Dem., with ✱72·47 for the classes
    (`qconvWhole`). P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star72_49_without_given`). -/
theorem q72_49 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P)) (Q : Sym V (.rel k l)) :
    QThm S (imp (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (symDesc (ᗡₖ ʻₖ (P ❘ₖ Q)) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ =ₖ δ)
      (symDesc (𝐃ₖ ʻₖ Q) fun γ => symDesc (ᗡₖ ʻₖ P) fun δ => γ ⊂ₖ δ))) :=
  have hK := Arg.isKind (S := S) (V := V) (.cls l)
  qimpIffTrans (qrelCdom.at2Under qrelCdom (qput (qgivenRProd P Q)) (qmemGiven Q _) (fun _ => Kind.ext_eqL hK _)
    fun _ => Kind.ext_eqR hK _) (qimpIffTransL (QThm.mp (qsym37_32c P Q) (hK.congrL _ _ _)) (qimpIffTrans
      (qconvWhole Q _) (qimpIffSymm (qrelDom.at2Under qrelCdom (qmemGiven Q _) (qput hP) (fun _ => qextSubL _)
        fun _ => qextSubR _))))
/-- ✱72·491 `⊢ :. P ∈ Cls → 1 . ⊃ : D'(P | Q) = D'P . ≡ . ᗡ'P ⊂ D'Q`. The lines of ✱72·49, with ✱72·471 for the
    classes (`qmanyWhole`). Q has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star72_491_without_given`). -/
theorem q72_491 [Reducibility S] (P : Sym V (.rel j k)) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (imp (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (symDesc (𝐃ₖ ʻₖ (P ❘ₖ Q)) fun γ => symDesc (𝐃ₖ ʻₖ P) fun δ => γ =ₖ δ)
      (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))) :=
  have hK := Arg.isKind (S := S) (V := V) (.cls j)
  qimpIffTrans (qrelDom.at2Under qrelDom (qput (qgivenRProd P Q)) (qmemGiven P _) (fun _ => Kind.ext_eqL hK _)
    fun _ => Kind.ext_eqR hK _) (qimpIffTransL (QThm.mp (qsym37_32 P Q) (hK.congrL _ _ _)) (qimpIffTrans
      (qmanyWhole P _) (qimpIffSymm (qrelCdom.at2Under qrelDom (qmemGiven P _) (qput hQ) (fun _ => qextSubL _)
        fun _ => qextSubR _))))
/-- ✱72·492 `⊢ :. P ∈ Cls → 1 . Q ∈ 1 → Cls . ⊃ : D'(P | Q) = D'P . ᗡ'(P | Q) = ᗡ'Q . ≡ . ᗡ'P = D'Q` [✱72·49·491] The
    lines of the two, for the classes, and ✱22·41. ✱72·49 and ✱72·491 themselves ask that some φ! give P and Q; here
    the hypothesis implies it. -/
theorem q72_492 [Reducibility S] (P : Sym V (.rel j k)) (Q : Sym V (.rel k l)) :
    QThm S (imp (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (iff
      (QF.and (symDesc (𝐃ₖ ʻₖ (P ❘ₖ Q)) fun γ => symDesc (𝐃ₖ ʻₖ P) fun δ => γ =ₖ δ)
        (symDesc (ᗡₖ ʻₖ (P ❘ₖ Q)) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ =ₖ δ))
      (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => γ =ₖ δ))) :=
  have hK := Arg.isKind (S := S) (V := V)
  have gP := qsyl (QL.t3_26 _ (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (qmemGiven (S := S) P (𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
  have gQ := qsyl (QL.t3_27 (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) _) (qmemGiven (S := S) Q (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
  qimpIffTrans (Kind.qimpAndIffCongr
    (qimpIffTrans (qrelDom.at2Under qrelDom (qput (qgivenRProd P Q)) gP (fun _ => Kind.ext_eqL (hK _) _)
      fun _ => Kind.ext_eqR (hK _) _) (qimpIffTransL (QThm.mp (qsym37_32 P Q) ((hK _).congrL _ _ _))
        (qsyl (QL.t3_26 _ _) (qmanyWhole P _))))
    (qimpIffTrans (qrelCdom.at2Under qrelCdom (qput (qgivenRProd P Q)) gQ (fun _ => Kind.ext_eqL (hK _) _)
      fun _ => Kind.ext_eqR (hK _) _) (qimpIffTransL (QThm.mp (qsym37_32c P Q) ((hK _).congrL _ _ _))
        (qsyl (QL.t3_27 _ _) (qconvWhole Q _)))))
    (qimpIffTransL (QL.t4_2 _) (qimpIffTrans (qsym22_41 (qput (qkfunCdom.1 P)) (qput (qkfunDom.1 Q)))
      (qimpIffSymm (qrelCdom.at2Under qrelDom gP gQ (fun _ => Kind.ext_eqL (hK _) _) fun _ => Kind.ext_eqR (hK _)
          _))))
end Prod
section Return
variable (R : Sym V (.rel k l))
/-- ✱72·5 `⊢ : R ∈ 1 → Cls . ⊃ . R''R̆''α = α ∩ D'R`. PM's Dem. (`qimgReturn`). -/
theorem q72_5 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => R ʻʻₖ R̆ₖ ʻʻₖ α =ₖ α ∩ₖ γ)) :=
  qdomPut (qmemGiven R _) ((qmapInterR α).ext (Kind.ext_eqR (Arg.isKind _) _)) (qimgReturn (qprodDom R) α)
/-- ✱72·501 `⊢ : R ∈ Cls → 1 . ⊃ . R̆''R''α = α ∩ ᗡ'R`. The lines of ✱72·5, with ✱71·191 for ✱71·19. -/
theorem q72_501 [Reducibility S] (α : Sym V (.cls l)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => R̆ₖ ʻʻₖ R ʻʻₖ α =ₖ α ∩ₖ γ)) :=
  qcdomPut (qmemGiven R _) ((qmapInterR α).ext (Kind.ext_eqR (Arg.isKind _) _)) (qimgReturn (qprodCdom R) α)
/-- ✱72·502 `⊢ : R ∈ 1 → Cls . α ⊂ D'R . ⊃ . R''R̆''α = α` [✱72·5 . ✱22·621] The hint, with ✱72·5 for the class that
    D'R is (`qimgReturnSub`). α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star72_502_without_given`). -/
theorem q72_502 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (R ʻʻₖ R̆ₖ ʻʻₖ α =ₖ α)) :=
  qimgReturnSub (QL.t3_26 _ _) (qprodDom R) (qput hα) (qsyl (QL.t3_27 _ _) (qrelDom.imp R (qextSubR α)))
/-- ✱72·503 `⊢ : R ∈ Cls → 1 . α ⊂ ᗡ'R . ⊃ . R̆''R''α = α`. The lines of ✱72·502, with ✱71·191 for ✱71·19
    (`qimgReturnSub`). α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star72_503_without_given`). -/
theorem q72_503 [Reducibility S] {α : Sym V (.cls l)} (hα : QThm S (symGiven α)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (R̆ₖ ʻʻₖ R ʻʻₖ α =ₖ α)) :=
  qimgReturnSub (QL.t3_26 _ _) (qprodCdom R) (qput hα) (qsyl (QL.t3_27 _ _) (qsubCdom R α))
/-- ✱72·504 `⊢ : λ ⊂ D'R_∈ . ⊃ . R_∈''R̆_∈''λ = λ` [✱72·502·15] The hint. R̆_∈ is Cnv'R_∈ here, not (R̆)_∈, as PM
    notes. Nothing is asked of R. λ, `lam` in Lean, has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star72_504_without_given`). -/
theorem q72_504 [Reducibility S] {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ symEps R) fun κ => lam ⊂ₖ κ) (symEps R ʻʻₖ (symEps R)̆ₖ ʻʻₖ lam =ₖ lam)) :=
  qsyl (qcomp (qput (q72_15 R)) (QL.t2_08 _)) (q72_502 (symEps R) hlam)
/-- ✱72·51 `⊢ : R ∈ 1 → Cls . α ⊂ D'R . β = R̆''α . ⊃ . α = R''β` [✱72·502 . ✱20·18] The hint. α has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star72_51_without_given`). -/
theorem q72_51 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (β : Sym V (.cls l)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (β =ₖ R̆ₖ ʻʻₖ α))
        (α =ₖ R ʻʻₖ β)) :=
  qsyl (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapImg R _ _)) (qsyl (QL.t3_26 _ _) (q72_502 R hα)))
    ((Arg.isKind _).symm _ _)
/-- ✱72·511 `⊢ : R ∈ Cls → 1 . β ⊂ ᗡ'R . α = R''β . ⊃ . β = R̆''α` [✱72·503 . ✱20·18] The hint. β has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star72_511_without_given`). -/
theorem q72_511 [Reducibility S] (α : Sym V (.cls k)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (α =ₖ R ʻʻₖ β))
        (β =ₖ R̆ₖ ʻʻₖ α)) :=
  qsyl (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapImg R̆ₖ _ _)) (qsyl (QL.t3_26 _ _) (q72_503 R hβ)))
    ((Arg.isKind _).symm _ _)
/-- ✱72·512 `⊢ :. R ∈ 1 → 1 . β ⊂ ᗡ'R . ⊃ : y ∈ β . ≡ . R'y ∈ R''β`. PM's Dem. Its line (2) is had from the lines of
    ✱72·501, for the class that ᗡ'R is, and β ⊂ ᗡ'R, where PM has ✱72·503; so nothing is asked of β. -/
theorem q72_512 [Reducibility S] (y : Sym V l) (β : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
      (iff (y ∈ₖ β) (symDesc (R ʻₖ y) fun x => x ∈ₖ R ʻʻₖ β))) :=
  have two : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
      (iff (y ∈ₖ R̆ₖ ʻʻₖ R ʻʻₖ β) (y ∈ₖ β))) :=
    qimpIffTrans (qsyl (qsyl (QL.t3_26 _ _) (qsyl (qoneR (QL.t2_08 _)) (qimgReturn (qprodCdom R) β)))
        (qextMemCls y _ _))
      (qimpIffTransL (qsym22_33 β _ y) (qimpIffSymm (qsyl (QThm.mp (QThm.mp (qsyl (qandR (qsyl (QL.t3_27 _ _)
        (qsubCdom R β))) (qsym22_46 β _ y)) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)) (qiffMp (QL.t4_71 _ _)))))
  qimpIffTrans (qimpIffSymm two) (qsyl (QL.t3_26 _ _) (qsyl (qoneL (QL.t2_08 _)) (q71_37 R y (R ʻʻₖ β))))
/-- ✱72·513 `⊢ :. R ∈ 1 → 1 : (y) . E!R'y : ⊃ : y ∈ β . ≡ . R'y ∈ R''β` [✱72·512 . ✱33·431] The hint. -/
theorem q72_513 [Reducibility S] (y : Sym V l) (β : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symAll fun y => symE (R ʻₖ y)))
      (iff (y ∈ₖ β) (symDesc (R ʻₖ y) fun x => x ∈ₖ R ʻʻₖ β))) :=
  qsyl (qcomp (QL.t3_26 _ _) (qcdomPut (qsyl (QL.t3_26 _ _) (qmemGiven R _)) (qextSubR β)
    (qsyl (QL.t3_27 _ _) (qsym33_431 R β)))) (q72_512 R y β)
/-- ✱72·52 `⊢ :. R ∈ 1 → 1 . α ⊂ D'R . β ⊂ ᗡ'R . ⊃ : α = R''β . ≡ . β = R̆''α` [✱72·51·511] The hint, with ✱71·103. α
    and β have the premise that some φ! gives each, which PM does not print (`not_qthm_star72_52_without_given_α`,
    `not_qthm_star72_52_without_given_β`). -/
theorem q72_52 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) {β : Sym V (.cls l)}
    (hβ : QThm S (symGiven β)) : QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ))
      (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (iff (α =ₖ R ʻʻₖ β) (β =ₖ R̆ₖ ʻʻₖ α))) :=
  qiffUnder
    (QThm.mp (qsyl (QThm.mp (qcomp (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qoneR (QL.t2_08 _)))) (QL.t3_27 _ _))
      (QL.t3_45 _ _ _)) (q72_511 R α hβ)) (QL.t3_3 _ _ _))
    (QThm.mp (qsyl (QThm.mp (qsyl (QL.t3_26 _ _) (QThm.mp (qoneL (QL.t2_08 _)) (QL.t3_45 _ _ _))) (QL.t3_45 _ _ _))
      (q72_51 R hα β)) (QL.t3_3 _ _ _))
/-- α ⊂ D'R under H, if H implies α = R''β and that a predicative function gives R (✱37·15), -/
theorem qimgSubDom [Reducibility S] {H : QF V} (gR : QThm S (imp H (symGiven R))) (α : Sym V (.cls k))
    (β : Sym V (.cls l))
    (h : QThm S (imp H (α =ₖ R ʻʻₖ β))) : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) :=
  qdomPut gR (qextSubR α) (qmprIff (qput (qsym37_15 R β)) (qsyl h (qextSubL _ _ _)))
/-- β ⊂ ᗡ'R under H, if H implies β = R̆''α and that a predicative function gives R (✱37·16). -/
theorem qimgSubCdom [Reducibility S] {H : QF V} (gR : QThm S (imp H (symGiven R))) (α : Sym V (.cls k))
    (β : Sym V (.cls l))
    (h : QThm S (imp H (β =ₖ R̆ₖ ʻʻₖ α))) : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) :=
  qcdomPut gR (qextSubR β) (qmprIff (qput (qsym37_16 R α)) (qsyl h (qextSubL _ _ _)))
/-- ✱72·53 `⊢ :. R ∈ 1 → 1 . ⊃ : β ⊂ ᗡ'R . α = R''β . ≡ . α ⊂ D'R . β = R̆''α`. PM's Dem., as two implications, each
    from ✱72·52 with ✱37·15 or ✱37·16; PM joins them by ✱5·32 and ✱4·71. α and β have the premise that some φ! gives
    each, which PM does not print (`not_qthm_star72_53_without_given_α`, `not_qthm_star72_53_without_given_β`). -/
theorem q72_53 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) {β : Sym V (.cls l)}
    (hβ : QThm S (symGiven β)) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff
      (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ) (α =ₖ R ʻʻₖ β))
      (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (β =ₖ R̆ₖ ʻʻₖ α)))) :=
  have g := fun {p : QF V} => qsyl (QL.t3_26 (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) p) (qmemGiven (S := S) R (𝟏ₖ ⟶ₖ 𝟏ₖ))
  qiffUnder
    (QThm.mp (qcomp (qimgSubDom R g α β (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (qcomp (qcomp (QL.t3_26 _ _) (qimgSubDom R g α β
        (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (q72_52 R hα hβ))))
            (QL.t3_3 _ _ _))
    (QThm.mp (qcomp (qimgSubCdom R g α β (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
          (qsyl (qcomp (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
        (qimgSubCdom R g α β (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (q72_52 R hα hβ)))) (QL.t3_3 _ _ _))
/-- ✱72·53 for values of the apparent variables α and β, with the classes that D'R and ᗡ'R are and the factors in the
    order of ✱72·54. -/
theorem qturnParts [Reducibility S] (φ : V (Arg.cls k).ty) (θ : V (Arg.cls l).ty) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff
      (QF.and (Arg.app (.cls k) φ =ₖ R ʻʻₖ Arg.app (.cls l) θ) (Arg.app (.cls l) θ ⊂ₖ symCdomCls R))
      (QF.and (Arg.app (.cls l) θ =ₖ R̆ₖ ʻʻₖ Arg.app (.cls k) φ) (Arg.app (.cls k) φ ⊂ₖ symDomCls R)))) :=
  have g := qmemGiven (S := S) R (𝟏ₖ ⟶ₖ 𝟏ₖ)
  qimpIffTrans (qimpIffTransL (QL.t4_3 _ _) (Kind.qimpAndIffCongr (qimpIffSymm (qrelCdom.atUnder g (qextSubR _)))
    (qput (QL.t4_2 _)))) (qimpIffTrans (q72_53 R ((Arg.isKind _).red_p φ) ((Arg.isKind _).red_p θ))
      (qimpIffTransR (Kind.qimpAndIffCongr (qrelDom.atUnder g (qextSubR _)) (qput (QL.t4_2 _))) (QL.t4_3 _ _)))
/-- ✱72·54 with the classes that Cl'ᗡ'R and Cl'D'R are. -/
theorem qconvEps [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    ((symEps R ↾ₖ symParts (fun β α => β ⊂ₖ α) (symCdomCls R))̆ₖ =ₖ
      symEps R̆ₖ ↾ₖ symParts (fun β α => β ⊂ₖ α) (symDomCls R))) :=
  qrelEqUnder (qput (qkfunConv.1 _)) (qput (qgivenLimCdom _ _)) fun θ φ =>
    qimpIffTransL (qiffTrans (qsym31_11 _ _ _) (qiffTrans (qsym35_101 _ _ _ _) (qandIffCongr
      ((qrelEps R).2 φ θ) (qrelCl.partAt _ θ)))) (qimpIffTransR (qturnParts R φ θ) (qiffSymm
        (qiffTrans (qsym35_101 _ _ _ _) (qandIffCongr ((qrelEps R̆ₖ).2 θ φ) (qrelCl.partAt _ φ)))))
/-- R ↾ γ, as a function of γ, preserves identity, and each of its values is one that a predicative function gives. -/
theorem qkfunLimCdom [Reducibility S] (T : Sym V (.rel k l)) : KFun S fun γ => T ↾ₖ γ :=
  ⟨fun γ => qgivenLimCdom T γ, (Double.symLimCdom (S := S)).2.2 T⟩
/-- ✱72·54 `⊢ : R ∈ 1 → 1 . ⊃ . Cnv'(R_∈ ↾ Cl'ᗡ'R) = (R̆)_∈ ↾ Cl'D'R`. PM's Dem. for the classes that Cl'ᗡ'R and
    Cl'D'R are (`qconvEps`). -/
theorem q72_54 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (symFnVia 𝐂𝐧𝐯ₖ (fun μ => symEps R ↾ₖ μ) (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ R))) fun P =>
      symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) fun ν => P =ₖ symEps R̆ₖ ↾ₖ ν)) :=
  have g := qmemGiven (S := S) R (𝟏ₖ ⟶ₖ 𝟏ₖ)
  have hK := Arg.isKind (S := S) (V := V) (.rel (.cls l) (.cls k))
  have hC := Arg.isKind (S := S) (V := V) (.cls (.cls l))
  qmprIff (qmprIff (qconvEps R) (qclDomPut g ((qkfunLimCdom _).ext (Kind.ext_eqR hK _))))
    (qviaPut qrelCnv (qkfunLimCdom _) (qmprIff (qput (hC.reflX (qrelCl.1.1 _))) (qclCdomPut g (Kind.ext_eqL hC _)))
      (Kind.ext_desc _ fun _ => Kind.ext_eqL hK _))
/-- ✱72·541 `⊢ : R ∈ 1 → 1 . S = R̆ . ⊃ . Cnv'(R_∈ ↾ D'S_∈) = S_∈ ↾ D'R_∈` [✱71·48·481 . ✱72·54] The hint, for the
    classes; D'S_∈ is had from ✱71·48 for R̆, which is ✱71·481 but for D'R̆ in the place of ᗡ'R. -/
theorem q72_541 [Reducibility S] (T : Sym V (.rel l k)) : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T =ₖ R̆ₖ))
    (symDesc (symFnVia 𝐂𝐧𝐯ₖ (fun μ => symEps R ↾ₖ μ) (𝐃ₖ ʻₖ symEps T)) fun P =>
      symDesc (𝐃ₖ ʻₖ symEps R) fun ν => P =ₖ symEps T ↾ₖ ν)) :=
  have hK := Arg.isKind (S := S) (V := V) (.rel (.cls l) (.cls k))
  let H := QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T =ₖ R̆ₖ)
  -- S_ε = (R̆)_ε
  have e : QThm S (imp H (symEps T =ₖ symEps R̆ₖ)) := qrelEqUnder (qput (qkfunImg T).given)
      (qput (qkfunImg R̆ₖ).given)
    fun φ θ => qimpIffTransL ((qrelEps T).2 φ θ) (qimpIffTransR (qsyl (QL.t3_27 _ _) (qsyl (qmapImgRel _ _ _)
      ((Arg.isKind _).congrR _ _ _))) (qiffSymm ((qrelEps R̆ₖ).2 φ θ)))
  have dT : QThm S (imp H (symDomCls (symEps T) =ₖ symParts (fun β α => β ⊂ₖ α) (symCdomCls R))) :=
    qeqTransUnder (qsyl e (qkfunDom.2 _ _)) (qeqTransUnder (qsyl (QL.t3_26 _ _) (qsyl (qoneConvL R) (qdomEps R̆ₖ)))
      (qput (QThm.mp (qsym33_2 R) (qrelCl.1.2 _ _))))
  have dR := qsyl (qsyl (QL.t3_26 (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T =ₖ R̆ₖ)) (qoneL (QL.t2_08 _))) (qdomEps (S := S) R)
  have main : QThm S (imp H ((symEps R ↾ₖ symDomCls (symEps T))̆ₖ =ₖ symEps T ↾ₖ symDomCls (symEps R))) :=
    qeqTransUnder (qsyl dT (qsyl ((qkfunLimCdom (symEps R)).2 _ _) (qkfunConv.2 _ _)))
      (qeqTransUnder (qsyl (QL.t3_26 _ _) (qconvEps R)) (qsyl (qeqTransUnder
        (qsyl e ((Double.symLimCdom (S := S)).2.1 _ _ _)) (qsyl dR ((qkfunLimCdom (symEps R̆ₖ)).2 _ _)))
          (hK.symm _ _)))
  qmprIff (qmprIff main (qput ((qrelDom.is (qkfunImg R).given).at ((qkfunLimCdom _).ext (Kind.ext_eqR hK _)))))
    (qviaPut qrelCnv (qkfunLimCdom _) (qput (qrelDom.is (qkfunImg T).given))
        (Kind.ext_desc _ fun _ => Kind.ext_eqL hK _))
/-- ✱72·55 `⊢ : R ∈ 1 → Cls . ⊃ . α ↿ R = R ↾ R̆''α = α ↿ R ↾ R̆''α`. PM's line (1), from `xRy . ⊃ : x ∈ α . ≡ . y ∈
    R̆''α` (`qacrossAt`). The second identity is had from it for values x and y, where PM has ✱35·11. -/
theorem q72_55 [Reducibility S] (α : Sym V (.cls k)) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (QF.and (α ↿ₖ R =ₖ R ↾ₖ R̆ₖ ʻʻₖ α) (R ↾ₖ R̆ₖ ʻʻₖ α =ₖ symLimBoth α R (R̆ₖ ʻʻₖ α)))) :=
  have at1 := fun φ θ => qacrossAt (S := S) (fun _ γ => q71_37 R _ γ) (QL.t2_08 (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) α φ θ
  have one := fun φ θ => qsyl (at1 φ θ) (qiffMp (QL.t5_32 _ _ _))
  qcomp
    (qrelEqUnder (qput (qgivenLimDom _ _)) (qput (qgivenLimCdom _ _)) fun φ θ => qimpIffTransL
      (qiffTrans (qsym35_1 α R _ _) (QL.t4_3 _ _)) (qimpIffTransR (one φ θ) (qiffSymm (qsym35_101 R _ _ _))))
    (qrelEqUnder (qput (qgivenLimCdom _ _)) (qput (qgivenLimBoth _ _ _)) fun φ θ => qimpIffTransL
      (qiffTrans (qsym35_101 R _ _ _) (QL.t4_24 _)) (qimpIffTransR (Kind.qimpAndIffCongr (qimpIffSymm (one φ θ))
        (qput (QL.t4_2 _))) (qiffSymm (qiffTrans (qsym35_102 α R _ _ _) (qiffTrans (qandCongrL _ (QL.t4_3 _ _))
          (qiffI (qcomp (QL.t3_26 _ _) (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _)))
            (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))))))
/-- ✱72·551 `⊢ : R ∈ Cls → 1 . ⊃ . R ↾ β = (R''β) ↿ R = (R''β) ↿ R ↾ β`. The lines of ✱72·55 for R̆. -/
theorem q72_551 [Reducibility S] (β : Sym V (.cls l)) : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (R ↾ₖ β =ₖ (R ʻʻₖ β) ↿ₖ R) ((R ʻʻₖ β) ↿ₖ R =ₖ symLimBoth (R ʻʻₖ β) R β))) :=
  have at1 := fun φ θ => qacrossAt (S := S) (fun _ γ => q71_371 R _ γ) (qconvMany R) β θ φ
  have one := fun φ θ => qsyl (qimpImpTrans (qput (qiffMpr (qsym31_11 R _ _))) (at1 φ θ)) (qiffMp (QL.t5_32 _ _ _))
  qcomp
    (qrelEqUnder (qput (qgivenLimCdom _ _)) (qput (qgivenLimDom _ _)) fun φ θ => qimpIffTransL
      (qsym35_101 R β _ _) (qimpIffTransR (one φ θ) (qiffSymm (qiffTrans (qsym35_1 _ R _ _) (QL.t4_3 _ _)))))
    (qrelEqUnder (qput (qgivenLimDom _ _)) (qput (qgivenLimBoth _ _ _)) fun φ θ => qimpIffTransL
      (qiffTrans (qiffTrans (qsym35_1 _ R _ _) (QL.t4_3 _ _)) (QL.t4_24 _)) (qimpIffTransR (Kind.qimpAndIffCongr
        (qput (QL.t4_2 _)) (qimpIffSymm (one φ θ))) (qiffSymm (qiffTrans (qsym35_102 _ R β _ _)
          (qiffTrans (qandCongrL _ (QL.t4_3 _ _)) (qiffI
              (qcomp (QL.t3_26 _ _) (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
            (QL.t3_27 _ _))) (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))))))
end Return
/-- ✱72·57 `⊢ : Q ↾ λ ∈ 1 → Cls . λ = Q̆''μ . ⊃ . μ ∩ D'Q = Q''λ`. From ✱71·17 and ✱37·1·105: if xQy and y ∈ λ, there
    is a z ∈ μ with zQy, and z = x. PM's Dem. goes through but is not followed. ✱72·5 gives μ ∩ D'(Q ↾ λ) in its line
    (4), `Q ↾ λ ∈ 1 → Cls . ⊃ . (Q ↾ λ)''(λ ↿ Q̆)''μ = μ ∩ D'Q`, and this is μ ∩ D'Q if λ = Q̆''μ, as the proposition
    supposes. The line is printed without that hypothesis, and with the printed one alone it does not hold for every
    Q, λ and μ (`check_star72_57_line_4`). Q has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star72_57_without_given`). -/
theorem q72_57 [Reducibility S] {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) (lam : Sym V (.cls l))
    (μ : Sym V (.cls k)) : QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (lam =ₖ Q̆ₖ ʻʻₖ μ))
      (symDesc (𝐃ₖ ʻₖ Q) fun γ => μ ∩ₖ γ =ₖ Q ʻʻₖ lam)) :=
  let H := QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (lam =ₖ Q̆ₖ ʻʻₖ μ)
  have inL := fun θ => qsyl (QL.t3_27 (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (lam =ₖ Q̆ₖ ʻʻₖ μ))
      (qextMemCls (S := S) (Arg.app l θ) _ _)
  qdomPut (qput hQ) ((qmapInterR μ).ext (Kind.ext_eqL (Arg.isKind _) _)) (qsymEqH (qgivenInter _ _) (qsymGivenImg _ _)
    fun φ =>
      let x := Arg.app (V := V) k φ
      qiffUnder
        (QThm.mp (qsyl (qandR (qsyl (qiffMp (qsym22_33 _ _ _)) (qandR (qiffMp (qsym33_13 Q x))))) (qsyl (qcomp
          (qandR (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qexR fun θ => qsyl (qcomp
            (qmprIff (qsyl (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
                (qsyl (QL.t3_27 _ _) (qiffMpr (qsym31_11 Q x _))))
              (qimgHas Q̆ₖ _ x μ)) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (inL θ)))) (QL.t3_27 _ _))
            (qimgHas Q x (Arg.app l θ) lam)))) (QL.t3_3 _ _ _))
        (QThm.mp (qsyl (qandR (qiffMp (qsym37_1 Q lam x))) (qexR fun θ =>
          let y := Arg.app (V := V) l θ
          have iy := qsyl (QL.t3_27 H (QF.and (y ∈ₖ lam) (symHolds x Q y))) (QL.t3_26 _ _)
          have xy := qsyl (QL.t3_27 H (QF.and (y ∈ₖ lam) (symHolds x Q y))) (QL.t3_27 _ _)
          have uniq := qsyl (QL.t3_26 H (QF.and (y ∈ₖ lam) (symHolds x Q y))) (qsyl (QL.t3_26 _ _)
            (qoneGives (S := S) (QL.t2_08 _)))
          qsyl (qcomp (qsyl (qcomp (QL.t2_08 _) (qsyl (qmpIff iy (qsyl (QL.t3_26 _ _) (inL θ)))
              (qiffMp (qsym37_105 Q μ y)))) (qexR fun η =>
                let z := Arg.app (V := V) k η
                have zx : QThm S (imp (QF.and (QF.and H (QF.and (y ∈ₖ lam) (symHolds x Q y)))
                    (QF.and (z ∈ₖ μ) (symHolds z Q y))) (z =ₖ x)) := qimpMpH (qcomp
                  (qsyl (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) iy))
                      (qiffMpr (qsym35_101 Q lam z y)))
                  (qsyl (qcomp (qsyl (QL.t3_26 _ _) xy) (qsyl (QL.t3_26 _ _) iy)) (qiffMpr (qsym35_101 Q lam x y))))
                  (qsyl (qsyl (QL.t3_26 _ _) uniq) (quniqAny _ z x y))
                qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl zx (qextMem μ z x))))
              (qsyl xy (qsyl (qsym33_14 Q φ θ) (QL.t3_26 _ _)))) (qiffMpr (qsym22_33 _ _ _)))) (QL.t3_3 _ _ _)))
/-! ## ✱72·59 to ✱72·66: R | R̆ and the principle of abstraction -/
section Back
variable {H : QF V} {A : Sym V (.rel k l)} {B : Sym V (.rel l k)} {D : Sym V (.cls k)}
/-- The lines of ✱72·59: `S | A | B = S ↾ D` under H, from A | B = I ↾ D under H, for any S, -/
theorem qprodReturn [Reducibility S] (hP : QThm S (imp H (A ❘ₖ B =ₖ 𝐈ₖ ↾ₖ D))) (T : Sym V (.rel j k)) :
    QThm S (imp H (T ❘ₖ A ❘ₖ B =ₖ T ↾ₖ D)) :=
  qeqTransUnder (qput (qsym34_21 T A B)) (qeqTransUnder (qsyl hP ((Double.symRProd (S := S)).2.2 T _ _))
      (qput (q50_6 T D)))
/-- and those of ✱72·6: S | A | B = S under K, if K implies H, that a predicative function gives S, and ᗡ'S ⊂ D, and H
    implies A | B = I ↾ D. -/
theorem qprodReturnAll [Reducibility S] {K : QF V} (hK : QThm S (imp K H)) (hP : QThm S (imp H (A ❘ₖ B =ₖ 𝐈ₖ ↾ₖ D)))
    {T : Sym V (.rel j k)} (gT : QThm S (imp K (symGiven T))) (s : QThm S (imp K (symCdomCls T ⊂ₖ D))) :
    QThm S (imp K (T ❘ₖ A ❘ₖ B =ₖ T)) := qeqTransUnder (qsyl hK (qprodReturn hP T)) (qlimAll gT s)
end Back
section Abstraction
variable (T : Sym V (.rel j k)) (R : Sym V (.rel k l))
/-- ✱72·59 `⊢ : R ∈ 1 → Cls . ⊃ . S | R | R̆ = S ↾ D'R`. PM's Dem., with ✱34·21 for the place of the brackets
    (`qprodReturn`). -/
theorem q72_59 [Reducibility S] :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => T ❘ₖ R ❘ₖ R̆ₖ =ₖ T ↾ₖ γ)) :=
  qdomPut (qmemGiven R _) ((qkfunLimCdom T).ext (Kind.ext_eqR (Arg.isKind _) _)) (qprodReturn (qprodDom R) T)
/-- ✱72·591 `⊢ : R ∈ Cls → 1 . ⊃ . S | R̆ | R = S ↾ ᗡ'R`. The lines of ✱72·59, with ✱71·191 for ✱71·19. -/
theorem q72_591 [Reducibility S] (T : Sym V (.rel j l)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => T ❘ₖ R̆ₖ ❘ₖ R =ₖ T ↾ₖ γ)) :=
  qcdomPut (qmemGiven R _) ((qkfunLimCdom T).ext (Kind.ext_eqR (Arg.isKind _) _)) (qprodReturn (qprodCdom R) T)
/-- A'X ⊂ B'Y implies FX ⊂ EY, for relations A and B that belong to F and E, and any X and Y. -/
theorem qsubBoth [Reducibility S] {A : Sym V (.rel (.cls k) m)} {F : Sym V m → Sym V (.cls k)} (hA : KRel S A F)
    {B : Sym V (.rel (.cls k) n)} {E : Sym V n → Sym V (.cls k)} (hB : KRel S B E) (X : Sym V m) (Y : Sym V n) :
    QThm S (imp (symDesc (A ʻₖ X) fun γ => symDesc (B ʻₖ Y) fun δ => γ ⊂ₖ δ) (F X ⊂ₖ E Y)) :=
  qmpIff (QL.t2_08 _) (hA.at2Under hB (qsyl (Kind.descE _) (qfnGiven A X)) (qsyl (qdescE2 _ _ _) (qfnGiven B Y))
    (fun _ => qextSubL _) fun _ => qextSubR _)
/-- ✱72·6 `⊢ : R ∈ 1 → Cls . ᗡ'S ⊂ D'R . ⊃ . S | R | R̆ = S` [✱72·59 . ✱35·452] The hint, for the classes
    (`qprodReturnAll`). -/
theorem q72_6 [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (ᗡₖ ʻₖ T) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => γ ⊂ₖ δ)) (T ❘ₖ R ❘ₖ R̆ₖ =ₖ T)) :=
  qprodReturnAll (QL.t3_26 _ _) (qprodDom R) (qsyl (QL.t3_27 _ _) (qcdomGiven T _))
    (qsyl (QL.t3_27 _ _) (qsubBoth qrelCdom qrelDom T R))
/-- ✱72·601 `⊢ : R ∈ Cls → 1 . ᗡ'S ⊂ ᗡ'R . ⊃ . S | R̆ | R = S`. The lines of ✱72·6, with ✱71·191 for ✱71·19
    (`qprodReturnAll`). -/
theorem q72_601 [Reducibility S] (T : Sym V (.rel j l)) : QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (ᗡₖ ʻₖ T) fun γ => symDesc (ᗡₖ ʻₖ R) fun δ => γ ⊂ₖ δ)) (T ❘ₖ R̆ₖ ❘ₖ R =ₖ T)) :=
  qprodReturnAll (QL.t3_26 _ _) (qprodCdom R) (qsyl (QL.t3_27 _ _) (qcdomGiven T _))
    (qsyl (QL.t3_27 _ _) (qsubBoth qrelCdom qrelCdom T R))
/-- ✱72·61 `⊢ : R ∈ 1 → Cls . ᗡ'S ⊂ D'R . ⊃ . S | R | R̆ | S̆ = S | S̆` [✱72·6 . ✱34·27] The hint. -/
theorem q72_61 [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (ᗡₖ ʻₖ T) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => γ ⊂ₖ δ)) (T ❘ₖ R ❘ₖ R̆ₖ ❘ₖ T̆ₖ =ₖ T ❘ₖ T̆ₖ)) :=
  qsyl (q72_6 T R) ((Double.symRProd (S := S)).2.1 _ _ _)
/-- ✱72·611 `⊢ : R ∈ Cls → 1 . ᗡ'S ⊂ ᗡ'R . ⊃ . S | R̆ | R | S̆ = S | S̆`. As ✱72·61, from ✱72·601. -/
theorem q72_611 [Reducibility S] (T : Sym V (.rel j l)) : QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (ᗡₖ ʻₖ T) fun γ => symDesc (ᗡₖ ʻₖ R) fun δ => γ ⊂ₖ δ)) (T ❘ₖ R̆ₖ ❘ₖ R ❘ₖ T̆ₖ =ₖ T ❘ₖ T̆ₖ)) :=
  qsyl (q72_601 R T) ((Double.symRProd (S := S)).2.1 _ _ _)
/-- S² = S and S = S̆ under H, from S = P and P² = P under H and P = P̆. -/
theorem qsquareOf [Reducibility S] {H : QF V} (T P : Sym V (.rel k k)) (h : QThm S (imp H (T =ₖ P)))
    (sq : QThm S (imp H (P ❘ₖ P =ₖ P))) (cv : QThm S (P =ₖ P̆ₖ)) : QThm S (imp H (QF.and (T ❘ₖ T =ₖ T) (T =ₖ T̆ₖ))) :=
  have hK := Arg.isKind (S := S) (V := V) (.rel k k)
  have h' := qsyl h (hK.symm _ _)
  qcomp (qeqTransUnder (qsyl h ((Double.symRProd (S := S)).2.1 _ _ _)) (qeqTransUnder
      (qsyl h ((Double.symRProd (S := S)).2.2 _ _ _)) (qeqTransUnder sq h')))
    (qeqTransUnder h (qeqTransUnder (qput cv) (qsyl h' (qkfunConv.2 _ _))))
/-- ✱72·62 `⊢ : R ∈ 1 → Cls . S = R | R̆ . ⊃ . S² = S . S = S̆`. PM's Dem. (`qsquareOf`). -/
theorem q72_62 [Reducibility S] (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T =ₖ R ❘ₖ R̆ₖ)) (QF.and (T ❘ₖ T =ₖ T) (T =ₖ T̆ₖ))) :=
  -- (2): R̆ | R | R̆ = R̆
  have two : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R̆ₖ ❘ₖ R ❘ₖ R̆ₖ =ₖ R̆ₖ)) :=
    qprodReturnAll (QL.t2_08 _) (qprodDom R) (qput (qkfunConv.1 R))
      (qput (QThm.mp (qsym22_42 (symDomCls R)) (qiffMp (QThm.mp (qsym33_21 R) (qextSubL (symDomCls R) _ _)))))
  qsquareOf T (R ❘ₖ R̆ₖ) (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qeqTransUnder (qput (qsym34_21 _ _ _)) (qeqTransUnder
    (qput (((Double.symRProd (S := S)).2.2 R _ _) |> QThm.mp (qsymEqSymm (qsym34_21 R̆ₖ R R̆ₖ))))
      (qsyl two ((Double.symRProd (S := S)).2.2 R _ _))))) (qsym34_7 R)
/-- ✱72·621 `⊢ :. R ∈ 1 → Cls . ⊃ : y(R̆ | R)z . ≡ . R'y = R'z`. PM's lines, those from ✱71·33·36 being line (1) of
    ✱71·54 (`qoneSameIff` of ✱71). -/
theorem q72_621 [Reducibility S] (y z : Sym V l) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (iff (symHolds y (R̆ₖ ❘ₖ R) z) (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v))) :=
  qimpIffTransL (qiffTrans (qsym34_1 R̆ₖ R y z) (q10_11_281 fun _ => qandCongrL _ (qsym31_11 R _ y)))
      (qoneSameIff R y z)
/-- ✱72·622 `⊢ :. R ∈ Cls → 1 . ⊃ : y(R | R̆)z . ≡ . R̆'y = R̆'z`. The lines of ✱72·621 for R̆. -/
theorem q72_622 [Reducibility S] (y z : Sym V k) : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (iff (symHolds y (R ❘ₖ R̆ₖ) z) (symDesc (R̆ₖ ʻₖ y) fun u => symDesc (R̆ₖ ʻₖ z) fun v => u =ₖ v))) :=
  qimpIffTransL (qiffTrans (qsym34_1 R R̆ₖ y z) (q10_11_281 fun _ => qandCongrL _ (qiffSymm (qsym31_11 R y _))))
    (qsyl (qconvMany R) (qoneSameIff R̆ₖ y z))
/-- ✱72·63 `⊢ : R ∈ Cls → 1 . S = R | R̆ . ⊃ . S² = S . S = S̆`. PM's Dem. (`qsquareOf`). -/
theorem q72_63 [Reducibility S] (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T =ₖ R ❘ₖ R̆ₖ)) (QF.and (T ❘ₖ T =ₖ T) (T =ₖ T̆ₖ))) :=
  -- (2): R | R̆ | R = R
  have two : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ❘ₖ R̆ₖ ❘ₖ R =ₖ R)) :=
    qprodReturnAll (QL.t2_08 _) (qprodCdom R) (qmemGiven R _) (qput (qsym22_42 _))
  qsquareOf T (R ❘ₖ R̆ₖ) (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qeqTransUnder (qput (qsymEqSymm (qsym34_21 _ _ _)))
    (qsyl two ((Double.symRProd (S := S)).2.1 _ _ R̆ₖ)))) (qsym34_7 R)
/-- S⃖ ↾ γ ∈ 1 → Cls, for any S and γ (✱72·12 . ✱71·26). -/
theorem qlimRelata [Reducibility S] (T : Sym V (.rel k l)) (γ : Sym V (.cls k)) : QThm S (T⃖ₖ ↾ₖ γ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) :=
  QThm.mp (qrelRelata T).one (q71_26 T⃖ₖ γ)
/-- ✱72·64 for the R that is Cnv'(S⃖ ↾ D'S), with S² ⪽ S for S² = S and the class that D'S is: `S² ⪽ S . S = S̆ . ⊃ .
    S = R | R̆`. -/
theorem qabstract [Reducibility S] (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (T ❘ₖ T ⪽ₖ T) (T =ₖ T̆ₖ)) (T =ₖ (T⃖ₖ ↾ₖ symDomCls T)̆ₖ ❘ₖ ((T⃖ₖ ↾ₖ symDomCls T)̆ₖ)̆ₖ)) :=
  let Q := T⃖ₖ ↾ₖ symDomCls T
  have g := (Arg.isKind (S := S) (V := V) k).red_p
  have hK := Arg.isKind (S := S) (V := V) (.cls k)
  qrelEqUnder (qsyl (QL.t3_27 _ _) (qeqGivenL T T̆ₖ)) (qput (qgivenRProd _ _)) fun φ θ =>
    -- y(R | R̆)z . ≡ . R̆'y = R̆'z . ≡ . y, z ∈ D'S . S⃖'y = S⃖'z
    have s := qiffTrans (qiffTrans (qiffTrans (qsym34_1 Q̆ₖ Q̆ₖ̆ₖ (Arg.app k φ) (Arg.app k θ)) (q10_11_281 fun _ =>
        qandIffCongr (qsym31_11 Q _ _) (qiffTrans (qsym31_11 Q̆ₖ _ _) (qsym31_11 Q _ _))))
        (QThm.mp (qlimRelata T _) (qoneSameIff (S := S) Q (Arg.app k φ) (Arg.app k θ))))
        (qiffTrans (qlimSame T⃖ₖ (symDomCls T) _ _)
            (qandCongrR _ (((qrelRelata T).is (g φ)).at2 ((qrelRelata T).is (g θ))
          (fun _ => Kind.ext_eqL hK _) fun _ => Kind.ext_eqR hK _)))
    qimpIffTransR (qsym34_85 T φ θ) (qiffSymm s)
/-- ✱72·64 `⊢ : S² = S . S = S̆ . R = Cnv'(S⃖ ↾ D'S) . ⊃ . R ∈ Cls → 1 . S = R | R̆`. PM's Dem. For its first links,
    by ✱72·622 and ✱31·34, line (1) of ✱71·54 is used for S⃖ ↾ D'S itself. ✱34·85 is used with y ∈ D'S beside z ∈ D'S,
    so that line (3) is not needed (`qabstract`). -/
theorem q72_64 [Reducibility S] (T : Sym V (.rel k k)) (R : Sym V (.rel k (.cls k))) : QThm S (imp
    (QF.and (QF.and (T ❘ₖ T =ₖ T) (T =ₖ T̆ₖ)) (symDesc (symFnVia 𝐂𝐧𝐯ₖ (fun γ => T⃖ₖ ↾ₖ γ) (𝐃ₖ ʻₖ T)) fun P => R =ₖ P))
    (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T =ₖ R ❘ₖ R̆ₖ))) :=
  let Q := T⃖ₖ ↾ₖ symDomCls T
  have hK := Arg.isKind (S := S) (V := V) (.rel k (.cls k))
  let H := QF.and (QF.and (T ❘ₖ T =ₖ T) (T =ₖ T̆ₖ))
    (symDesc (symFnVia 𝐂𝐧𝐯ₖ (fun γ => T⃖ₖ ↾ₖ γ) (𝐃ₖ ʻₖ T)) fun P => R =ₖ P)
  have gT : QThm S (imp H (symGiven T)) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qeqGivenL T T̆ₖ))
  have e : QThm S (imp H (R =ₖ Q̆ₖ)) := qmpIff (QL.t3_27 _ _) (qviaPut qrelCnv (qkfunLimCdom T⃖ₖ)
    (qdomPut gT (Kind.ext_eqL (Arg.isKind _) _) (qput ((Arg.isKind _).reflX (qkfunDom.1 T)))) (Kind.ext_eqR hK R))
  have e' := qsyl e (hK.symm _ _)
  qcomp (qmprIff (qput (QThm.mp (qlimRelata T _) (qconvOne 𝟏ₖ 𝐂𝐥𝐬ₖ (QL.t2_08 _)))) (qsyl e (qextMem _ _ _)))
    (qeqTransUnder (qsyl (QL.t3_26 _ _) (qsyl (qandMono (qeqSubR _ _) (QL.t2_08 _)) (qabstract T)))
      (qeqTransUnder (qsyl e' ((Double.symRProd (S := S)).2.1 _ _ _))
        (qsyl (qsyl e' (qkfunConv.2 _ _)) ((Double.symRProd (S := S)).2.2 _ _ _))))
/-- ✱72·65 `⊢ : S² = S . S = S̆ . ≡ . (∃R) . R ∈ Cls → 1 . S = R | R̆` [✱72·63·64] The hint, with the lines of ✱72·64
    for the R that is Cnv'(S⃖ ↾ D'S). The apparent variable R relates things to classes of things of the same type, as
    that R does. For a relation R of any other type the implication from right to left is ✱72·63. -/
theorem q72_65 [Reducibility S] (T : Sym V (.rel k k)) : QThm S (iff (QF.and (T ❘ₖ T =ₖ T) (T =ₖ T̆ₖ))
    (symEx fun R : Sym V (.rel k (.cls k)) => QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T =ₖ R ❘ₖ R̆ₖ))) :=
  have hK := Arg.isKind (S := S) (V := V) (.rel k k)
  have ext : Kind.Ext S (Arg.el (.rel k (.cls k))) fun R : Sym V (.rel k (.cls k)) =>
      QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T =ₖ R ❘ₖ R̆ₖ) := Kind.ext_and (qextMem _) fun _ _ => qsyl
    (qeqTransUnder ((Double.symRProd (S := S)).2.1 _ _ _)
        (qsyl (qkfunConv.2 _ _) ((Double.symRProd (S := S)).2.2 _ _ _)))
    (hK.congrR _ _ T)
  qiffI (qsyl (qcomp (qput (QThm.mp (qlimRelata T _) (qconvOne 𝟏ₖ 𝐂𝐥𝐬ₖ (QL.t2_08 _))))
      (qsyl (qandMono (qeqSubR _ _) (QL.t2_08 _)) (qabstract T))) (Kind.ex_at ext (qkfunConv.1 _)))
    (QThm.mp (q10_11 fun φ => q72_63 (Arg.app _ φ) T) (qiffMp (q10_23 _ _)))
/-- ✱72·66 `⊢ : S² ⪽ S . S = S̆ . ≡ . (∃R) . R ∈ Cls → 1 . S = R | R̆` [✱72·65 . ✱34·81] The hint. This is PM's
    principle of abstraction. R is as in ✱72·65. -/
theorem q72_66 [Reducibility S] (T : Sym V (.rel k k)) : QThm S (iff (QF.and (T ❘ₖ T ⪽ₖ T) (T =ₖ T̆ₖ))
    (symEx fun R : Sym V (.rel k (.cls k)) => QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T =ₖ R ❘ₖ R̆ₖ))) :=
  qiffTrans (qsym34_81 T) (q72_65 T)
end Abstraction

/-! ## ✱72·7 to ✱72·81 -/
/-- The lines of ✱72·7: A ↾ D ∈ 1 → 1 under H, if H implies R ∈ 1 → Cls, for a relation A that belongs to F, if y ∈ Fx
    and xRy agree, and x ∈ D implies ∃!Fx, at every value of the apparent variables x and y. -/
theorem qlimClsOne [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} (hR : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    {A : Sym V (.rel (.cls l) k)} {F : Sym V k → Sym V (.cls l)} (hA : KRel S A F)
    (hF : ∀ θ φ, QThm S (iff (Arg.app l θ ∈ₖ F (Arg.app k φ)) (symHolds (Arg.app k φ) R (Arg.app l θ))))
    {D : Sym V (.cls k)} (hD : ∀ φ, QThm S (imp (Arg.app k φ ∈ₖ D) (∃!ₖ F (Arg.app k φ)))) :
    QThm S (imp H (A ↾ₖ D ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  have g := (Arg.isKind (S := S) (V := V) k).red_p
  have hK := Arg.isKind (S := S) (V := V) (.cls l)
  qmprIff (q10_11_21 fun φ => q10_11_21 fun θ => QThm.mp (qsyl (qcomp (qcomp (QL.t3_26 _ _)
      (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (qiffMp ((hA.is (g φ)).at2 (hA.is (g θ)) (fun _ => Kind.ext_eqL hK _)
        fun _ => Kind.ext_eqR hK _))))) (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (hD φ)))))
      (qexR fun ζ =>
        let w := Arg.app (V := V) l ζ
        qimpMpH (qcomp (qsyl (QL.t3_27 _ _) (qiffMp (hF ζ φ))) (qsyl (qmpIff (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _)
          (qsyl (QL.t3_27 _ _) (qextMemCls w _ _)))) (qiffMp (hF ζ θ)))) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
            (qsyl (qoneGives hR) (quniqAny R _ _ w)))))) (QL.t3_3 _ _ _)) (qput (QThm.mp hA.one (q71_55 A D)))
section Lims
variable (R : Sym V (.rel k l))
/-- ✱72·7 with the class that D'R is, -/
theorem qrelataOne1 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R⃖ₖ ↾ₖ symDomCls R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qlimClsOne (QL.t2_08 _) (qrelRelata R) (fun _ _ => qmemRelata R _ _) fun _ => qiffMp (qsym33_4 R _)
/-- ✱72·71 with the class that ᗡ'R is. -/
theorem qreferentsOne1 [Reducibility S] : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R⃗ₖ ↾ₖ symCdomCls R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qlimClsOne (qconvMany R) (qrelReferents R) (fun _ _ => qiffTrans (qmemReferents R _ _) (qiffSymm (qsym31_11 R _ _)))
    fun _ => qiffMp (qsym33_41 R _)
/-- ✱72·7 `⊢ : R ∈ 1 → Cls . ⊃ . R⃖ ↾ D'R ∈ 1 → 1`. PM's lines, with R ∈ 1 → Cls, the hypothesis of the proposition,
    in line (2) (`qlimClsOne`). ✱71·18, which the line cites, has it. The line is printed without it, and so it does
    not hold for every R, y and z (`check_star72_7_line_2`). A common member of R⃖'y and R⃖'z gives y = z by ✱71·17,
    for ✱71·18. -/
theorem q72_7 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => R⃖ₖ ↾ₖ γ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qdomPut (qmemGiven R _) (qextLimMem _ _) (qrelataOne1 R)
/-- ✱72·71 `⊢ : R ∈ Cls → 1 . ⊃ . R⃗ ↾ ᗡ'R ∈ 1 → 1`. The lines of ✱72·7 for R̆ (`qlimClsOne`). -/
theorem q72_71 [Reducibility S] : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => R⃗ₖ ↾ₖ γ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qcdomPut (qmemGiven R _) (qextLimMem _ _) (qreferentsOne1 R)
/-- ✱72·72 `⊢ : R ∈ 1 → 1 . ⊃ . R⃗ ↾ ᗡ'R, R⃖ ↾ D'R ∈ 1 → 1`. ✱72·71 and ✱72·7, by ✱71·103. -/
theorem q72_72 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and
    (symDesc (ᗡₖ ʻₖ R) fun γ => R⃗ₖ ↾ₖ γ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => R⃖ₖ ↾ₖ γ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) :=
  qcomp (qsyl (qoneR (QL.t2_08 _)) (q72_71 R)) (qsyl (qoneL (QL.t2_08 _)) (q72_7 R))
end Lims
/-- A ↾ λ ∈ 1 → 1 under H, for a relation A that belongs to F, if H and `P, Q ∈ λ . FP = FQ` imply P = Q at every
    value of the apparent variables P and Q (✱71·55). -/
theorem qlimSideOne [Reducibility S] {A : Sym V (.rel (.cls m) (.rel k l))} {F : Sym V (.rel k l) → Sym V (.cls m)}
    (hA : KRel S A F) {H : QF V} (lam : Sym V (.cls (.rel k l)))
    (h : ∀ φ θ, QThm S (imp (QF.and H (QF.and (QF.and (Arg.app _ φ ∈ₖ lam) (Arg.app _ θ ∈ₖ lam))
      (F (Arg.app _ φ) =ₖ F (Arg.app _ θ)))) (Arg.app (.rel k l) φ =ₖ Arg.app (.rel k l) θ))) :
    QThm S (imp H (A ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  have g := (Arg.isKind (S := S) (V := V) (.rel k l)).red_p
  have hK := Arg.isKind (S := S) (V := V) (.cls m)
  qmprIff (q10_11_21 fun φ => q10_11_21 fun θ => QThm.mp (qsyl (qandR (qandR (qiffMp ((hA.is (g φ)).at2 (hA.is (g θ))
    (fun _ => Kind.ext_eqL hK _) fun _ => Kind.ext_eqR hK _)))) (h φ θ)) (QL.t3_3 _ _ _))
      (qput (QThm.mp hA.one (q71_55 A lam)))
/-- `p . (∃x) . φx . (∃y) . ψy . ⊃ . r`, if `p . φx . ψy . ⊃ . r` is proved for any x and y (✱11·54). -/
theorem qex2R {σ τ : Ty} {p C : QF V} {B : V σ → QF V} {E : V τ → QF V}
    (h : ∀ x y, QThm S (imp (QF.and p (QF.and (B x) (E y))) C)) : QThm S (imp (QF.and p (QF.and (ex B) (ex E))) C) :=
  qsyl (qandR (qiffMpr (q11_54 B E))) (qexR fun x => qexR fun y => h x y)
/-- The lines of ✱72·8: `λ ⊂ D'N . ⊃ . A ↾ λ ∈ 1 → 1`, for a relation A that belongs to F and a P that preserves
    identity, if RNy implies p and R = Py, and F(Py) and ι'y agree under p, at every value of the apparent variables R
    and y. In ✱72·8 N is x ↓, Py is x ↓ y, A is ᗡ, and p says that a predicative function gives x. -/
theorem qcouplesOne [Reducibility S] {N : Sym V (.rel (.rel k l) m)} {P : Sym V m → Sym V (.rel k l)} {p : QF V}
    (hN : ∀ φ θ, QThm S (imp (symHolds (Arg.app _ φ) N (Arg.app m θ)) (QF.and p (Arg.app _ φ =ₖ P (Arg.app m θ)))))
    (hP : KMap S P) {A : Sym V (.rel (.cls m) (.rel k l))} {F : Sym V (.rel k l) → Sym V (.cls m)} (hA : KRel S A F)
    (hF : ∀ θ, QThm S (imp p (F (P (Arg.app m θ)) =ₖ symUnit (Arg.app m θ)))) (lam : Sym V (.cls (.rel k l))) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ N) fun κ => lam ⊂ₖ κ) (A ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  have hK := Arg.isKind (S := S) (V := V) (.rel k l)
  have gm := (Arg.isKind (S := S) (V := V) m).red_p
  qlimSideOne hA lam fun φ θ =>
    let R := Arg.app (V := V) (.rel k l) φ
    let T := Arg.app (V := V) (.rel k l) θ
    have sub := fun φ => qsyl (qrelDom.imp (S := S) N (qextSubR lam)) (q10_1 _ φ)
    have ex := fun φ => qiffMp (qsym33_13 (S := S) N (Arg.app _ φ))
    qsyl (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qcomp
        (qsyl (qimpMpH (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_26 _ _) (sub φ)))
            (ex φ))
        (qsyl (qimpMpH (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qsyl (QL.t3_26 _ _) (sub θ)))
            (ex θ))))
      (qex2R fun ξ η =>
        let y := Arg.app (V := V) m ξ
        let z := Arg.app (V := V) m η
        let K := QF.and (F R =ₖ F T) (QF.and (symHolds R N y) (symHolds T N z))
        have a : QThm S (imp K (QF.and p (R =ₖ P y))) := qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (hN φ ξ))
        have b : QThm S (imp K (QF.and p (T =ₖ P z))) := qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (hN θ η))
        have c := fun {R : Sym V (.rel k l)} {ξ : V m.ty} (h : QThm S (imp K (QF.and p (R =ₖ P (Arg.app m ξ))))) =>
          qeqTransUnder (qsyl (qsyl h (QL.t3_27 _ _)) (hA.1.2 _ _)) (qsyl (qsyl h (QL.t3_26 _ _)) (hF ξ))
        have yz : QThm S (imp K (y =ₖ z)) := qmpIff (qeqTransUnder (qsyl (c a) ((Arg.isKind _).symm _ _))
          (qeqTransUnder (QL.t3_26 _ _) (c b))) (qunitEq (qput (gm ξ)))
        qeqTransUnder (qsyl a (QL.t3_27 _ _)) (qeqTransUnder (qsyl yz (hP _ _))
            (qsyl (qsyl b (QL.t3_27 _ _)) (hK.symm _ _))))
/-- ✱72·8 `⊢ : λ ⊂ D'x ↓ . ⊃ . ᗡ ↾ λ ∈ 1 → 1` [✱55·28·22 . ✱71·58] If P and Q are in λ and ᗡ'P = ᗡ'Q, then P = x ↓ y
    and Q = x ↓ z for some y and z (`qdownLPair`, for ✱55·22), ι'y = ι'z and P = Q; so ✱71·55, in the place of ✱71·58
    (`qcouplesOne`). Nothing is asked of x: if some P is in D'x ↓, some φ! gives x. -/
theorem q72_8 [Reducibility S] (x : Sym V k) (lam : Sym V (.cls (.rel k l))) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ (x ↓ₖ)) fun κ => lam ⊂ₖ κ) (ᗡₖ ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qcouplesOne (fun _ _ => qdownLPair _ x _) (qmapPairR x) qrelCdom (fun _ => qpairCdom (QL.t2_08 _) _) lam
/-- ✱72·81 `⊢ : λ ⊂ D'↓ x . ⊃ . D ↾ λ ∈ 1 → 1` [✱55·281·221 . ✱71·58] The lines of ✱72·8, with ✱55·221 for ✱55·22
    (`qcouplesOne`). -/
theorem q72_81 [Reducibility S] (x : Sym V l) (lam : Sym V (.cls (.rel k l))) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ (↓ₖ x)) fun κ => lam ⊂ₖ κ) (𝐃ₖ ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qcouplesOne (fun _ _ => qdownRPair _ _ x) (qmapPairL x) qrelDom (fun _ => qpairDom _ (QL.t2_08 _)) lam

/-! ## ✱72·9 to ✱72·94 -/
/-- `S ⪽ R . ⊃ : xSy . ⊃ . xRy`, for any x and y (✱23·46). -/
theorem qsubHolds [Reducibility S] (T R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (T ⪽ₖ R) (imp (symHolds x T y) (symHolds x R y))) :=
  QThm.mp (qsyl (QL.t3_22 _ _) (qsym23_46 T R x y)) (QL.t3_3 _ _ _)
section PartsOf
variable {R T : Sym V (.rel k l)}
/-- `xSy . ≡ . xRy . y ∈ ᗡ'S` under H, for the class that ᗡ'S is and values of the apparent variables x and y, if H
    implies R ∈ 1 → Cls and S ⪽ R: ✱72·92. -/
theorem qpartAt [Reducibility S] {H : QF V} (hR : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) (hT : QThm S (imp H (T ⪽ₖ R)))
    (φ : V k.ty) (θ : V l.ty) : QThm S (imp H (iff (symHolds (Arg.app k φ) T (Arg.app l θ))
      (QF.and (symHolds (Arg.app k φ) R (Arg.app l θ)) (Arg.app l θ ∈ₖ symCdomCls T)))) :=
  have s := fun φ => qsyl hT (qsyl (q10_1 _ φ) (q10_1 (fun θ => imp (symHolds (Arg.app k φ) T (Arg.app l θ))
    (symHolds (Arg.app k φ) R (Arg.app l θ))) θ))
  qiffUnder (QThm.mp (qcomp (QThm.mp (s φ) (QL.t3_31 _ _ _))
      (qsyl (QL.t3_27 _ _) (qsyl (qsym33_14 T φ θ) (QL.t3_27 _ _))))
      (QL.t3_3 _ _ _))
    (QThm.mp (qsyl (qcomp (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _)
      (qsyl (QL.t3_27 _ _) (qiffMp (qsym33_131 T _))))) (qexR fun η =>
        qmpIff (QL.t3_27 _ _) (qsyl (qimpMpH (qcomp
            (qimpMpH (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (s η))))
          (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (qoneGives hR)
            (quniqAny R (Arg.app k η) (Arg.app k φ) (Arg.app l θ)))))) (qextHoldsL T _ _ _)))) (QL.t3_3 _ _ _))
variable (R T : Sym V (.rel k l))
/-- ✱72·9 `⊢ :. R ∈ 1 → Cls . S ⪽ R . ⊃ : E!S'y . ≡ . R'y = S'y . ≡ . y ∈ ᗡ'S`. PM's Dem. ✱71·22 asks that some φ!
    give S. Each member of line (1) implies it, so that nothing is asked of S. -/
theorem q72_9 [Reducibility S] (y : Sym V l) : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R)) (QF.and
    (iff (symE (T ʻₖ y)) (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v))
    (iff (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v) (symDesc (ᗡₖ ʻₖ T) fun γ => y ∈ₖ γ)))) :=
  let H := QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R)
  -- (1), if a predicative function gives S
  have one : QThm S (imp H (iff (symE (T ʻₖ y)) (symDesc (ᗡₖ ʻₖ T) fun γ => y ∈ₖ γ))) :=
    qiffOfBothH (r := symGiven T) (qvalueGivenRel T y) (qcdomGiven T _)
        (QThm.mp (qimpIffSymm (qimpIffTransL (qinCdom T y)
      (qsyl (qoneClsSub (QL.t3_26 (symGiven T) H) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
          (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
        (qoneExists T y)))) (QL.t3_3 _ _ _))
  -- (2) and (3)
  have two : QThm S (imp H (iff (symE (T ʻₖ y)) (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v))) :=
    qiffUnder (qimpImpTransR (qimpImpTrans (qput (qsym30_32 (T ʻₖ y))) (qdescMonoH (T ʻₖ y)
        (G' := fun x => symDesc (R ʻₖ y) fun z => x =ₖ z) fun φ => qimpImpTrans
          (qsyl (QL.t3_27 _ _) (qsubHolds T R (Arg.app k φ) y))
          (qsyl (QL.t3_26 _ _) (qsyl (q71_36 R (Arg.app k φ) y) (QL.t3_27 _ _))))) (qdescTurn _ _))
      (qput (qdescE2 _ _ _))
  qcomp two (qimpIffTrans (qimpIffSymm two) one)
/-- ✱72·91 with the classes that ᗡ'(R ∸ S), ᗡ'R and ᗡ'S are, -/
theorem qcdomDiff [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R))
    (symCdomCls (R ∩̇ₖ ∸ₖT) =ₖ (symCdomCls R) −ₖ symCdomCls T)) :=
  qsymEqH (qkfunCdom.1 _) (qgivenInter _ _) fun θ =>
    let y := Arg.app (V := V) l θ
    let H := QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R)
    -- (1), and xRy . ⊃ : ∼(xSy) . ≡ . y ∼∈ ᗡ'S
    have e : ∀ φ, QThm S (imp H (iff (symHolds (Arg.app k φ) (R ∩̇ₖ ∸ₖT) y)
        (QF.and (symHolds (Arg.app k φ) R y) (y ∼∈ₖ symCdomCls T)))) := fun φ =>
      qimpIffTransL (qiffTrans (qsym23_33 R _ _ _) (qandCongrR _ (qcomplRAt T φ θ)))
          (qsyl (QThm.mp (qnegUnder (qimpIffTrans
        (qimpIffTransR (qsyl (QL.t3_26 _ _) (qpartAt (QL.t3_26 _ _) (QL.t3_27 _ _) φ θ)) (QL.t4_3 _ _))
          (qimpIffSymm (qsyl (QL.t3_27 H _) (QL.t4_73 _ _))))) (QL.t3_3 _ _ _)) (qiffMp (QL.t5_32 _ _ _)))
    qimpIffTransL (qsym33_131 _ y) (qimpIffTransR (Kind.qimpEx e) (qiffTrans (qex_and_perm _ _) (qiffSymm (qiffTrans
      (qsym22_32 _ _ y) (qandCongrL _ (qsym33_131 R y))))))
/-- ✱72·91 `⊢ : R ∈ 1 → Cls . S ⪽ R . ⊃ . ᗡ'(R ∸ S) = ᗡ'R − ᗡ'S`. PM's line (1). Then, where xRy, xSy is equivalent to
    y ∈ ᗡ'S, which is ✱72·92 for values x and y (`qpartAt`); PM has ✱71·36, ✱14·15 and ✱72·9. S, `T` in Lean, has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star72_91_without_given`). -/
theorem q72_91 [Reducibility S] {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R)) (symDesc (ᗡₖ ʻₖ (R ∩̇ₖ ∸ₖT)) fun γ => symDesc (ᗡₖ ʻₖ R) fun δ =>
      symDesc (ᗡₖ ʻₖ T) fun ε => γ =ₖ δ −ₖ ε)) :=
  have hK := Arg.isKind (S := S) (V := V) (.cls l)
  qcdomPut (qput (qgivenRInter _ _)) (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL hK _)
    (qmprIff (qcdomDiff R T) (qrelCdom.at2Under qrelCdom (qsyl (QL.t3_26 _ _) (qmemGiven R _)) (qput hT)
      (fun δ => (qmapDiffL δ).ext (Kind.ext_eqR hK _)) fun γ => (qmapDiffR γ).ext (Kind.ext_eqR hK _)))
/-- ✱72·911 with the classes that D'(R ∸ S), D'R and D'S are. -/
theorem qdomDiff [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ⪽ₖ R))
    (symDomCls (R ∩̇ₖ ∸ₖT) =ₖ (symDomCls R) −ₖ symDomCls T)) :=
  have c : QThm S ((R ∩̇ₖ ∸ₖT)̆ₖ =ₖ R̆ₖ ∩̇ₖ ∸ₖ(T̆ₖ)) := qsymEqTrans (qsym31_14 R ∸ₖT)
      (QThm.mp (qsym31_16 T) (qmapRInterR R̆ₖ _ _))
  qeqTransUnder (qput (qsymEqTrans (qsym33_21 _) (QThm.mp c (qkfunCdom.2 _ _)))) (qeqTransUnder
    (qsyl (qandMono (qconvMany R) (qiffMp (qsym31_4 T R))) (qcdomDiff R̆ₖ T̆ₖ))
    (qput (qsymEqTrans (QThm.mp (qsymEqSymm (qsym33_21 R)) (qmapDiffL _ _ _)) (QThm.mp (qsymEqSymm (qsym33_21 T))
      (qmapDiffR _ _ _)))))
/-- ✱72·911 `⊢ : R ∈ Cls → 1 . S ⪽ R . ⊃ . D'(R ∸ S) = D'R − D'S`. ✱72·91 for R̆ and S̆, with the classes
    (`qdomDiff`). S, `T` in Lean, has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star72_911_without_given`). -/
theorem q72_911 [Reducibility S] {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ⪽ₖ R)) (symDesc (𝐃ₖ ʻₖ (R ∩̇ₖ ∸ₖT)) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ =>
      symDesc (𝐃ₖ ʻₖ T) fun ε => γ =ₖ δ −ₖ ε)) :=
  have hK := Arg.isKind (S := S) (V := V) (.cls k)
  qdomPut (qput (qgivenRInter _ _)) (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL hK _)
    (qmprIff (qdomDiff R T) (qrelDom.at2Under qrelDom (qsyl (QL.t3_26 _ _) (qmemGiven R _)) (qput hT)
      (fun δ => (qmapDiffL δ).ext (Kind.ext_eqR hK _)) fun γ => (qmapDiffR γ).ext (Kind.ext_eqR hK _)))
/-- ✱72·92 `⊢ : R ∈ 1 → Cls . S ⪽ R . ⊃ . S = R ↾ ᗡ'S`. PM's line (1). For line (3), if xRy and y ∈ ᗡ'S, there is a z
    with zSy, hence zRy, and z = x by ✱71·17 (`qpartAt`); PM has ✱71·36, ✱72·9, ✱14·142 and ✱30·31. S, `T` in Lean,
    has the premise that some φ! gives it, which PM does not print (`not_qthm_star72_92_without_given`). -/
theorem q72_92 [Reducibility S] {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R)) (symDesc (ᗡₖ ʻₖ T) fun γ => T =ₖ R ↾ₖ γ)) :=
  qcdomPut (qput hT) ((qkfunLimCdom R).ext (Kind.ext_eqR (Arg.isKind _) _)) (qrelEqUnder (qput hT)
    (qput (qgivenLimCdom _ _)) fun φ θ => qimpIffTransR (qpartAt (QL.t3_26 _ _) (QL.t3_27 _ _) φ θ)
      (qiffSymm (qsym35_101 R _ _ _)))
/-- ✱72·921 `⊢ : R ∈ Cls → 1 . S ⪽ R . ⊃ . S = (D'S) ↿ R`. The lines of ✱72·92 for R̆ and S̆ (`qpartAt`). S, `T` in
    Lean, has the premise that some φ! gives it, which PM does not print (`not_qthm_star72_921_without_given`). -/
theorem q72_921 [Reducibility S] {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ⪽ₖ R)) (symDesc (𝐃ₖ ʻₖ T) fun γ => T =ₖ γ ↿ₖ R)) :=
  qdomPut (qput hT) (KMap.ext (F := fun γ => γ ↿ₖ R) (fun γ γ' => (Double.symLimDom (S := S)).2.1 γ γ' R)
      (Kind.ext_eqR (Arg.isKind _) _)) (qrelEqUnder (qput hT) (qput (qgivenLimDom _ _)) fun φ θ =>
    qimpIffTransL (qiffSymm (qsym31_11 T _ _)) (qimpIffTransR (qsyl (qandMono (qconvMany R) (qiffMp (qsym31_4 T R)))
      (qpartAt (QL.t3_26 _ _) (QL.t3_27 _ _) θ φ)) (qiffTrans (qandIffCongr (qsym31_11 R _ _)
        (QThm.mp (qsymEqSymm (qsym33_21 T)) (qextMemCls _ _ _)))
            (qiffTrans (QL.t4_3 _ _) (qiffSymm (qsym35_1 _ R _ _))))))
/-- `G(ιx)(φx) . ≡ : E!(ιx)(φx) : φx . ⊃_x . Gx`, for an extensional G (✱14·21·25). -/
theorem qdescEvery [Reducibility S] (Φ : Sym V k → QF V) {G : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G) :
    QThm S (iff (symDesc Φ G) (QF.and (symE Φ) (symAll fun x => imp (Φ x) (G x)))) :=
  qiffTrans (qiffTrans (QThm.mp (Kind.descE G) (qiffMp (QL.t4_71 _ _))) (QL.t4_3 _ _))
    (QThm.mp ((Arg.isKind k).d30_33_all hG) (qiffMp (QL.t5_32 _ _ _)))
/-- `y ∈ ᗡ'R . ⊃_y . (R'y)Sy : ≡ . E!!R''ᗡ'R . R ⪽ S`, for the class that ᗡ'R is: PM's Dem. of ✱72·93 up to its last
    line. -/
theorem qeveryValue [Reducibility S] : QThm S (iff (symAll fun y => imp (y ∈ₖ symCdomCls R)
    (symDesc (R ʻₖ y) fun x => symHolds x T y)) (QF.and (E‼ₖ R ʻʻ symCdomCls R) (R ⪽ₖ T))) :=
  qiffTrans (q10_11_271 fun θ => qiffTrans (qimpIffCongr (QL.t4_2 _) (qdescEvery (R ʻₖ Arg.app l θ)
      (qextHoldsL T (Arg.app l θ)))) (qiffSymm (QL.t4_76 _ _ _))) (qiffTrans (q10_22 _ _) (qandCongrR _
    (qiffTrans (q10_11_271 fun θ => qiffTrans (qiffSymm (q10_21 _ _)) (q10_11_271 fun φ => qiffI
      (qsyl (QL.t3_31 _ _ _) (QThm.mp (qcomp (qsyl (qsym33_14 R φ θ) (QL.t3_27 _ _)) (QL.t2_08 _)) (QL.t2_06 _ _ _)))
        (QL.t2_02 _ _))) (q11_2 _))))
/-- ✱72·93 `⊢ :. R ∈ 1 → Cls . R ⪽ S . ≡ : y ∈ ᗡ'R . ⊃_y . (R'y)Sy`. PM's Dem. (`qeveryValue`). R has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star72_93_without_given`). -/
theorem q72_93 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (T : Sym V (.rel k l)) :
    QThm S (iff (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ⪽ₖ T)) (symAll fun y => imp (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ)
      (symDesc (R ʻₖ y) fun x => symHolds x T y))) :=
  qiffTrans (qandCongrL _ (qiffTrans (q71_16 R) ((qrelCdom.is hR).at (qextImgE R))))
      (qiffTrans (qiffSymm (qeveryValue R T))
    (q10_11_271 fun _ => QThm.mp (qiffSymm (qinCdom R _)) (QL.t4_84 _ _ _)))
/-- ✱72·931 `⊢ :. R ∈ Cls → 1 . R ⪽ S . ≡ : x ∈ D'R . ⊃_x . xS(R̆'x)`. The lines of ✱72·93 for R̆ and S̆
    (`qeveryValue`). R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star72_931_without_given`). -/
theorem q72_931 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (T : Sym V (.rel k l)) :
    QThm S (iff (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ⪽ₖ T)) (symAll fun x => imp (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ)
      (symDesc (R̆ₖ ʻₖ x) fun y => symHolds x T y))) :=
  qiffTrans (qandIffCongr (qiffTrans (q71_211 hR)
      (qiffTrans (q71_16 R̆ₖ) ((qrelCdom.is (qkfunConv.1 R)).at (qextImgE R̆ₖ))))
      (qsym31_4 R T)) (qiffTrans (qiffSymm (qeveryValue R̆ₖ T̆ₖ)) (q10_11_271 fun _ =>
    qimpIffCongr (qiffSymm (qinDomConv R _)) (qdescIff _ fun _ => qsym31_11 T _ _)))
/-- ✱72·94 `⊢ :. R, S ∈ 1 → Cls . ⊃ : ∃̇!R ∩̇ S . ≡ . (∃y) . R'y = S'y`. PM's Dem., with ✱71·33 for its last link,
    where PM has ✱14·205. -/
theorem q72_94 [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (iff (∃̇!ₖ (R ∩̇ₖ T))
    (symEx fun y => symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v))) :=
  qimpIffTransL (qiffTrans (q10_11_281 fun _ => q10_11_281 fun _ => qsym23_33 R T _ _) (q11_23 _))
    (Kind.qimpEx fun θ => qimpIffSymm (qimpIffTrans (qsyl (QL.t3_26 _ _) (qoneSome R (Arg.app l θ) fun u =>
      symDesc (T ʻₖ Arg.app l θ) fun v => u =ₖ v)) (Kind.qimpEx fun φ => qsyl (qsyl (QL.t3_27 _ _)
        (q71_36 T (Arg.app k φ) (Arg.app l θ))) (qandCongrRImp _ _ _))))
end PartsOf
/-! ## The notions for terms -/
/-- The first part of ✱72·242, ✱72·44 and ✱72·92 without a premise, for relations R and S between terms, any function
    φ of a term, and classes α and β of terms. -/
theorem check_star72_terms [Reducibility S] {a b : Ty} (R T : Sym V (.rel (.ind a) (.ind b))) (z : V a) (w : V b)
    (φ : V a → QF V) (α β : Sym V (.cls (.ind a))) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff (symDesc (symFnVia R (fun y => y) (R̆ₖ ʻₖ z)) φ)
      (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => symMem (k := .ind a) z γ) (φ z)))) ∧
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ))
      (symDesc (𝐃ₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (R̆ₖ ʻʻₖ α =ₖ R̆ₖ ʻʻₖ β)) (α =ₖ β)) ∧
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R)) (symDesc (ᗡₖ ʻₖ T) fun γ => T =ₖ R ↾ₖ γ)) :=
  ⟨qsyl (q72_242 R (Kind.ext_ind φ) (ψ := fun _ => symGiven R) (Kind.ext_const _) z w) (QL.t3_26 _ _),
    q72_44 R (Arg.given_cls α) (Arg.given_cls β), q72_92 R (Arg.given_rel T)⟩
/-- Line (4) of PM's Dem. of ✱72·57, with only the hypothesis that is printed on it, is false at Q = I, λ = Λ and μ =
    V: I ↾ Λ is in 1 → Cls, the left member of the identity is Λ, and the right is V. Here λ is not Q̆''μ, as the
    proposition supposes it to be. -/
theorem check_star72_57_line_4 [Reducibility S] (x : V k.ty) : QThm S
    (.neg (imp ((𝐈ₖ : Sym V (.rel k k)) ↾ₖ Λₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (𝐃ₖ ʻₖ (𝐈ₖ : Sym V (.rel k k))) fun γ => (𝐈ₖ ↾ₖ Λₖ) ʻʻₖ (Λₖ ↿ₖ 𝐈ₖ̆ₖ) ʻʻₖ 𝐕ₖ =ₖ 𝐕ₖ ∩ₖ γ))) :=
  let γ := (Λₖ ↿ₖ (𝐈ₖ : Sym V (.rel k k))̆ₖ) ʻʻₖ 𝐕ₖ
  have one : QThm S ((𝐈ₖ : Sym V (.rel k k)) ↾ₖ Λₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) := QThm.mp qidentOne.1 (q71_26 𝐈ₖ Λₖ)
  have l : QThm S (((𝐈ₖ : Sym V (.rel k k)) ↾ₖ Λₖ) ʻʻₖ γ =ₖ Λₖ) := QThm.mp
      (QThm.mp (qsym37_15 (𝐈ₖ ↾ₖ Λₖ) γ) (qiffMp (QThm.mp
    (qsymEqTrans (qsym37_401 𝐈ₖ Λₖ) (qsym37_29 𝐈ₖ)) (qextSubR _ _ _)))) (qiffMpr (qsym24_13 (qsymGivenImg _ _)))
  have r : QThm S (𝐕ₖ ∩ₖ symDomCls (𝐈ₖ : Sym V (.rel k k)) =ₖ 𝐕ₖ) :=
    qsymEqTrans (QThm.mp qdomIdent.1 (qmapInterR _ _ _)) (qsym24_26 qgivenUniv)
  QThm.mp (qsym24_1 x) (QThm.mp (qsyl (qsyl (qimpMpH (qput one) (QL.t2_08 _)) (qiffMp ((qrelDom.is qgivenIdent).at
    ((qmapInterR _).ext (Kind.ext_eqR (Arg.isKind _) _)))))
        (qeqTransUnder (qput (qsymEqSymm l)) (qeqTransUnder (QL.t2_08 _) (qput r))))
      (QL.t2_16 _ _))
/-- Line (2) of PM's Dem. of ✱72·7, `y, z ∈ D'R . R⃖'y = R⃖'z . ⊃ . y = z`, with only the hypothesis that is printed
    on it. It does not hold for every y and z at R = V̇, a relation between classes: R⃖'y and R⃖'z are both V, and the
    line would give Λ = V. This R is not in 1 → Cls, as the proposition supposes R to be. -/
theorem check_star72_7_line_2 [Reducibility S] (x : V k.ty) :
    let R : Sym V (.rel (.cls k) (.cls k)) := 𝐕̇ₖ
    QThm S (.neg (symAll fun y => symAll fun z => imp (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => y ∈ₖ γ)
      (symDesc (𝐃ₖ ʻₖ R) fun γ => z ∈ₖ γ)) (symDesc (R⃖ₖ ʻₖ y) fun u => symDesc (R⃖ₖ ʻₖ z) fun v => u =ₖ v))
        (y =ₖ z))) :=
  let R : Sym V (.rel (.cls k) (.cls k)) := 𝐕̇ₖ
  have g := (Arg.isKind (S := S) (V := V) (.cls k)).red_p
  have hK := Arg.isKind (S := S) (V := V) (.cls (.cls k))
  have hC := Arg.isKind (S := S) (V := V) (.cls k)
  have hold := fun φ θ => qsym25_104 (S := S) (g φ) (g θ)
  have inD := fun φ => QThm.mp (QThm.mp (QThm.mp (hold φ φ) (qsym33_14 R φ φ)) (QL.t3_26 _ _)) (qiffMpr (qinDom R _))
  have same := fun φ θ => qsymEqI (S := S) ((qkfunRelata R).1 (Arg.app (.cls k) φ))
    ((qkfunRelata R).1 (Arg.app (.cls k) θ)) fun χ => qiffI (qput (QThm.mp (hold θ χ) (qiffMpr (qmemRelata R _ _))))
      (qput (QThm.mp (hold φ χ) (qiffMpr (qmemRelata R _ _))))
  have same' := fun φ θ => QThm.mp (same φ θ) (qiffMpr (((qrelRelata R).is (g φ)).at2 ((qrelRelata R).is (g θ))
    (fun _ => Kind.ext_eqL hK _) fun _ => Kind.ext_eqR hK _))
  have t := fun φ θ => QThm.mp (qandI (qandI (inD φ) (inD θ)) (same' φ θ))
    (QL.t2_27 _ (Arg.app (.cls k) φ =ₖ Arg.app (.cls k) θ))
  have toEq : QThm S (imp (symAll fun y : Sym V (.cls k) => symAll fun z => y =ₖ z) ((Λₖ : Sym V (.cls k)) =ₖ 𝐕ₖ)) :=
    qsyl (Kind.all_at (Kind.ext_all fun _ => Kind.ext_eqL hC _) qgivenNull) (Kind.all_at (Kind.ext_eqR hC _) qgivenUniv)
  QThm.mp (qsym24_1 x) (QThm.mp (qsyl (q10_11_21 fun φ => q10_11_21 fun θ =>
    qsyl (qsyl (q10_1 _ φ) (q10_1 _ θ)) (t φ θ)) toEq) (QL.t2_16 _ _))
/-! ## What the premises are for -/
/-- If (↓ x)_∈ ∈ 1 → 1, then a predicative function gives x: otherwise (↓ x)''Λ and (↓ x)''V are both Λ. φ shows that
    the type of y ↓ x's y has an element. -/
theorem qdownNeeds [Reducibility S] (x : Sym V l) (φ : V k.ty)
    (h : QThm S (symEps ((↓ₖ x) : Sym V (.rel (.rel k l) k)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) : QThm S (symGiven x) :=
  let A := ((↓ₖ x) : Sym V (.rel (.rel k l) k))
  have n : ∀ β, QThm S (imp (.neg (symGiven x)) (A ʻʻₖ β =ₖ Λₖ)) := fun β => qsyl (q10_11_21 fun ρ =>
    QThm.mp (qmemDownRGiven x β (Arg.app (.rel k l) ρ)) (QL.t2_16 _ _)) (qiffMp (qsym24_15 (qsymGivenImg A β)))
  have s : QThm S (imp (.neg (symGiven x)) ((Λₖ : Sym V (.cls k)) =ₖ 𝐕ₖ)) := qsyl
      (qcomp (qput (QThm.mp h (qoneR (QL.t2_08 _))))
      (qmprIff (qeqTransUnder (n Λₖ) (qsyl (n 𝐕ₖ) ((Arg.isKind _).symm _ _))) (qput (((qrelEps A).is qgivenNull).at2
        ((qrelEps A).is qgivenUniv) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _)
            _))))
    (q71_531 (symEps A) Λₖ 𝐕ₖ)
  QThm.mp (QThm.mp (qsym24_1 φ) (QThm.mp s (QL.t2_16 _ _))) (QL.t2_14 _)
/-- `θ = φ . ⊃ : ψφ . ⊃ . ψ(ιX)(ΦX)`, if θ = (ιX)(ΦX) is proved, for any function ψ, extensional or not, and values θ
    and φ of apparent variables. -/
theorem qdescPoint [Reducibility S] {Φ ψ : Sym V k → QF V} {θ : V k.ty}
    (e : QThm S (symDesc Φ fun u => Arg.app k θ =ₖ u)) (φ : V k.ty) :
    QThm S (imp (Arg.app k θ =ₖ Arg.app k φ) (imp (ψ (Arg.app k φ)) (symDesc Φ ψ))) :=
  QThm.mp (qsyl (qcomp (QL.t2_08 _) (qput e)) (qexR fun _ => qsyl (qcomp (q10_11_21 fun ξ =>
      qimpIffTrans (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (q10_1 _ ξ))) (qsyl (qeqTransUnder (qsyl (QL.t3_27 _ _)
        (qsyl (QL.t3_27 _ _) ((Arg.isKind _).symm _ _))) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
            ((Arg.isKind _).congrR _ _ _)))
    (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (q10_24 (fun φ => QF.and (.all fun ξ => iff (Φ (Arg.app k ξ))
      (Arg.app k ξ =ₖ Arg.app k φ)) (ψ (Arg.app k φ))) φ))) (QL.t3_3 _ _ _)
/-- θ = I'θ and θ = Ĭ'θ, for a value θ of an apparent variable; -/
theorem qidentVal [Reducibility S] (θ : V k.ty) : QThm S (symDesc (𝐈ₖ ʻₖ Arg.app k θ) fun u => Arg.app k θ =ₖ u) ∧
    QThm S (symDesc (𝐈ₖ̆ₖ ʻₖ Arg.app k θ) fun u => Arg.app k θ =ₖ u) :=
  have i : QThm S (symHolds (Arg.app k θ) 𝐈ₖ (Arg.app k θ)) := QThm.mp ((Arg.isKind _).refl θ) (qiffMpr (q50_1 _ _))
  ⟨QThm.mp i (qiffMpr (QThm.mp qidentOne.1 (q71_36 𝐈ₖ _ _))), QThm.mp i
      (qiffMpr (QThm.mp qidentOne.2 (q71_361 𝐈ₖ _ _)))⟩
/-- θ ∈ D'I and θ ∈ ᗡ'I; -/
theorem qidentIn [Reducibility S] (θ : V k.ty) : QThm S (symDesc (𝐃ₖ ʻₖ 𝐈ₖ) fun γ => Arg.app k θ ∈ₖ γ) ∧
    QThm S (symDesc (ᗡₖ ʻₖ 𝐈ₖ) fun γ => Arg.app k θ ∈ₖ γ) :=
  have m := QThm.mp (QThm.mp ((Arg.isKind _).refl θ) (qiffMpr (q50_1 _ _))) (qsym33_14 𝐈ₖ θ θ)
  ⟨QThm.mp (QThm.mp m (QL.t3_26 _ _)) (qiffMpr (qinDom 𝐈ₖ _)), QThm.mp (QThm.mp m (QL.t3_27 _ _))
      (qiffMpr (qinCdom 𝐈ₖ _))⟩
/-- θ = I'Ĭ'θ and θ = Ĭ'I'θ (✱72·24·241). -/
theorem qidentVia [Reducibility S] (θ : V k.ty) :
    QThm S (symDesc (symFnVia 𝐈ₖ (fun y => y) (𝐈ₖ̆ₖ ʻₖ Arg.app k θ)) fun u => Arg.app k θ =ₖ u) ∧
    QThm S (symDesc (symFnVia 𝐈ₖ̆ₖ (fun y => y) (𝐈ₖ ʻₖ Arg.app k θ)) fun u => Arg.app k θ =ₖ u) :=
  ⟨QThm.mp (qidentIn θ).1 (qiffMp (QThm.mp q72_17 (q72_24 𝐈ₖ _))), QThm.mp (qidentIn θ).2
      (qiffMp (QThm.mp q72_17 (q72_241 𝐈ₖ _)))⟩
/-- Λ̇''γ = Λ, -/
theorem qnullImgR [Reducibility S] (γ : Sym V (.cls l)) : QThm S ((Λ̇ₖ : Sym V (.rel k l)) ʻʻₖ γ =ₖ Λₖ) :=
  QThm.mp (QThm.mp (qsym37_15 Λ̇ₖ γ) (qiffMp (QThm.mp qnullSides.2 (qextSubR _ _ _))))
      (qiffMpr (qsym24_13 (qsymGivenImg _ _)))
/-- and the same for the converse of Λ̇. -/
theorem qnullImgConv [Reducibility S] (γ : Sym V (.cls k)) : QThm S ((Λ̇ₖ : Sym V (.rel k l))̆ₖ ʻʻₖ γ =ₖ Λₖ) :=
  QThm.mp (QThm.mp (qsym37_16 Λ̇ₖ γ) (qiffMp (QThm.mp qnullSides.1 (qextSubR _ _ _))))
      (qiffMpr (qsym24_13 (qsymGivenImg _ _)))
/-- If no predicative function gives α, then α ⊂ D'Λ̇ and α ⊂ ᗡ'Λ̇. -/
theorem qoffSides [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (imp (.neg (symGiven α)) (symDesc (𝐃ₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun γ => α ⊂ₖ γ)) ∧
    QThm S (imp (.neg (symGiven α)) (symDesc (ᗡₖ ʻₖ (Λ̇ₖ : Sym V (.rel l k))) fun γ => α ⊂ₖ γ)) :=
  ⟨qsyl (qnoMembers α _) (qiffMpr ((qrelDom.is qgivenRNull).at (qextSubR α))),
    qsyl (qnoMembers α _) (qiffMpr ((qrelCdom.is qgivenRNull).at (qextSubR α)))⟩
/-- Λ ⊂ D'Λ̇ and Λ ⊂ ᗡ'Λ̇. -/
theorem qnullIn [Reducibility S] : QThm S (symDesc (𝐃ₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun γ => Λₖ ⊂ₖ γ) ∧
    QThm S (symDesc (ᗡₖ ʻₖ (Λ̇ₖ : Sym V (.rel l k))) fun γ => Λₖ ⊂ₖ γ) :=
  ⟨QThm.mp (qsym24_12 _) (qiffMpr ((qrelDom.is qgivenRNull).at (qextSubR Λₖ))),
    QThm.mp (qsym24_12 _) (qiffMpr ((qrelCdom.is qgivenRNull).at (qextSubR Λₖ)))⟩
/-- g is proved, if H implies `A . ≡ . B`, B is proved, A implies g, and ∼g implies H; -/
theorem qneedIff {H A B g : QF V} (h : QThm S (imp H (iff A B))) (b : QThm S B) (a : QThm S (imp A g))
    (n : QThm S (imp (.neg g) H)) : QThm S g := qneedImp (qmprIff (qput b) h) a n
/-- g is proved, if H implies `A . ≡ . B`, A is proved, B implies g, and ∼g implies H. -/
theorem qneedIffR {H A B g : QF V} (h : QThm S (imp H (iff A B))) (b : QThm S A) (a : QThm S (imp B g))
    (n : QThm S (imp (.neg g) H)) : QThm S g := qneedImp (qmpIff (qput b) h) a n
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱72·14 is not a theorem for α ♀ β = ẑ(tagExpr α) (`taggedOp`, PM/Star38.lean), of which PM's printed condition
    E!(x ♀ y) holds (`check_star38_tagged_E`), in any system: ♀ N ∈ 1 → Cls asserts that some φ! gives ♀ N, so that x
    ♀ N would be the same for identical x. This is about the part of `Double` on x alone, not about the like part on
    y. -/
theorem not_qthm_star72_14_tagged (S : Sys tagModel.den) :
    ¬ ∀ x y : Sym tagModel.den (.cls (.ind .ind)), QThm S (QF.and
      (opLeft (k := .cls (.ind .ind)) (l := .cls (.ind .ind)) (m := .cls (.ind .ind)) taggedOp x ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
      (opRight (k := .cls (.ind .ind)) (l := .cls (.ind .ind)) (m := .cls (.ind .ind)) taggedOp y ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
          fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  let S' : Sys tagModel.den := ⟨S.compr, true, S.style⟩
  let k : Arg := .cls (.ind .ind)
  let N : Sym tagModel.den k := Arg.app k (tagModel.lam1 fun _ => true)
  let T : Sym tagModel.den (.rel k k) := opRight (k := k) (l := k) (m := k) taggedOp N
  -- some φ! gives ♀N, x̂ŷ(x = taggedOp y)
  have g : QThm S' (symGiven T) := QThm.mp (QThm.mp (qthm_withRed (h N N)) (QL.t3_27 _ _)) (qmemGiven T _)
  have t := fun φ θ => QThm.mp g ((Arg.isRel k k).holdsRed (Arg.isKind k) (Arg.isKind k) T φ θ)
  -- so that identical x and y have identical taggedOp
  have c : ∀ φ θ, QThm S' (imp (symEq (k := k) (Arg.app k θ) (Arg.app k φ))
      (symEq (k := k) (taggedOp (Arg.app k θ) N) (taggedOp (Arg.app k φ) N))) :=
    fun φ θ => qsyl (q10_11_21 fun η => qimpIffTransL (qiffSymm (t η θ))
        (qimpIffTransR (qextHoldsR T (Arg.app k η) _ _) (t η φ)))
      (qiffMp ((Arg.isKind k).s183 (Arg.given_cls (taggedOp (Arg.app k θ) N)) (taggedOp (Arg.app k φ) N)))
  let u : tagModel.den .ind := ()
  have d : ∀ φ θ, QThm S' (imp (symEq (k := k) (taggedOp (pf θ) N) (taggedOp (pf φ) N))
      (iff (tagExpr (pf θ)) (tagExpr (pf φ)))) := fun φ θ =>
    qimpIffTransL (qiffSymm (q20_3 (fun _ => tagExpr (pf θ)) u)) (qimpIffTransR
      ((Kind.isCls_cls.memEq u) (taggedOp (pf θ) N) (taggedOp (pf φ) N)) (q20_3 (fun _ => tagExpr (pf φ)) u))
  not_qthm_tagExpr_ext (S := S') fun φ θ => qsyl (c φ θ) (d φ θ)
/-- ✱72·182 is not a theorem for every Lean function x of the type of a class of classes, in any system: a proposition
    about x ↓ y asserts that predicative functions give x and y. -/
theorem not_qthm_star72_182_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.cls cl)) (y : Sym tagModel.den cl),
      QThm S (symCouple x y fun P => P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (qthm_withRed (h taggedCls Λₖ)))
/-- The same for y. -/
theorem not_qthm_star72_182_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den cl) (y : Sym tagModel.den (.cls cl)),
      QThm S (symCouple x y fun P => P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (qthm_withRed (h Λₖ taggedCls)))
/-- ✱72·185 is not a theorem for every Lean function x of the type of a class of classes, in any system: if no φ!
    gives x, then no relation is y ↓ x, so that (↓ x)''β is Λ both for β = Λ and for β = V. -/
theorem not_qthm_star72_185_without_given (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.cls cl)),
      QThm S (symEps ((↓ₖ x) : Sym tagModel.den (.rel (.rel cl (.cls cl)) cl)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qdownNeeds (k := cl) taggedCls (tagModel.lam1 fun _ => true) (qthm_withRed (h taggedCls)))
/-- ✱72·242 is not a theorem for every Lean function φ and every ψ of a class, in any system: at R = I, with one
    function for φ and for ψ, its first part would give that identical z have equivalent φz. -/
theorem not_qthm_star72_242_without_ext_φ (S : Sys tagModel.den) :
    ¬ ∀ (φ ψ : Sym tagModel.den cl → QF tagModel.den) (R : Sym tagModel.den (.rel cl cl)) (z w : Sym tagModel.den cl),
      QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and (iff (symDesc (symFnVia R (fun y => y) (R̆ₖ ʻₖ z)) φ) (QF.and (symDesc
        (𝐃ₖ ʻₖ R) fun γ => z ∈ₖ γ) (φ z))) (iff (symDesc (symFnVia R̆ₖ (fun x => x) (R ʻₖ w)) ψ) (QF.and (symDesc
        (ᗡₖ ʻₖ R) fun γ => w ∈ₖ γ) (ψ w))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ => qimpImpTransR
    (qdescPoint (qidentVia θ).1 φ) (qsyl (qiffMp (QThm.mp (QThm.mp q72_17
      (qthm_withRed (h tagExpr tagExpr 𝐈ₖ (Arg.app cl θ) (Arg.app cl θ)))) (QL.t3_26 _ _))) (QL.t3_27 _ _)))
/-- The same for ψ, by the second part. -/
theorem not_qthm_star72_242_without_ext_ψ (S : Sys tagModel.den) :
    ¬ ∀ (φ ψ : Sym tagModel.den cl → QF tagModel.den) (R : Sym tagModel.den (.rel cl cl)) (z w : Sym tagModel.den cl),
      QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and (iff (symDesc (symFnVia R (fun y => y) (R̆ₖ ʻₖ z)) φ) (QF.and (symDesc
        (𝐃ₖ ʻₖ R) fun γ => z ∈ₖ γ) (φ z))) (iff (symDesc (symFnVia R̆ₖ (fun x => x) (R ʻₖ w)) ψ) (QF.and (symDesc
        (ᗡₖ ʻₖ R) fun γ => w ∈ₖ γ) (ψ w))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ => qimpImpTransR
    (qdescPoint (qidentVia θ).2 φ) (qsyl (qiffMp (QThm.mp (QThm.mp q72_17
      (qthm_withRed (h tagExpr tagExpr 𝐈ₖ (Arg.app cl θ) (Arg.app cl θ)))) (QL.t3_27 _ _))) (QL.t3_27 _ _)))
/-- ✱72·243 is not a theorem for every Lean function φ of a class, in any system: at R = I and ψw = φ(I'w), which is
    extensional in w, the right member holds, and the left would give that identical z have equivalent φz. -/
theorem not_qthm_star72_243_without_ext_φ (S : Sys tagModel.den) :
    ¬ ∀ (φ ψ : Sym tagModel.den cl → QF tagModel.den) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff (symAll fun z => iff (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => z ∈ₖ γ) (φ z))
        (symDesc (R̆ₖ ʻₖ z) ψ)) (symAll fun w => iff (symDesc (R ʻₖ w) φ) (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => w ∈ₖ
        γ) (ψ w))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ => qimpImpTransR
    (qimpImpTransR (qdescPoint (qidentVal θ).1 φ) (QThm.mp ((Arg.isKind _).refl θ) (qdescPoint
      (ψ := fun w => symDesc (𝐈ₖ ʻₖ w) tagExpr) (qidentVal θ).2 θ)))
    (qsyl (qiffMpr (QThm.mp (QThm.mp (q10_11 fun ξ => qiffI (qcomp (qput (qidentIn ξ).2) (QL.t2_08 _)) (QL.t3_27 _ _))
      (qiffMpr (QThm.mp q72_17 (qthm_withRed (h tagExpr (fun w => symDesc (𝐈ₖ ʻₖ w) tagExpr) 𝐈ₖ)))))
        (q10_1 _ θ))) (QL.t3_27 _ _)))
/-- The same for ψ, at R = I and φz = ψ(Ĭ'z). -/
theorem not_qthm_star72_243_without_ext_ψ (S : Sys tagModel.den) :
    ¬ ∀ (φ ψ : Sym tagModel.den cl → QF tagModel.den) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff (symAll fun z => iff (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => z ∈ₖ γ) (φ z))
        (symDesc (R̆ₖ ʻₖ z) ψ)) (symAll fun w => iff (symDesc (R ʻₖ w) φ) (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => w ∈ₖ
        γ) (ψ w))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ => qimpImpTransR
    (qimpImpTransR (qdescPoint (qidentVal θ).2 φ) (QThm.mp ((Arg.isKind _).refl θ) (qdescPoint
      (ψ := fun z => symDesc (𝐈ₖ̆ₖ ʻₖ z) tagExpr) (qidentVal θ).1 θ)))
    (qsyl (qiffMp (QThm.mp (QThm.mp (q10_11 fun ξ => qiffI (QL.t3_27 _ _) (qcomp (qput (qidentIn ξ).1) (QL.t2_08 _)))
      (qiffMp (QThm.mp q72_17 (qthm_withRed (h (fun z => symDesc (𝐈ₖ̆ₖ ʻₖ z) tagExpr) tagExpr 𝐈ₖ)))))
        (q10_1 _ θ))) (QL.t3_27 _ _)))
/-- ✱72·44 is not a theorem for every Lean function α of the type of a class of classes, in any system: at R = Λ̇ and
    β = Λ, if no φ! gives α, then α has no members, the hypothesis holds, and the consequent asserts that one does. -/
theorem not_qthm_star72_44_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (symDesc (𝐃ₖ ʻₖ
        R) fun γ => β ⊂ₖ γ)) (R̆ₖ ʻʻₖ α =ₖ R̆ₖ ʻʻₖ β)) (α =ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls Λₖ)) (qeqGivenL _ _) (qcomp (qcomp (qcomp
    (qput qnullOne.1) (qoffSides _).1) (qput qnullIn.1))
        (qput (qsymEqTrans (qnullImgConv _) (qsymEqSymm (qnullImgConv _))))))
/-- The same for β. -/
theorem not_qthm_star72_44_without_given_β (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (symDesc (𝐃ₖ ʻₖ
        R) fun γ => β ⊂ₖ γ)) (R̆ₖ ʻʻₖ α =ₖ R̆ₖ ʻʻₖ β)) (α =ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedCls)) (qeqGivenR _ _) (qcomp (qcomp (qcomp
    (qput qnullOne.1) (qput qnullIn.1)) (qoffSides _).1)
        (qput (qsymEqTrans (qnullImgConv _) (qsymEqSymm (qnullImgConv _))))))
/-- The same as for ✱72·44, for ✱72·441 and α, -/
theorem not_qthm_star72_441_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ
        R) fun γ => β ⊂ₖ γ)) (R ʻʻₖ α =ₖ R ʻʻₖ β)) (α =ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls Λₖ)) (qeqGivenL _ _) (qcomp (qcomp (qcomp
    (qput qnullOne.2.1) (qoffSides _).2) (qput qnullIn.2))
        (qput (qsymEqTrans (qnullImgR _) (qsymEqSymm (qnullImgR _))))))
/-- and for β. -/
theorem not_qthm_star72_441_without_given_β (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ
        R) fun γ => β ⊂ₖ γ)) (R ʻʻₖ α =ₖ R ʻʻₖ β)) (α =ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedCls)) (qeqGivenR _ _) (qcomp (qcomp (qcomp
    (qput qnullOne.2.1) (qput qnullIn.2)) (qoffSides _).2)
        (qput (qsymEqTrans (qnullImgR _) (qsymEqSymm (qnullImgR _))))))
/-- ✱72·49 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ the left member holds, and the right, which is about ᗡ'P, asserts that some φ! gives P. -/
theorem not_qthm_star72_49_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (symDesc (ᗡₖ ʻₖ (P ❘ₖ Q)) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ =ₖ δ)
        (symDesc (𝐃ₖ ʻₖ Q) fun γ => symDesc (ᗡₖ ʻₖ P) fun δ => γ ⊂ₖ δ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp (qsymEqTrans (qsym37_32c taggedRel Λ̇ₖ)
    (qsymEqTrans (qnullImgConv _) (qsymEqSymm qnullSides.1))) (qiffMpr ((qrelCdom.is (qgivenRProd _ _)).at2
      (qrelCdom.is qgivenRNull) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)))
    (qiffMp (QThm.mp qnullOne.1 (qthm_withRed (h taggedRel Λ̇ₖ))))) (qdescOut _ fun _ => qcdomGiven _ _))
/-- The same for ✱72·491 and Q, at P = Λ̇. -/
theorem not_qthm_star72_491_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (symDesc (𝐃ₖ ʻₖ (P ❘ₖ Q)) fun γ => symDesc (𝐃ₖ ʻₖ P) fun δ => γ =ₖ δ)
        (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp (qsymEqTrans (qsym37_32 Λ̇ₖ taggedRel)
    (qsymEqTrans (qnullImgR _) (qsymEqSymm qnullSides.2))) (qiffMpr ((qrelDom.is (qgivenRProd _ _)).at2
      (qrelDom.is qgivenRNull) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)))
    (qiffMp (QThm.mp qnullOne.2.1 (qthm_withRed (h Λ̇ₖ taggedRel))))) (qdescOut _ fun _ => qdomGiven _ _))
/-- ✱72·502 is not a theorem for every Lean function α of the type of a class of classes, in any system: at R = Λ̇, if
    no φ! gives α, then α ⊂ D'R, and the consequent asserts that one does. -/
theorem not_qthm_star72_502_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (R ʻʻₖ R̆ₖ ʻʻₖ α =ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qeqGivenR _ _)
    (qcomp (qput qnullOne.1) (qoffSides _).1))
/-- The same for ✱72·503. -/
theorem not_qthm_star72_503_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (R̆ₖ ʻʻₖ R ʻʻₖ α =ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qeqGivenR _ _)
    (qcomp (qput qnullOne.2.1) (qoffSides _).2))
/-- The same for ✱72·504 and λ. -/
theorem not_qthm_star72_504_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (symDesc (𝐃ₖ ʻₖ symEps R) fun κ => lam ⊂ₖ κ) (symEps R ʻʻₖ (symEps R)̆ₖ ʻʻₖ lam =ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qeqGivenR _ _)
    (qsyl (qnoMembers taggedCls _) (qiffMpr ((qrelDom.is (qkfunImg _).given).at (qextSubR _)))))
/-- The same for ✱72·51 and α, at β = R̆''α. -/
theorem not_qthm_star72_51_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (β =ₖ R̆ₖ ʻʻₖ α)) (α =ₖ
        R ʻʻₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls (Λ̇ₖ̆ₖ ʻʻₖ taggedCls))) (qeqGivenL _ _)
    (qcomp (qcomp (qput qnullOne.1) (qoffSides _).1) (qput ((Arg.isKind _).reflX (qsymGivenImg _ _)))))
/-- The same for ✱72·511 and β, at α = R''β. -/
theorem not_qthm_star72_511_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (α =ₖ R ʻʻₖ β)) (β =ₖ
        R̆ₖ ʻʻₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ (Λ̇ₖ ʻʻₖ taggedCls) taggedCls)) (qeqGivenL _ _)
    (qcomp (qcomp (qput qnullOne.2.1) (qoffSides _).2) (qput ((Arg.isKind _).reflX (qsymGivenImg _ _)))))
/-- The same for ✱72·52 and α, at β = R̆''α: the right member of the equivalence holds, and the left asserts that some
    φ! gives α. -/
theorem not_qthm_star72_52_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ R) fun γ
        => β ⊂ₖ γ)) (iff (α =ₖ R ʻʻₖ β) (β =ₖ R̆ₖ ʻʻₖ α))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedIff (qthm_withRed (h Λ̇ₖ taggedCls (Λ̇ₖ̆ₖ ʻʻₖ taggedCls)))
      ((Arg.isKind _).reflX (qsymGivenImg _ _))
    (qeqGivenL _ _) (qcomp (qcomp (qput qnullOne.2.2) (qoffSides _).1)
      (qput (QThm.mp (qsym37_16 _ _) (qiffMpr ((qrelCdom.is qgivenRNull).at (qextSubR _)))))))
/-- The same for β, at α = R''β, with left and right interchanged. -/
theorem not_qthm_star72_52_without_given_β (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ R) fun γ
        => β ⊂ₖ γ)) (iff (α =ₖ R ʻʻₖ β) (β =ₖ R̆ₖ ʻʻₖ α))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedIffR (qthm_withRed (h Λ̇ₖ (Λ̇ₖ ʻʻₖ taggedCls) taggedCls))
      ((Arg.isKind _).reflX (qsymGivenImg _ _))
    (qeqGivenL _ _) (qcomp (qcomp (qput qnullOne.2.2)
      (qput (QThm.mp (qsym37_15 _ _) (qiffMpr ((qrelDom.is qgivenRNull).at (qextSubR _)))))) (qoffSides _).2))
/-- The same for ✱72·53 and α, -/
theorem not_qthm_star72_53_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ) (α =ₖ R ʻʻₖ β)) (QF.and
        (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (β =ₖ R̆ₖ ʻʻₖ α)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (QThm.mp qnullOne.2.2 (qthm_withRed
    (h Λ̇ₖ taggedCls (Λ̇ₖ̆ₖ ʻʻₖ taggedCls))))) (qsyl (QL.t3_27 _ _) (qeqGivenL _ _))
    (qcomp (qoffSides _).1 (qput ((Arg.isKind _).reflX (qsymGivenImg _ _)))))
/-- and for β. -/
theorem not_qthm_star72_53_without_given_β (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ) (α =ₖ R ʻʻₖ β)) (QF.and
        (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (β =ₖ R̆ₖ ʻʻₖ α)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (QThm.mp qnullOne.2.2 (qthm_withRed
    (h Λ̇ₖ (Λ̇ₖ ʻʻₖ taggedCls) taggedCls)))) (qsyl (QL.t3_27 _ _) (qeqGivenL _ _))
    (qcomp (qoffSides _).2 (qput ((Arg.isKind _).reflX (qsymGivenImg _ _)))))
/-- ✱72·57 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: if no
    φ! gives Q, then Q ↾ λ holds between no two things, the hypothesis holds at λ = Q̆''μ, and the consequent, which
    is about D'Q, asserts that one does. -/
theorem not_qthm_star72_57_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (μ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (lam =ₖ Q̆ₖ ʻʻₖ μ)) (symDesc (𝐃ₖ ʻₖ Q) fun γ => μ ∩ₖ γ =ₖ Q
        ʻʻₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel (taggedRel̆ₖ ʻʻₖ Λₖ) Λₖ)) (qdomGiven _ _)
    (qcomp (qoneL (qoneEmpty (qgivenLimCdom _ _) fun _ _ => QThm.mp (qsyl (qiffMp (qsym35_101 taggedRel _ _ _))
      (qsyl (QL.t3_26 _ _) (qholdsGivenM _ _ _))) (QL.t2_16 _ _))) (qput ((Arg.isKind _).reflX (qsymGivenImg _ _)))))
/-- ✱72·91 is not a theorem for every Lean function S of the type of a relation between classes, in any system: at R =
    Λ̇, if no φ! gives S, then S ⪽ R, and the consequent, which is about ᗡ'S, asserts that one does. -/
theorem not_qthm_star72_91_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (T : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R)) (symDesc (ᗡₖ ʻₖ (R ∩̇ₖ ∸ₖT)) fun γ => symDesc (ᗡₖ ʻₖ R)
        fun δ => symDesc (ᗡₖ ʻₖ T) fun ε => γ =ₖ δ −ₖ ε)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedRel))
    (qdescOut _ fun _ => qdescOut _ fun _ => qcdomGiven _ _) (qcomp (qput qnullOne.1) (qoffSub _ _)))
/-- The same for ✱72·911. -/
theorem not_qthm_star72_911_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (T : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ⪽ₖ R)) (symDesc (𝐃ₖ ʻₖ (R ∩̇ₖ ∸ₖT)) fun γ => symDesc (𝐃ₖ ʻₖ R)
        fun δ => symDesc (𝐃ₖ ʻₖ T) fun ε => γ =ₖ δ −ₖ ε)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedRel))
    (qdescOut _ fun _ => qdescOut _ fun _ => qdomGiven _ _) (qcomp (qput qnullOne.2.1) (qoffSub _ _)))
/-- The same for ✱72·92. -/
theorem not_qthm_star72_92_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (T : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R)) (symDesc (ᗡₖ ʻₖ T) fun γ => T =ₖ R ↾ₖ γ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedRel)) (qcdomGiven _ _)
    (qcomp (qput qnullOne.1) (qoffSub _ _)))
/-- The same for ✱72·921. -/
theorem not_qthm_star72_921_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (T : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ⪽ₖ R)) (symDesc (𝐃ₖ ʻₖ T) fun γ => T =ₖ γ ↿ₖ R)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedRel)) (qdomGiven _ _)
    (qcomp (qput qnullOne.2.1) (qoffSub _ _)))
/-- ✱72·93 is not a theorem for every Lean function R of the type of a relation between classes, in any system: if no
    φ! gives R, then y ∈ ᗡ'R is false for every y, the right member holds, and the left asserts that one does. -/
theorem not_qthm_star72_93_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (T : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ⪽ₖ T)) (symAll fun y => imp (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ)
        (symDesc (R ʻₖ y) fun x => symHolds x T y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel Λ̇ₖ)))
      (qsyl (QL.t3_26 _ _) (qmemGiven _ _))
    (q10_11_21 fun _ => qnotGiven (qcdomGiven _ _)))
/-- The same for ✱72·931. -/
theorem not_qthm_star72_931_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (T : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ⪽ₖ T)) (symAll fun x => imp (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ)
        (symDesc (R̆ₖ ʻₖ x) fun y => symHolds x T y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel Λ̇ₖ)))
      (qsyl (QL.t3_26 _ _) (qmemGiven _ _))
    (q10_11_21 fun _ => qnotGiven (qdomGiven _ _)))
end CounterModels
end PM

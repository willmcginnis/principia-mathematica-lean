import PM.Star42
/-!
  ✱43: the relations of a relative product to its factors (1910 print, pp. 340–342; summary p. 340, numbered items pp.
  340–342). The print has 38 numbered items: the definition ✱43·01 (p. 340) and 37 propositions, ✱43·1 to ✱43·51. All
  37 are proved here, ✱43·491 with β where the print has α (below).

    ✱43·01   R ‖ S = (R❘) ❘ (❘S)   Df   (`QF.symPar R S`, `R ‖ₖ S`)
  R❘ and ❘S are the relations that ✱38·01 and ✱38·02 form from the sign ❘ (`QF.symProdL`, `QF.symProdR`): R❘ relates R
  ❘ Q to Q, and ❘S relates Q ❘ S to Q. The number is about "the relation which holds between P and Q whenever P = Q ❘
  R, or whenever P = R ❘ Q, or whenever P = R ❘ Q ❘ S, where R and S are fixed" (p. 340). ❘ stands here for PM's
  upright stroke.

  Kinds of argument. The relations R, Q, S and P are between things of any kinds between which the products are
  significant. In ✱43·31 to ✱43·312 the P that is limited is a relation of something to relations, and C'R❘ asks for
  an R of things of one kind; so does ✱43·34.

  Conditions that PM does not print. Fifteen of the 37 have one, that some φ! gives a real letter (`symGiven`): Q in
  ✱43·1 to ✱43·122, P in ✱43·31, ·311, ·312, ·4 and ·401, and R in ✱43·34. For a relation between terms it is a
  theorem (`Arg.given_rel`), so that ✱43·1 to ✱43·122, ✱43·34, ✱43·4 and ✱43·401 hold as printed for relations between
  terms (`check_star43_1_terms`, `check_star43_112_terms` and `check_star43_4_terms` write three of them out). For P
  in ✱43·31 it is proved for a relation of terms to relations between terms that `RelExpr` builds
  (`Arg.given_indRelExpr`), and in general for a relation extensional in both its terms (`qgivenRel`). Each of the
  fifteen, taken for all its letters, implies the premise (`check_star43_1_given_needed` and those after it), and
  without it is not a theorem for every Lean function (the counter-models at the end). In ✱43·1, ·101 and ·102 the
  premise is for the implication from right to left, in ✱43·31, ·311 and ·312 for the second link. The other 22 ask
  nothing of their letters; in ✱43·48, ·481 and ·5 the hypothesis asserts that P is so given.

  ✱43·491. The print has (❘R) ↾ λ = {❘(α ↿ R)} ↾ λ under the hypothesis s'ᗡ''λ ⊂ β (p. 342). α is not in the
  hypothesis, and the proposition so printed is not a theorem, for relations and classes of individuals either
  (`not_qthm_star43_491_printed`). With β for α it holds for any letters, and that is the statement here. The second
  edition has β (1925, p. 326). None of the authors' published lists has an entry for it.

  Scope, as in PM/Star41.lean. In ✱43·4 R❘'P stands inside D'R❘'P and has, by ✱30·02, the scope γD(R❘'P). In ✱43·43,
  ✱43·48, ✱43·481 and ✱43·5 (R ‖ S)'ṡ'λ, Q❘'P and the like have the identity as their scope, and D'P and ᗡ'P the
  inclusion they stand in. R ❘ Q ❘ S is (R ❘ Q) ❘ S (✱34·22). A chain is the product of its links.

  Proofs. "The following propositions are for the most part immediate consequences of the definitions, and proofs are
  therefore usually omitted" (p. 341): PM gives a Dem. for 6 of the 37, a hint for 9, "Proof as in" an earlier number
  for 4, and nothing for 18. The docstrings say what the proof of each of the 18 is, and for the others describe some differences from
  PM's. `data/star43_ledger.json` has a row for each. Two sets of steps are made once for all: `KRel.prodEq` has the lines of ✱43·2 for
  relations that belong to functions, given its two hypotheses, and `qlimWhole` those of ✱43·31.

  The print. Statements and Dem.s were read from the page images of a scan of the 1910 print and compared with the
  Gutenberg #78050 transcription, and the print is followed but for ✱43·491. The transcription has | for ‖ in the
  first member of ✱43·21, ✱35·45 for ✱35·452 in the Dem. of ✱43·31 and an italic D in the hypothesis of ✱43·51; it has
  the α of ✱43·491.

  Names: `q43_1` is ✱43·1, and so on. PM's λ is `lam`, and PM's relation S is `T`, `S` being the system of rules.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k l m n : Arg}
/-- ✱43·01 `R ‖ S = (R|) | (|S)` Df (p. 340). -/
@[reducible] def symPar (R : Sym V (.rel k l)) (T : Sym V (.rel m n)) : Sym V (.rel (.rel k n) (.rel l m)) :=
  symRProd (symProdL (m := n) R) (symProdR (k := l) T)
end QF

/-- `R ‖ₖ T` (✱43·01) -/
scoped infix:72 " ‖ₖ " => QF.symPar

variable {V : Ty → Type} {S : Sys V} {k l m n i j : Arg}

/-! ## Steps used throughout, each listed in the ledger where used -/

/-- A = A' gives A | B = A' | B (✱34·27), -/
theorem qprodPutL [Reducibility S] {A A' : Sym V (.rel k l)} (h : QThm S (A =ₖ A')) (B : Sym V (.rel l m)) :
    QThm S (A ❘ₖ B =ₖ A' ❘ₖ B) := QThm.mp h (Double.symRProd.2.1 A A' B)
/-- and B = B' gives A | B = A | B' (✱34·28). -/
theorem qprodPutR [Reducibility S] (A : Sym V (.rel k l)) {B B' : Sym V (.rel l m)} (h : QThm S (B =ₖ B')) :
    QThm S (A ❘ₖ B =ₖ A ❘ₖ B') := QThm.mp h (Double.symRProd.2.2 A B B')
/-- R| is given by a predicative function, -/
theorem qgivenProdL [Reducibility S] (R : Sym V (.rel k l)) : QThm S (symGiven (symProdL (m := m) R)) :=
  KFun.given (qrelProdL R).1
/-- and |R. -/
theorem qgivenProdR [Reducibility S] (R : Sym V (.rel l m)) : QThm S (symGiven (symProdR (k := k) R)) :=
  KFun.given (qrelProdR R).1

/-! ## ✱43·1 to ✱43·122 -/

/-- ✱43·1 `⊢ : P(R❘)Q . ≡ . P = R ❘ Q`. PM prints no proof; it is ✱38·1 for the sign ❘. Q has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star43_1_without_given`); it is for the implication from right to
    left (`check_star43_1_half`). -/
theorem q43_1 [Reducibility S] (P : Sym V (.rel k m)) (R : Sym V (.rel k l)) {Q : Sym V (.rel l m)}
    (hQ : QThm S (symGiven Q)) : QThm S (iff (symHolds P (symProdL R) Q) (P =ₖ R ❘ₖ Q)) := q38_1 .symRProd P R hQ

/-- ✱43·101 `⊢ : P(❘R)Q . ≡ . P = Q ❘ R`. PM prints no proof; it is ✱38·101 for the sign ❘. Q has the same premise
    (`not_qthm_star43_101_without_given`). -/
theorem q43_101 [Reducibility S] (P : Sym V (.rel k m)) (R : Sym V (.rel l m)) {Q : Sym V (.rel k l)}
    (hQ : QThm S (symGiven Q)) : QThm S (iff (symHolds P (symProdR R) Q) (P =ₖ Q ❘ₖ R)) := q38_101 .symRProd P hQ R

/-- ✱43·102 `⊢ : P(R ‖ S)Q . ≡ . P = R ❘ Q ❘ S`. PM prints no proof. The proof has the lines of ✱43·2, with ✱43·101
    beside ✱43·1; ✱34·21 is used since R ❘ Q ❘ S is (R ❘ Q) ❘ S (✱34·22). Q has the same premise
    (`not_qthm_star43_102_without_given`). PM's S is `T`. -/
theorem q43_102 [Reducibility S] (P : Sym V (.rel k n)) (R : Sym V (.rel k l)) (T : Sym V (.rel m n))
    {Q : Sym V (.rel l m)} (hQ : QThm S (symGiven Q)) :
    QThm S (iff (symHolds P (R ‖ₖ T) Q) (P =ₖ R ❘ₖ Q ❘ₖ T)) :=
  calc symHolds P (R ‖ₖ T) Q
      ≡ symEx (fun M => QF.and (P =ₖ R ❘ₖ M) (M =ₖ Q ❘ₖ T)) :=
        qiffTrans (qsym34_1 _ _ P Q) (q10_11_281 fun μ => qandIffCongr
          (q43_1 P R ((Arg.isKind (.rel l n)).red_p μ)) (q43_101 (Arg.app (.rel l n) μ) T hQ))  -- ✱43·1·101
    _ ≡ (P =ₖ R ❘ₖ (Q ❘ₖ T)) := qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _)
        (qexAt (Double.symRProd.extR P R) (qgivenRProd Q T))                      -- ✱13·195
    _ ≡ (P =ₖ R ❘ₖ Q ❘ₖ T) :=
        QThm.mp (qsymEqSymm (qsym34_21 R Q T)) ((Arg.isKind (.rel k n)).congrR _ _ P)  -- ✱34·21

/-- R ‖ T belongs to R | Q | T as a function of Q. -/
theorem qrelPar [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n)) :
    KRel S (R ‖ₖ T) fun Q => R ❘ₖ Q ❘ₖ T :=
  ⟨⟨fun Q => qgivenRProd (R ❘ₖ Q) T, fun Q Q' => qsyl (Double.symRProd.2.2 R Q Q') (Double.symRProd.2.1 _ _ T)⟩,
    fun φ θ => q43_102 (Arg.app (.rel k n) φ) R T ((Arg.isKind (.rel l m)).red_p θ)⟩

/-- ✱43·11 `⊢ . R❘'Q = R ❘ Q`. PM prints no proof; it is had from ✱43·1 by ✱30·3, as ✱38·11 from ✱38·1. Q has the
    premise of ✱43·1 (`not_qthm_star43_11_without_given`). -/
theorem q43_11 [Reducibility S] (R : Sym V (.rel k l)) {Q : Sym V (.rel l m)} (hQ : QThm S (symGiven Q)) :
    QThm S (symDesc (symProdL R ʻₖ Q) fun T => T =ₖ R ❘ₖ Q) :=
  (Arg.isKind (.rel k m)).descIs (qgivenRProd R Q) fun φ => q43_1 (Arg.app (.rel k m) φ) R hQ

/-- ✱43·111 `⊢ . ❘R'Q = Q ❘ R`. PM prints no proof; it is had from ✱43·101 as ✱43·11 from ✱43·1. Q has the premise of
    ✱43·1 (`not_qthm_star43_111_without_given`). -/
theorem q43_111 [Reducibility S] (R : Sym V (.rel l m)) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (symDesc (symProdR R ʻₖ Q) fun T => T =ₖ Q ❘ₖ R) :=
  (Arg.isKind (.rel k m)).descIs (qgivenRProd Q R) fun φ => q43_101 (Arg.app (.rel k m) φ) R hQ

/-- ✱43·112 `⊢ . (R ‖ S)'Q = R ❘ Q ❘ S`. PM prints no proof; it is had from ✱43·102 as ✱43·11 from ✱43·1. Q has the
    premise of ✱43·1 (`not_qthm_star43_112_without_given`). PM's S is `T`. -/
theorem q43_112 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n)) {Q : Sym V (.rel l m)}
    (hQ : QThm S (symGiven Q)) : QThm S (symDesc ((R ‖ₖ T) ʻₖ Q) fun U => U =ₖ R ❘ₖ Q ❘ₖ T) :=
  (Arg.isKind (.rel k n)).descIs (qgivenRProd (R ❘ₖ Q) T) fun φ => q43_102 (Arg.app (.rel k n) φ) R T hQ

/-- ✱43·12 `⊢ . E!R❘'Q`. PM prints no proof; it is had from ✱43·11 by ✱14·21. Q has the premise of ✱43·1
    (`not_qthm_star43_12_without_given`). -/
theorem q43_12 [Reducibility S] (R : Sym V (.rel k l)) {Q : Sym V (.rel l m)} (hQ : QThm S (symGiven Q)) :
    QThm S (symE (symProdL R ʻₖ Q)) := QThm.mp (q43_11 R hQ) (Kind.descE _)

/-- ✱43·121 `⊢ . E!❘R'Q`. PM prints no proof; it is had from ✱43·111 by ✱14·21. Q has the premise of ✱43·1
    (`not_qthm_star43_121_without_given`). -/
theorem q43_121 [Reducibility S] (R : Sym V (.rel l m)) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (symE (symProdR R ʻₖ Q)) := QThm.mp (q43_111 R hQ) (Kind.descE _)

/-- ✱43·122 `⊢ . E!(R ‖ S)'Q`. PM prints no proof; it is had from ✱43·112 by ✱14·21. Q has the premise of ✱43·1
    (`not_qthm_star43_122_without_given`). PM's S is `T`. -/
theorem q43_122 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n)) {Q : Sym V (.rel l m)}
    (hQ : QThm S (symGiven Q)) : QThm S (symE ((R ‖ₖ T) ʻₖ Q)) := QThm.mp (q43_112 R T hQ) (Kind.descE _)

/-! ## ✱43·2 to ✱43·22 -/

/-- ✱43·2 `⊢ . (R❘) ❘ (S❘) = (R ❘ S)❘`. The lines are PM's; the first uses ✱34·1, which the Dem. does not name. PM's S
    is `T`. -/
theorem q43_2 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) :
    QThm S (symProdL R ❘ₖ symProdL T =ₖ symProdL (m := n) (R ❘ₖ T)) :=
  qsymEqRI (qgivenRProd _ _) (qgivenProdL _) fun φ θ =>
    let L := Arg.app (.rel k n) φ
    let N := Arg.app (.rel m n) θ
    have hN := (Arg.isKind (S := S) (.rel m n)).red_p θ
    calc symHolds L (symProdL R ❘ₖ symProdL T) N
        ≡ symEx (fun M => QF.and (L =ₖ R ❘ₖ M) (M =ₖ T ❘ₖ N)) :=
          qiffTrans (qsym34_1 _ _ L N) (q10_11_281 fun μ => qandIffCongr
            (q43_1 L R ((Arg.isKind (.rel l n)).red_p μ)) (q43_1 (Arg.app (.rel l n) μ) T hN))  -- ✱43·1
      _ ≡ (L =ₖ R ❘ₖ (T ❘ₖ N)) := qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _)
          (qexAt (Double.symRProd.extR L R) (qgivenRProd T N))                     -- [✱13·195
      _ ≡ (L =ₖ (R ❘ₖ T) ❘ₖ N) :=
          QThm.mp (qsymEqSymm (qsym34_21 R T N)) ((Arg.isKind (.rel k n)).congrR _ _ L)  -- .✱34·21]
      _ ≡ symHolds L (symProdL (R ❘ₖ T)) N := qiffSymm (q43_1 L (R ❘ₖ T) hN)       -- [✱43·1]

/-- If A belongs to F and B to G, `L(A | B)N . ≡ . L = F(GN)`, for an N that a predicative function gives: the lines of
    ✱43·2 (✱34·1, ✱43·1, ✱13·195). -/
theorem KRel.prodVal [Reducibility S] {A : Sym V (.rel k l)} {B : Sym V (.rel l m)} {F : Sym V l → Sym V k}
    {G : Sym V m → Sym V l} (hA : KRel S A F) (hB : KRel S B G) (L : Sym V k) {N : Sym V m} (hN : QThm S (symGiven N)) :
    QThm S (iff (symHolds L (A ❘ₖ B) N) (L =ₖ F (G N))) :=
  calc symHolds L (A ❘ₖ B) N
      ≡ symEx (fun M => QF.and (symHolds L A M) (symHolds M B N)) := qsym34_1 A B L N
    _ ≡ symEx (fun M => QF.and (M =ₖ G N) (L =ₖ F M)) :=
        q10_11_281 fun μ => qiffTrans (qandIffCongr (hA.val L ((Arg.isKind l).red_p μ)) (hB.val (Arg.app l μ) hN))
            (QL.t4_3 _ _)
    _ ≡ (L =ₖ F (G N)) := qexAt (hA.1.ext (Kind.ext_eqR (Arg.isKind k) L)) (hB.1.1 N)

/-- A | B = C, if A, B and C belong to F, G and H, some predicative function gives C, and F(GN) = HN for every N that a
    predicative function gives: the lines of ✱43·2. -/
theorem KRel.prodEq [Reducibility S] {A : Sym V (.rel k l)} {B : Sym V (.rel l m)} {C : Sym V (.rel k m)}
    {F : Sym V l → Sym V k} {G : Sym V m → Sym V l} {H : Sym V m → Sym V k} (hA : KRel S A F) (hB : KRel S B G)
    (hC : KRel S C H) (g : QThm S (symGiven C)) (e : ∀ θ, QThm S (F (G (Arg.app m θ)) =ₖ H (Arg.app m θ))) :
    QThm S (A ❘ₖ B =ₖ C) :=
  qsymEqRI (qgivenRProd _ _) g fun φ θ =>
    have hN := (Arg.isKind (S := S) m).red_p θ
    qiffTrans (hA.prodVal hB (Arg.app k φ) hN)
      (qiffTrans (QThm.mp (e θ) ((Arg.isKind k).congrR _ _ _)) (qiffSymm (hC.val (Arg.app k φ) hN)))

/-- ✱43·201 `⊢ . (❘R) ❘ (❘S) = ❘(S ❘ R)` [Proof as in ✱43·2] The lines of ✱43·2, made once for three relations
    that belong to functions, given two hypotheses (`KRel.prodEq`). PM's S is `T`. -/
theorem q43_201 [Reducibility S] (R : Sym V (.rel l m)) (T : Sym V (.rel k l)) :
    QThm S (symProdR R ❘ₖ symProdR T =ₖ symProdR (k := n) (T ❘ₖ R)) :=
  (qrelProdR R).prodEq (qrelProdR T) (qrelProdR _) (qgivenProdR _) fun θ => qsym34_21 (Arg.app (.rel n k) θ) T R

/-- ✱43·202 `⊢ . (❘R) ❘ (S❘) = (S❘) ❘ (❘R) = S ‖ R` [Proof as in ✱43·2] The first link by the lines of ✱43·2
    (`KRel.prodEq`): both members hold between L and N if L = (S ❘ N) ❘ R. The second is the definition ✱43·01. PM's S
    is `T`. -/
theorem q43_202 [Reducibility S] (R : Sym V (.rel m n)) (T : Sym V (.rel k l)) :
    QThm S (QF.and (symProdR R ❘ₖ symProdL T =ₖ symProdL T ❘ₖ symProdR R)
      (symProdL T ❘ₖ symProdR R =ₖ T ‖ₖ R)) :=
  qandI ((qrelProdR R).prodEq (qrelProdL T) (qrelPar T R) (qgivenRProd _ _) fun θ =>
      (Arg.isKind (.rel k n)).reflX (qgivenRProd (T ❘ₖ Arg.app (.rel l m) θ) R))
    ((Arg.isKind (.rel (.rel k n) (.rel l m))).reflX (qgivenRProd _ _))

/-- ✱43·21 `⊢ . (P ‖ Q) ❘ (R❘) = (P ❘ R) ‖ Q`. PM prints no proof. By the lines of ✱43·2 (`KRel.prodEq`), with ✱34·21.
    -/
theorem q43_21 [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel m n)) (R : Sym V (.rel l i)) :
    QThm S ((P ‖ₖ Q) ❘ₖ symProdL R =ₖ (P ❘ₖ R) ‖ₖ Q) :=
  (qrelPar P Q).prodEq (qrelProdL R) (qrelPar _ Q) (qgivenRProd _ _) fun θ =>
    qprodPutL (qsymEqSymm (qsym34_21 P R (Arg.app (.rel i m) θ))) Q

/-- ✱43·211 `⊢ . (R❘) ❘ (P ‖ Q) = (R ❘ P) ‖ Q`. PM prints no proof. As ✱43·21, with ✱34·21 used twice. -/
theorem q43_211 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel l m)) (Q : Sym V (.rel n i)) :
    QThm S (symProdL R ❘ₖ (P ‖ₖ Q) =ₖ (R ❘ₖ P) ‖ₖ Q) :=
  (qrelProdL R).prodEq (qrelPar P Q) (qrelPar _ Q) (qgivenRProd _ _) fun θ =>
    let N := Arg.app (.rel m n) θ
    qsymEqTrans (qsymEqSymm (qsym34_21 R (P ❘ₖ N) Q)) (qprodPutL (qsymEqSymm (qsym34_21 R P N)) Q)

/-- ✱43·212 `⊢ . (P ‖ Q) ❘ (❘R) = P ‖ (R ❘ Q)`. PM prints no proof. As ✱43·211. -/
theorem q43_212 [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel m n)) (R : Sym V (.rel i m)) :
    QThm S ((P ‖ₖ Q) ❘ₖ symProdR R =ₖ P ‖ₖ (R ❘ₖ Q)) :=
  (qrelPar P Q).prodEq (qrelProdR R) (qrelPar P _) (qgivenRProd _ _) fun θ =>
    let N := Arg.app (.rel l i) θ
    qsymEqTrans (qprodPutL (qsymEqSymm (qsym34_21 P N R)) Q) (qsym34_21 (P ❘ₖ N) R Q)

/-- ✱43·213 `⊢ . (❘R) ❘ (P ‖ Q) = P ‖ (Q ❘ R)`. PM prints no proof. As ✱43·21. -/
theorem q43_213 [Reducibility S] (R : Sym V (.rel n i)) (P : Sym V (.rel k l)) (Q : Sym V (.rel m n)) :
    QThm S (symProdR R ❘ₖ (P ‖ₖ Q) =ₖ P ‖ₖ (Q ❘ₖ R)) :=
  (qrelProdR R).prodEq (qrelPar P Q) (qrelPar P _) (qgivenRProd _ _) fun θ =>
    qsym34_21 (P ❘ₖ Arg.app (.rel l m) θ) Q R

/-- ✱43·22 `⊢ . (P ‖ Q) ❘ (R ‖ S) = (P ❘ R) ‖ (S ❘ Q)`. PM prints no proof. As ✱43·21, with ✱34·21 used three times.
    PM's S is `T`. -/
theorem q43_22 [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel m n)) (R : Sym V (.rel l i))
    (T : Sym V (.rel j m)) : QThm S ((P ‖ₖ Q) ❘ₖ (R ‖ₖ T) =ₖ (P ❘ₖ R) ‖ₖ (T ❘ₖ Q)) :=
  (qrelPar P Q).prodEq (qrelPar R T) (qrelPar _ _) (qgivenRProd _ _) fun θ =>
    let N := Arg.app (.rel i j) θ
    qsymEqTrans (qprodPutL (qsymEqTrans (qsymEqSymm (qsym34_21 P (R ❘ₖ N) T))
      (qprodPutL (qsymEqSymm (qsym34_21 P R N)) T)) Q) (qsym34_21 ((P ❘ₖ R) ❘ₖ N) T Q)

/-! ## ✱43·3 to ✱43·34 -/

/-- ✱43·3 `⊢ . (P) . P ∈ ᗡ'R❘` [✱43·12 . ✱33·43] The class that ᗡ'R❘ is, is put for it. P is an apparent letter, so
    nothing is asked of it. -/
theorem q43_3 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (symAll fun P => symDesc (ᗡₖ ʻₖ symProdL (m := m) R) fun γ => P ∈ₖ γ) :=
  q10_11 fun φ => QThm.mp (QThm.mp (q43_12 R ((Arg.isKind (.rel l m)).red_p φ)) (qsym33_43 _ _))
    (qiffMpr ((qrelCdom.is (qgivenProdL R)).at (qextMemCls _)))                   -- ✱43·12.✱33·43

/-- ✱43·301 `⊢ . (P) . P ∈ ᗡ'❘R`. PM prints no proof. As ✱43·3, with ✱43·121. -/
theorem q43_301 [Reducibility S] (R : Sym V (.rel l m)) :
    QThm S (symAll fun P => symDesc (ᗡₖ ʻₖ symProdR (k := k) R) fun γ => P ∈ₖ γ) :=
  q10_11 fun φ => QThm.mp (QThm.mp (q43_121 R ((Arg.isKind (.rel k l)).red_p φ)) (qsym33_43 _ _))
    (qiffMpr ((qrelCdom.is (qgivenProdR R)).at (qextMemCls _)))                   -- ✱43·121.✱33·43

/-- ✱43·302 `⊢ . (P) . P ∈ ᗡ'(R ‖ S)`. PM prints no proof. As ✱43·3, with ✱43·122. PM's S is `T`. -/
theorem q43_302 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n)) :
    QThm S (symAll fun P => symDesc (ᗡₖ ʻₖ (R ‖ₖ T)) fun γ => P ∈ₖ γ) :=
  q10_11 fun φ => QThm.mp (QThm.mp (q43_122 R T ((Arg.isKind (.rel l m)).red_p φ)) (qsym33_43 _ _))
    (qiffMpr ((qrelCdom.is (qgivenRProd _ _)).at (qextMemCls _)))                 -- ✱43·122.✱33·43

/-- `P ↾ ᗡ'A = P ↾ C'A = P` for a P that a predicative function gives, if A is so given and E!A'Y for every Y: the
    lines of ✱43·31. -/
theorem qlimWhole [Reducibility S] {A : Sym V (.rel l l)} (gA : QThm S (symGiven A))
    (h : ∀ θ, QThm S (symE (A ʻₖ Arg.app l θ)))
    {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (QF.and (symDesc (ᗡₖ ʻₖ A) fun α => symDesc (𝐂ₖ ʻₖ A) fun β => P ↾ₖ α =ₖ P ↾ₖ β)
      (symDesc (𝐂ₖ ʻₖ A) fun β => P ↾ₖ β =ₖ P)) :=
  have h1 : QThm S (symCdomCls P ⊂ₖ symCdomCls A) := QThm.mp (q10_11 h) (qsym33_431 A _)  -- ✱43·12.✱33·431 (1)
  have h2 : QThm S (symCdomCls P ⊂ₖ symFldCls A) :=
    QThm.mp (qandI h1 (QThm.mp (qsym33_161 A) (QL.t3_27 _ _))) (qsym22_44 _ _ _)   -- [✱33·161] (2)
  have e1 := QThm.mp h1 (qsym35_452 hP _)
  have e2 := QThm.mp h2 (qsym35_452 hP _)                                         -- (1).(2).✱35·452
  have m : KMap S fun α : Sym V (.cls l) => P ↾ₖ α := Double.symLimCdom.2.2 P
  qandI ((qrelCdom.is gA).eq (qrelField.is gA) m m (qsymEqTrans e1 (qsymEqSymm e2))) ((qrelField.is gA).eqL m e2)

/-- ✱43·31 `⊢ . P ↾ ᗡ'R❘ = P ↾ C'R❘ = P`. The lines are PM's (`qlimWhole`), for the classes put for ᗡ'P, ᗡ'R❘ and
    C'R❘. C'R❘ asks for a relation R of things of one kind. P has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star43_31_without_given`): it is for the second link, and the first holds for any P
    (`check_star43_31_first_link`). -/
theorem q43_31 [Reducibility S] {P : Sym V (.rel k (.rel l m))} (hP : QThm S (symGiven P)) (R : Sym V (.rel l l)) :
    QThm S (QF.and (symDesc (ᗡₖ ʻₖ symProdL R) fun α => symDesc (𝐂ₖ ʻₖ symProdL R) fun β => P ↾ₖ α =ₖ P ↾ₖ β)
      (symDesc (𝐂ₖ ʻₖ symProdL R) fun β => P ↾ₖ β =ₖ P)) :=
  qlimWhole (qgivenProdL R) (fun θ => q43_12 R ((Arg.isKind (.rel l m)).red_p θ)) hP

/-- ✱43·311 `⊢ . P ↾ ᗡ'❘R = P ↾ C'❘R = P`. PM prints no proof. The lines of ✱43·31, with ✱43·121 for ✱43·12, and with
    its premise (`not_qthm_star43_311_without_given`). -/
theorem q43_311 [Reducibility S] {P : Sym V (.rel k (.rel l m))} (hP : QThm S (symGiven P)) (R : Sym V (.rel m m)) :
    QThm S (QF.and (symDesc (ᗡₖ ʻₖ symProdR R) fun α => symDesc (𝐂ₖ ʻₖ symProdR R) fun β => P ↾ₖ α =ₖ P ↾ₖ β)
      (symDesc (𝐂ₖ ʻₖ symProdR R) fun β => P ↾ₖ β =ₖ P)) :=
  qlimWhole (qgivenProdR R) (fun θ => q43_121 R ((Arg.isKind (.rel l m)).red_p θ)) hP

/-- ✱43·312 `⊢ . P ↾ ᗡ'(R ‖ S) = P ↾ C'(R ‖ S) = P`. PM prints no proof. The lines of ✱43·31, with ✱43·122 for ✱43·12,
    and with its premise (`not_qthm_star43_312_without_given`). PM's S is `T`. -/
theorem q43_312 [Reducibility S] {P : Sym V (.rel k (.rel l m))} (hP : QThm S (symGiven P)) (R : Sym V (.rel l l))
    (T : Sym V (.rel m m)) :
    QThm S (QF.and (symDesc (ᗡₖ ʻₖ (R ‖ₖ T)) fun α => symDesc (𝐂ₖ ʻₖ (R ‖ₖ T)) fun β => P ↾ₖ α =ₖ P ↾ₖ β)
      (symDesc (𝐂ₖ ʻₖ (R ‖ₖ T)) fun β => P ↾ₖ β =ₖ P)) :=
  qlimWhole (qgivenRProd _ _) (fun θ => q43_122 R T ((Arg.isKind (.rel l m)).red_p θ)) hP

/-- ✱43·34 `⊢ . R❘'R = ❘R'R = R²` [✱43·11·111] R relates things of one kind, and R² is R ❘ R (✱34·02). R has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star43_34_without_given`). -/
theorem q43_34 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (symDesc (symProdL R ʻₖ R) fun T => symDesc (symProdR R ʻₖ R) fun U => T =ₖ U)
      (symDesc (symProdR R ʻₖ R) fun U => U =ₖ R ❘ₖ R)) :=
  have a : KIs S (symProdL R ʻₖ R) (R ❘ₖ R) := q43_11 R hR                          -- ✱43·11
  have b : KIs S (symProdR R ʻₖ R) (R ❘ₖ R) := q43_111 R hR                         -- ·111
  qandI (a.eq b .id .id ((Arg.isKind (.rel k k)).reflX (qgivenRProd R R))) b

/-! ## ✱43·4 to ✱43·43 -/

/-- ✱43·4 `⊢ . R''D'P = D'R❘'P` [✱37·32 . ✱43·1] ✱43·11, which comes from ✱43·1 by ✱30·3, stands for ✱43·1. D'P has
    the identity as its scope, and R❘'P, by ✱30·02, γD(R❘'P). P has the premise that some φ! gives it, which PM does
    not print (`not_qthm_star43_4_without_given`). -/
theorem q43_4 [Reducibility S] (R : Sym V (.rel k l)) {P : Sym V (.rel l m)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (symFnVia 𝐃ₖ (fun Q => Q) (symProdL R ʻₖ P)) fun γ => R ʻʻₖ α =ₖ γ) :=
  have a : KIs S (symProdL R ʻₖ P) (R ❘ₖ P) := q43_11 R hP
  (qrelDom.is hP).eq (qrelDom.via1 a) (qmapImg R) .id (qsymEqSymm (qsym37_32 R P))  -- ✱37·32

/-- ✱43·401 `⊢ . R̆''ᗡ'P = ᗡ'❘R'P` [✱37·32 . ✱43·101] As ✱43·4, with the second part of ✱37·32 and ✱43·111, and with
    its premise (`not_qthm_star43_401_without_given`). -/
theorem q43_401 [Reducibility S] (R : Sym V (.rel l m)) {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (symFnVia ᗡₖ (fun Q => Q) (symProdR R ʻₖ P)) fun γ => R̆ₖ ʻʻₖ α =ₖ γ) :=
  have a : KIs S (symProdR R ʻₖ P) (P ❘ₖ R) := q43_111 R hP
  (qrelCdom.is hP).eq (qrelCdom.via1 a) (qmapImg R̆ₖ) .id (qsymEqSymm (qsym37_32c P R))  -- ✱37·32

/-- ✱43·41 `⊢ . R'''D''λ = D''R❘''λ` [✱43·4 . ✱37·355] ✱37·355 is used as the case R_∈ for R of ✱37·353 (`KRel.img2`).
    ✱43·4 is used at an apparent P, so nothing is asked of λ. -/
theorem q43_41 [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel l m))) :
    QThm S (R ʻʻʻₖ 𝐃ₖ ʻʻₖ lam =ₖ 𝐃ₖ ʻʻₖ symProdL R ʻʻₖ lam) :=
  (qrelEps R).img2 qrelDom qrelDom (qrelProdL R) (fun θ =>
    have g := (Arg.isKind (S := S) (.rel l m)).red_p θ
    have a : KIs S (symProdL R ʻₖ Arg.app (.rel l m) θ) (R ❘ₖ Arg.app (.rel l m) θ) := q43_11 R g
    (qrelDom.is g).out (qrelDom.via1 a) (qmapImg R) .id (q43_4 R g)) lam          -- ✱43·4 . ✱37·355

/-- ✱43·411 `⊢ . R̆'''ᗡ''λ = ᗡ''❘R''λ` [✱43·401 . ✱37·355] As ✱43·41. -/
theorem q43_411 [Reducibility S] (R : Sym V (.rel l m)) (lam : Sym V (.cls (.rel k l))) :
    QThm S (R̆ₖ ʻʻʻₖ ᗡₖ ʻʻₖ lam =ₖ ᗡₖ ʻʻₖ symProdR R ʻʻₖ lam) :=
  (qrelEps R̆ₖ).img2 qrelCdom qrelCdom (qrelProdR R) (fun θ =>
    have g := (Arg.isKind (S := S) (.rel k l)).red_p θ
    have a : KIs S (symProdR R ʻₖ Arg.app (.rel k l) θ) (Arg.app (.rel k l) θ ❘ₖ R) := q43_111 R g
    (qrelCdom.is g).out (qrelCdom.via1 a) (qmapImg R̆ₖ) .id (q43_401 R g)) lam     -- ✱43·401 . ✱37·355

/-- ✱43·42 `⊢ . ṡ'R❘''λ = R ❘ ṡ'λ`. The lines are PM's; the first uses ✱13·195 too, which the Dem. does not name
    (`KRel.rsumAt`), and not ✱43·1: what R❘ is comes from the condition on ♀ of ✱38. -/
theorem q43_42 [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel l m))) :
    QThm S (ṡʻsymProdL R ʻʻₖ lam =ₖ R ❘ₖ ṡʻlam) :=
  qsymEqRI (qgivenRSum _) (qgivenRProd _ _) fun φ θ =>
    let x := Arg.app k φ
    let z := Arg.app m θ
    calc symHolds x (ṡʻsymProdL R ʻʻₖ lam) z
        ≡ symEx (fun T => QF.and (T ∈ₖ lam) (symHolds x (R ❘ₖ T) z)) := (qrelProdL R).rsumAt lam x z
                                                                                  -- ✱41·11.✱37·1.✱43·1
      _ ≡ symEx (fun T => QF.and (T ∈ₖ lam) (symEx fun y => QF.and (symHolds x R y) (symHolds y T z))) :=
          q10_11_281 fun ρ => qandCongrR _ (qsym34_1 R (Arg.app (.rel l m) ρ) x z)  -- [✱34·1]
      _ ≡ symEx (fun y => QF.and (symHolds x R y) (symEx fun T => QF.and (T ∈ₖ lam) (symHolds y T z))) :=
          qiffTrans (Kind.qexSwap _ _ _) (q10_11_281 fun _ => QL.t4_3 _ _)         -- [✱11·6]
      _ ≡ symHolds x (R ❘ₖ ṡʻlam) z := qiffSymm (qiffTrans (qsym34_1 R (ṡʻlam) x z)
          (q10_11_281 fun η => qandCongrR _ (q41_11 lam (Arg.app l η) z)))         -- [✱41·11.✱34·1]

/-- ✱43·421 `⊢ . ṡ'❘R''λ = (ṡ'λ) ❘ R` [Proof as in ✱43·42] The lines of ✱43·42, with the condition on ♀ of ✱38
    in place of ✱43·101. -/
theorem q43_421 [Reducibility S] (R : Sym V (.rel l m)) (lam : Sym V (.cls (.rel k l))) :
    QThm S (ṡʻsymProdR R ʻʻₖ lam =ₖ (ṡʻlam) ❘ₖ R) :=
  qsymEqRI (qgivenRSum _) (qgivenRProd _ _) fun φ θ =>
    let x := Arg.app k φ
    let z := Arg.app m θ
    calc symHolds x (ṡʻsymProdR R ʻʻₖ lam) z
        ≡ symEx (fun T => QF.and (T ∈ₖ lam) (symHolds x (T ❘ₖ R) z)) := (qrelProdR R).rsumAt lam x z
                                                                                  -- ✱41·11.✱37·1.✱43·101
      _ ≡ symEx (fun T => QF.and (T ∈ₖ lam) (symEx fun y => QF.and (symHolds y R z) (symHolds x T y))) :=
          q10_11_281 fun ρ => qandCongrR _ (qiffTrans (qsym34_1 (Arg.app (.rel k l) ρ) R x z)
            (q10_11_281 fun _ => QL.t4_3 _ _))                                    -- ✱34·1
      _ ≡ symEx (fun y => QF.and (symEx fun T => QF.and (T ∈ₖ lam) (symHolds x T y)) (symHolds y R z)) :=
          Kind.qexSwap _ _ _                                                      -- ✱11·6
      _ ≡ symHolds x ((ṡʻlam) ❘ₖ R) z := qiffSymm (qiffTrans (qsym34_1 (ṡʻlam) R x z)
          (q10_11_281 fun η => qandCongrL _ (q41_11 lam x (Arg.app l η))))         -- ✱41·11.✱34·1

/-- ✱43·43 `⊢ . ṡ'(R ‖ S)''λ = (R ‖ S)'ṡ'λ`. The lines are PM's, and ✱34·21, since the third line is (R ❘ ṡ'λ) ❘ S and
    ✱43·421 gives R ❘ (ṡ'λ ❘ S). PM's S is `T`. -/
theorem q43_43 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n)) (lam : Sym V (.cls (.rel l m))) :
    QThm S (symDesc ((R ‖ₖ T) ʻₖ ṡʻlam) fun U => ṡʻ(R ‖ₖ T) ʻʻₖ lam =ₖ U) :=
  have a : KIs S ((R ‖ₖ T) ʻₖ ṡʻlam) (R ❘ₖ ṡʻlam ❘ₖ T) := q43_112 R T (qgivenRSum lam)
  have h1 : QThm S (ṡʻ(R ‖ₖ T) ʻʻₖ lam =ₖ ṡʻsymProdL R ʻʻₖ symProdR T ʻʻₖ lam) :=
    QThm.mp (qsym37_33 (symProdL R) (symProdR T) lam) (qkfunRSum.2 _ _)            -- ✱37·33
  have h2 : QThm S (ṡʻsymProdL R ʻʻₖ symProdR T ʻʻₖ lam =ₖ R ❘ₖ ṡʻsymProdR T ʻʻₖ lam) := q43_42 R _  -- [✱43·42]
  have h3 : QThm S (R ❘ₖ ṡʻsymProdR T ʻʻₖ lam =ₖ R ❘ₖ ((ṡʻlam) ❘ₖ T)) := qprodPutR R (q43_421 T lam)  -- [✱43·421]
  a.eqR .id (qsymEqTrans h1 (qsymEqTrans h2 (qsymEqTrans h3 (qsymEqSymm (qsym34_21 R (ṡʻlam) T)))))  -- [✱43·112]

/-! ## ✱43·48 to ✱43·51 -/

/-- A'P = B'P is extensional in P, A and B being any relations. -/
theorem qextDescEq [Reducibility S] (A B : Sym V (.rel k l)) :
    Kind.Ext S (Arg.el l) fun P => symDesc (A ʻₖ P) fun T => symDesc (B ʻₖ P) fun U => T =ₖ U :=
  Kind.ext_ex fun φ => Kind.ext_and
    (Kind.ext_all fun χ => Kind.ext_iff (qextHoldsR A (Arg.app k χ)) (Kind.ext_const _))
    (qextDescCond (fun U P => symHolds U B P) (fun U => qextHoldsR B U) fun U => Arg.app k φ =ₖ U)

/-- What holds of every P that a predicative function gives holds of any P under a hypothesis that asserts that P is so
    given. -/
theorem qgivenUnder {H G : Sym V k → QF V} (g : ∀ P, QThm S (imp (H P) (symGiven P)))
    (hH : Kind.Ext S (Arg.el k) H) (hG : Kind.Ext S (Arg.el k) G)
    (h : ∀ φ, QThm S (imp (H (Arg.app k φ)) (G (Arg.app k φ)))) (P : Sym V k) : QThm S (imp (H P) (G P)) :=
  qimpMpH (QL.t2_08 _) (qsyl (g P) (qgivenImp (G := fun P => imp (H P) (G P)) (Kind.ext_imp hH hG) h P))

/-- D'P ⊂ α, D'P having that scope, is extensional in P. -/
theorem qextDomSub [Reducibility S] (α : Sym V (.cls k)) :
    Kind.Ext S (Arg.el (.rel k l)) fun P => symDesc (𝐃ₖ ʻₖ P) fun γ => γ ⊂ₖ α :=
  qextDescCond (fun γ P => symHolds γ 𝐃ₖ P) (fun γ => qextHoldsR 𝐃ₖ γ) _
/-- ᗡ'P ⊂ β likewise. -/
theorem qextCdomSub [Reducibility S] (β : Sym V (.cls l)) :
    Kind.Ext S (Arg.el (.rel k l)) fun P => symDesc (ᗡₖ ʻₖ P) fun γ => γ ⊂ₖ β :=
  qextDescCond (fun γ P => symHolds γ ᗡₖ P) (fun γ => qextHoldsR ᗡₖ γ) _

/-- T = X and U = Y from A'P and B'P, under a hypothesis: `A'P = B'P` from X = Y. -/
theorem KIs.eqH [Reducibility S] {H : QF V} {Φ Ψ : Sym V k → QF V} {X Y : Sym V k} (h : KIs S Φ X) (h' : KIs S Ψ Y)
    (e : QThm S (imp H (X =ₖ Y))) : QThm S (imp H (symDesc Φ fun T => symDesc Ψ fun U => T =ₖ U)) :=
  qsyl e (qsyl (qiffMpr (h'.at (Kind.ext_eqR (Arg.isKind k) X))) (qiffMpr (h.at (Kind.ext_desc Ψ fun θ =>
    Kind.ext_eqL (Arg.isKind k) (Arg.app k θ)))))

/-- ✱43·48 `⊢ : D'P ⊂ α . ⊃ . Q❘'P = (Q ↾ α)❘'P` [✱35·481] ✱43·11, which the hint does not name, gives the relations
    that the two descriptions are. The proof is for a P that some φ! gives; the hypothesis asserts that one gives P,
    so that P may be any Lean function (`qgivenUnder`). -/
theorem q43_48 [Reducibility S] (Q : Sym V (.rel k l)) (P : Sym V (.rel l m)) (α : Sym V (.cls l)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ P) fun γ => γ ⊂ₖ α)
      (symDesc (symProdL Q ʻₖ P) fun T => symDesc (symProdL (Q ↾ₖ α) ʻₖ P) fun U => T =ₖ U)) :=
  qgivenUnder (fun P => qsyl (Kind.descE _) (qfnGiven 𝐃ₖ P)) (qextDomSub α) (qextDescEq _ _) (fun φ =>
    have g := (Arg.isKind (S := S) (.rel l m)).red_p φ
    KIs.eqH (q43_11 Q g) (q43_11 (Q ↾ₖ α) g) (qsyl (qsyl (qkfunDom.imp (qextSubL α) _) (qsym35_481 Q α _))
      ((Arg.isKind (.rel k m)).symm _ _))) P                                      -- ✱35·481

/-- ✱43·481 `⊢ : ᗡ'P ⊂ β . ⊃ . ❘R'P = ❘(β ↿ R)'P` [✱35·48] As ✱43·48, with ✱43·111. -/
theorem q43_481 [Reducibility S] (R : Sym V (.rel l m)) (P : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun γ => γ ⊂ₖ β)
      (symDesc (symProdR R ʻₖ P) fun T => symDesc (symProdR (β ↿ₖ R) ʻₖ P) fun U => T =ₖ U)) :=
  qgivenUnder (fun P => qsyl (Kind.descE _) (qfnGiven ᗡₖ P)) (qextCdomSub β) (qextDescEq _ _) (fun φ =>
    have g := (Arg.isKind (S := S) (.rel k l)).red_p φ
    KIs.eqH (q43_111 R g) (q43_111 (β ↿ₖ R) g) (qsyl (qsyl (qkfunCdom.imp (qextSubL β) _) (qsym35_48 _ β R))
      ((Arg.isKind (.rel k m)).symm _ _))) P                                      -- ✱35·48

/-- ✱43·49 `⊢ : s'D''λ ⊂ α . ⊃ . (Q❘) ↾ λ = {(Q ↾ α)❘} ↾ λ`. The lines are PM's. E!!D''λ, which ✱40·43 asks for, is
    had as ✱33·12 is. -/
theorem q43_49 [Reducibility S] (Q : Sym V (.rel k l)) (lam : Sym V (.cls (.rel l m))) (α : Sym V (.cls l)) :
    QThm S (imp (sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ α) (symProdL Q ↾ₖ lam =ₖ symProdL (Q ↾ₖ α) ↾ₖ lam)) :=
  have h1 : QThm S (imp (sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ α) (symAll fun P => imp (P ∈ₖ lam) (symDesc (𝐃ₖ ʻₖ P) fun γ => γ ⊂ₖ α))) :=
    qiffMp (QThm.mp (qrelDom.imgE lam) (q40_43 𝐃ₖ lam α))                          -- ✱40·43
  qsyl (qsyl h1 (q10_11_27 fun φ => QThm.mp (q43_48 Q (Arg.app (.rel l m) φ) α) (QL.t2_05 _ _ _)))  -- [✱43·48] (1)
    (qsym35_71 _ _ lam)                                                           -- (1).✱35·71

/-- ✱43·491 `⊢ : s'ᗡ''λ ⊂ β . ⊃ . (❘R) ↾ λ = {❘(β ↿ R)} ↾ λ` [Proof as in ✱43·49] The print has α ↿ R for β ↿ R (p.
    342). So printed, with an α that nothing limits, it is not a theorem (`not_qthm_star43_491_printed`). The second
    edition has β (1925, p. 326), as ✱43·481 and ✱43·51 have. The lines of ✱43·49, with ✱33·121 and ✱43·481. -/
theorem q43_491 [Reducibility S] (R : Sym V (.rel l m)) (lam : Sym V (.cls (.rel k l))) (β : Sym V (.cls l)) :
    QThm S (imp (sʻᗡₖ ʻʻₖ lam ⊂ₖ β) (symProdR R ↾ₖ lam =ₖ symProdR (β ↿ₖ R) ↾ₖ lam)) :=
  have h1 : QThm S (imp (sʻᗡₖ ʻʻₖ lam ⊂ₖ β) (symAll fun P => imp (P ∈ₖ lam) (symDesc (ᗡₖ ʻₖ P) fun γ => γ ⊂ₖ β))) :=
    qiffMp (QThm.mp (qrelCdom.imgE lam) (q40_43 ᗡₖ lam β))                         -- ✱40·43
  qsyl (qsyl h1 (q10_11_27 fun φ => QThm.mp (q43_481 R (Arg.app (.rel k l) φ) β) (QL.t2_05 _ _ _)))  -- ✱43·481
    (qsym35_71 _ _ lam)                                                           -- ✱35·71

/-- ✱43·5 `⊢ : D'P ⊂ α . ᗡ'P ⊂ β . ⊃ . (Q ‖ R)'P = {(Q ↾ α) ‖ (β ↿ R)}'P` [✱35·48·481 . ✱43·112] With ✱34·21 between
    ✱35·481, which changes the first factor of Q ❘ P ❘ R, and ✱35·48, which changes P ❘ R. P may be any Lean function,
    as in ✱43·48. -/
theorem q43_5 [Reducibility S] (Q : Sym V (.rel k l)) (R : Sym V (.rel m n)) (P : Sym V (.rel l m))
    (α : Sym V (.cls l)) (β : Sym V (.cls m)) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ P) fun γ => γ ⊂ₖ α) (symDesc (ᗡₖ ʻₖ P) fun γ => γ ⊂ₖ β))
      (symDesc ((Q ‖ₖ R) ʻₖ P) fun T => symDesc (((Q ↾ₖ α) ‖ₖ (β ↿ₖ R)) ʻₖ P) fun U => T =ₖ U)) :=
  qgivenUnder (fun P => qsyl (QL.t3_26 _ _) (qsyl (Kind.descE _) (qfnGiven 𝐃ₖ P)))
    (Kind.ext_and (qextDomSub α) (qextCdomSub β)) (qextDescEq _ _) (fun φ =>
      let P := Arg.app (V := V) (.rel l m) φ
      have g := (Arg.isKind (S := S) (.rel l m)).red_p φ
      have a := qsyl (qsyl (qkfunDom.imp (qextSubL α) P) (qsym35_481 Q α P)) ((Arg.isKind (.rel k m)).symm _ _)
                                                                                  -- ✱35·481
      have b := qsyl (qsyl (qkfunCdom.imp (qextSubL β) P) (qsym35_48 P β R)) ((Arg.isKind (.rel l n)).symm _ _)
                                                                                  -- ✱35·48
      -- Q | P | R = (Q ↾ α) | P | R = (Q ↾ α) | (P | R) = (Q ↾ α) | (P | (β ↿ R)) = (Q ↾ α) | P | (β ↿ R)
      have a' := qsyl a (Double.symRProd.2.1 (Q ❘ₖ P) ((Q ↾ₖ α) ❘ₖ P) R)
      have b' := qsyl b (Double.symRProd.2.2 (Q ↾ₖ α) (P ❘ₖ R) (P ❘ₖ (β ↿ₖ R)))
      have hK := Arg.isKind (S := S) (.rel k n)
      KIs.eqH (q43_112 Q R g) (q43_112 (Q ↾ₖ α) (β ↿ₖ R) g) (qsyl (qandMono a'
        (qsyl (qsyl (qcomp (QThm.mp (qsym34_21 (Q ↾ₖ α) P R) (QL.t2_02 _ _)) b') (hK.trans _ _ _))
          (qiffMp (QThm.mp (qsymEqSymm (qsym34_21 (Q ↾ₖ α) P (β ↿ₖ R))) (hK.congrR _ _ _))))) (hK.trans _ _ _))) P
                                                                                  -- ✱43·112

/-- ✱43·51 `⊢ : s'D''λ ⊂ α . s'ᗡ''λ ⊂ β . ⊃ . (Q ‖ R) ↾ λ = {(Q ↾ α) ‖ (β ↿ R)} ↾ λ`. The lines are PM's. ✱40·43 is
    used for D and for ᗡ. -/
theorem q43_51 [Reducibility S] (Q : Sym V (.rel k l)) (R : Sym V (.rel m n)) (lam : Sym V (.cls (.rel l m)))
    (α : Sym V (.cls l)) (β : Sym V (.cls m)) :
    QThm S (imp (QF.and (sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ α) (sʻᗡₖ ʻʻₖ lam ⊂ₖ β))
      ((Q ‖ₖ R) ↾ₖ lam =ₖ ((Q ↾ₖ α) ‖ₖ (β ↿ₖ R)) ↾ₖ lam)) :=
  have h1 := qandMono (qiffMp (QThm.mp (qrelDom.imgE lam) (q40_43 𝐃ₖ lam α)))
    (qiffMp (QThm.mp (qrelCdom.imgE lam) (q40_43 ᗡₖ lam β)))                       -- ✱40·43
  qsyl (qsyl h1 (qsyl (qiffMpr (q10_22 _ _)) (q10_11_27 fun φ =>
      qsyl (qiffMp (QL.t4_76 _ _ _)) (QThm.mp (q43_5 Q R (Arg.app (.rel l m) φ) α β) (QL.t2_05 _ _ _)))))
                                                                                  -- [✱43·5] (1)
    (qsym35_71 _ _ lam)                                                           -- (1).✱35·71

/-! ## The definitions and some instances checked -/

/-- ✱43·01, and R| and |R by ✱38·01 and ✱38·02, for relations between terms, in the notation of the earlier files. -/
theorem check_star43_01 (a b c d : Ty) (R : V a → V b → QF V) (T : V c → V d → QF V) :
    @symProdL V (.ind a) (.ind b) (.ind d) R = (fun P Q => relEq P (R ❘ Q)) ∧
    @symProdR V (.ind b) (.ind c) (.ind d) T = (fun P Q => relEq P (Q ❘ T)) ∧
    @symPar V (.ind a) (.ind b) (.ind c) (.ind d) R T = fun P Q => relEx fun M =>
      QF.and (relRelHolds P (fun P M => relEq P (R ❘ M)) M) (relRelHolds M (fun M Q => relEq M (Q ❘ T)) Q) :=
  ⟨rfl, rfl, rfl⟩

/-- ✱43·1 for relations between terms, as printed: no premise on Q. -/
theorem check_star43_1_terms [Reducibility S] {a b c : Ty} (P : V a → V c → QF V) (R : V a → V b → QF V)
    (Q : V b → V c → QF V) : QThm S (iff (relRelHolds P (fun P Q => relEq P (R ❘ Q)) Q) (relEq P (R ❘ Q))) :=
  q43_1 (k := .ind a) (l := .ind b) (m := .ind c) P R (Arg.given_rel Q)

/-- ✱43·112 for relations between terms, as printed: (R ‖ S)'Q = R | Q | S. -/
theorem check_star43_112_terms [Reducibility S] {a b c d : Ty} (R : V a → V b → QF V) (T : V c → V d → QF V)
    (Q : V b → V c → QF V) :
    let D := fun P => relRelHolds P (symPar (k := .ind a) (l := .ind b) (m := .ind c) (n := .ind d) R T) Q
    QThm S (descRel D fun U => relEq U ((R ❘ Q) ❘ T)) :=
  q43_112 (k := .ind a) (l := .ind b) (m := .ind c) (n := .ind d) R T (Arg.given_rel Q)

/-- ✱43·4 for relations between terms, as printed: no premise on P. -/
theorem check_star43_4_terms [Reducibility S] {a b c : Ty} (R : V a → V b → QF V) (P : V b → V c → QF V) :
    QThm S (descCls (𝐃 ʻ P) fun α => descCls (fun γ => descRel ((fun P Q => relEq P (R ❘ Q)) ʻ P) fun Q => relCRHolds
        γ 𝐃 Q)
      fun γ => clsEq (R ʻʻ α) γ) :=
  q43_4 (k := .ind a) (l := .ind b) (m := .ind c) R (Arg.given_rel P)

/-- "(R ‖ S)''λ will be the class of relations R | P | S where P ∈ λ" (p. 340). -/
theorem check_star43_par_img [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n))
    (lam : Sym V (.cls (.rel l m)))
    (U : Sym V (.rel k n)) : QThm S (iff (U ∈ₖ (R ‖ₖ T) ʻʻₖ lam)
        (symEx fun P => QF.and (P ∈ₖ lam) (U =ₖ R ❘ₖ P ❘ₖ T))) :=
  (qrelPar R T).mem U lam

/-- A relation of a term to a relation between terms, xPR, that `RelExpr` builds in R is given by some φ!, so that the
    premise of ✱43·31 holds for it. -/
theorem Arg.given_indRelExpr [Reducibility S] {a b c : Ty} {P : V a → (V b → V c → QF V) → QF V}
    (h : ∀ x, RelExpr (P x)) : QThm S (symGiven (k := .rel (.ind a) (.rel (.ind b) (.ind c))) P) :=
  qgivenRel (k := .ind a) (l := .rel (.ind b) (.ind c)) (fun _ => Kind.ext_ind _) fun x => qrel21_18 (P x)
      (relExpr_ext (h x))

/-! ## What the premises are for -/

/-- The implications of ✱43·1, ✱43·101 and ✱43·102 from left to right, for any Q. -/
theorem check_star43_1_half [Reducibility S] (P : Sym V (.rel k m)) (R : Sym V (.rel k l)) (Q : Sym V (.rel l m)) :
    QThm S (imp (symHolds P (symProdL R) Q) (P =ₖ R ❘ₖ Q)) := (qrelProdL R).half P Q
/-- ✱43·101 -/
theorem check_star43_101_half [Reducibility S] (P : Sym V (.rel k m)) (R : Sym V (.rel l m)) (Q : Sym V (.rel k l)) :
    QThm S (imp (symHolds P (symProdR R) Q) (P =ₖ Q ❘ₖ R)) := (qrelProdR R).half P Q
/-- ✱43·102 -/
theorem check_star43_102_half [Reducibility S] (P : Sym V (.rel k n)) (R : Sym V (.rel k l)) (T : Sym V (.rel m n))
    (Q : Sym V (.rel l m)) : QThm S (imp (symHolds P (R ‖ₖ T) Q) (P =ₖ R ❘ₖ Q ❘ₖ T)) := (qrelPar R T).half P Q

/-- `P ↾ ᗡ'A = P ↾ C'A`, the first link of ✱43·31, ✱43·311 and ✱43·312, for any P. -/
theorem check_star43_31_first_link [Reducibility S] {A : Sym V (.rel l l)} (gA : QThm S (symGiven A))
    (h : ∀ θ, QThm S (symE (A ʻₖ Arg.app l θ))) (P : Sym V (.rel k l)) :
    QThm S (symDesc (ᗡₖ ʻₖ A) fun α => symDesc (𝐂ₖ ʻₖ A) fun β => P ↾ₖ α =ₖ P ↾ₖ β) :=
  have m : KMap S fun α : Sym V (.cls l) => P ↾ₖ α := Double.symLimCdom.2.2 P
  have h1 : ∀ θ, QThm S (Arg.app l θ ∈ₖ symCdomCls A) := fun θ => QThm.mp (h θ) (qsym33_43 A _)
  (qrelCdom.is gA).eq (qrelField.is gA) m m (qsymEqRI (qgivenLimCdom _ _) (qgivenLimCdom _ _) fun _ θ =>
    qiffTrans (qsym35_101 P _ _ _) (qiffTrans (qandCongrR _ (QThm.mp (qandI (h1 θ) (QThm.mp (h1 θ) (QThm.mp
      (QThm.mp (qsym33_161 A) (QL.t3_27 _ _)) (q10_1 (fun θ => imp (Arg.app l θ ∈ₖ symCdomCls A)
        (Arg.app l θ ∈ₖ symFldCls A)) θ)))) (QL.t5_1 _ _))) (qiffSymm (qsym35_101 P _ _ _))))

/-- A = X asserts that X is given by a predicative function. -/
theorem qeqGivenR [Reducibility S] (A X : Sym V k) : QThm S (imp (A =ₖ X) (symGiven X)) :=
  qsyl ((Arg.isKind k).symm A X) ((Arg.isKind k).el_red X _)
/-- If ✱43·1 holds at P = R | Q, then Q is given by a predicative function; -/
theorem check_star43_1_given_needed [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l m))
    (h : QThm S (iff (symHolds (R ❘ₖ Q) (symProdL R) Q) (R ❘ₖ Q =ₖ R ❘ₖ Q))) : QThm S (symGiven Q) :=
  check_star38_1_given_needed .symRProd R Q h
/-- if ✱43·101 holds at P = Q | R, likewise; -/
theorem check_star43_101_given_needed [Reducibility S] (R : Sym V (.rel l m)) (Q : Sym V (.rel k l))
    (h : QThm S (iff (symHolds (Q ❘ₖ R) (symProdR R) Q) (Q ❘ₖ R =ₖ Q ❘ₖ R))) : QThm S (symGiven Q) :=
  check_star38_101_given_needed .symRProd Q R h
/-- if ✱43·102 holds at P = R | Q | S, likewise; -/
theorem check_star43_102_given_needed [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n))
    (Q : Sym V (.rel l m))
    (h : QThm S (iff (symHolds (R ❘ₖ Q ❘ₖ T) (R ‖ₖ T) Q) (R ❘ₖ Q ❘ₖ T =ₖ R ❘ₖ Q ❘ₖ T))) : QThm S (symGiven Q) :=
  QThm.mp (QThm.mp ((Arg.isKind (.rel k n)).reflX (qgivenRProd _ _)) (qiffMpr h))
      (qsyl (qholdsGiven _ _ Q) (QL.t3_27 _ _))
/-- and a proposition about A'Q asserts it of Q, whatever the relation A is (✱43·11 to ✱43·122, ✱43·34, ✱43·4,
    ✱43·401). -/
theorem check_star43_desc_given_needed [Reducibility S] (A : Sym V (.rel k l)) (Q : Sym V l) (G : Sym V k → QF V)
    (h : QThm S (symDesc (A ʻₖ Q) G)) : QThm S (symGiven Q) := QThm.mp h (qsyl (Kind.descE _) (qfnGiven A Q))
/-- If the second link of ✱43·31, ✱43·311 or ✱43·312 holds for P, then P is given by a predicative function. -/
theorem check_star43_31_given_needed [Reducibility S] (Φ : Sym V (.cls l) → QF V) (P : Sym V (.rel k l))
    (h : QThm S (symDesc Φ fun β => P ↾ₖ β =ₖ P)) : QThm S (symGiven P) := QThm.mp h (qdescOut Φ fun _ => qeqGivenR _ P)

section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)

/-- ✱43·1 is not a theorem for all Lean functions P, Q and R of two classes, in any system. -/
theorem not_qthm_star43_1_without_given (S : Sys tagModel.den) :
    ¬ ∀ P R Q : Sym tagModel.den (.rel cl cl),
      QThm S (iff (symHolds P (symProdL R) Q) (P =ₖ R ❘ₖ Q)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (check_star43_1_given_needed taggedRel taggedRel (qthm_withRed (h _ _ _)))

/-- The same for ✱43·101. -/
theorem not_qthm_star43_101_without_given (S : Sys tagModel.den) :
    ¬ ∀ P R Q : Sym tagModel.den (.rel cl cl),
      QThm S (iff (symHolds P (symProdR R) Q) (P =ₖ Q ❘ₖ R)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (check_star43_101_given_needed taggedRel taggedRel (qthm_withRed (h _ _ _)))

/-- The same for ✱43·102. -/
theorem not_qthm_star43_102_without_given (S : Sys tagModel.den) :
    ¬ ∀ P R T Q : Sym tagModel.den (.rel cl cl),
      QThm S (iff (symHolds P (R ‖ₖ T) Q) (P =ₖ R ❘ₖ Q ❘ₖ T)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (check_star43_102_given_needed taggedRel taggedRel taggedRel (qthm_withRed (h _ _ _ _)))

/-- The same for ✱43·11. -/
theorem not_qthm_star43_11_without_given (S : Sys tagModel.den) :
    ¬ ∀ R Q : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc (symProdL R ʻₖ Q) fun T => T =ₖ R ❘ₖ Q) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (check_star43_desc_given_needed _ taggedRel _ (qthm_withRed (h taggedRel taggedRel)))

/-- The same for ✱43·111. -/
theorem not_qthm_star43_111_without_given (S : Sys tagModel.den) :
    ¬ ∀ R Q : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc (symProdR R ʻₖ Q) fun T => T =ₖ Q ❘ₖ R) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (check_star43_desc_given_needed _ taggedRel _ (qthm_withRed (h taggedRel taggedRel)))

/-- The same for ✱43·112. -/
theorem not_qthm_star43_112_without_given (S : Sys tagModel.den) :
    ¬ ∀ R T Q : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc ((R ‖ₖ T) ʻₖ Q) fun U => U =ₖ R ❘ₖ Q ❘ₖ T) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (check_star43_desc_given_needed _ taggedRel _
      (qthm_withRed (h taggedRel taggedRel taggedRel)))

/-- The same for ✱43·12. -/
theorem not_qthm_star43_12_without_given (S : Sys tagModel.den) :
    ¬ ∀ R Q : Sym tagModel.den (.rel cl cl),
      QThm S (symE (symProdL (m := cl) R ʻₖ Q)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel taggedRel)) (qfnGiven _ taggedRel))

/-- The same for ✱43·121. -/
theorem not_qthm_star43_121_without_given (S : Sys tagModel.den) :
    ¬ ∀ R Q : Sym tagModel.den (.rel cl cl),
      QThm S (symE (symProdR (k := cl) R ʻₖ Q)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel taggedRel)) (qfnGiven _ taggedRel))

/-- The same for ✱43·122. -/
theorem not_qthm_star43_122_without_given (S : Sys tagModel.den) :
    ¬ ∀ R T Q : Sym tagModel.den (.rel cl cl),
      QThm S (symE ((R ‖ₖ T) ʻₖ Q)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel taggedRel taggedRel)) (qfnGiven _ taggedRel))

/-- X̂R̂(tagExpr X), a relation of a class of individuals to a relation between such classes. -/
@[reducible] def taggedToRel : Sym tagModel.den (.rel cl (.rel cl cl)) := fun X _ => tagExpr X
/-- That some φ! gives it is not a theorem of any system. -/
theorem not_qthm_taggedToRel_given (S : Sys tagModel.den) : ¬ QThm S (symGiven taggedToRel) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    qleftGives (S := ⟨S.compr, true, S.style⟩) (k := cl) (l := .rel cl cl) tagExpr (tagModel.lam2 fun _ _ => true)
      (qthm_withRed h) θ φ

/-- ✱43·31 is not a theorem for every Lean function P of a class and a relation, in any system. -/
theorem not_qthm_star43_31_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl (.rel cl cl))) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (symDesc (ᗡₖ ʻₖ symProdL R) fun α => symDesc (𝐂ₖ ʻₖ symProdL R) fun β => P ↾ₖ α =ₖ P ↾ₖ β)
        (symDesc (𝐂ₖ ʻₖ symProdL R) fun β => P ↾ₖ β =ₖ P)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedToRel_given _ (check_star43_31_given_needed _ taggedToRel
    (QThm.mp (qthm_withRed (h taggedToRel taggedRel)) (QL.t3_27 _ _)))

/-- The same for ✱43·311. -/
theorem not_qthm_star43_311_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl (.rel cl cl))) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (symDesc (ᗡₖ ʻₖ symProdR R) fun α => symDesc (𝐂ₖ ʻₖ symProdR R) fun β => P ↾ₖ α =ₖ P ↾ₖ β)
        (symDesc (𝐂ₖ ʻₖ symProdR R) fun β => P ↾ₖ β =ₖ P)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedToRel_given _ (check_star43_31_given_needed _ taggedToRel
    (QThm.mp (qthm_withRed (h taggedToRel taggedRel)) (QL.t3_27 _ _)))

/-- The same for ✱43·312. -/
theorem not_qthm_star43_312_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl (.rel cl cl))) (R T : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (symDesc (ᗡₖ ʻₖ (R ‖ₖ T)) fun α => symDesc (𝐂ₖ ʻₖ (R ‖ₖ T)) fun β => P ↾ₖ α =ₖ P ↾ₖ β)
        (symDesc (𝐂ₖ ʻₖ (R ‖ₖ T)) fun β => P ↾ₖ β =ₖ P)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedToRel_given _ (check_star43_31_given_needed _ taggedToRel
    (QThm.mp (qthm_withRed (h taggedToRel taggedRel taggedRel)) (QL.t3_27 _ _)))

/-- ✱43·34 is not a theorem for every Lean function R of two classes, in any system. -/
theorem not_qthm_star43_34_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (QF.and (symDesc (symProdL R ʻₖ R) fun T => symDesc (symProdR R ʻₖ R) fun U => T =ₖ U)
        (symDesc (symProdR R ʻₖ R) fun U => U =ₖ R ❘ₖ R)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (check_star43_desc_given_needed _ taggedRel _
      (QThm.mp (qthm_withRed (h taggedRel)) (QL.t3_27 _ _)))

/-- ✱43·4 is not a theorem for all Lean functions P and R of two classes, in any system. -/
theorem not_qthm_star43_4_without_given (S : Sys tagModel.den) :
    ¬ ∀ R P : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (symFnVia 𝐃ₖ (fun Q => Q) (symProdL R ʻₖ P)) fun γ => R ʻʻₖ α =ₖ
          γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (check_star43_desc_given_needed _ taggedRel _ (qthm_withRed (h taggedRel taggedRel)))

/-- The same for ✱43·401. -/
theorem not_qthm_star43_401_without_given (S : Sys tagModel.den) :
    ¬ ∀ R P : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (symFnVia ᗡₖ (fun Q => Q) (symProdR R ʻₖ P)) fun γ => R̆ₖ ʻʻₖ α =ₖ
          γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (check_star43_desc_given_needed _ taggedRel _ (qthm_withRed (h taggedRel taggedRel)))

/-- ✱43·491 as it is printed, with α for the second β, is not a theorem in any system, although all its letters stand
    for classes and relations of individuals: at α = Λ, β = V, R = V̇ and λ = V it gives V̇ | V̇ = V̇ | (Λ ↿ V̇), of
    which the first member holds between any two individuals and the second between none. -/
theorem not_qthm_star43_491_printed (S : Sys tagModel.den) :
    ¬ ∀ (α β : Sym tagModel.den cl) (R : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))
        (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))),
      QThm S (imp (sʻᗡₖ ʻʻₖ lam ⊂ₖ β) (symProdR (k := .ind .ind) R ↾ₖ lam =ₖ symProdR (α ↿ₖ R) ↾ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  let S' : Sys tagModel.den := ⟨S.compr, true, S.style⟩
  let i : Arg := .ind .ind
  let o : Sym tagModel.den i := ()
  let U : Sym tagModel.den (.rel i i) := 𝐕̇ₖ
  let W : Sym tagModel.den (.cls (.rel i i)) := 𝐕ₖ
  let Z : Sym tagModel.den (.rel i i) := (Λₖ : Sym tagModel.den (.cls i)) ↿ₖ U
  have gU : QThm S' (symGiven U) := qgivenRUniv
  have e : QThm S' (symProdR (k := i) U ↾ₖ W =ₖ symProdR Z ↾ₖ W) :=
    QThm.mp (q10_11 fun φ => QThm.mp (qsym24_104 ((Arg.isKind i).red_p φ)) (QL.t2_02 _ _)) (qthm_withRed (h Λₖ 𝐕ₖ U W))
  -- V̇ | V̇ has the relation (|V̇) ↾ V to V̇, and so the relation {|(Λ ↿ V̇)} ↾ V
  have a : QThm S' (symHolds (U ❘ₖ U) (symProdR (k := i) U ↾ₖ W) U) :=
    QThm.mp (qandI (QThm.mp ((Arg.isKind (.rel i i)).reflX (qgivenRProd U U)) (qiffMpr (q43_101 _ U gU)))
        (qsym24_104 gU))
      (qiffMpr (qsym35_101 _ W _ U))
  have b : QThm S' (U ❘ₖ U =ₖ U ❘ₖ Z) := QThm.mp (QThm.mp (QThm.mp a (qiffMp (QThm.mp e (qextHoldsAny _ _ _ _))))
    (qiffMp (qsym35_101 _ W _ U))) (qsyl (QL.t3_26 _ _) (qiffMp (q43_101 _ Z gU)))
  have u : QThm S' (symHolds o U o) := qsym25_104 (Arg.given_ind _) (Arg.given_ind _)
  have c : QThm S' (symHolds o (U ❘ₖ Z) o) := QThm.mp (QThm.mp (QThm.mp (qandI u u)
      (q10_24 (fun y => QF.and (symHolds o U (Arg.app i y)) (symHolds (Arg.app i y) U o)) ()))
    (qiffMpr (qsym34_1 U U o o))) (qiffMp (QThm.mp b (qextHoldsAny o o _ _)))
  have d : QThm S' (.neg (symHolds o (U ❘ₖ Z) o)) := QThm.mp (qsyl (qiffMp (qsym34_1 U Z o o)) (QThm.mp (q10_11 fun y =>
    qsyl (QL.t3_27 _ _) (qsyl (qiffMp (qsym35_1 Λₖ U (Arg.app i y) o)) (qsyl (QL.t3_26 _ _)
      (QThm.mp (qsym24_105 (Arg.app i y)) (QL.t2_21 _ _))))) (qiffMp (q10_23 _ _)))) (QL.t2_01 _)
  not_qthm_of_countermodel tagModel (p := .neg (.atom "φ" [])) rfl (QThm.mp c (QThm.mp d (QL.t2_21 _ _)))
end CounterModels

end PM

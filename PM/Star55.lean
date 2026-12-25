import PM.KindPairs
/-!
  ✱55: ordinal couples (1910 print, pp. 383–394; summary pp. 383–385, numbered items pp. 385–394). The print has 81
  numbered items: the definitions ✱55·01 and ✱55·02 (p. 385) and 79 propositions, ✱55·1 to ✱55·64. All 79 are proved
  here.

    ✱55·01   x ↓ y = ι'x ↑ ι'y            Df   (`QF.symCouple`)
    ✱55·02   R'x ↓ y = R'(x ↓ y)          Df   (`QF.symFnCouple`)
  x ↓ y is the relation that holds of x and y and of no other pair (✱55·13). PM says of couples that "they are the
  smallest existent relations, just as unit classes are the smallest existent classes" (p. 383). ✱55·202, by which x ↓
  y = z ↓ w is x = z . y = w, is the property that is asked of an ordered pair.

  Kinds of argument. x and y are things of any two kinds (`Arg`, PM/Star38.lean), of one kind where the print has C, J
  or ι'x ∪ ι'y; the kinds are parameters of each proposition. R, S, P, Q are relations between things of such kinds.
  The letter S is taken by the system, so that PM's S is `T`; PM's φ is `ψ`.

  x ↓ y is made of two descriptions. By ✱55·01 it stands for ι'x ↑ ι'y, so that a proposition about it, G(x ↓ y), is
  [ι'x] [ι'y] . G(ι'x ↑ ι'y). As in PM/Star51.lean the scope of each printed ι'x is the smallest printed proposition
  around it, that is a member of an equivalence, an implication, a product or a sum; and as for 0 in PM/Star54.lean, x
  ↓ y has at each place where it is printed the scope that ι'x ↑ ι'y would have there, the description written first
  having the larger scope. In R'(x ↓ y) they have the scope of ✱30·02, and in R̂ŷ(R = x ↓ y), which x↓ is by ✱38·01,
  the scope R = x ↓ y. By `qcouple` G(x ↓ y) is G of the relation ŷ(y = x) ↑ ẑ(z = y) (`QF.symPair`), if G is
  extensional and predicative functions give x and y. (R'x) ↓ y in ✱55·58 has ι'(R'x) in the place of ι'x
  (`QF.symCoupleOf`).

  PM states this convention for descriptions (pp. 74, 181 and 182) and for R'x (p. 246), not for ↓ by name. Which
  letters have a condition, below, depends on it. With the whole proposition as its scope a couple asserts that its
  two letters are given, whatever is said of it (`qcoupleGiven`), so that ✱55·13 would need a condition on x and y
  (`check_star55_13_scope`), and so would each of the 33 below that has a couple of real letters, on the letters of
  its couples. With the scope inside the inclusion, ✱55·521 needs none (`check_star55_521_scope`).

  Conditions that PM does not print. 46 of the 79 have one.
  - In 44 of them it is, of some letter, that some φ! gives it (`symGiven`), of a class α that (∃φ) . α = ẑ(φ!z): x
    and y in ✱55·1, ·11, ·12, ·121, ·132, ·134, ·14, ·15, ·161, ·17, ·224, ·43, ·521, ·57, ·571, ·572 and ·573; x in
    ✱55·2, ·21, ·24, ·241, ·25, ·251, ·26, ·261, ·28, ·281, ·282, ·283, ·29, ·291 and ·581; z in ✱55·201; y in ✱55·58;
    z and w in ✱55·6; x, y, z and w in ✱55·32, ·4 and ·52; x, y, α and β in ✱55·262; R in ✱55·35; R, x and y in
    ✱55·341; R, x, y, z and w in ✱55·5; P and R in ✱55·63; Q and S in ✱55·631. PM proves this of every class
    (✱20·151), and α stands for nothing else. A Lean letter may be any Lean function of its type, and of some of these
    it is not a theorem (`taggedCls`, PM/Star50.lean).
  - In ✱55·41 and ·42 it is of φ: that φ(a, b) and φ(x, y) are equivalent if a = x and b = y, and the like at z and w
    (`PairExt`, PM/Star54.lean). Here a and b are values of the apparent variables, of the forms
    `Arg.app k ξ` and `Arg.app l η`. PM proves the like of every φ (✱13·12, and ✱20·18 for a class). The Dem.s use it
    at these two pairs. The letters have no condition there.
  - Where x, y, z and w are terms, α and β classes of terms and P, Q, R and S relations between terms, `symGiven` is a
    theorem of each (`Arg.given_ind`, `Arg.given_cls`, `Arg.given_rel`); and where a and b are terms, so is `PairExt`
    of every φ (`check_star55_41_terms`). PM/Star50.lean and PM/Star51.lean say for which other letters and functions
    they are.
  - Without its condition none of the 46 is a theorem for every Lean function (the counter-models at the end: one for
    each letter, and for φ one for each of its two pairs). Half of the condition on φ is enough for ✱55·41 where x, y,
    z and w are themselves φ!'s (`check_star55_41_half`), and not at every letter that a φ! gives
    (`not_qthm_star55_41_with_half`).
  - The other 33, ✱55·13, ·16, ·202 and ·3 among them, ask nothing of their letters. In most, each member of an
    equivalence, or a hypothesis, asserts what is wanted. In ✱55·22, ·221, ·23, ·231, ·233, ·27 and ·292 two classes
    or relations are identical even if no φ! gives x.

  A chain is the product of its links, and products and sums of several terms are grouped from the left (✱4·34, ✱2·33,
  ✱23·71); R | P | S is (R | P) | S.

  The print. The statements and Dem.s were read from the page images of a scan of the 1910 print and compared with the
  Gutenberg #78050 transcription, and the print is followed, but for the first two of these slips in its statements.
  ✱55·281 has "=" for the second "≡ ."; the authors' list of errata corrects it. ✱55·35 has Λ for Λ̇, which its own
  Dem. has. ✱55·262, ·28 and ·281 begin with "⊢ ." where "⊢ :" is wanted. In the Dem.s, the first line of ✱55·224 has
  ↑ for ↓ twice, which the authors' list corrects too, and Λ is printed for Λ̇ in the second line of ✱55·341 and twice
  at line (2) of ✱55·5. In line [✱4·4] of the Dem. of ✱55·42, "(∃a, b) :" should have three dots, as in the line
  before: ": ∨ :" ends its scope (p. 10), and a and b would be free in the second term. The second edition keeps this
  last slip (1925, p. 372) and has the others right (pp. 369–374). It changes no statement otherwise, but for brackets
  round ι'x and ι'y in ✱55·1 (p. 368); in ✱55·42 (p. 372) the scan is not clear at one dot. In statements the
  transcription differs from the print in these places: "↓ι'x" for ↓y'x in ✱55·11; "x↓y'x" for ↓y'x in ✱55·121; R̆ for
  R̂ in ✱55·22 and ·221; no braces after R̂ in ✱55·23 and ·231; the errata applied in ✱55·281; ⊍ for ∩̇ in ✱55·3; no
  braces round x ↓ y ⊍ z ↓ w in ✱55·4.

  The ledger `data/star55_ledger.json` has a row for each proof of a numbered proposition, which compares its
  citations with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of
  steps. Names: `q55_1` is ✱55·1, and so on. The steps for the relations come before the propositions that use them.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k l m : Arg}
/-- G[{(ια)(Φα)} ↑ {(ιβ)(Ψβ)}], α ↑ β in G with a description for each class; the one written first has the larger
    scope. -/
@[reducible] def symCoupleOf (Φ : Sym V (.cls k) → QF V) (Ψ : Sym V (.cls l) → QF V) (G : Sym V (.rel k l) → QF V) :
    QF V := symDesc Φ fun α => symDesc Ψ fun β => G (symArrow α β)
/-- ✱55·01 `x ↓ y = ι'x ↑ ι'y` Df (p. 385): G(x ↓ y) is G(ι'x ↑ ι'y). -/
@[reducible] def symCouple (x : Sym V k) (y : Sym V l) (G : Sym V (.rel k l) → QF V) : QF V :=
  symCoupleOf (symFn symIota x) (symFn symIota y) G
/-- The relation ŷ(y = x) ↑ ẑ(z = y), which x ↓ y is. -/
@[reducible] def symPair (x : Sym V k) (y : Sym V l) : Sym V (.rel k l) := symArrow (symUnit x) (symUnit y)
/-- x↓, by ✱38·01: R̂ŷ(R = x ↓ y). -/
@[reducible] def symDownL (x : Sym V k) : Sym V (.rel (.rel k l) l) := fun R y => symCouple x y fun P => symEq R P
/-- ↓y, by ✱38·02: R̂x̂(R = x ↓ y). -/
@[reducible] def symDownR (y : Sym V l) : Sym V (.rel (.rel k l) k) := fun R x => symCouple x y fun P => symEq R P
/-- ✱55·02 `R'x ↓ y = R'(x ↓ y)` Df (p. 385): the condition of the description R'(x ↓ y), in which ι'x and ι'y have the
    scope of ✱30·02. -/
@[reducible] def symFnCouple (A : Sym V (.rel m (.rel k l))) (x : Sym V k) (y : Sym V l) : Sym V m → QF V := fun X =>
  symCouple x y fun P => symHolds X A P
end QF

/-- `(x ↓ₖ)`, PM's x↓ -/
scoped postfix:max " ↓ₖ" => QF.symDownL
/-- `(↓ₖ y)`, PM's ↓y -/
scoped prefix:max "↓ₖ" => QF.symDownR

variable {V : Ty → Type} {S : Sys V} {k l m n : Arg}

/-! ## Steps used throughout, each listed in the ledger where used -/

/-- z{ŷ(y = x) ↑ ẑ(z = y)}w . ≡ . z = x . w = y, for any four: PM's Dem. of ✱55·13 for the relation. -/
theorem qpairAt [Reducibility S] (z x : Sym V k) (w y : Sym V l) :
    QThm S (iff (symHolds z (symPair x y) w) (QF.and (z =ₖ x) (w =ₖ y))) :=
  qiffTrans (qsym35_103 _ _ z w) (qandIffCongr (qmemUnit z x) (qmemUnit w y))      -- ✱35·103 [✱51·15]
/-- A predicative function gives the relation. -/
theorem qgivenPair [Reducibility S] (x : Sym V k) (y : Sym V l) : QThm S (symGiven (symPair x y)) := qgivenArrow _ _
/-- Identical x have identical relations, -/
theorem qmapPairL [Reducibility S] (y : Sym V l) : KMap S fun x : Sym V k => symPair x y := fun x x' =>
  qsyl (qkfunUnit.2 x x') (Double.symArrow.2.1 _ _ _)
/-- and identical y. -/
theorem qmapPairR [Reducibility S] (x : Sym V k) : KMap S fun y : Sym V l => symPair x y := fun y y' =>
  qsyl (qkfunUnit.2 y y') (Double.symArrow.2.2 _ _ _)
/-- A proposition about x ↓ y asserts that predicative functions give x and y. -/
theorem qcoupleGiven [Reducibility S] (x : Sym V k) (y : Sym V l) (G : Sym V (.rel k l) → QF V) :
    QThm S (imp (symCouple x y G) (QF.and (symGiven x) (symGiven y))) :=
  let G1 : Sym V (.cls k) → QF V := fun α => symDesc (ιₖ ʻₖ y) fun β => G (α ⇡ₖ β)
  qcomp (qiotaGiven x G1) (qdescOut (G := G1) (ιₖ ʻₖ x) fun θ => qiotaGiven y fun β => G (Arg.app (.cls k) θ ⇡ₖ β))

section Couple
variable {H : QF V} {x : Sym V k} {y : Sym V l} {z : Sym V m} {w : Sym V n}
/-- G(x ↓ y) . ≡ . G{ŷ(y = x) ↑ ẑ(z = y)} under H, if H implies that predicative functions give x and y, for an
    extensional G. -/
theorem qcoupleUnder [Reducibility S] (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y)))
    {G : Sym V (.rel k l) → QF V} (hG : Kind.Ext S (Arg.el (.rel k l)) G) :
    QThm S (imp H (iff (symCouple x y G) (G (symPair x y)))) :=
  qimpIffTrans (qiotaUnder hx (G := fun α => symDesc (ιₖ ʻₖ y) fun β => G (α ⇡ₖ β)) (Kind.ext_desc _ fun _ =>
      KMap.ext (fun α α' => Double.symArrow.2.1 α α' _) hG))
    (qiotaUnder hy (G := fun β => G (symUnit x ⇡ₖ β)) (KMap.ext (fun β β' => Double.symArrow.2.2 _ β β') hG))
/-- The same with x and y given outright. -/
theorem qcouple [Reducibility S] (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
    {G : Sym V (.rel k l) → QF V} (hG : Kind.Ext S (Arg.el (.rel k l)) G) :
    QThm S (iff (symCouple x y G) (G (symPair x y))) := QThm.mp hx (qcoupleUnder (QL.t2_08 _) (qput hy) hG)
/-- A . ≡ . G(x ↓ y), for an extensional G, if A asserts that predicative functions give x and y, and A . ≡ .
    G{ŷ(y = x) ↑ ẑ(z = y)} for such x and y. -/
theorem qcoupleIff [Reducibility S] {A : QF V} {G : Sym V (.rel k l) → QF V} (hG : Kind.Ext S (Arg.el (.rel k l)) G)
    (hA : QThm S (imp A (QF.and (symGiven x) (symGiven y))))
    (h : QThm S (imp (QF.and (symGiven x) (symGiven y)) (iff A (G (symPair x y))))) : QThm S (iff A (symCouple x y G)) :=
  qiffOfBoth hA (qcoupleGiven x y G) (qimpIffTrans h (qimpIffSymm (qcoupleUnder (QL.t3_26 _ _) (QL.t3_27 _ _) hG)))
/-- What G(P) implies for every relation P, G(x ↓ y) implies. -/
theorem qcoupleOut {C : QF V} {x : Sym V k} {y : Sym V l} {G : Sym V (.rel k l) → QF V}
    (h : ∀ P, QThm S (imp (G P) C)) : QThm S (imp (symCouple x y G) C) :=
  qdescOut (G := fun α => symDesc (ιₖ ʻₖ y) fun β => G (α ⇡ₖ β)) (ιₖ ʻₖ x) fun _ => qdescOut (ιₖ ʻₖ y) fun _ => h _
/-- Two couples: G(x ↓ y, z ↓ w) asserts that predicative functions give the four, -/
theorem qcouple2Given [Reducibility S] (x : Sym V k) (y : Sym V l) (z : Sym V m) (w : Sym V n)
    (G : Sym V (.rel k l) → Sym V (.rel m n) → QF V) :
    QThm S (imp (symCouple x y fun P => symCouple z w (G P))
      (QF.and (QF.and (symGiven x) (symGiven y)) (QF.and (symGiven z) (symGiven w)))) :=
  qcomp (qcoupleGiven x y _) (qcoupleOut fun P => qcoupleGiven z w (G P))
/-- G(x ↓ y) is extensional in Z if G is, for every relation in the place of x ↓ y; -/
theorem qextCouple {j : Arg} {F : Sym V j → Sym V (.rel k l) → QF V} (h : ∀ P, Kind.Ext S (Arg.el j) fun Z => F Z P) :
    Kind.Ext S (Arg.el j) fun Z => symCouple x y (F Z) :=
  Kind.ext_desc (F := fun α Z => symDesc (ιₖ ʻₖ y) fun β => F Z (α ⇡ₖ β)) (ιₖ ʻₖ x) fun _ =>
    Kind.ext_desc (ιₖ ʻₖ y) fun _ => h _
/-- and under H it is the proposition about the two relations, for a G extensional in each. -/
theorem qcouple2Under [Reducibility S] (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y)))
    (hz : QThm S (imp H (symGiven z))) (hw : QThm S (imp H (symGiven w)))
    {G : Sym V (.rel k l) → Sym V (.rel m n) → QF V} (h1 : ∀ Q, Kind.Ext S (Arg.el (.rel k l)) fun P => G P Q)
    (h2 : ∀ P, Kind.Ext S (Arg.el (.rel m n)) (G P)) :
    QThm S (imp H (iff (symCouple x y fun P => symCouple z w (G P)) (G (symPair x y) (symPair z w)))) :=
  qimpIffTrans (qcoupleUnder hx hy (qextCouple h1)) (qcoupleUnder hz hw (h2 _))
end Couple
/-- G(x ↓ y) is extensional in x, whatever G is, -/
theorem qextCoupleL [Reducibility S] (y : Sym V l) (G : Sym V (.rel k l) → QF V) :
    Kind.Ext S (Arg.el k) fun x => symCouple x y G :=
  qextDescCond (fun α x => symHolds α ιₖ x) (fun α => qextHoldsR ιₖ α) fun α => symDesc (ιₖ ʻₖ y) fun β => G (α ⇡ₖ β)
/-- and in y. -/
theorem qextCoupleR [Reducibility S] (x : Sym V k) (G : Sym V (.rel k l) → QF V) :
    Kind.Ext S (Arg.el l) fun y => symCouple x y G :=
  Kind.ext_desc (F := fun α y => symDesc (ιₖ ʻₖ y) fun β => G (α ⇡ₖ β)) (ιₖ ʻₖ x) fun θ =>
    qextDescCond (fun β y => symHolds β ιₖ y) (fun β => qextHoldsR ιₖ β) fun β => G (Arg.app (.cls k) θ ⇡ₖ β)
/-- If GP implies G'P for every relation P, then G(x ↓ y) implies G'(x ↓ y). -/
theorem qcoupleMono {x : Sym V k} {y : Sym V l} {G G' : Sym V (.rel k l) → QF V}
    (h : ∀ P, QThm S (imp (G P) (G' P))) : QThm S (imp (symCouple x y G) (symCouple x y G')) :=
  qdescMono (G := fun α => symDesc (ιₖ ʻₖ y) fun β => G (α ⇡ₖ β)) (G' := fun α => symDesc (ιₖ ʻₖ y) fun β => G' (α ⇡ₖ β))
    (ιₖ ʻₖ x) fun _ => qdescMono (ιₖ ʻₖ y) fun _ => h _

/-! The relations x↓ and ↓y. -/

/-- x↓ is extensional in both its terms, -/
theorem qextDownL [Reducibility S] (x : Sym V k) :
    (∀ y, Kind.Ext S (Arg.el (.rel k l)) fun R => ((x ↓ₖ) : Sym V (.rel (.rel k l) l)) R y) ∧
      ∀ R, Kind.Ext S (Arg.el l) (((x ↓ₖ) : Sym V (.rel (.rel k l) l)) R) :=
  ⟨fun _ => qextCouple fun P => Kind.ext_eqL (Arg.isKind (.rel k l)) P, fun _ => qextCoupleR x _⟩
/-- and ↓y; -/
theorem qextDownR [Reducibility S] (y : Sym V l) :
    (∀ x, Kind.Ext S (Arg.el (.rel k l)) fun R => ((↓ₖ y) : Sym V (.rel (.rel k l) k)) R x) ∧
      ∀ R, Kind.Ext S (Arg.el k) (((↓ₖ y) : Sym V (.rel (.rel k l) k)) R) :=
  ⟨fun _ => qextCouple fun P => Kind.ext_eqL (Arg.isKind (.rel k l)) P, fun _ => qextCoupleL y _⟩
/-- so predicative functions give them, whatever x and y are. -/
theorem qgivenDownL [Reducibility S] (x : Sym V k) : QThm S (symGiven ((x ↓ₖ) : Sym V (.rel (.rel k l) l))) :=
  qgivenRel (qextDownL x).1 (qextDownL x).2
/-- ↓y -/
theorem qgivenDownR [Reducibility S] (y : Sym V l) : QThm S (symGiven ((↓ₖ y) : Sym V (.rel (.rel k l) k))) :=
  qgivenRel (qextDownR y).1 (qextDownR y).2
/-- R = x ↓ y asserts that predicative functions give R, x and y. -/
theorem qeqCoupleGiven [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (symCouple x y fun P => R =ₖ P) (QF.and (symGiven R) (QF.and (symGiven x) (symGiven y)))) :=
  qcomp (qcoupleOut fun P => qeqGivenL R P) (qcoupleGiven x y _)
/-- `R = x ↓ y . ≡ . R = ŷ(y = x) ↑ ẑ(z = y)` under H, if H implies that predicative functions give x and y. -/
theorem qeqCoupleUnder [Reducibility S] {H : QF V} {x : Sym V k} {y : Sym V l} (R : Sym V (.rel k l))
    (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (iff (symCouple x y fun P => R =ₖ P) (R =ₖ symPair x y))) :=
  qcoupleUnder hx hy (Kind.ext_eqR (Arg.isKind (.rel k l)) R)

/-! ## ✱55·1 to ✱55·17 -/

/-- ✱55·1 `⊢ . x ↓ y = ι'x ↑ ι'y` [(✱55·01)] By the definition x ↓ y stands for ι'x ↑ ι'y, so that the two members are
    one expression. The descriptions in the two are taken with the scopes that the header states, and the identity is
    then that of the relation with itself. x and y have the premise that some φ! gives them, which PM does not print
    (`not_qthm_star55_1_without_given_x`, `not_qthm_star55_1_without_given_y`). -/
theorem q55_1 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (symCouple x y fun P => symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => P =ₖ α ⇡ₖ β) :=
  have hR := Arg.isKind (S := S) (.rel k l)
  QThm.mp (hR.reflX (qgivenPair x y)) (qiffMpr (qiffTrans
    (qcouple hx hy (G := fun P => symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => P =ₖ α ⇡ₖ β)
      (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL hR _))
    (qcouple hx hy (Kind.ext_eqR hR (symPair x y)))))
/-- R(x↓)y . ≡ . R = x ↓ y: x↓ at its terms, by ✱38·01 and the step of ✱21·3. -/
theorem qdownLAt [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    QThm S (iff (symHolds R (x ↓ₖ) y) (symCouple x y fun P => R =ₖ P)) :=
  qsymHoldsAny (ψ := (x ↓ₖ)) (qextDownL x).1 (qextDownL x).2
    (qsyl (qeqCoupleGiven R x y) (qandMono (QL.t2_08 _) (QL.t3_27 _ _)))
/-- R(↓y)x . ≡ . R = x ↓ y, likewise, by ✱38·02. -/
theorem qdownRAt [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    QThm S (iff (symHolds R (↓ₖ y) x) (symCouple x y fun P => R =ₖ P)) :=
  qsymHoldsAny (ψ := (↓ₖ y)) (qextDownR y).1 (qextDownR y).2
    (qsyl (qeqCoupleGiven R x y) (qandMono (QL.t2_08 _) (QL.t3_26 _ _)))
/-- For an x that a predicative function gives, x↓ belongs to ŷ(y = x) ↑ ẑ(z = y) as a function of y, -/
theorem qrelDownL [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    KRel S ((x ↓ₖ) : Sym V (.rel (.rel k l) l)) (symPair x) :=
  ⟨⟨qgivenPair x, qmapPairR x⟩, fun φ θ => qiffTrans (qdownLAt _ x _)
    (qcouple hx ((Arg.isKind l).red_p θ) (Kind.ext_eqR (Arg.isKind (.rel k l)) (Arg.app (.rel k l) φ)))⟩
/-- and for such a y, ↓y to it as a function of x. -/
theorem qrelDownR [Reducibility S] {y : Sym V l} (hy : QThm S (symGiven y)) :
    KRel S ((↓ₖ y) : Sym V (.rel (.rel k l) k)) fun x => symPair x y :=
  ⟨⟨fun x => qgivenPair x y, qmapPairL y⟩, fun φ θ => qiffTrans (qdownRAt _ _ y)
    (qcouple ((Arg.isKind k).red_p θ) hy (Kind.ext_eqR (Arg.isKind (.rel k l)) (Arg.app (.rel k l) φ)))⟩
/-- Identical x have identical x↓, -/
theorem qmapDownL [Reducibility S] : KMap S fun x : Sym V k => ((x ↓ₖ) : Sym V (.rel (.rel k l) l)) := fun x x' =>
  qsymEqRH (qgivenDownL x) (qgivenDownL x') fun _ _ => qimpIffTransL (qdownLAt _ x _) (qimpIffTransR
    (qextCoupleL _ _ x x') (qiffSymm (qdownLAt _ x' _)))
/-- and identical y identical ↓y. -/
theorem qmapDownR [Reducibility S] : KMap S fun y : Sym V l => ((↓ₖ y) : Sym V (.rel (.rel k l) k)) := fun y y' =>
  qsymEqRH (qgivenDownR y) (qgivenDownR y') fun _ _ => qimpIffTransL (qdownRAt _ _ y) (qimpIffTransR
    (qextCoupleR _ _ y y') (qiffSymm (qdownRAt _ _ y')))
/-- A'(x ↓ y) = F{ŷ(y = x) ↑ ẑ(z = y)}, if A belongs to F and predicative functions give x and y. -/
theorem KRel.atCouple [Reducibility S] {A : Sym V (.rel m (.rel k l))} {F : Sym V (.rel k l) → Sym V m} (h : KRel S A F)
    {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    KIs S (symFnCouple A x y) (F (symPair x y)) :=
  (Arg.isKind m).descIs (h.1.1 _) fun χ => qiffTrans (qcouple hx hy (qextHoldsR A (Arg.app m χ)))
    (h.val (Arg.app m χ) (qgivenPair x y))

/-- ✱55·11 `⊢ . x↓'y = ↓y'x = x ↓ y = ι'x ↑ ι'y` [✱38·11 . ✱55·1] The chain is the product of its three links. In the
    place of ✱38·11, which assumes a binary operation satisfying `Double`, stand `qrelDownL` and `qrelDownR`: x↓'y and
    ↓y'x are the relation that x ↓ y is. x and y have the premise of ✱55·1 (`not_qthm_star55_11_without_given_x`,
    `not_qthm_star55_11_without_given_y`). -/
theorem q55_11 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (QF.and (QF.and
      (symDesc ((x ↓ₖ) ʻₖ y) fun P => symDesc ((↓ₖ y) ʻₖ x) fun Q => P =ₖ Q)
      (symDesc ((↓ₖ y) ʻₖ x) fun P => symCouple x y fun Q => P =ₖ Q))
      (symCouple x y fun P => symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => P =ₖ α ⇡ₖ β)) :=
  have hR := Arg.isKind (S := S) (.rel k l)
  have r := hR.reflX (qgivenPair (S := S) x y)
  have a : KIs S ((x ↓ₖ) ʻₖ y) (symPair x y) := (qrelDownL hx).is hy                -- ✱38·11
  have b : KIs S ((↓ₖ y) ʻₖ x) (symPair x y) := (qrelDownR hy).is hx
  qandI (qandI (a.eq b .id .id r) (QThm.mp (QThm.mp r (qiffMpr (qcouple hx hy (Kind.ext_eqR hR _))))
    (qiffMpr (b.at (qextCouple fun Q => Kind.ext_eqL hR Q))))) (q55_1 hx hy)       -- ✱55·1

/-- ✱55·12 `⊢ . E!x↓'y` [✱55·11 . ✱14·21] x and y have the premise of ✱55·1 (`not_qthm_star55_12_without_given_x`,
    `not_qthm_star55_12_without_given_y`). -/
theorem q55_12 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (symE (((x ↓ₖ) : Sym V (.rel (.rel k l) l)) ʻₖ y)) :=
  QThm.mp (QThm.mp (QThm.mp (q55_11 hx hy) (QL.t3_26 _ _)) (QL.t3_26 _ _)) (Kind.descE _)  -- ✱55·11.✱14·21
/-- ✱55·121 `⊢ . E!↓y'x`. No hint in the print; as ✱55·12, from the second link of ✱55·11. x and y have the premise of
    ✱55·1 (`not_qthm_star55_121_without_given_x`, `not_qthm_star55_121_without_given_y`). -/
theorem q55_121 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (symE (((↓ₖ y) : Sym V (.rel (.rel k l) k)) ʻₖ x)) :=
  QThm.mp (QThm.mp (QThm.mp (q55_11 hx hy) (QL.t3_26 _ _)) (QL.t3_27 _ _)) (Kind.descE _)  -- ✱55·11.✱14·21
/-- ✱55·122 `⊢ : R(x↓)y . ≡ . R = x ↓ y` [✱55·11] Not from the hint, which would bring its premise: x↓ is R̂ŷ(R = x ↓
    y) by ✱38·01, and this is the step of ✱21·3 (`qdownLAt`). Nothing is asked of the letters. -/
theorem q55_122 [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    QThm S (iff (symHolds R (x ↓ₖ) y) (symCouple x y fun P => R =ₖ P)) := qdownLAt R x y
/-- ✱55·123 `⊢ : R(↓y)x . ≡ . R = x ↓ y` [✱55·11] As ✱55·122, by ✱38·02 (`qdownRAt`). Nothing is asked of the
    letters. -/
theorem q55_123 [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    QThm S (iff (symHolds R (↓ₖ y) x) (symCouple x y fun P => R =ₖ P)) := qdownRAt R x y

/-- ✱55·13 `⊢ : z(x ↓ y)w . ≡ . z = x . w = y`. PM's Dem., line by line, for the relation (`qpairAt`), with ✱51·15 for
    the class that ι'x is. Nothing is asked of the letters: each member asserts that some φ! gives x and y. -/
theorem q55_13 [Reducibility S] (z x : Sym V k) (w y : Sym V l) :
    QThm S (iff (symCouple x y fun P => symHolds z P w) (QF.and (z =ₖ x) (w =ₖ y))) :=
  qiffSymm (qcoupleIff (qextHoldsAny z w) (qandMono (qeqGivenR z x) (qeqGivenR w y)) (qput (qiffSymm (qpairAt z x w y))))
/-- ✱55·132 `⊢ . x(x ↓ y)y` [✱55·13] With ✱13·15. x and y have the premise of ✱55·1
    (`not_qthm_star55_132_without_given_x`, `not_qthm_star55_132_without_given_y`). -/
theorem q55_132 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (symCouple x y fun P => symHolds x P y) :=
  QThm.mp (qandI ((Arg.isKind k).reflX hx) ((Arg.isKind l).reflX hy)) (qiffMpr (q55_13 x x y y))
/-- ✱55·134 `⊢ . ∃̇!(x ↓ y)` [✱55·132] x and y have the premise of ✱55·1 (`not_qthm_star55_134_without_given_x`,
    `not_qthm_star55_134_without_given_y`). -/
theorem q55_134 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (symCouple x y fun P => ∃̇!ₖ P) := QThm.mp (q55_132 hx hy) (qcoupleMono fun P => qexHolds P x y)

/-- ŷ(y = x) ↑ ẑ(z = y) is the converse of ẑ(z = y) ↑ ŷ(y = x). -/
theorem qpairConv [Reducibility S] (x : Sym V k) (y : Sym V l) : QThm S (symPair x y =ₖ (symPair y x)̆ₖ) :=
  qsymEqRI (qgivenPair x y) (qkfunConv.1 _) fun _ _ => qiffTrans (qpairAt _ x _ y) (qiffTrans (QL.t4_3 _ _)
    (qiffSymm (qiffTrans (qsym31_11 (symPair y x) _ _) (qpairAt _ y _ x))))
/-- ✱55·14 `⊢ . x ↓ y = Cnv'y ↓ x` [✱55·13 . ✱31·131] In the place of ✱31·131 stands ✱31·11 for things of any kind, in
    `qpairConv`. "Cnv'y ↓ x" is Cnv'(y ↓ x) by ✱55·02. x and y have the premise of ✱55·1
    (`not_qthm_star55_14_without_given_x`, `not_qthm_star55_14_without_given_y`). -/
theorem q55_14 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (symCouple x y fun P => symDesc (symFnCouple 𝐂𝐧𝐯ₖ y x) fun Q => P =ₖ Q) :=
  have hR := Arg.isKind (S := S) (.rel k l)
  QThm.mp ((qrelCnv.atCouple hy hx).eqR .id (qpairConv x y))
    (qiffMpr (qcouple hx hy (Kind.ext_desc _ fun _ => Kind.ext_eqL hR _)))

section Sides
variable {H : QF V} {x : Sym V k} {y : Sym V l}
/-- ∃!ŷ(y = x) under H, if H implies that a predicative function gives x (✱51·161). -/
theorem qexUnit [Reducibility S] (hx : QThm S (imp H (symGiven x))) : QThm S (imp H (∃!ₖ symUnit x)) :=
  qsyl hx (q10_11_28 fun _ => qsyl ((Arg.isKind k).symm _ _) (qiffMpr (qmemUnit _ x)))
/-- D'{ŷ(y = x) ↑ ẑ(z = y)} = ŷ(y = x), if H implies that a predicative function gives y, -/
theorem qpairDom [Reducibility S] (x : Sym V k) (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (symDomCls (symPair x y) =ₖ symUnit x)) := qsym35_85 (qkfunUnit.1 x) (qexUnit hy)
/-- ᗡ' of it is ẑ(z = y), if H implies that a predicative function gives x, -/
theorem qpairCdom [Reducibility S] (hx : QThm S (imp H (symGiven x))) (y : Sym V l) :
    QThm S (imp H (symCdomCls (symPair x y) =ₖ symUnit y)) := qsym35_86 (qkfunUnit.1 y) (qexUnit hx)
/-- and C' of it the sum of the two, if H implies that predicative functions give x and y. -/
theorem qpairFld [Reducibility S] {y : Sym V k} (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (symFldCls (symPair x y) =ₖ symUnit x ∪ₖ symUnit y)) :=
  qeqTransUnder (qput (qsym33_16 _)) (qeqTransUnder (qsyl (qpairDom x hy) (qmapUnionL _ _ _))
    (qsyl (qpairCdom hx y) (qmapUnionR _ _ _)))
/-- A'Y = ι'x is FY = ŷ(y = x) under H, if A belongs to F and H implies that predicative functions give Y and x. -/
theorem qsideUnder [Reducibility S] {A : Sym V (.rel (.cls k) n)} {F : Sym V n → Sym V (.cls k)} (h : KRel S A F)
    {Y : Sym V n} (hY : QThm S (imp H (symGiven Y))) (hx : QThm S (imp H (symGiven x))) :
    QThm S (imp H (iff (symDesc (A ʻₖ Y) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) (F Y =ₖ symUnit x))) :=
  have hC := Arg.isKind (S := S) (.cls k)
  qimpIffTrans (h.atUnder hY (Kind.ext_desc _ fun _ => Kind.ext_eqL hC _)) (qiotaUnder hx (Kind.ext_eqR hC (F Y)))
end Sides

/-- ✱55·15 `⊢ . D'x ↓ y = ι'x . ᗡ'x ↓ y = ι'y . C'x ↓ y = ι'x ∪ ι'y` [✱35·85·86 . ✱51·161] The hint, for the relation
    (`qpairDom`, `qpairCdom`, `qpairFld`); ✱51·161 is used as `qexUnit`, by which ŷ(y = x) is not empty. x and y have
    the premise of ✱55·1 (`not_qthm_star55_15_without_given_x`, `not_qthm_star55_15_without_given_y`). -/
theorem q55_15 [Reducibility S] {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (QF.and (QF.and
      (symDesc (symFnCouple 𝐃ₖ x y) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
      (symDesc (symFnCouple ᗡₖ x y) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β))
      (symDesc (symFnCouple 𝐂ₖ x y) fun α => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)) :=
  have hC := Arg.isKind (S := S) (.cls k)
  have f := QThm.mp hx (qpairFld (QL.t2_08 _) (qput hy))
  qandI (qandI ((qrelDom.atCouple hx hy).eq (qrelIota.is hx) .id .id (QThm.mp hy (qpairDom x (QL.t2_08 _))))
      ((qrelCdom.atCouple hx hy).eq (qrelIota.is hy) .id .id (QThm.mp hx (qpairCdom (QL.t2_08 _) y))))
    (QThm.mp (QThm.mp f (qiffMpr (qiotaUnion hx hy (Kind.ext_eqR hC _)))) (qiffMpr ((qrelField.atCouple hx hy).at
      (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL hC _))))

/-- `p . q : p . r : ≡ : p . q . r` -/
theorem qandShare (p q r : QF V) : QThm S (iff (QF.and (QF.and p q) (QF.and p r)) (QF.and p (QF.and q r))) :=
  qiffI (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qandMono (QL.t3_27 _ _) (QL.t3_27 _ _)))
    (qcomp (qandMono (QL.t2_08 _) (QL.t3_26 _ _)) (qandMono (QL.t2_08 _) (QL.t3_27 _ _)))
/-- PM's Dem. of ✱55·16 for the classes and the relation, under H, if H implies that predicative functions give R, x and
    y. -/
theorem qsidesPair [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {x : Sym V k} {y : Sym V l}
    (hR : QThm S (imp H (symGiven R))) (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (iff (QF.and (symDomCls R =ₖ symUnit x) (symCdomCls R =ₖ symUnit y)) (R =ₖ symPair x y))) :=
  let Z : Sym V k → QF V := fun z => symEx fun w => symHolds z R w
  let W : Sym V l → QF V := fun w => symEx fun z => symHolds z R w
  have eZ : Kind.Ext S (Arg.el k) Z := Kind.ext_ex fun θ => qextHoldsL R (Arg.app l θ)
  have eW : Kind.Ext S (Arg.el l) W := Kind.ext_ex fun θ => qextHoldsR R (Arg.app k θ)
  calc QF.and (symDomCls R =ₖ symUnit x) (symCdomCls R =ₖ symUnit y)
      ≡[H] QF.and (symAll fun z => iff (Z z) (z =ₖ x)) (symAll fun w => iff (W w) (w =ₖ y)) := qput (qandIffCongr
        (qiffTrans (QThm.mp (qkfunDom.1 R) (qunitMembers x (QL.t2_08 _)))
          (q10_11_271 fun _ => qiffIffCongr (qsym33_13 R _) (QL.t4_2 _)))
        (qiffTrans (QThm.mp (qkfunCdom.1 R) (qunitMembers y (QL.t2_08 _)))
          (q10_11_271 fun _ => qiffIffCongr (qsym33_131 R _) (QL.t4_2 _))))        -- ✱33·13·131.✱51·15
    _ ≡[H] QF.and (QF.and (∃̇!ₖ R) (symAll fun z => imp (Z z) (z =ₖ x)))
          (QF.and (symEx W) (symAll fun w => imp (W w) (w =ₖ y))) := Kind.qimpAndIffCongr
        (qimpIffTrans (qsym14_122Under eZ hx) (qimpIffTransR (qsym14_122ExUnder eZ hx) (QL.t4_3 _ _)))
        (qimpIffTrans (qsym14_122Under eW hy) (qimpIffTransR (qsym14_122ExUnder eW hy) (QL.t4_3 _ _)))  -- [✱14·122]
    _ ≡ QF.and (∃̇!ₖ R) (QF.and (symAll fun z => imp (Z z) (z =ₖ x)) (symAll fun w => imp (W w) (w =ₖ y))) :=
        qiffTrans (qandCongrR _ (qandCongrL _ (q11_23 _))) (qandShare _ _ _)       -- [✱11·23.✱4·71]
    _ ≡ QF.and (∃̇!ₖ R) (QF.and (symAll fun z => symAll fun w => imp (symHolds z R w) (z =ₖ x))
          (symAll fun z => symAll fun w => imp (symHolds z R w) (w =ₖ y))) := qandCongrR _ (qandIffCongr
        (q10_11_271 fun _ => qiffSymm (q10_23 _ _))
        (qiffTrans (q10_11_271 fun _ => qiffSymm (q10_23 _ _)) (q11_2 _)))         -- [✱10·23]
    _ ≡ QF.and (∃̇!ₖ R) (symAll fun z => symAll fun w => imp (symHolds z R w) (QF.and (z =ₖ x) (w =ₖ y))) :=
        qandCongrR _ (q11_391 _ _ _)                                              -- [✱11·391]
    _ ≡[H] symAll (fun z => symAll fun w => iff (symHolds z R w) (QF.and (z =ₖ x) (w =ₖ y))) :=
        qimpIffSymm (qsym14_123Under R hx hy)                                     -- [✱14·123]
    _ ≡ symAll (fun z => symAll fun w => iff (symHolds z R w) (symHolds z (symPair x y) w)) := q10_11_271 fun _ =>
        q10_11_271 fun _ => qiffIffCongr (QL.t4_2 _) (qiffSymm (qpairAt _ x _ y))   -- [✱55·13]
    _ ≡[H] (R =ₖ symPair x y) := qimpIffSymm (qmembersRUnder hR (qput (qgivenPair x y)))  -- [✱21·43]
/-- ✱55·16 `⊢ : D'R = ι'x . ᗡ'R = ι'y . ≡ . R = x ↓ y`. PM's Dem., line by line, for the relation and the classes
    (`qsidesPair`); its lines [✱14·122] to [✱14·123] are taken in the same order. Nothing is asked of the letters:
    each member asserts that some φ! gives them. -/
theorem q55_16 [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    QThm S (iff (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
        (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β))
      (symCouple x y fun P => R =ₖ P)) :=
  let H : QF V := QF.and (symGiven R) (QF.and (symGiven x) (symGiven y))
  have hR : QThm S (imp H (symGiven R)) := QL.t3_26 _ _
  have hx : QThm S (imp H (symGiven x)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
  have hy : QThm S (imp H (symGiven y)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
  qiffOfBoth (r := H) (qcomp (qsyl (QL.t3_26 _ _) (qdomGiven R _))
      (qandMono (qdescOut _ fun _ => qiotaGiven x _) (qdescOut _ fun _ => qiotaGiven y _))) (qeqCoupleGiven R x y)
    (qimpIffTrans (Kind.qimpAndIffCongr (qsideUnder qrelDom hR hx) (qsideUnder qrelCdom hR hy))
      (qimpIffTrans (qsidesPair hR hx hy) (qimpIffSymm (qeqCoupleUnder R hx hy))))

/-- ῐ'κ = x from κ = ŷ(y = x), for an x that a predicative function gives (✱51·51). -/
theorem qinvUnit [Reducibility S] {κ : Sym V (.cls k)} {x : Sym V k} (hx : QThm S (symGiven x))
    (h : QThm S (κ =ₖ symUnit x)) : KIs S (ιₖ̆ₖ ʻₖ κ) x :=
  QThm.mp (QThm.mp (QThm.mp h (qiffMpr ((qrelIota.is hx).at (Kind.ext_eqR (Arg.isKind (.cls k)) κ))))
      (qiffMp (QThm.mp (q51_51 κ x) (QL.t3_26 _ _))))
    (qdescMono _ fun _ => (Arg.isKind k).symm _ _)
/-- ✱55·161 `⊢ . x ↓ y = ῐ'R̂(D'R = ι'x . ᗡ'R = ι'y)`. PM's Dem., line by line. x and y have the premise of ✱55·1
    (`not_qthm_star55_161_without_given_x`, `not_qthm_star55_161_without_given_y`). -/
theorem q55_161 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (symCouple x y fun P => symDesc (ιₖ̆ₖ ʻₖ fun R => QF.and
      (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β)) fun Q => P =ₖ Q) :=
  have hR := Arg.isKind (S := S) (.rel k l)
  have e : ∀ R : Sym V (.rel k l), QThm S (iff (QF.and
      (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β)) (R =ₖ symPair x y)) := fun R =>
    qiffTrans (q55_16 R x y) (qcouple hx hy (Kind.ext_eqR hR R))                   -- ✱55·16
  have u := qinvUnit (S := S) (qgivenPair x y) ((Arg.isCls (.rel k l)).eqI hR
    (Kind.ext_of_iff e (Kind.ext_eqL hR _)) fun _ => e _)                         -- ✱20·15 [✱51·11] (1).✱51·51
  QThm.mp (u.eqR .id (hR.reflX (qgivenPair x y))) (qiffMpr (qcouple hx hy (Kind.ext_desc _ fun _ => Kind.ext_eqL hR _)))
/-- ✱55·17 `⊢ . x ↓ y = ῐ'(D⃖'ι'x ∩ ᗡ⃖'ι'y)` [✱55·161 . ✱33·6·61] Not from ✱55·161 but from its two steps,
    `qsidesPair` (✱55·16) and ✱51·51 (`qinvUnit`), taken for the class D⃖'ι'x ∩ ᗡ⃖'ι'y; ✱33·6·61 are there by what
    D⃖'ι'x and ᗡ⃖'ι'y are for things of any kind (`qmemRelata`, `qrelDom`, `qrelCdom`). x and y have the premise of
    ✱55·1 (`not_qthm_star55_17_without_given_x`, `not_qthm_star55_17_without_given_y`). -/
theorem q55_17 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (symCouple x y fun P => symDesc (fun R => symDesc (symFnVia 𝐃ₖ⃖ₖ (fun α => α) (ιₖ ʻₖ x)) fun κ =>
      symDesc (symFnVia ᗡₖ⃖ₖ (fun β => β) (ιₖ ʻₖ y)) fun μ => symHolds R ιₖ̆ₖ (κ ∩ₖ μ)) fun Q => P =ₖ Q) :=
  have hR := Arg.isKind (S := S) (.rel k l)
  let K : Sym V (.cls (.rel k l)) := symRelCls 𝐃ₖ (symUnit x) ∩ₖ symRelCls ᗡₖ (symUnit y)
  have a : KIs S (symFnVia 𝐃ₖ⃖ₖ (fun α => α) (ιₖ ʻₖ x)) (symRelCls (𝐃ₖ : Sym V (.rel (.cls k) (.rel k l))) (symUnit x)) :=
    (qrelRelata 𝐃ₖ).via1 (qrelIota.is hx)
  have b : KIs S (symFnVia ᗡₖ⃖ₖ (fun β => β) (ιₖ ʻₖ y)) (symRelCls (ᗡₖ : Sym V (.rel (.cls l) (.rel k l))) (symUnit y)) :=
    (qrelRelata ᗡₖ).via1 (qrelIota.is hy)
  have e : QThm S (K =ₖ symUnit (symPair x y)) := qsymEqI (qgivenInter _ _) (qkfunUnit.1 _) fun φ =>
    have g := hR.red_p φ
    let R := Arg.app (V := V) (.rel k l) φ
    calc (R ∈ₖ K)
        ≡ QF.and (symUnit x =ₖ symDomCls R) (symUnit y =ₖ symCdomCls R) := qiffTrans (qsym22_33 _ _ R) (qandIffCongr
          (qiffTrans (qmemRelata 𝐃ₖ _ R) (qrelDom.val _ g)) (qiffTrans (qmemRelata ᗡₖ _ R) (qrelCdom.val _ g)))  -- ✱33·6·61
      _ ≡ QF.and (symDomCls R =ₖ symUnit x) (symCdomCls R =ₖ symUnit y) := qandIffCongr (qsym13_16 _ _) (qsym13_16 _ _)
      _ ≡ (R =ₖ symPair x y) := QThm.mp g (qsidesPair (QL.t2_08 _) (qput hx) (qput hy))
      _ ≡ (R ∈ₖ symUnit (symPair x y)) := qiffSymm (qmemUnit R _)
  have u : KIs S (ιₖ̆ₖ ʻₖ K) (symPair x y) := qinvUnit (qgivenPair x y) e
  have w : QThm S (symDesc (fun R => symDesc (symFnVia 𝐃ₖ⃖ₖ (fun α => α) (ιₖ ʻₖ x)) fun κ =>
      symDesc (symFnVia ᗡₖ⃖ₖ (fun β => β) (ιₖ ʻₖ y)) fun μ => symHolds R ιₖ̆ₖ (κ ∩ₖ μ)) fun Q => symPair x y =ₖ Q) :=
    QThm.mp (u.eqR .id (hR.reflX (qgivenPair x y))) (qiffMp (Kind.descCongr _ fun χ => qiffSymm (a.at2 b
      (G := fun κ μ => symHolds (Arg.app (.rel k l) χ) ιₖ̆ₖ (κ ∩ₖ μ))
      (fun μ => (qmapInterL μ).ext (qextHoldsR ιₖ̆ₖ _)) fun κ => (qmapInterR κ).ext (qextHoldsR ιₖ̆ₖ _))))
  QThm.mp w (qiffMpr (qcouple hx hy (Kind.ext_desc _ fun _ => Kind.ext_eqL hR _)))

/-! ## ✱55·2 to ✱55·233 -/

section Four
variable {H : QF V} {x : Sym V k} {y : Sym V l} {z : Sym V k} {w : Sym V l}
/-- X = Y . ≡ . X' = Y', from X = X' and Y = Y', all under H. -/
theorem qeqBoth [Reducibility S] {X X' Y Y' : Sym V k} (h : QThm S (imp H (X =ₖ X'))) (h' : QThm S (imp H (Y =ₖ Y'))) :
    QThm S (imp H (iff (X =ₖ Y) (X' =ₖ Y'))) :=
  qimpIffTrans (qsyl h ((Arg.isKind k).congrL X X' Y)) (qsyl h' ((Arg.isKind k).congrR Y Y' X'))
/-- PM's Dem. of ✱55·202, lines (1) to (3), for the relations, if H implies that predicative functions give x, y and
    w. For z this is had from x = z. -/
theorem qpairEq [Reducibility S] (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y)))
    (hw : QThm S (imp H (symGiven w))) :
    QThm S (imp H (iff (symPair x y =ₖ symPair z w) (QF.and (x =ₖ z) (y =ₖ w)))) :=
  have a : QThm S (imp H (imp (symPair x y =ₖ symPair z w) (x =ₖ z))) := qimpImpTrans (qput (qkfunDom.2 _ _))
    (qsyl (qimpIffTrans (qeqBoth (qpairDom x hy) (qpairDom z hw)) (qunitEq hx)) (QL.t3_26 _ _))  -- ✱30·37.✱33·12
  have b : QThm S (imp H (imp (symPair x y =ₖ symPair z w) (y =ₖ w))) :=
    have c : QThm S (imp (QF.and H (x =ₖ z)) (imp (symPair x y =ₖ symPair z w) (y =ₖ w))) :=
      have hx' := qsyl (QL.t3_26 H (x =ₖ z)) hx
      have hz' := qsyl (QL.t3_27 H (x =ₖ z)) (qeqGivenR x z)
      qimpImpTrans (qput (qkfunCdom.2 _ _)) (qsyl (qimpIffTrans (qeqBoth (qpairCdom hx' y) (qpairCdom hz' w))
        (qunitEq (qsyl (QL.t3_26 _ _) hy))) (QL.t3_26 _ _))                       -- ✱33·121 [✱55·15] [✱51·23]
    let E : QF V := symPair x y =ₖ symPair z w
    have hE : QThm S (imp (QF.and H E) E) := QL.t3_27 _ _
    have p : QThm S (imp (QF.and H E) (QF.and H (x =ₖ z))) :=
      qcomp (QL.t3_26 _ _) (qimpMpH hE (qsyl (QL.t3_26 _ _) a))
    QThm.mp (qimpMpH hE (qsyl p c)) (QL.t3_3 _ _ _)
  qiffUnder (qsyl (qcomp a b) (QL.t3_43 _ _ _)) (qput (qeqTransUnder (qsyl (QL.t3_26 _ _) (qmapPairL y x z))
    (qsyl (QL.t3_27 _ _) (qmapPairR z y w))))                                     -- ✱55·2·201 [✱13·17] (1).(2)
/-- `x ↓ y = z ↓ w . ≡ . x = z . y = w`: nothing is asked of the letters. -/
theorem qcoupleEq [Reducibility S] (x z : Sym V k) (y w : Sym V l) :
    QThm S (iff (symCouple x y fun P => symCouple z w fun Q => P =ₖ Q) (QF.and (x =ₖ z) (y =ₖ w))) :=
  let H : QF V := QF.and (QF.and (symGiven x) (symGiven y)) (QF.and (symGiven z) (symGiven w))
  have hR := Arg.isKind (S := S) (.rel k l)
  have hx : QThm S (imp H (symGiven x)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have hy : QThm S (imp H (symGiven y)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have hz : QThm S (imp H (symGiven z)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
  have hw : QThm S (imp H (symGiven w)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
  qiffOfBoth (r := H) (qcouple2Given x y z w _) (qcomp (qandMono (qeqGivenL _ _) (qeqGivenL _ _))
      (qandMono (qeqGivenR _ _) (qeqGivenR _ _)))
    (qimpIffTrans (qcouple2Under hx hy hz hw (G := fun P Q => P =ₖ Q) (Kind.ext_eqL hR) (Kind.ext_eqR hR))
      (qpairEq hx hy hw))
end Four

/-- ✱55·2 `⊢ : x ↓ y = x ↓ z . ≡ . y = z`. From `qcoupleEq`, which is line (3) of the Dem. of ✱55·202, with ✱13·15 for
    x. The steps are those of PM's Dem., with D as well as ᗡ. x has the premise of ✱55·1, for the implication from
    right to left. For a given y and z it is enough that y = z implies that some φ! gives x, as `qcoupleEq` shows.
    Without any premise the proposition is not a theorem for every x, y and z (`not_qthm_star55_2_without_given`). -/
theorem q55_2 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (y z : Sym V l) :
    QThm S (iff (symCouple x y fun P => symCouple x z fun Q => P =ₖ Q) (y =ₖ z)) :=
  qiffTrans (qcoupleEq x x y z) (qand_true_left ((Arg.isKind k).reflX hx))
/-- ✱55·201 `⊢ : x ↓ z = y ↓ z . ≡ . x = y`. No Dem. in the print; as ✱55·2. z has the premise of ✱55·1, for the
    implication from right to left (`not_qthm_star55_201_without_given`). -/
theorem q55_201 [Reducibility S] {z : Sym V l} (hz : QThm S (symGiven z)) (x y : Sym V k) :
    QThm S (iff (symCouple x z fun P => symCouple y z fun Q => P =ₖ Q) (x =ₖ y)) :=
  qiffTrans (qcoupleEq x y z z) (qiffTrans (QL.t4_3 _ _) (qand_true_left ((Arg.isKind l).reflX hz)))
/-- ✱55·202 `⊢ : x ↓ y = z ↓ w . ≡ . x = z . y = w . ≡ . y ↓ x = w ↓ z`. PM's Dem., for the relations (`qpairEq`),
    except that line (1) is not from ✱55·2·201, which here come from this: identical x have identical relations, and
    identical y (`qmapPairL`, `qmapPairR`). The chain is the product of its two links. Nothing is asked of the
    letters. -/
theorem q55_202 [Reducibility S] (x z : Sym V k) (y w : Sym V l) :
    QThm S (QF.and
      (iff (symCouple x y fun P => symCouple z w fun Q => P =ₖ Q) (QF.and (x =ₖ z) (y =ₖ w)))
      (iff (QF.and (x =ₖ z) (y =ₖ w)) (symCouple y x fun P => symCouple w z fun Q => P =ₖ Q))) :=
  qandI (qcoupleEq x z y w) (qiffTrans (QL.t4_3 _ _) (qiffSymm (qcoupleEq y w x z)))  -- (3).(4)

/-- ✱55·21 `⊢ . ᗡ'x↓ = V . ᗡ'↓x = V` [✱33·432 . ✱55·12·121] ✱33·432 is there as ✱33·43 with ✱24·14. "ᗡ'x↓" is ᗡ'(x↓).
    x has the premise of ✱55·1 (`not_qthm_star55_21_without_given`). -/
theorem q55_21 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and
      (symDesc (ᗡₖ ʻₖ ((x ↓ₖ) : Sym V (.rel (.rel k l) l))) fun β => β =ₖ 𝐕ₖ)
      (symDesc (ᗡₖ ʻₖ ((↓ₖ x) : Sym V (.rel (.rel m k) m))) fun β => β =ₖ 𝐕ₖ)) :=
  have a : ∀ {n j : Arg} (A : Sym V (.rel n j)), QThm S (symGiven A) → (∀ θ, QThm S (symE (A ʻₖ Arg.app j θ))) →
      QThm S (symDesc (ᗡₖ ʻₖ A) fun β => β =ₖ 𝐕ₖ) := fun {_ j} A gA h => (qrelCdom.is gA).eqL .id
    (QThm.mp (q10_11 fun θ => QThm.mp (h θ) (qsym33_43 A (Arg.app j θ))) (qiffMp (qsym24_14 (qkfunCdom.1 A))))
                                                                                  -- ✱33·432
  qandI (a _ (qgivenDownL x) fun θ => q55_12 hx ((Arg.isKind l).red_p θ))
    (a _ (qgivenDownR x) fun θ => q55_121 ((Arg.isKind m).red_p θ) hx)
/-- ✱55·22 `⊢ . D'x↓ = R̂{(∃y) . R = x ↓ y}` [✱55·122] With ✱33·13. Nothing is asked of x. -/
theorem q55_22 [Reducibility S] (x : Sym V k) :
    QThm S (symDesc (𝐃ₖ ʻₖ ((x ↓ₖ) : Sym V (.rel (.rel k l) l))) fun κ =>
      κ =ₖ fun R => symEx fun y => symCouple x y fun P => R =ₖ P) :=
  (qrelDom.is (qgivenDownL x)).eqL .id (qsymEqMem (Kind.ext_ex fun θ => qextHoldsL _ (Arg.app l θ)) fun φ =>
    qiffTrans (qsym33_13 _ _) (q10_11_281 fun _ => q55_122 (Arg.app (.rel k l) φ) x _))  -- ✱55·122
/-- ✱55·221 `⊢ . D'↓x = R̂{(∃y) . R = y ↓ x}` [✱55·123] With ✱33·13. Nothing is asked of x. -/
theorem q55_221 [Reducibility S] (x : Sym V l) :
    QThm S (symDesc (𝐃ₖ ʻₖ ((↓ₖ x) : Sym V (.rel (.rel k l) k))) fun κ =>
      κ =ₖ fun R => symEx fun y => symCouple y x fun P => R =ₖ P) :=
  (qrelDom.is (qgivenDownR x)).eqL .id (qsymEqMem (Kind.ext_ex fun θ => qextHoldsL _ (Arg.app k θ)) fun φ =>
    qiffTrans (qsym33_13 _ _) (q10_11_281 fun _ => q55_123 (Arg.app (.rel k l) φ) _ x))  -- ✱55·123
/-- (∃y) . A'R = ι'y . ≡ . A'R ∈ 1 (✱52·1). -/
theorem qexSide [Reducibility S] (A : Sym V (.rel (.cls m) n)) (R : Sym V n) :
    QThm S (iff (symEx fun y : Sym V m => symDesc (A ʻₖ R) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β)
      (symDesc (A ʻₖ R) fun α => α ∈ₖ 𝟏ₖ)) :=
  qiffTrans (qdescEx _ _) (qdescIff _ fun _ => qiffSymm (q52_1 _))
/-- ✱55·222 `⊢ : R ∈ D'x↓ . ≡ . D'R = ι'x . ᗡ'R ∈ 1`. PM's Dem., line by line. Nothing is asked of the letters: each
    member asserts that some φ! gives R and x. -/
theorem q55_222 [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) :
    QThm S (iff (symDesc (𝐃ₖ ʻₖ ((x ↓ₖ) : Sym V (.rel (.rel k l) l))) fun κ => R ∈ₖ κ)
      (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
        (symDesc (ᗡₖ ʻₖ R) fun β => β ∈ₖ 𝟏ₖ))) :=
  calc symDesc (𝐃ₖ ʻₖ ((x ↓ₖ) : Sym V (.rel (.rel k l) l))) (fun κ => R ∈ₖ κ)
      ≡ symEx (fun y => symCouple x y fun P => R =ₖ P) := qiffTrans ((qrelDom.is (qgivenDownL x)).at (qextMemCls R))
        (qiffTrans (qsym33_13 _ R) (q10_11_281 fun _ => q55_122 R x _))            -- ✱55·22
    _ ≡ symEx (fun y => QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
          (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β)) := q10_11_281 fun _ => qiffSymm (q55_16 R x _)
    _ ≡ QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
          (symEx fun y => symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β) := q10_35 _ _  -- [✱10·35]
    _ ≡ QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
          (symDesc (ᗡₖ ʻₖ R) fun β => β ∈ₖ 𝟏ₖ) := qandCongrR _ (qexSide ᗡₖ R)       -- [✱52·1]
/-- ✱55·223 `⊢ : R ∈ D'↓x . ≡ . ᗡ'R = ι'x . D'R ∈ 1` [Proof as in ✱55·222] -/
theorem q55_223 [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V l) :
    QThm S (iff (symDesc (𝐃ₖ ʻₖ ((↓ₖ x) : Sym V (.rel (.rel k l) k))) fun κ => R ∈ₖ κ)
      (QF.and (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
        (symDesc (𝐃ₖ ʻₖ R) fun β => β ∈ₖ 𝟏ₖ))) :=
  calc symDesc (𝐃ₖ ʻₖ ((↓ₖ x) : Sym V (.rel (.rel k l) k))) (fun κ => R ∈ₖ κ)
      ≡ symEx (fun y => symCouple y x fun P => R =ₖ P) := qiffTrans ((qrelDom.is (qgivenDownR x)).at (qextMemCls R))
        (qiffTrans (qsym33_13 _ R) (q10_11_281 fun _ => q55_123 R _ x))            -- ✱55·221
    _ ≡ symEx (fun y => QF.and (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
          (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β)) :=
        q10_11_281 fun _ => qiffTrans (qiffSymm (q55_16 R _ x)) (QL.t4_3 _ _)      -- ✱55·16
    _ ≡ QF.and (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
          (symDesc (𝐃ₖ ʻₖ R) fun β => β ∈ₖ 𝟏ₖ) := qiffTrans (q10_35 _ _) (qandCongrR _ (qexSide 𝐃ₖ R))
                                                                                  -- [✱10·35] [✱52·1]
/-- A'R = ι'x gives A'R ∈ 1, for an x that a predicative function gives (✱52·22, by ✱52·1). -/
theorem qsideOne [Reducibility S] (A : Sym V (.rel (.cls m) n)) (R : Sym V n) {x : Sym V m} (hx : QThm S (symGiven x)) :
    QThm S (imp (symDesc (A ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) (symDesc (A ʻₖ R) fun α => α ∈ₖ 𝟏ₖ)) :=
  qdescMono _ fun φ => qsyl (Kind.ex_at (G := fun x => symDesc (ιₖ ʻₖ x) fun β => Arg.app (.cls m) φ =ₖ β)
    (qextDescCond (fun α x => symHolds α ιₖ x) (fun α => qextHoldsR ιₖ α) _) hx) (qiffMpr (q52_1 _))
/-- ✱55·224 `⊢ . D'x↓ ∩ D'↓y = ι'(x ↓ y)`. PM's Dem., line by line, for the members; its first line has ↑ for ↓ twice
    in the print, which the authors corrected. x and y have the premise of ✱55·1
    (`not_qthm_star55_224_without_given_x`, `not_qthm_star55_224_without_given_y`). -/
theorem q55_224 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (symDesc (𝐃ₖ ʻₖ (x ↓ₖ)) fun κ => symDesc (𝐃ₖ ʻₖ (↓ₖ y)) fun μ =>
      symDesc (symFnCouple ιₖ x y) fun ν => κ ∩ₖ μ =ₖ ν) :=
  have hC := Arg.isKind (S := S) (.cls (.rel k l))
  have a := qrelDom.is (qgivenDownL (S := S) (l := l) x)
  have b := qrelDom.is (qgivenDownR (S := S) (k := k) y)
  have e : QThm S (symDomCls (x ↓ₖ) ∩ₖ symDomCls (↓ₖ y) =ₖ symUnit (symPair x y)) :=
    qsymEqI (qgivenInter _ _) (qkfunUnit.1 _) fun φ =>
    let R := Arg.app (V := V) (.rel k l) φ
    let X : QF V := symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β
    let Y : QF V := symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β
    calc (R ∈ₖ symDomCls (x ↓ₖ) ∩ₖ symDomCls (↓ₖ y))
        ≡ QF.and (QF.and X (symDesc (ᗡₖ ʻₖ R) fun β => β ∈ₖ 𝟏ₖ)) (QF.and Y (symDesc (𝐃ₖ ʻₖ R) fun β => β ∈ₖ 𝟏ₖ)) :=
          qiffTrans (qsym22_33 _ _ R) (qandIffCongr (qiffTrans (qiffSymm (a.at (qextMemCls R))) (q55_222 R x))
            (qiffTrans (qiffSymm (b.at (qextMemCls R))) (q55_223 R y)))            -- ✱55·222·223
      _ ≡ QF.and X Y := qiffI (qandMono (QL.t3_26 _ _) (QL.t3_26 _ _)) (qcomp
          (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsideOne ᗡₖ R hy)))
          (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsideOne 𝐃ₖ R hx))))         -- [✱52·22.✱4·71]
      _ ≡ (R =ₖ symPair x y) := qiffTrans (q55_16 R x y) (qcouple hx hy (Kind.ext_eqR (Arg.isKind (.rel k l)) R))
                                                                                  -- [✱55·16]
      _ ≡ (R ∈ₖ symUnit (symPair x y)) := qiffSymm (qmemUnit R _)                  -- [✱51·15]
  QThm.mp ((qrelIota.atCouple hx hy).eqR .id e) (qiffMpr (a.at2 b
    (G := fun κ μ => symDesc (symFnCouple ιₖ x y) fun ν => κ ∩ₖ μ =ₖ ν)
    (fun μ => Kind.ext_desc _ fun _ => (qmapInterL μ).ext (Kind.ext_eqL hC _))
    fun κ => Kind.ext_desc _ fun _ => (qmapInterR κ).ext (Kind.ext_eqL hC _)))

/-- ✱55·23 `⊢ . x↓''α = R̂{(∃y) . y ∈ α . R = x ↓ y}` [✱38·13] ✱38·13 assumes `Double`. Here we use the
    analogue of ✱37·1, and ✱55·122. Nothing is asked of the letters. -/
theorem q55_23 [Reducibility S] (x : Sym V k) (α : Sym V (.cls l)) :
    QThm S ((x ↓ₖ) ʻʻₖ α =ₖ fun R => symEx fun y => QF.and (y ∈ₖ α) (symCouple x y fun P => R =ₖ P)) :=
  qsymEqMem (qsymExtImg _ α) fun φ => qiffTrans (qsym37_1 _ α _) (q10_11_281 fun _ =>
    qandCongrR _ (q55_122 (Arg.app (.rel k l) φ) x _))
/-- ✱55·231 `⊢ . ↓x''α = R̂{(∃y) . y ∈ α . R = y ↓ x}` [✱38·131] As ✱55·23, by ✱55·123. -/
theorem q55_231 [Reducibility S] (x : Sym V l) (α : Sym V (.cls k)) :
    QThm S ((↓ₖ x) ʻʻₖ α =ₖ fun R => symEx fun y => QF.and (y ∈ₖ α) (symCouple y x fun P => R =ₖ P)) :=
  qsymEqMem (qsymExtImg _ α) fun φ => qiffTrans (qsym37_1 _ α _) (q10_11_281 fun _ =>
    qandCongrR _ (q55_123 (Arg.app (.rel k l) φ) _ x))

/-- A = A' gives A''α = A'''α. -/
theorem qmapImgL [Reducibility S] (α : Sym V (.cls l)) : KMap S fun A : Sym V (.rel k l) => A ʻʻₖ α := fun A A' =>
  qsymEqH (qsymGivenImg A α) (qsymGivenImg A' α) fun _ => qimpIffTransL (qsym37_1 A α _) (qimpIffTransR
    (Kind.qimpEx fun _ => qsyl (qextHoldsAny _ _ A A') (qandCongrRImp _ _ _)) (qiffSymm (qsym37_1 A' α _)))
/-- R ∈ ↓y''α asserts that a predicative function gives y, -/
theorem qmemDownRGiven [Reducibility S] (y : Sym V l) (α : Sym V (.cls k)) (R : Sym V (.rel k l)) :
    QThm S (imp (R ∈ₖ (↓ₖ y) ʻʻₖ α) (symGiven y)) :=
  qsyl (qiffMp (qsym37_1 _ α R)) (QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) (qsyl (qiffMp (qdownRAt R _ y))
    (qsyl (qcoupleGiven _ y _) (QL.t3_27 _ _)))) (qiffMp (q10_23 _ _)))
/-- and R ∈ x↓''α that one gives x. -/
theorem qmemDownLGiven [Reducibility S] (x : Sym V k) (α : Sym V (.cls l)) (R : Sym V (.rel k l)) :
    QThm S (imp (R ∈ₖ (x ↓ₖ) ʻʻₖ α) (symGiven x)) :=
  qsyl (qiffMp (qsym37_1 _ α R)) (QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) (qsyl (qiffMp (qdownLAt R x _))
    (qsyl (qcoupleGiven x _ _) (QL.t3_26 _ _)))) (qiffMp (q10_23 _ _)))
/-- ✱55·232 for x and y that predicative functions give. -/
theorem qdownMeet [Reducibility S] {x y : Sym V l} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
    (α β : Sym V (.cls k)) :
    QThm S (iff (∃!ₖ ((↓ₖ x) ʻʻₖ α) ∩ₖ ((↓ₖ y) ʻʻₖ β)) (QF.and (x =ₖ y) (∃!ₖ α ∩ₖ β))) :=
  calc (∃!ₖ ((↓ₖ x) ʻʻₖ α) ∩ₖ ((↓ₖ y) ʻʻₖ β))
      ≡ symEx (fun R => QF.and (R ∈ₖ (↓ₖ x) ʻʻₖ α) (R ∈ₖ (↓ₖ y) ʻʻₖ β)) := q10_11_281 fun _ => qsym22_33 _ _ _
    _ ≡ symEx (fun z => QF.and (z ∈ₖ α) (symPair z x ∈ₖ (↓ₖ y) ʻʻₖ β)) :=
        (qrelDownR hx).exImg α (qextMem _)                                        -- ✱55·231.✱11·55 [✱13·195]
    _ ≡ symEx (fun z => QF.and (z ∈ₖ α) (symEx fun w => QF.and (w ∈ₖ β) (QF.and (z =ₖ w) (x =ₖ y)))) :=
        q10_11_281 fun φ => qandCongrR _ (qiffTrans ((qrelDownR hy).mem _ β) (q10_11_281 fun _ => qandCongrR _
          (QThm.mp hx (qpairEq (qput ((Arg.isKind k).red_p φ)) (QL.t2_08 _) (qput hy)))))  -- [✱55·202]
    _ ≡ symEx (fun z => QF.and (z ∈ₖ α ∩ₖ β) (x =ₖ y)) := q10_11_281 fun φ => qiffTrans (qandCongrR _ (qiffTrans
          (q10_11_281 fun _ => qiffSymm (QL.t4_32 _ _ _)) (qiffTrans (qex_and_perm _ _)
            (qandCongrL _ (qexSame (qextMem β) φ)))))
        (qiffTrans (qiffSymm (QL.t4_32 _ _ _)) (qandCongrL _ (qiffSymm (qsym22_33 α β _))))  -- [✱13·195]
    _ ≡ QF.and (x =ₖ y) (∃!ₖ α ∩ₖ β) := qiffTrans (qex_and_perm _ _) (QL.t4_3 _ _)   -- [✱10·35]
/-- ✱55·232 `⊢ : ∃!↓x''α ∩ ↓y''β . ≡ . x = y . ∃!α ∩ β`. PM's Dem., line by line, where some φ! gives x and y
    (`qdownMeet`); each member asserts that. Nothing is asked of the letters. -/
theorem q55_232 [Reducibility S] (x y : Sym V l) (α β : Sym V (.cls k)) :
    QThm S (iff (∃!ₖ ((↓ₖ x) ʻʻₖ α) ∩ₖ ((↓ₖ y) ʻʻₖ β)) (QF.and (x =ₖ y) (∃!ₖ α ∩ₖ β))) :=
  have hK := Arg.isKind (S := S) l
  have mx : ∀ γ : Sym V (.cls k), KMap S fun x : Sym V l => ((↓ₖ x) : Sym V (.rel (.rel k l) k)) ʻʻₖ γ := fun γ =>
    KMap.comp (qmapImgL γ) qmapDownR
  have n : Kind.Ext S (Arg.el (.cls (.rel k l))) fun κ : Sym V (.cls (.rel k l)) => ∃!ₖ κ :=
    Kind.ext_ex fun _ => qextMemCls _
  have g : QThm S (imp (∃!ₖ ((↓ₖ x) ʻʻₖ α) ∩ₖ ((↓ₖ y) ʻʻₖ β)) (QF.and (symGiven x) (symGiven y))) :=
    QThm.mp (q10_11 fun φ => qsyl (qiffMp (qsym22_33 _ _ (Arg.app (.rel k l) φ)))
      (qandMono (qmemDownRGiven x α _) (qmemDownRGiven y β _))) (qiffMp (q10_23 _ _))
  qiffOfBoth g (qsyl (QL.t3_26 _ _) (qcomp (qeqGivenL x y) (qeqGivenR x y)))
    (qliftUnder (G := fun x y => iff (∃!ₖ ((↓ₖ x) ʻʻₖ α) ∩ₖ ((↓ₖ y) ʻʻₖ β)) (QF.and (x =ₖ y) (∃!ₖ α ∩ₖ β)))
      (fun y => Kind.ext_iff (KMap.ext (KMap.comp (qmapInterL _) (mx α)) n)
        (Kind.ext_and (Kind.ext_eqL hK y) (Kind.ext_const _)))
      (fun x => Kind.ext_iff (KMap.ext (KMap.comp (qmapInterR _) (mx β)) n)
        (Kind.ext_and (Kind.ext_eqR hK x) (Kind.ext_const _)))
      (fun φ θ => qdownMeet (hK.red_p φ) (hK.red_p θ) α β) (QL.t3_26 _ _) (QL.t3_27 _ _))
/-- ✱55·233 `⊢ : x ≠ y . ⊃ . ↓x''α ∩ ↓y''β = Λ` [✱55·232 . Transp] With ✱24·51. Nothing is asked of the letters. -/
theorem q55_233 [Reducibility S] (x y : Sym V l) (α β : Sym V (.cls k)) :
    QThm S (imp (x ≠ₖ y) (((↓ₖ x) ʻʻₖ α) ∩ₖ ((↓ₖ y) ʻʻₖ β) =ₖ Λₖ)) :=
  qsyl (QThm.mp (qsyl (qiffMp (q55_232 x y α β)) (QL.t3_26 _ _)) (QL.t2_16 _ _))    -- ✱55·232.Transp
    (qiffMp (QThm.mp (qgivenInter _ _) (qsym24_51Under (QL.t2_08 _))))

/-! ## ✱55·24 to ✱55·292 -/

/-- ✱55·24 `⊢ . ṡ'x↓''α = ι'x ↑ α`. PM's Dem., line by line, for z and w (its second and third lines are one step
    here). x has the premise of ✱55·1 (`not_qthm_star55_24_without_given`). -/
theorem q55_24 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls l)) :
    QThm S (symDesc (ιₖ ʻₖ x) fun β => ṡʻ((x ↓ₖ) ʻʻₖ α) =ₖ β ⇡ₖ α) :=
  (qrelIota.is hx).eqR (F := fun β => β ⇡ₖ α) (fun β β' => Double.symArrow.2.1 β β' α)
    (qsymEqRI (qgivenRSum _) (qgivenArrow _ _) fun φ θ =>
      let z := Arg.app (V := V) k φ
      let w := Arg.app (V := V) l θ
      calc symHolds z (ṡʻ((x ↓ₖ) ʻʻₖ α)) w
          ≡ symEx (fun y => QF.and (y ∈ₖ α) (symHolds z (symPair x y) w)) :=
            (qrelDownL hx).rsumAt α z w                                           -- ✱41·11 [✱55·23] [✱13·195]
        _ ≡ symEx (fun y => QF.and (z =ₖ x) (QF.and (y ∈ₖ α) (w =ₖ y))) :=
            q10_11_281 fun _ => qiffTrans (qandCongrR _ (qpairAt z x w _)) (qandPerm _ _ _)  -- [✱55·13]
        _ ≡ QF.and (z =ₖ x) (w ∈ₖ α) := qiffTrans (q10_35 _ _) (qandCongrR _ (qexSame (qextMem α) θ))  -- [✱13·195]
        _ ≡ symHolds z (symUnit x ⇡ₖ α) w :=
            qiffSymm (qiffTrans (qsym35_103 _ α z w) (qandCongrL _ (qmemUnit z x))))  -- [✱51·15.✱35·103]
/-- ✱55·241 `⊢ . ṡ'↓x''α = α ↑ ι'x` [Proof as in ✱55·24] x has the premise of ✱55·1
    (`not_qthm_star55_241_without_given`). -/
theorem q55_241 [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)) :
    QThm S (symDesc (ιₖ ʻₖ x) fun β => ṡʻ((↓ₖ x) ʻʻₖ α) =ₖ α ⇡ₖ β) :=
  (qrelIota.is hx).eqR (F := fun β => α ⇡ₖ β) (fun β β' => Double.symArrow.2.2 α β β')
    (qsymEqRI (qgivenRSum _) (qgivenArrow _ _) fun φ θ =>
      let z := Arg.app (V := V) k φ
      let w := Arg.app (V := V) l θ
      calc symHolds z (ṡʻ((↓ₖ x) ʻʻₖ α)) w
          ≡ symEx (fun y => QF.and (y ∈ₖ α) (symHolds z (symPair y x) w)) := (qrelDownR hx).rsumAt α z w
        _ ≡ symEx (fun y => QF.and (QF.and (y ∈ₖ α) (z =ₖ y)) (w =ₖ x)) :=
            q10_11_281 fun _ => qiffTrans (qandCongrR _ (qpairAt z _ w x)) (qiffSymm (QL.t4_32 _ _ _))
        _ ≡ QF.and (z ∈ₖ α) (w =ₖ x) := qiffTrans (qex_and_perm _ _) (qandCongrL _ (qexSame (qextMem α) φ))
        _ ≡ symHolds z (α ⇡ₖ symUnit x) w :=
            qiffSymm (qiffTrans (qsym35_103 α _ z w) (qandCongrR _ (qmemUnit w x))))

/-- If B belongs to G and A to F, and F(Gy) = γ for every y, then ∃!α implies A''B''α = ŷ(y = γ): the lines of
    ✱55·25. -/
theorem qimgConst [Reducibility S] {A : Sym V (.rel n m)} {B : Sym V (.rel m l)} {F : Sym V m → Sym V n}
    {G : Sym V l → Sym V m} (hA : KRel S A F) (hB : KRel S B G) {γ : Sym V n}
    (e : ∀ θ, QThm S (F (G (Arg.app l θ)) =ₖ γ)) (α : Sym V (.cls l)) :
    QThm S (imp (∃!ₖ α) (A ʻʻₖ B ʻʻₖ α =ₖ symUnit γ)) :=
  have hK := Arg.isKind (S := S) n
  qsymEqH (qsymGivenImg _ _) (qkfunUnit.1 _) fun φ =>
    let β := Arg.app (V := V) n φ
    calc (β ∈ₖ A ʻʻₖ B ʻʻₖ α)
        ≡ symEx (fun y => QF.and (y ∈ₖ α) (β =ₖ F (G y))) := qiffTrans (hA.mem β _)
          (hB.exImg α (G := fun R => β =ₖ F R) (hA.1.ext (Kind.ext_eqR hK β)))      -- ✱37·67.✱33·12.✱55·12
      _ ≡ symEx (fun y => QF.and (y ∈ₖ α) (β =ₖ γ)) :=
          q10_11_281 fun θ => qandCongrR _ (QThm.mp (e θ) (hK.congrR _ _ β))       -- [✱55·15]
      _ ≡ QF.and (∃!ₖ α) (β =ₖ γ) := qex_and_perm _ _                              -- [✱10·35] (1)
      _ ≡[∃!ₖ α] (β =ₖ γ) := qimpIffSymm (qimpIffTransR (QL.t4_73 _ _) (QL.t4_3 _ _))
      _ ≡ (β ∈ₖ symUnit γ) := qiffSymm (qmemUnit β γ)                              -- [✱51·15]
/-- ✱55·25 `⊢ : ∃!α . ⊃ . D''x↓''α = ι'ι'x`. PM's Dem., line by line, for the class that ι'x is (`qimgConst`). x has
    the premise of ✱55·1 (`not_qthm_star55_25_without_given`). -/
theorem q55_25 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls l)) :
    QThm S (imp (∃!ₖ α) (symDesc (symFnVia ιₖ (fun β => β) (ιₖ ʻₖ x)) fun γ => 𝐃ₖ ʻʻₖ (x ↓ₖ) ʻʻₖ α =ₖ γ)) :=
  qsyl (qimgConst qrelDom (qrelDownL hx)
      (fun θ => QThm.mp ((Arg.isKind l).red_p θ) (qpairDom x (QL.t2_08 _))) α)
    (qiffMpr ((qiotaIota hx).at (Kind.ext_eqR (Arg.isKind (.cls (.cls k))) _)))
/-- ✱55·251 `⊢ : ∃!α . ⊃ . ᗡ''↓x''α = ι'ι'x` [Proof as in ✱55·25] x has the premise of ✱55·1
    (`not_qthm_star55_251_without_given`). -/
theorem q55_251 [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)) :
    QThm S (imp (∃!ₖ α) (symDesc (symFnVia ιₖ (fun β => β) (ιₖ ʻₖ x)) fun γ => ᗡₖ ʻʻₖ (↓ₖ x) ʻʻₖ α =ₖ γ)) :=
  qsyl (qimgConst qrelCdom (qrelDownR hx)
      (fun θ => QThm.mp ((Arg.isKind k).red_p θ) (qpairCdom (QL.t2_08 _) x)) α)
    (qiffMpr ((qiotaIota hx).at (Kind.ext_eqR (Arg.isKind (.cls (.cls l))) _)))
/-- ✱55·26 `⊢ . ᗡ''x↓''α = ι''α` [✱55·15 . ✱37·35] x has the premise of ✱55·1 (`not_qthm_star55_26_without_given`). -/
theorem q55_26 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls l)) :
    QThm S (ᗡₖ ʻʻₖ (x ↓ₖ) ʻʻₖ α =ₖ ιₖ ʻʻₖ α) :=
  qsymEqSymm (qrelIota.img1 qrelCdom (qrelDownL hx) (fun θ => qsymEqSymm
    (QThm.mp hx (qpairCdom (QL.t2_08 _) (Arg.app l θ)))) α)                        -- ✱55·15.✱37·35
/-- ✱55·261 `⊢ . D''↓x''α = ι''α` [✱55·15 . ✱37·35] x has the premise of ✱55·1 (`not_qthm_star55_261_without_given`).
    -/
theorem q55_261 [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)) :
    QThm S (𝐃ₖ ʻʻₖ (↓ₖ x) ʻʻₖ α =ₖ ιₖ ʻʻₖ α) :=
  qsymEqSymm (qrelIota.img1 qrelDom (qrelDownR hx) (fun θ => qsymEqSymm
    (QThm.mp hx (qpairDom (Arg.app k θ) (QL.t2_08 _)))) α)                         -- ✱55·15.✱37·35
/-- ✱55·262 `⊢ : ↓x''α = ↓y''β . ⊃ . α = β` [✱55·261 . ✱53·22] With `qmapImg` and `qsumCongr`: identical classes have
    identical images and identical sums. The print has "⊢ ." for "⊢ :". The four letters have the premise that some φ!
    gives them, which PM does not print (`not_qthm_star55_262_without_given_x`, `not_qthm_star55_262_without_given_y`,
    `not_qthm_star55_262_without_given_alpha`, `not_qthm_star55_262_without_given_beta`). -/
theorem q55_262 [Reducibility S] {x y : Sym V l} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
    {α β : Sym V (.cls k)} (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β)) :
    QThm S (imp ((↓ₖ x) ʻʻₖ α =ₖ (↓ₖ y) ʻʻₖ β) (α =ₖ β)) :=
  qsyl (qmapImg 𝐃ₖ _ _) (qsyl (qmpIff (QL.t2_08 _) (qeqBoth (qput (q55_261 hx α)) (qput (q55_261 hy β))))  -- ✱55·261
    (qsyl (qsumCongr _ _) (qmpIff (QL.t2_08 _) (qeqBoth (qput (q53_22 hα)) (qput (q53_22 hβ))))))  -- ✱53·22

section Fields
variable (x y : Sym V k)
/-- γ = C'(x ↓ y), with the class for C', is γ = ι'x ∪ ι'y, for x and y that predicative functions give; -/
theorem qfldIs [Reducibility S] {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) (γ : Sym V (.cls k)) :
    QThm S (iff (γ =ₖ symFldCls (symPair x y)) (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun δ => γ =ₖ β ∪ₖ δ)) :=
  have hC := Arg.isKind (S := S) (.cls k)
  qiffTrans (QThm.mp (QThm.mp hx (qpairFld (QL.t2_08 _) (qput hy))) (hC.congrR _ _ γ))
    (qiffSymm (qiotaUnion hx hy (Kind.ext_eqR hC γ)))
/-- and so is γ = C'(y ↓ x). -/
theorem qfldIsTurned [Reducibility S] {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
    (γ : Sym V (.cls k)) :
    QThm S (iff (γ =ₖ symFldCls (symPair y x)) (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun δ => γ =ₖ β ∪ₖ δ)) :=
  have hC := Arg.isKind (S := S) (.cls k)
  qiffTrans (QThm.mp (qsymEqTrans (QThm.mp hy (qpairFld (QL.t2_08 _) (qput hx))) (qsym22_57 _ _)) (hC.congrR _ _ γ))
    (qiffSymm (qiotaUnion hx hy (Kind.ext_eqR hC γ)))
/-- γ = ι'x ∪ ι'y is extensional in x. -/
theorem qextCoupleOf [Reducibility S] (y : Sym V k) (γ : Sym V (.cls k)) : Kind.Ext S (Arg.el k) fun x : Sym V k =>
    symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun δ => γ =ₖ β ∪ₖ δ :=
  qextDescCond (fun α x => symHolds α ιₖ x) (fun α => qextHoldsR ιₖ α) _
end Fields

/-- `γ ∈ C''B''α . ≡ . (∃y) . y ∈ α . γ = ι'x ∪ ι'y` for a relation Bx of couples to terms, which belongs to a function Fx
    with C'(Fx y) = ι'x ∪ ι'y if a predicative function gives x, and whose holding asserts that one does: x↓ and ↓x
    are such. Nothing is asked of x. -/
theorem qfldImg [Reducibility S] {B : Sym V k → Sym V (.rel (.rel k k) k)} {F : Sym V k → Sym V k → Sym V (.rel k k)}
    (hB : ∀ {x}, QThm S (symGiven x) → KRel S (B x) (F x)) (hm : KMap S B)
    (g : ∀ x (α : Sym V (.cls k)) R, QThm S (imp (R ∈ₖ B x ʻʻₖ α) (symGiven x)))
    (e : ∀ {x y : Sym V k}, QThm S (symGiven x) → QThm S (symGiven y) → ∀ γ : Sym V (.cls k), QThm S
      (iff (γ =ₖ symFldCls (F x y)) (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun δ => γ =ₖ β ∪ₖ δ)))
    (x : Sym V k) (α : Sym V (.cls k)) (γ : Sym V (.cls k)) :
    QThm S (iff (γ ∈ₖ 𝐂ₖ ʻʻₖ B x ʻʻₖ α)
      (symEx fun y => QF.and (y ∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun δ => γ =ₖ β ∪ₖ δ))) :=
  qiffOfBoth (r := symGiven x)
    (qsyl (qiffMp (qsym37_1 𝐂ₖ _ γ)) (QThm.mp (q10_11 fun _ => qsyl (QL.t3_26 _ _) (g x α _)) (qiffMp (q10_23 _ _))))
    (QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) (qiotaGiven x _)) (qiffMp (q10_23 _ _)))
    (qgivenImp (G := fun x => iff (γ ∈ₖ 𝐂ₖ ʻʻₖ B x ʻʻₖ α)
        (symEx fun y => QF.and (y ∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun δ => γ =ₖ β ∪ₖ δ)))
      (Kind.ext_iff (KMap.ext (KMap.comp (qmapImg 𝐂ₖ) (KMap.comp (qmapImgL α) hm)) (qextMemCls γ))
        (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (qextCoupleOf _ γ)))
      (fun φ => have hx := (Arg.isKind (S := S) k).red_p φ
        qiffTrans (qrelField.mem γ _) (qiffTrans ((hB hx).exImg α (G := fun R => γ =ₖ symFldCls R)
          (qkfunField.ext (Kind.ext_eqR (Arg.isKind (.cls k)) γ))) (q10_11_281 fun θ => qandCongrR _
            (e hx ((Arg.isKind k).red_p θ) γ)))) x)
/-- ✱55·27 `⊢ . C''↓x''α = C''x↓''α = β̂{(∃y) . y ∈ α . β = ι'x ∪ ι'y}` [✱55·15] For the members, as in ✱55·25
    (`qfldImg`). The chain is the product of its two links. Nothing is asked of the letters. -/
theorem q55_27 [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)) :
    QThm S (QF.and (𝐂ₖ ʻʻₖ (↓ₖ x) ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ (x ↓ₖ) ʻʻₖ α)
      (𝐂ₖ ʻʻₖ (x ↓ₖ) ʻʻₖ α =ₖ fun β => symEx fun y => QF.and (y ∈ₖ α)
        (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ y) fun δ => β =ₖ γ ∪ₖ δ))) :=
  have a := fun φ => qfldImg (S := S) (F := fun x y => symPair y x) qrelDownR qmapDownR qmemDownRGiven qfldIsTurned x α
    (Arg.app (.cls k) φ)
  have b := fun φ => qfldImg (S := S) (F := fun x y => symPair x y) qrelDownL qmapDownL qmemDownLGiven qfldIs x α
    (Arg.app (.cls k) φ)
  qandI (qsymEqI (qsymGivenImg _ _) (qsymGivenImg _ _) fun φ => qiffTrans (a φ) (qiffSymm (b φ)))
    (qsymEqMem (qsymExtImg _ _) b)

/-- A'(x ↓ y) exists only if predicative functions give x and y. -/
theorem qfnCoupleGiven [Reducibility S] (A : Sym V (.rel m (.rel k l))) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (symE (symFnCouple A x y)) (QF.and (symGiven x) (symGiven y))) :=
  qsyl (Arg.isKind m).exOf (QThm.mp (q10_11 fun _ => qcoupleGiven x y _) (qiffMp (q10_23 _ _)))
/-- (ια)(Φyα) = (ια)(Φzα) . ≡ . y = z, if for every y that a predicative function gives (ια)(Φyα) is Fy, with
    Fy = Fz . ≡ . y = z, and if E!(ια)(Φyα) implies that one gives y. -/
theorem qdescInj [Reducibility S] {Φ : Sym V l → Sym V m → QF V} (hΦ : ∀ X, Kind.Ext S (Arg.el l) fun y => Φ y X)
    (g : ∀ y, QThm S (imp (symE (Φ y)) (symGiven y))) {F : Sym V l → Sym V m}
    (h : ∀ {y}, QThm S (symGiven y) → KIs S (Φ y) (F y))
    (i : ∀ {y z}, QThm S (symGiven y) → QThm S (symGiven z) → QThm S (iff (F y =ₖ F z) (y =ₖ z))) (y z : Sym V l) :
    QThm S (iff (symDesc (Φ y) fun α => symDesc (Φ z) fun β => α =ₖ β) (y =ₖ z)) :=
  have hK := Arg.isKind (S := S) l
  have hM := Arg.isKind (S := S) m
  qiffOfBoth (r := QF.and (symGiven y) (symGiven z)) (qcomp (qsyl (Kind.descE _) (g y)) (qdescOut _ fun _ =>
      qsyl (Kind.descE _) (g z))) (qcomp (qeqGivenL y z) (qeqGivenR y z))
    (qliftUnder (G := fun y z => iff (symDesc (Φ y) fun α => symDesc (Φ z) fun β => α =ₖ β) (y =ₖ z))
      (fun z => Kind.ext_iff (qextDescCond (fun α y => Φ y α) hΦ _) (Kind.ext_eqL hK z))
      (fun y => Kind.ext_iff (Kind.ext_desc _ fun _ => qextDescCond (fun α y => Φ y α) hΦ _) (Kind.ext_eqR hK y))
      (fun φ θ => have gy := hK.red_p φ
        have gz := hK.red_p θ
        qiffTrans ((h gy).at2 (h gz) (G := fun α β => α =ₖ β) (Kind.ext_eqL hM) (Kind.ext_eqR hM)) (i gy gz))
      (QL.t3_26 _ _) (QL.t3_27 _ _))
/-- ✱55·28 `⊢ : ᗡ'x ↓ y = ᗡ'x ↓ z . ≡ . y = z . ≡ . x ↓ y = x ↓ z` [✱55·15 . ✱51·23 . ✱55·2] The print has "⊢ ." for
    "⊢ :". x has the premise of ✱55·1 (`not_qthm_star55_28_without_given`). -/
theorem q55_28 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (y z : Sym V l) :
    QThm S (QF.and
      (iff (symDesc (symFnCouple ᗡₖ x y) fun α => symDesc (symFnCouple ᗡₖ x z) fun β => α =ₖ β) (y =ₖ z))
      (iff (y =ₖ z) (symCouple x y fun P => symCouple x z fun Q => P =ₖ Q))) :=
  qandI (qdescInj (Φ := symFnCouple ᗡₖ x) (fun _ => qextCoupleR x _) (fun y => qsyl (qfnCoupleGiven ᗡₖ x y) (QL.t3_27 _ _))
      (qrelCdom.atCouple hx) (fun {y z} hy _ => QThm.mp hy (qimpIffTrans (qeqBoth (qpairCdom (qput hx) y)
        (qpairCdom (qput hx) z)) (qunitEq (QL.t2_08 _)))) y z)                     -- ✱55·15.✱51·23
    (qiffSymm (q55_2 hx y z))                                                     -- ✱55·2
/-- ✱55·281 `⊢ : D'y ↓ x = D'z ↓ x . ≡ . y = z . ≡ . y ↓ x = z ↓ x`. No hint in the print; as ✱55·28, by ✱55·201. The
    print has "⊢ ." for "⊢ :", and "=" for the second "≡ .", which the authors corrected. x has the premise of ✱55·1
    (`not_qthm_star55_281_without_given`). -/
theorem q55_281 [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)) (y z : Sym V k) :
    QThm S (QF.and
      (iff (symDesc (symFnCouple 𝐃ₖ y x) fun α => symDesc (symFnCouple 𝐃ₖ z x) fun β => α =ₖ β) (y =ₖ z))
      (iff (y =ₖ z) (symCouple y x fun P => symCouple z x fun Q => P =ₖ Q))) :=
  qandI (qdescInj (Φ := fun y => symFnCouple 𝐃ₖ y x) (fun _ => qextCoupleL x _)
      (fun y => qsyl (qfnCoupleGiven 𝐃ₖ y x) (QL.t3_26 _ _)) (fun hy => qrelDom.atCouple hy hx)
      (fun {y z} hy _ => QThm.mp hy (qimpIffTrans (qeqBoth (qpairDom y (qput hx)) (qpairDom z (qput hx)))
        (qunitEq (QL.t2_08 _)))) y z)
    (qiffSymm (q55_201 hx y z))
/-- ✱55·282 `⊢ : C'x ↓ y = C'x ↓ z . ≡ . y = z . ≡ . x ↓ y = x ↓ z` [✱55·15·2 . ✱54·21] x has the premise of ✱55·1
    (`not_qthm_star55_282_without_given`). -/
theorem q55_282 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (y z : Sym V k) :
    QThm S (QF.and
      (iff (symDesc (symFnCouple 𝐂ₖ x y) fun α => symDesc (symFnCouple 𝐂ₖ x z) fun β => α =ₖ β) (y =ₖ z))
      (iff (y =ₖ z) (symCouple x y fun P => symCouple x z fun Q => P =ₖ Q))) :=
  qandI (qdescInj (Φ := symFnCouple 𝐂ₖ x) (fun _ => qextCoupleR x _) (fun y => qsyl (qfnCoupleGiven 𝐂ₖ x y) (QL.t3_27 _ _))
      (qrelField.atCouple hx) (fun hy hz => QThm.mp hy (qimpIffTrans
        (qeqBoth (qpairFld (qput hx) (QL.t2_08 _)) (qpairFld (qput hx) (qput hz)))
        (qunitUnionEq (QL.t2_08 _) (qput hz)))) y z)                              -- ✱55·15.✱54·21
    (qiffSymm (q55_2 hx y z))
/-- ✱55·283 `⊢ : C'y ↓ x = C'z ↓ x . ≡ . y = z . ≡ . y ↓ x = z ↓ x`. No hint in the print; as ✱55·282, with ✱22·57 and
    ✱55·201. x has the premise of ✱55·1 (`not_qthm_star55_283_without_given`). -/
theorem q55_283 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (y z : Sym V k) :
    QThm S (QF.and
      (iff (symDesc (symFnCouple 𝐂ₖ y x) fun α => symDesc (symFnCouple 𝐂ₖ z x) fun β => α =ₖ β) (y =ₖ z))
      (iff (y =ₖ z) (symCouple y x fun P => symCouple z x fun Q => P =ₖ Q))) :=
  have f : ∀ {y : Sym V k}, QThm S (symGiven y) → QThm S (symFldCls (symPair y x) =ₖ symUnit x ∪ₖ symUnit y) := fun hy =>
    qsymEqTrans (QThm.mp hy (qpairFld (QL.t2_08 _) (qput hx))) (qsym22_57 _ _)
  qandI (qdescInj (Φ := fun y => symFnCouple 𝐂ₖ y x) (fun _ => qextCoupleL x _)
      (fun y => qsyl (qfnCoupleGiven 𝐂ₖ y x) (QL.t3_26 _ _)) (fun hy => qrelField.atCouple hy hx)
      (fun hy hz => QThm.mp hy (qimpIffTrans (qeqBoth (qput (f hy)) (qput (f hz)))
        (qunitUnionEq (QL.t2_08 _) (qput hz)))) y z)
    (qiffSymm (q55_201 hx y z))
/-- ✱55·29 `⊢ . ᗡ | (x↓) = ι` [✱55·15 . ✱34·42] x has the premise of ✱55·1 (`not_qthm_star55_29_without_given`). -/
theorem q55_29 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (ᗡₖ ❘ₖ (x ↓ₖ) =ₖ (ιₖ : Sym V (.rel (.cls l) l))) :=
  qrelCdom.prodEq (qrelDownL hx) qrelIota qgivenIota fun θ => QThm.mp hx (qpairCdom (QL.t2_08 _) (Arg.app l θ))
/-- ✱55·291 `⊢ . D | (↓x) = ι` [✱55·15 . ✱34·42] x has the premise of ✱55·1 (`not_qthm_star55_291_without_given`). -/
theorem q55_291 [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)) :
    QThm S (𝐃ₖ ❘ₖ (↓ₖ x) =ₖ (ιₖ : Sym V (.rel (.cls k) k))) :=
  qrelDom.prodEq (qrelDownR hx) qrelIota qgivenIota fun θ => QThm.mp hx (qpairDom (Arg.app k θ) (QL.t2_08 _))
/-- `γ(C | B)y . ≡ . γ = ι'x ∪ ι'y`, for a relation Bx as in `qfldImg`, at γ and y that predicative functions give. -/
theorem qfldProd [Reducibility S] {B : Sym V k → Sym V (.rel (.rel k k) k)} {F : Sym V k → Sym V k → Sym V (.rel k k)}
    (hB : ∀ {x}, QThm S (symGiven x) → KRel S (B x) (F x)) (hm : KMap S B)
    (g : ∀ x R y, QThm S (imp (symHolds R (B x) y) (symGiven x)))
    (e : ∀ {x y : Sym V k}, QThm S (symGiven x) → QThm S (symGiven y) → ∀ γ : Sym V (.cls k), QThm S
      (iff (γ =ₖ symFldCls (F x y)) (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun δ => γ =ₖ β ∪ₖ δ)))
    (x : Sym V k) (γ : Sym V (.cls k)) (θ : V k.ty) :
    QThm S (iff (symHolds γ (𝐂ₖ ❘ₖ B x) (Arg.app k θ))
      (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ Arg.app k θ) fun δ => γ =ₖ β ∪ₖ δ)) :=
  qiffOfBoth (r := symGiven x)
    (qsyl (qiffMp (qsym34_1 𝐂ₖ _ γ _)) (QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) (g x _ _)) (qiffMp (q10_23 _ _))))
    (qiotaGiven x _)
    (qgivenImp (G := fun x => iff (symHolds γ (𝐂ₖ ❘ₖ B x) (Arg.app k θ))
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ Arg.app k θ) fun δ => γ =ₖ β ∪ₖ δ))
      (Kind.ext_iff (KMap.ext (KMap.comp (fun P P' => Double.symRProd.2.2 𝐂ₖ P P') hm) (qextHoldsAny γ _))
        (qextCoupleOf _ γ))
      (fun φ => have hx := (Arg.isKind (S := S) k).red_p φ
        have hy := (Arg.isKind (S := S) k).red_p θ
        qiffTrans (qrelField.prodVal (hB hx) γ hy) (e hx hy γ)) x)
/-- ✱55·292 `⊢ . C | (x↓) = C | (↓x) = α̂ŷ(α = ι'x ∪ ι'y)` [✱55·15 . ✱34·41] The hint, for the terms of the relations
    (`qfldProd`). The chain is the product of its two links. Nothing is asked of x. -/
theorem q55_292 [Reducibility S] (x : Sym V k) :
    QThm S (QF.and (𝐂ₖ ❘ₖ (x ↓ₖ) =ₖ 𝐂ₖ ❘ₖ (↓ₖ x)) (𝐂ₖ ❘ₖ (↓ₖ x) =ₖ fun α y =>
      symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)) :=
  let T : Sym V (.rel (.cls k) k) := fun α y => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ
  have hC := Arg.isKind (S := S) (.cls k)
  have t1 : ∀ y, Kind.Ext S (Arg.el (.cls k)) fun α => T α y := fun _ =>
    Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL hC _
  have t2 : ∀ α, Kind.Ext S (Arg.el k) (T α) := fun _ =>
    Kind.ext_desc _ fun _ => qextDescCond (fun α x => symHolds α ιₖ x) (fun α => qextHoldsR ιₖ α) _
  have a := fun φ => qfldProd (S := S) (F := fun x y => symPair x y) qrelDownL qmapDownL
    (fun x R y => qsyl (qiffMp (qdownLAt R x y)) (qsyl (qcoupleGiven x y _) (QL.t3_26 _ _))) qfldIs x (Arg.app (.cls k) φ)
  have b := fun φ => qfldProd (S := S) (F := fun x y => symPair y x) qrelDownR qmapDownR
    (fun x R y => qsyl (qiffMp (qdownRAt R y x)) (qsyl (qcoupleGiven y x _) (QL.t3_27 _ _))) qfldIsTurned x
        (Arg.app (.cls k) φ)
  qandI (qsymEqRI (qgivenRProd _ _) (qgivenRProd _ _) fun φ θ => qiffTrans (a φ θ) (qiffSymm (b φ θ)))
    (qsymEqRI (qgivenRProd _ _) (qgivenRel t1 t2) fun φ θ => qiffTrans (b φ θ)
      (qiffSymm (qsym21_3 (ψ := T) t1 t2 (hC.red_p φ) ((Arg.isKind k).red_p θ))))
/-! ## ✱55·3 to ✱55·37 -/

section Meet
variable {H : QF V} {x : Sym V k} {y : Sym V l}
/-- ŷ(y = x) ↑ ẑ(z = y) ⪽ R . ≡ . xRy, if H implies that predicative functions give x and y. -/
theorem qpairSub [Reducibility S] (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y)))
    (R : Sym V (.rel k l)) : QThm S (imp H (iff (symPair x y ⪽ₖ R) (symHolds x R y))) :=
  qimpIffTransL (q10_11_271 fun _ => q10_11_271 fun _ => QThm.mp (qpairAt _ x _ y) (QL.t4_84 _ _ _))  -- ✱55·13
    (qsym13_21Under (qpairHolds R x y) hx hy)                                     -- ✱13·21
/-- ∃̇!{ŷ(y = x) ↑ ẑ(z = y) ∩̇ R} . ≡ . xRy, likewise. -/
theorem qpairMeet [Reducibility S] (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y)))
    (R : Sym V (.rel k l)) : QThm S (imp H (iff (∃̇!ₖ symPair x y ∩̇ₖ R) (symHolds x R y))) :=
  qimpIffTransL (q10_11_281 fun _ => q10_11_281 fun _ => qiffTrans (qsym23_33 _ R _ _)
    (qandCongrL _ (qpairAt _ x _ y))) (qsym13_22Under (qpairHolds R x y) hx hy)   -- ✱55·13.✱13·22
/-- XRY asserts that predicative functions give R, X and Y. -/
theorem qholdsGivenAll [Reducibility S] (x : Sym V k) (R : Sym V (.rel k l)) (y : Sym V l) :
    QThm S (imp (symHolds x R y) (QF.and (symGiven R) (QF.and (symGiven x) (symGiven y)))) :=
  qcomp (qholdsGivenM x R y) (qholdsGiven x R y)
/-- A . ≡ . G(x ↓ y, x ↓ y), x ↓ y being printed twice, as `qcoupleIff`. -/
theorem qcoupleIff2 [Reducibility S] {A : QF V} {G : Sym V (.rel k l) → Sym V (.rel k l) → QF V}
    (h1 : ∀ Q, Kind.Ext S (Arg.el (.rel k l)) fun P => G P Q) (h2 : ∀ P, Kind.Ext S (Arg.el (.rel k l)) (G P))
    (hA : QThm S (imp A (QF.and (symGiven x) (symGiven y))))
    (h : QThm S (imp (QF.and (symGiven x) (symGiven y)) (iff A (G (symPair x y) (symPair x y))))) :
    QThm S (iff A (symCouple x y fun P => symCouple x y (G P))) :=
  qcoupleIff (G := fun P => symCouple x y (G P)) (qextCouple h1) hA
    (qimpIffTrans h (qimpIffSymm (qcoupleUnder (QL.t3_26 _ _) (QL.t3_27 _ _) (h2 _))))
end Meet

/-- ✱55·3 `⊢ : xRy . ≡ . x ↓ y ⪽ R . ≡ . ∃̇!(x ↓ y) ∩̇ R` [✱13·21·22 . ✱55·13] The hint, for the relation that x ↓ y
    is (`qpairSub`, `qpairMeet`). Nothing is asked of the letters: each member asserts that some φ! gives x and y. -/
theorem q55_3 [Reducibility S] (x : Sym V k) (y : Sym V l) (R : Sym V (.rel k l)) :
    QThm S (QF.and (iff (symHolds x R y) (symCouple x y fun P => P ⪽ₖ R))
      (iff (symCouple x y fun P => P ⪽ₖ R) (symCouple x y fun P => ∃̇!ₖ P ∩̇ₖ R))) :=
  have a : QThm S (iff (symHolds x R y) (symCouple x y fun P => P ⪽ₖ R)) := qcoupleIff (qextRSubL R) (qholdsGiven x R y)
    (qimpIffSymm (qpairSub (QL.t3_26 _ _) (QL.t3_27 _ _) R))
  have b : QThm S (iff (symHolds x R y) (symCouple x y fun P => ∃̇!ₖ P ∩̇ₖ R)) :=
    qcoupleIff ((qmapRInterL R).ext qextRNonempty) (qholdsGiven x R y)
      (qimpIffSymm (qpairMeet (QL.t3_26 _ _) (QL.t3_27 _ _) R))
  qandI a (qiffTrans (qiffSymm a) b)
/-- ✱55·31 `⊢ : x ↓ y = z ↓ w . ≡ . z(x ↓ y)w . ≡ . x(z ↓ w)y . ≡ . x = z . y = w`. PM's Dem. gets line (1) from
    ✱55·16·15 and ✱51·23; here it is `qcoupleEq`, the first link of ✱55·202. The rest is as printed. The chain is the
    product of its three links. Nothing is asked of the letters. -/
theorem q55_31 [Reducibility S] (x z : Sym V k) (y w : Sym V l) :
    QThm S (QF.and (QF.and
      (iff (symCouple x y fun P => symCouple z w fun Q => P =ₖ Q) (symCouple x y fun P => symHolds z P w))
      (iff (symCouple x y fun P => symHolds z P w) (symCouple z w fun P => symHolds x P y)))
      (iff (symCouple z w fun P => symHolds x P y) (QF.and (x =ₖ z) (y =ₖ w)))) :=
  have h1 := qcoupleEq (S := S) x z y w                                           -- (1)
  have h2 := qiffSymm (q55_13 (S := S) x z y w)                                    -- [✱55·13] (2)
  have h3 : QThm S (iff (QF.and (x =ₖ z) (y =ₖ w)) (symCouple x y fun P => symHolds z P w)) :=
    qiffTrans (qandIffCongr (qsym13_16 x z) (qsym13_16 y w)) (qiffSymm (q55_13 z x w y))  -- [(1).✱13·16] [✱55·13] (3)
  qandI (qandI (qiffTrans h1 h3) (qiffTrans (qiffSymm h3) h2)) (qiffSymm h2)       -- (1).(2).(3)

/-- Two couples whose letters are given outright. -/
theorem qcouple2 [Reducibility S] {x : Sym V k} {y : Sym V l} {z : Sym V m} {w : Sym V n} (hx : QThm S (symGiven x))
    (hy : QThm S (symGiven y)) (hz : QThm S (symGiven z)) (hw : QThm S (symGiven w))
    {G : Sym V (.rel k l) → Sym V (.rel m n) → QF V} (h1 : ∀ Q, Kind.Ext S (Arg.el (.rel k l)) fun P => G P Q)
    (h2 : ∀ P, Kind.Ext S (Arg.el (.rel m n)) (G P)) :
    QThm S (iff (symCouple x y fun P => symCouple z w (G P)) (G (symPair x y) (symPair z w))) :=
  QThm.mp hx (qcouple2Under (QL.t2_08 _) (qput hy) (qput hz) (qput hw) h1 h2)
/-- ✱55·32 for the relations: they have no pair in common if and only if x ≠ z or y ≠ w. -/
theorem qpairsApart [Reducibility S] {x : Sym V k} {y : Sym V l} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
    (z : Sym V k) (w : Sym V l) :
    QThm S (iff (symPair x y ∩̇ₖ symPair z w =ₖ Λ̇ₖ) (.or (x ≠ₖ z) (y ≠ₖ w))) :=
  qiffTrans (qiffSymm (qsym25_51 (qgivenRInter _ _))) (qiffTrans (qiffNeg (qiffTrans
    (QThm.mp hx (qpairMeet (QL.t2_08 _) (qput hy) (symPair z w)))                  -- ✱55·3
    (qpairAt x z y w))) (QL.t4_51 _ _))                                           -- [✱55·13] (1).Transp
/-- ✱55·32 `⊢ :. x ↓ y ∩̇ z ↓ w = Λ̇ . ≡ : x ≠ z . ∨ . y ≠ w`. PM's Dem., line by line (`qpairsApart`), with ✱25·51
    and ✱4·51 for "Transp". The four letters have the premise that some φ! gives them, for the implication from right
    to left (`not_qthm_star55_32_without_given_x`, `not_qthm_star55_32_without_given_y`,
    `not_qthm_star55_32_without_given_z`, `not_qthm_star55_32_without_given_w`). -/
theorem q55_32 [Reducibility S] {x z : Sym V k} {y w : Sym V l} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
    (hz : QThm S (symGiven z)) (hw : QThm S (symGiven w)) :
    QThm S (iff (symCouple x y fun P => symCouple z w fun Q => P ∩̇ₖ Q =ₖ Λ̇ₖ) (.or (x ≠ₖ z) (y ≠ₖ w))) :=
  have e := Kind.ext_eqL (Arg.isKind (S := S) (.rel k l)) Λ̇ₖ
  qiffTrans (qcouple2 hx hy hz hw (G := fun P Q => P ∩̇ₖ Q =ₖ Λ̇ₖ) (fun Q => (qmapRInterL Q).ext e)
    fun P => (qmapRInterR P).ext e) (qpairsApart hx hy z w)
/-- ✱55·33 `⊢ : xRy . ≡ . x ↓ y ∩̇ R = x ↓ y` [✱55·3 . ✱23·621] Nothing is asked of the letters. -/
theorem q55_33 [Reducibility S] (x : Sym V k) (y : Sym V l) (R : Sym V (.rel k l)) :
    QThm S (iff (symHolds x R y) (symCouple x y fun P => symCouple x y fun Q => P ∩̇ₖ R =ₖ Q)) :=
  have hR := Arg.isKind (S := S) (.rel k l)
  qcoupleIff2 (G := fun P Q => P ∩̇ₖ R =ₖ Q) (fun Q => (qmapRInterL R).ext (Kind.ext_eqL hR Q)) (fun _ => Kind.ext_eqR hR _)
    (qholdsGiven x R y) (qimpIffTrans (qimpIffSymm (qpairSub (QL.t3_26 _ _) (QL.t3_27 _ _) R))  -- ✱55·3
      (qsym23_621 R (qput (qgivenPair x y))))                                     -- ✱23·621

/-- ✱55·34 for the relation, if H implies that predicative functions give R, x and y. PM's Dem., line by line. -/
theorem qpairNonempty [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {x : Sym V k} {y : Sym V l}
    (hR : QThm S (imp H (symGiven R))) (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (iff (QF.and (∃̇!ₖ R) (R ⪽ₖ symPair x y)) (R =ₖ symPair x y))) :=
  calc QF.and (∃̇!ₖ R) (R ⪽ₖ symPair x y)
      ≡ QF.and (∃̇!ₖ R) (symAll fun z => symAll fun w => imp (symHolds z R w) (QF.and (z =ₖ x) (w =ₖ y))) :=
        qandCongrR _ (q10_11_271 fun _ => q10_11_271 fun _ => QThm.mp (qpairAt _ x _ y) (QL.t4_85 _ _ _))  -- ✱55·13
    _ ≡[H] symAll (fun z => symAll fun w => iff (symHolds z R w) (QF.and (z =ₖ x) (w =ₖ y))) :=
        qimpIffSymm (qsym14_123Under R hx hy)                                     -- [✱14·123]
    _ ≡ symAll (fun z => symAll fun w => iff (symHolds z R w) (symHolds z (symPair x y) w)) := q10_11_271 fun _ =>
        q10_11_271 fun _ => qiffIffCongr (QL.t4_2 _) (qiffSymm (qpairAt _ x _ y))   -- [✱55·13]
    _ ≡[H] (R =ₖ symPair x y) := qimpIffSymm (qmembersRUnder hR (qput (qgivenPair x y)))
/-- ✱55·34 `⊢ : ∃̇!R . R ⪽ x ↓ y . ≡ . R = x ↓ y`. PM's Dem., line by line, for the relation (`qpairNonempty`).
    Nothing is asked of the letters: each member asserts that some φ! gives them. -/
theorem q55_34 [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    QThm S (iff (QF.and (∃̇!ₖ R) (symCouple x y fun P => R ⪽ₖ P)) (symCouple x y fun P => R =ₖ P)) :=
  let H : QF V := QF.and (symGiven R) (QF.and (symGiven x) (symGiven y))
  have hx : QThm S (imp H (symGiven x)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
  have hy : QThm S (imp H (symGiven y)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
  qiffOfBoth (r := H) (qandMono (qnonemptyRGiven R) (qcoupleGiven x y _)) (qeqCoupleGiven R x y)
    (qimpIffTrans (Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (qcoupleUnder hx hy (qextRSubR R)))
      (qimpIffTrans (qpairNonempty (QL.t3_26 _ _) hx hy) (qimpIffSymm (qeqCoupleUnder R hx hy))))
/-- ✱55·341 for the relation, at R, x and y that predicative functions give. PM's Dem., line by line. -/
theorem qsubPair [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) {x : Sym V k} {y : Sym V l}
    (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (iff (R ⪽ₖ symPair x y) (.or (R =ₖ Λ̇ₖ) (R =ₖ symPair x y))) :=
  let P : QF V := R ⪽ₖ symPair x y
  calc P
      ≡ .or (QF.and P (R =ₖ Λ̇ₖ)) (QF.and P (R ≠ₖ Λ̇ₖ)) := QL.t4_42 _ _              -- ✱4·42
    _ ≡ .or (QF.and P (R =ₖ Λ̇ₖ)) (QF.and P (∃̇!ₖ R)) := qorIffCongr (QL.t4_2 _) (qandCongrR _
        (qiffSymm (QThm.mp hR (qsym25_54Under (QL.t2_08 _)))))                     -- [✱25·54]
    _ ≡ .or (QF.and P (R =ₖ Λ̇ₖ)) (R =ₖ symPair x y) := qorIffCongr (QL.t4_2 _) (qiffTrans (QL.t4_3 _ _)
        (QThm.mp hR (qpairNonempty (QL.t2_08 _) (qput hx) (qput hy))))             -- [✱55·34]
    _ ≡ .or (R =ₖ Λ̇ₖ) (R =ₖ symPair x y) := qorIffCongr (qiffTrans (QL.t4_3 _ _) (qiffSymm (QThm.mp
        (qmprIff (qput (qsym25_12 _)) (qextRSubL (symPair x y) R Λ̇ₖ)) (qiffMp (QL.t4_71 _ _))))) (QL.t4_2 _)  -- [✱25·12]
/-- ✱55·341 `⊢ :. R ⪽ x ↓ y . ≡ : R = Λ̇ . ∨ . R = x ↓ y`. PM's Dem., line by line, for the relation (`qsubPair`); its
    second line has Λ for Λ̇ in the print. R has the premise that some φ! gives it, for the implication from left to
    right, and x and y for the one from right to left (`not_qthm_star55_341_without_given_R`,
    `not_qthm_star55_341_without_given_x`, `not_qthm_star55_341_without_given_y`). -/
theorem q55_341 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) {x : Sym V k} {y : Sym V l}
    (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (iff (symCouple x y fun P => R ⪽ₖ P) (.or (R =ₖ Λ̇ₖ) (symCouple x y fun P => R =ₖ P))) :=
  qiffTrans (qcouple hx hy (qextRSubR R)) (qiffTrans (qsubPair hR hx hy) (qorIffCongr (QL.t4_2 _)
    (qiffSymm (qcouple hx hy (Kind.ext_eqR (Arg.isKind (.rel k l)) R)))))
/-- P = P' gives U ∸ P = U ∸ P'. -/
theorem qmapRDiffR [Reducibility S] (U : Sym V (.rel k l)) : KMap S fun P : Sym V (.rel k l) => U ∩̇ₖ ∸ₖP :=
  KMap.comp (qmapRInterR U) qsym23_83
/-- ✱55·35 `⊢ : R ∩̇ x ↓ y = Λ̇ . R ⊍ x ↓ y = S . ≡ . xSy . R = S ∸ x ↓ y`. PM's Dem., line by line. PM's S is `T`.
    The print has "= Λ" in the statement, where the Dem. has Λ̇, which is followed here. R has the premise that some
    φ! gives it, for the implication from left to right (`not_qthm_star55_35_without_given`). Nothing is asked of x, y
    and S. -/
theorem q55_35 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (x : Sym V k) (y : Sym V l)
    (T : Sym V (.rel k l)) :
    QThm S (iff (QF.and (symCouple x y fun P => R ∩̇ₖ P =ₖ Λ̇ₖ) (symCouple x y fun P => R ⊍ₖ P =ₖ T))
      (QF.and (symHolds x T y) (symCouple x y fun P => R =ₖ T ∩̇ₖ ∸ₖP))) :=
  let H : QF V := QF.and (symGiven T) (QF.and (symGiven x) (symGiven y))
  have hK := Arg.isKind (S := S) (.rel k l)
  have hx : QThm S (imp H (symGiven x)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
  have hy : QThm S (imp H (symGiven y)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
  qiffOfBoth (r := H) (qsyl (QL.t3_27 _ _) (qcomp (qcoupleOut fun P => qeqGivenR (R ⊍ₖ P) T) (qcoupleGiven x y _)))
    (qsyl (QL.t3_26 _ _) (qholdsGivenAll x T y))
    (qimpIffTrans (Kind.qimpAndIffCongr (qcoupleUnder hx hy ((qmapRInterR R).ext (Kind.ext_eqL hK Λ̇ₖ)))
        (qcoupleUnder hx hy ((qmapRUnionR R).ext (Kind.ext_eqL hK T))))
      (qimpIffTrans (qsym25_47 (symPair x y) (qput hR) (QL.t3_26 _ _))             -- ✱25·47
        (Kind.qimpAndIffCongr (qpairSub hx hy T)                                   -- [✱55·3]
          (qimpIffSymm (qcoupleUnder hx hy ((qmapRDiffR T).ext (Kind.ext_eqR hK R)))))))
/-- (R ∸ P) ⊍ P = P ⊍ R (✱23·91). -/
theorem qtakePutR [Reducibility S] (R P : Sym V (.rel k l)) : QThm S ((R ∩̇ₖ ∸ₖP) ⊍ₖ P =ₖ P ⊍ₖ R) :=
  qsymEqTrans (qsym23_57 _ _) (qsymEqSymm (qsym23_91 P R))
/-- ✱55·36 for the relation: `xRy . ≡ . {R ∸ x ↓ y} ⊍ x ↓ y = R`, if H implies that predicative functions give R, x and
    y. -/
theorem qpairPut [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {x : Sym V k} {y : Sym V l}
    (hR : QThm S (imp H (symGiven R))) (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (iff (symHolds x R y) ((R ∩̇ₖ ∸ₖ(symPair x y)) ⊍ₖ symPair x y =ₖ R))) :=
  calc symHolds x R y
      ≡[H] (symPair x y ⪽ₖ R) := qimpIffSymm (qpairSub hx hy R)                    -- ✱55·3
    _ ≡[H] (symPair x y ⊍ₖ R =ₖ R) := qsym23_62 _ hR                               -- [✱23·62]
    _ ≡ ((R ∩̇ₖ ∸ₖ(symPair x y)) ⊍ₖ symPair x y =ₖ R) :=
        qiffSymm (QThm.mp (qtakePutR R _) ((Arg.isKind (.rel k l)).congrL _ _ R))   -- [✱23·91]
/-- ✱55·36 `⊢ : xRy . ≡ . (R ∸ x ↓ y) ⊍ x ↓ y = R`. PM's Dem., line by line, for the relation (`qpairPut`). Nothing is
    asked of the letters. -/
theorem q55_36 [Reducibility S] (x : Sym V k) (y : Sym V l) (R : Sym V (.rel k l)) :
    QThm S (iff (symHolds x R y) (symCouple x y fun P => symCouple x y fun Q => (R ∩̇ₖ ∸ₖP) ⊍ₖ Q =ₖ R)) :=
  let H : QF V := QF.and (symGiven R) (QF.and (symGiven x) (symGiven y))
  have e := Kind.ext_eqL (Arg.isKind (S := S) (.rel k l)) R
  have hx : QThm S (imp H (symGiven x)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
  have hy : QThm S (imp H (symGiven y)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
  qiffOfBoth (r := H) (qholdsGivenAll x R y)
    (qcomp (qcoupleOut fun _ => qcoupleOut fun _ => qeqGivenR _ R) (qcoupleGiven x y _))
    (qimpIffTrans (qpairPut (QL.t3_26 _ _) hx hy) (qimpIffSymm (qcouple2Under hx hy hx hy
      (G := fun P Q => (R ∩̇ₖ ∸ₖP) ⊍ₖ Q =ₖ R) (fun Q => (KMap.comp (qmapRUnionL Q) (qmapRDiffR R)).ext e)
      fun _ => (qmapRUnionR _).ext e)))
/-- ✱55·37 `⊢ : x ∈ α . y ∈ β . ≡ . x ↓ y ⪽ α ↑ β`. PM's Dem., line by line. Nothing is asked of the letters. -/
theorem q55_37 [Reducibility S] (x : Sym V k) (y : Sym V l) (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (iff (QF.and (x ∈ₖ α) (y ∈ₖ β)) (symCouple x y fun P => P ⪽ₖ α ⇡ₖ β)) :=
  qiffTrans (qiffSymm (qsym35_103 α β x y)) (QThm.mp (q55_3 x y (α ⇡ₖ β)) (QL.t3_26 _ _))  -- ✱35·103 [✱55·3]

/-! ## ✱55·4 to ✱55·51 -/

/-- a{ŷ(y = x) ↑ ẑ(z = y) ⊍ …}b, ✱55·4 for the relations and any letters. -/
theorem qpairsAt [Reducibility S] (a x z : Sym V k) (b y w : Sym V l) :
    QThm S (iff (symHolds a (symPair x y ⊍ₖ symPair z w) b)
      (.or (QF.and (a =ₖ x) (b =ₖ y)) (QF.and (a =ₖ z) (b =ₖ w)))) :=
  qiffTrans (qsym23_34 _ _ a b) (qorIffCongr (qpairAt a x b y) (qpairAt a z b w))   -- ✱55·13.✱23·34
/-- ✱55·4 `⊢ :. a{x ↓ y ⊍ z ↓ w}b . ≡ : a = x . b = y . ∨ . a = z . b = w` [✱55·13 . ✱23·34] The hint, for the
    relations (`qpairsAt`). x, y, z and w have the premise that some φ! gives them, for the implication from right to
    left: either term of the sum on the right leaves two of them unmentioned (`not_qthm_star55_4_without_given_x`,
    `not_qthm_star55_4_without_given_y`, `not_qthm_star55_4_without_given_z`, `not_qthm_star55_4_without_given_w`).
    Nothing is asked of a and b. -/
theorem q55_4 [Reducibility S] (a : Sym V k) (b : Sym V l) {x z : Sym V k} {y w : Sym V l} (hx : QThm S (symGiven x))
    (hy : QThm S (symGiven y)) (hz : QThm S (symGiven z)) (hw : QThm S (symGiven w)) :
    QThm S (iff (symCouple x y fun P => symCouple z w fun Q => symHolds a (P ⊍ₖ Q) b)
      (.or (QF.and (a =ₖ x) (b =ₖ y)) (QF.and (a =ₖ z) (b =ₖ w)))) :=
  qiffTrans (qcouple2 hx hy hz hw (G := fun P Q => symHolds a (P ⊍ₖ Q) b)
    (fun Q => (qmapRUnionL Q).ext (qextHoldsAny a b)) fun P => (qmapRUnionR P).ext (qextHoldsAny a b))
    (qpairsAt a x z b y w)

section Sum
variable {x z : Sym V k} {y w : Sym V l}
/-- R = x ↓ y ⊍ z ↓ w asserts that predicative functions give x, y, z and w, -/
theorem qeqSumGiven [Reducibility S] (R : Sym V (.rel k l)) (x z : Sym V k) (y w : Sym V l) :
    QThm S (imp (symCouple x y fun P => symCouple z w fun Q => R =ₖ P ⊍ₖ Q)
      (QF.and (QF.and (symGiven x) (symGiven y)) (QF.and (symGiven z) (symGiven w)))) := qcouple2Given x y z w _
/-- and gives aRb . ≡ : a = x . b = y . ∨ . a = z . b = w (✱55·4). -/
theorem qsumAt [Reducibility S] (R : Sym V (.rel k l)) (x z : Sym V k) (y w : Sym V l) (a : Sym V k) (b : Sym V l) :
    QThm S (imp (symCouple x y fun P => symCouple z w fun Q => R =ₖ P ⊍ₖ Q)
      (iff (symHolds a R b) (.or (QF.and (a =ₖ x) (b =ₖ y)) (QF.and (a =ₖ z) (b =ₖ w))))) :=
  have e := Kind.ext_eqR (Arg.isKind (S := S) (.rel k l)) R
  have g := QL.t2_08 (S := S) (QF.and (QF.and (symGiven x) (symGiven y)) (QF.and (symGiven z) (symGiven w)))
  have g1 := qsyl g (QL.t3_26 _ _)
  have g2 := qsyl g (QL.t3_27 _ _)
  qimpIffTransR (qsyl (qimpOfUnder (qeqSumGiven R x z y w) (qcouple2Under (qsyl g1 (QL.t3_26 _ _))
      (qsyl g1 (QL.t3_27 _ _)) (qsyl g2 (QL.t3_26 _ _)) (qsyl g2 (QL.t3_27 _ _)) (G := fun P Q => R =ₖ P ⊍ₖ Q)
        (fun Q => (qmapRUnionL Q).ext e) fun P => (qmapRUnionR P).ext e)) (qextHoldsAny a b _ _)) (qpairsAt a x z b y w)
end Sum
/-- ✱55·41 `⊢ :: R = x ↓ y ⊍ z ↓ w . ⊃ :. aRb . ⊃_{a,b} . φ(a, b) : ≡ . φ(x, y) . φ(z, w)`. PM's Dem., line by line;
    ✱13·21 is `qsym13_21Under`. PM's φ is `ψ`. φ has the premise `PairExt`, which PM does not print, at x and y and at
    z and w: if a = x and b = y, then φ(a, b) . ≡ . φ(x, y) (`not_qthm_star55_41_without_ext_first`,
    `not_qthm_star55_41_without_ext_second`). Here a and b are values of the apparent variables, `Arg.app k ξ`
    and `Arg.app l η`. The half from right to left is what the proposition itself gives, if it holds for every R with x
    and y for z and w, and predicative functions give x and y (`check_star55_41_needed`). That half is enough where x,
    y, z and w are themselves φ!'s (`check_star55_41_half`), and not at every letter that a φ! gives
    (`not_qthm_star55_41_with_half`). Nothing is asked of the letters, since R = x ↓ y ⊍ z ↓ w asserts that some φ!
    gives them. -/
theorem q55_41 [Reducibility S] (R : Sym V (.rel k l)) {x z : Sym V k} {y w : Sym V l} {ψ : Sym V k → Sym V l → QF V}
    (h1 : PairExt S ψ x y) (h2 : PairExt S ψ z w) :
    QThm S (imp (symCouple x y fun P => symCouple z w fun Q => R =ₖ P ⊍ₖ Q)
      (iff (symAll fun a => symAll fun b => imp (symHolds a R b) (ψ a b)) (QF.and (ψ x y) (ψ z w)))) :=
  let H : QF V := symCouple x y fun P => symCouple z w fun Q => R =ₖ P ⊍ₖ Q
  have g := qeqSumGiven (S := S) R x z y w
  have g1 := qsyl g (QL.t3_26 _ _)
  have g2 := qsyl g (QL.t3_27 _ _)
  calc symAll (fun a => symAll fun b => imp (symHolds a R b) (ψ a b))
      ≡[H] symAll (fun a => symAll fun b => imp (.or (QF.and (a =ₖ x) (b =ₖ y)) (QF.and (a =ₖ z) (b =ₖ w))) (ψ a b)) :=
        Kind.qimpAll fun _ => Kind.qimpAll fun _ => qsyl (qsumAt R x z y w _ _) (QL.t4_84 _ _ _)  -- ✱55·4
    _ ≡ symAll (fun a => symAll fun b => QF.and (imp (QF.and (a =ₖ x) (b =ₖ y)) (ψ a b))
          (imp (QF.and (a =ₖ z) (b =ₖ w)) (ψ a b))) :=
        q10_11_271 fun _ => q10_11_271 fun _ => qiffSymm (QL.t4_77 _ _ _)          -- [✱4·77]
    _ ≡ QF.and (symAll fun a => symAll fun b => imp (QF.and (a =ₖ x) (b =ₖ y)) (ψ a b))
          (symAll fun a => symAll fun b => imp (QF.and (a =ₖ z) (b =ₖ w)) (ψ a b)) := qiffSymm (q11_31 _ _)  -- [✱11·31]
    _ ≡[H] QF.and (ψ x y) (ψ z w) := Kind.qimpAndIffCongr
        (qsym13_21Under h1 (qsyl g1 (QL.t3_26 _ _)) (qsyl g1 (QL.t3_27 _ _)))
        (qsym13_21Under h2 (qsyl g2 (QL.t3_26 _ _)) (qsyl g2 (QL.t3_27 _ _)))      -- [✱13·21]
/-- ✱55·42 `⊢ :: R = x ↓ y ⊍ z ↓ w . ⊃ :. (∃a, b) . aRb . φ(a, b) . ≡ : φ(x, y) . ∨ . φ(z, w)`. PM's Dem., line by line;
    ✱13·22 is `qsym13_22Under`. In its line [✱4·4] the print has ":" after "(∃a, b)", where ":." is wanted, and is false
    by the strict rule for dots (`check_star55_42_line_of_star4_4`). PM's φ is `ψ`. φ has the premise of ✱55·41
    (`not_qthm_star55_42_without_ext_first`, `not_qthm_star55_42_without_ext_second`);
    the half from left to right is what this proposition gives, if it holds for every R with x and y for z and w, and
    predicative functions give x and y (`check_star55_42_needed`). Nothing is asked of the letters. -/
theorem q55_42 [Reducibility S] (R : Sym V (.rel k l)) {x z : Sym V k} {y w : Sym V l} {ψ : Sym V k → Sym V l → QF V}
    (h1 : PairExt S ψ x y) (h2 : PairExt S ψ z w) :
    QThm S (imp (symCouple x y fun P => symCouple z w fun Q => R =ₖ P ⊍ₖ Q)
      (iff (symEx fun a => symEx fun b => QF.and (symHolds a R b) (ψ a b)) (.or (ψ x y) (ψ z w)))) :=
  let H : QF V := symCouple x y fun P => symCouple z w fun Q => R =ₖ P ⊍ₖ Q
  have g := qeqSumGiven (S := S) R x z y w
  have g1 := qsyl g (QL.t3_26 _ _)
  have g2 := qsyl g (QL.t3_27 _ _)
  calc symEx (fun a => symEx fun b => QF.and (symHolds a R b) (ψ a b))
      ≡[H] symEx (fun a => symEx fun b => QF.and (.or (QF.and (a =ₖ x) (b =ₖ y)) (QF.and (a =ₖ z) (b =ₖ w))) (ψ a b)) :=
        Kind.qimpEx fun _ => Kind.qimpEx fun _ => qsyl (qsumAt R x z y w _ _) (QL.t4_36 _ _ _)  -- ✱55·4
    _ ≡ symEx (fun a => symEx fun b => .or (QF.and (QF.and (a =ₖ x) (b =ₖ y)) (ψ a b))
          (QF.and (QF.and (a =ₖ z) (b =ₖ w)) (ψ a b))) :=
        q10_11_281 fun _ => q10_11_281 fun _ => qandOrL _ _ _                      -- [✱4·4]
    _ ≡ .or (symEx fun a => symEx fun b => QF.and (QF.and (a =ₖ x) (b =ₖ y)) (ψ a b))
          (symEx fun a => symEx fun b => QF.and (QF.and (a =ₖ z) (b =ₖ w)) (ψ a b)) := qiffSymm (q11_41 _ _)  -- [✱11·41]
    _ ≡[H] .or (ψ x y) (ψ z w) := qorUnder
        (qsym13_22Under h1 (qsyl g1 (QL.t3_26 _ _)) (qsyl g1 (QL.t3_27 _ _)))
        (qsym13_22Under h2 (qsyl g2 (QL.t3_26 _ _)) (qsyl g2 (QL.t3_27 _ _)))      -- [✱13·22]

/-- XPY . ⊃ : P = Q . ⊃ . XQY -/
theorem qswapEq [Reducibility S] (P Q : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (symHolds x P y) (imp (P =ₖ Q) (symHolds x Q y))) :=
  QThm.mp (qsyl (qextHoldsAny x y P Q) (QL.t3_26 _ _)) (QL.t2_04 _ _ _)

section Sums
variable {H : QF V} {x z a c : Sym V k} {y w b d : Sym V l}
/-- x ↓ y ⊍ z ↓ w = a ↓ b ⊍ c ↓ d asserts that predicative functions give the eight letters, -/
theorem qsumsGiven [Reducibility S] (x z a c : Sym V k) (y w b d : Sym V l) :
    QThm S (imp (symCouple x y fun P => symCouple z w fun Q => symCouple a b fun P' => symCouple c d fun Q' =>
        P ⊍ₖ Q =ₖ P' ⊍ₖ Q')
      (QF.and (QF.and (QF.and (symGiven x) (symGiven y)) (QF.and (symGiven z) (symGiven w)))
        (QF.and (QF.and (symGiven a) (symGiven b)) (QF.and (symGiven c) (symGiven d))))) :=
  qcomp (qcouple2Given x y z w _) (qcoupleOut fun _ => qcoupleOut fun _ => qcouple2Given a b c d _)
/-- and it is the identity of the sums of the relations, under H, if H implies that. -/
theorem qsumsUnder [Reducibility S] (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y)))
    (hz : QThm S (imp H (symGiven z))) (hw : QThm S (imp H (symGiven w))) (ha : QThm S (imp H (symGiven a)))
    (hb : QThm S (imp H (symGiven b))) (hc : QThm S (imp H (symGiven c))) (hd : QThm S (imp H (symGiven d))) :
    QThm S (imp H (iff (symCouple x y fun P => symCouple z w fun Q => symCouple a b fun P' => symCouple c d fun Q' =>
        P ⊍ₖ Q =ₖ P' ⊍ₖ Q') (symPair x y ⊍ₖ symPair z w =ₖ symPair a b ⊍ₖ symPair c d))) :=
  have hR := Arg.isKind (S := S) (.rel k l)
  qimpIffTrans (qcouple2Under hx hy hz hw
      (G := fun P Q => symCouple a b fun P' => symCouple c d fun Q' => P ⊍ₖ Q =ₖ P' ⊍ₖ Q')
      (fun Q => qextCouple fun _ => qextCouple fun _ => (qmapRUnionL Q).ext (Kind.ext_eqL hR _))
      fun P => qextCouple fun _ => qextCouple fun _ => (qmapRUnionR P).ext (Kind.ext_eqL hR _))
    (qcouple2Under ha hb hc hd (G := fun P' Q' => symPair x y ⊍ₖ symPair z w =ₖ P' ⊍ₖ Q')
      (fun Q => (qmapRUnionL Q).ext (Kind.ext_eqR hR _)) fun P => (qmapRUnionR P).ext (Kind.ext_eqR hR _))
/-- A pair of the first sum is a pair of the second: x ↓ y ⊍ z ↓ w = a ↓ b ⊍ c ↓ d gives x = a . y = b . ∨ . x = c . y =
    d, for the relations, if H implies that predicative functions give x and y. -/
theorem qsumsFirst [Reducibility S] (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (imp (symPair x y ⊍ₖ symPair z w =ₖ symPair a b ⊍ₖ symPair c d)
      (.or (QF.and (x =ₖ a) (y =ₖ b)) (QF.and (x =ₖ c) (y =ₖ d))))) :=
  have t : QThm S (imp H (symHolds x (symPair x y ⊍ₖ symPair z w) y)) :=
    qsyl (qsyl (qcomp (qreflUnder hx) (qreflUnder hy)) (QL.t2_2 _ _)) (qiffMpr (qpairsAt x x z y y w))  -- ✱13·15
  qimpImpTransR (qsyl t (qswapEq _ _ x y)) (qiffMp (qpairsAt x a c y b d))         -- ✱55·4, at x and y
end Sums
/-- `p ∨ r . q ∨ r . ⊃ . r`, if `p . q ⊃ r` (✱4·41) -/
theorem qjoinOr {p q r : QF V} (h : QThm S (imp (QF.and p q) r)) : QThm S (imp (QF.and (.or p r) (.or q r)) r) :=
  qsyl (qandMono (qiffMp (QL.t4_31 _ _)) (qiffMp (QL.t4_31 _ _))) (qsyl (qiffMpr (QL.t4_41 r p q))
    (QThm.mp (qandI (QL.t2_08 _) h) (QL.t3_44 _ _ _)))
/-- PM's Dem. of ✱55·43, lines (1) to (3), for the relations, if H implies that predicative functions give z, w, c and
    d. -/
theorem qsumsSame [Reducibility S] {H : QF V} (x : Sym V k) (y : Sym V l) {z c : Sym V k} {w d : Sym V l}
    (hz : QThm S (imp H (symGiven z))) (hw : QThm S (imp H (symGiven w))) (hc : QThm S (imp H (symGiven c)))
    (hd : QThm S (imp H (symGiven d))) :
    QThm S (imp H (iff (symPair x y ⊍ₖ symPair z w =ₖ symPair x y ⊍ₖ symPair c d) (QF.and (z =ₖ c) (w =ₖ d)))) :=
  let E : QF V := symPair x y ⊍ₖ symPair z w =ₖ symPair x y ⊍ₖ symPair c d
  have h1 : QThm S (imp (QF.and (z =ₖ c) (w =ₖ d)) E) := qsyl (qeqTransUnder (qsyl (QL.t3_26 _ _) (qmapPairL w z c))
    (qsyl (QL.t3_27 _ _) (qmapPairR c w d))) (qmapRUnionR _ _ _)                   -- ✱55·202 [✱23·551] (1)
  have m : ∀ {u : Sym V k} {v : Sym V l}, QThm S (imp H (symGiven u)) → QThm S (imp H (symGiven v)) →
      QThm S (imp H (symHolds u (symPair x y ⊍ₖ symPair u v) v)) := fun {u v} gu gv => qsyl (qsyl (qcomp (qreflUnder gu)
    (qreflUnder gv)) (QThm.add _ _)) (qiffMpr (qpairsAt u x u v y v))
  have a : QThm S (imp H (imp E (.or (QF.and (z =ₖ x) (w =ₖ y)) (QF.and (z =ₖ c) (w =ₖ d))))) :=
    qimpImpTransR (qsyl (m hz hw) (qswapEq _ _ z w)) (qiffMp (qpairsAt z x c w y d))  -- ✱23·58 [✱55·3·13.✱23·34]
  have b : QThm S (imp H (imp E (.or (QF.and (c =ₖ x) (d =ₖ y)) (QF.and (z =ₖ c) (w =ₖ d))))) :=
    qimpImpTrans (qput ((Arg.isKind (.rel k l)).symm _ _)) (qimpImpTransR (qsyl (m hc hd) (qswapEq _ _ c d))
      (qsyl (qiffMp (qpairsAt c x z d y w)) (qiffMp (qorIffCongr (QL.t4_2 _)
        (qandIffCongr (qsym13_16 c z) (qsym13_16 d w))))))                        -- [✱13·16]
  have j : QThm S (imp (QF.and (QF.and (z =ₖ x) (w =ₖ y)) (QF.and (c =ₖ x) (d =ₖ y))) (QF.and (z =ₖ c) (w =ₖ d))) :=
    qsyl (qiffMp (qandCross _ _ _ _)) (qandMono
      (qsyl (qandMono (QL.t2_08 _) ((Arg.isKind k).symm c x)) ((Arg.isKind k).trans z x c))
      (qsyl (qandMono (QL.t2_08 _) ((Arg.isKind l).symm d y)) ((Arg.isKind l).trans w y d)))  -- ✱13·172
  qiffUnder (qimpImpTransR (qsyl (qcomp a b) (QL.t3_43 _ _ _)) (qjoinOr j)) (qput h1)  -- [✱4·41] [✱13·172] (2) (1).(2)
/-- ✱55·43 `⊢ : x ↓ y ⊍ z ↓ w = x ↓ y ⊍ c ↓ d . ≡ . z = c . w = d . ≡ . z ↓ w = c ↓ d`. PM's Dem. for (1), (3) and the
    end. For line (2), `qsumsSame` takes the pairs of one sum to the other by the identity of the sums (`qswapEq`), and
    reads them by ✱55·4 (`qpairsAt`). PM has the two inclusions and ✱55·3·13 for this. The chain is the product of its
    two links. x and y have the premise of ✱55·1, for the implication from right to left
    (`not_qthm_star55_43_without_given_x`, `not_qthm_star55_43_without_given_y`). Nothing is asked of z, w, c and d. -/
theorem q55_43 [Reducibility S] {x : Sym V k} {y : Sym V l} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
    (z c : Sym V k) (w d : Sym V l) :
    QThm S (QF.and
      (iff (symCouple x y fun P => symCouple z w fun Q => symCouple x y fun P' => symCouple c d fun Q' =>
        P ⊍ₖ Q =ₖ P' ⊍ₖ Q') (QF.and (z =ₖ c) (w =ₖ d)))
      (iff (QF.and (z =ₖ c) (w =ₖ d)) (symCouple z w fun P => symCouple c d fun Q => P =ₖ Q))) :=
  let H : QF V := QF.and (QF.and (symGiven z) (symGiven w)) (QF.and (symGiven c) (symGiven d))
  have hz : QThm S (imp H (symGiven z)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have hw : QThm S (imp H (symGiven w)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have hc : QThm S (imp H (symGiven c)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
  have hd : QThm S (imp H (symGiven d)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
  qandI (qiffOfBoth (r := H) (qsyl (qsumsGiven x z x c y w y d) (qandMono (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qcomp (qandMono (qeqGivenL _ _) (qeqGivenL _ _)) (qandMono (qeqGivenR _ _) (qeqGivenR _ _)))
      (qimpIffTrans (qsumsUnder (qput hx) (qput hy) hz hw (qput hx) (qput hy) hc hd) (qsumsSame x y hz hw hc hd)))
    (qiffSymm (qcoupleEq z c w d))                                                -- (3).✱55·202

/-- PM's Dem. of ✱55·431 for the relations, if H implies that predicative functions give the eight letters. -/
theorem qsumsCases [Reducibility S] {H : QF V} {x z a c : Sym V k} {y w b d : Sym V l}
    (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y))) (hz : QThm S (imp H (symGiven z)))
    (hw : QThm S (imp H (symGiven w))) (ha : QThm S (imp H (symGiven a))) (hb : QThm S (imp H (symGiven b)))
    (hc : QThm S (imp H (symGiven c))) (hd : QThm S (imp H (symGiven d))) :
    QThm S (imp H (iff (symPair x y ⊍ₖ symPair z w =ₖ symPair a b ⊍ₖ symPair c d)
      (.or (QF.and (QF.and (x =ₖ a) (y =ₖ b)) (QF.and (z =ₖ c) (w =ₖ d)))
        (QF.and (QF.and (x =ₖ c) (y =ₖ d)) (QF.and (z =ₖ a) (w =ₖ b)))))) :=
  have hR := Arg.isKind (S := S) (.rel k l)
  let E : QF V := symPair x y ⊍ₖ symPair z w =ₖ symPair a b ⊍ₖ symPair c d
  have u : ∀ {u u' v v'}, QThm S (imp (QF.and (u =ₖ u') (v =ₖ v')) (symPair (k := k) (l := l) u v =ₖ symPair u' v')) :=
    fun {_ _ _ _} => qeqTransUnder (qsyl (QL.t3_26 _ _) (qmapPairL _ _ _)) (qsyl (QL.t3_27 _ _) (qmapPairR _ _ _))
  have t : ∀ {p q : QF V} {u : Sym V k} {v : Sym V l} {B : Sym V (.rel k l)}, QThm S (imp p (symPair x y =ₖ symPair u v)) →
      QThm S (imp E (symPair x y ⊍ₖ symPair z w =ₖ symPair u v ⊍ₖ B)) →
      QThm S (imp H (iff (symPair u v ⊍ₖ symPair z w =ₖ symPair u v ⊍ₖ B) q)) →
      QThm S (imp (QF.and H E) (imp p (QF.and p q))) := fun h e i =>
    QThm.mp (qcomp (QL.t3_27 _ _) (qmpIff (qeqTransUnder (qsyl (qsyl (QL.t3_27 _ _) h) (qsyl (qmapRUnionL _ _ _)
      (hR.symm _ _))) (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) e)) (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) i)))
      (QL.t3_3 _ _ _)
  have c1 : QThm S (imp (QF.and H E) (.or (QF.and (x =ₖ a) (y =ₖ b)) (QF.and (x =ₖ c) (y =ₖ d)))) :=
    QThm.mp (qsumsFirst hx hy) (QL.t3_31 _ _ _)                                    -- (1)
  have c3 := t (B := symPair c d) (u (u := x) (u' := a) (v := y) (v' := b)) (QL.t2_08 _) (qsumsSame a b hz hw hc hd)
                                                                                  -- ✱55·43 [✱13·171] (2).✱4·7 (3)
  have c4 := t (B := symPair a b) (u (u := x) (u' := c) (v := y) (v' := d))
    (qeqTransUnder (QL.t2_08 _) (qput (qsym23_57 _ _))) (qsumsSame c d hz hw ha hb)  -- Similarly (4)
  have r : QThm S (imp (QF.and (QF.and (x =ₖ a) (y =ₖ b)) (QF.and (z =ₖ c) (w =ₖ d))) E) :=
    qeqTransUnder (qsyl (qsyl (QL.t3_26 _ _) u) (qmapRUnionL _ _ _)) (qsyl (qsyl (QL.t3_27 _ _) u) (qmapRUnionR _ _ _))
  have r' : QThm S (imp (QF.and (QF.and (x =ₖ c) (y =ₖ d)) (QF.and (z =ₖ a) (w =ₖ b))) E) :=
    qeqTransUnder (qeqTransUnder (qsyl (qsyl (QL.t3_26 _ _) u) (qmapRUnionL _ _ _))
      (qsyl (qsyl (QL.t3_27 _ _) u) (qmapRUnionR _ _ _))) (qput (qsym23_57 _ _))
  qiffUnder (QThm.mp (qimpMpH c1 (qsyl (qcomp c3 c4) (QL.t3_48 _ _ _ _))) (QL.t3_3 _ _ _))  -- (1).(3).(4)
    (qput (QThm.mp (qandI r r') (QL.t3_44 _ _ _)))
/-- `p . q . r . s`, grouped from the left, is `p . q : r . s`, on each side of ∨. -/
theorem qorGroup (p q r s p' q' r' s' : QF V) : QThm S (iff
    (.or (QF.and (QF.and p q) (QF.and r s)) (QF.and (QF.and p' q') (QF.and r' s')))
    (.or (QF.and (QF.and (QF.and p q) r) s) (QF.and (QF.and (QF.and p' q') r') s'))) :=
  qorIffCongr (qiffSymm (QL.t4_32 _ _ _)) (qiffSymm (QL.t4_32 _ _ _))
/-- The first half of ✱55·44. -/
theorem qsumsEq [Reducibility S] (x z a c : Sym V k) (y w b d : Sym V l) :
    QThm S (iff (symCouple x y fun P => symCouple z w fun Q => symCouple a b fun P' => symCouple c d fun Q' =>
        P ⊍ₖ Q =ₖ P' ⊍ₖ Q')
      (.or (QF.and (QF.and (QF.and (x =ₖ a) (y =ₖ b)) (z =ₖ c)) (w =ₖ d))
        (QF.and (QF.and (QF.and (x =ₖ c) (y =ₖ d)) (z =ₖ a)) (w =ₖ b)))) :=
  let H1 : QF V := QF.and (QF.and (symGiven x) (symGiven y)) (QF.and (symGiven z) (symGiven w))
  let H2 : QF V := QF.and (QF.and (symGiven a) (symGiven b)) (QF.and (symGiven c) (symGiven d))
  let H : QF V := QF.and H1 H2
  have g1 : QThm S (imp H H1) := QL.t3_26 _ _
  have g2 : QThm S (imp H H2) := QL.t3_27 _ _
  have hx := qsyl (qsyl g1 (QL.t3_26 _ _)) (QL.t3_26 _ _)
  have hy := qsyl (qsyl g1 (QL.t3_26 _ _)) (QL.t3_27 _ _)
  have hz := qsyl (qsyl g1 (QL.t3_27 _ _)) (QL.t3_26 _ _)
  have hw := qsyl (qsyl g1 (QL.t3_27 _ _)) (QL.t3_27 _ _)
  have ha := qsyl (qsyl g2 (QL.t3_26 _ _)) (QL.t3_26 _ _)
  have hb := qsyl (qsyl g2 (QL.t3_26 _ _)) (QL.t3_27 _ _)
  have hc := qsyl (qsyl g2 (QL.t3_27 _ _)) (QL.t3_26 _ _)
  have hd := qsyl (qsyl g2 (QL.t3_27 _ _)) (QL.t3_27 _ _)
  have l : ∀ {u u' : Sym V k} {v v' : Sym V l}, QThm S (imp (QF.and (u =ₖ u') (v =ₖ v')) (QF.and
      (QF.and (symGiven u) (symGiven v)) (QF.and (symGiven u') (symGiven v')))) := fun {_ _ _ _} =>
    qcomp (qandMono (qeqGivenL _ _) (qeqGivenL _ _)) (qandMono (qeqGivenR _ _) (qeqGivenR _ _))
  have m1 : QThm S (imp (QF.and (QF.and (x =ₖ a) (y =ₖ b)) (QF.and (z =ₖ c) (w =ₖ d))) H) :=
    qsyl (qandMono l l) (qiffMp (qandCross _ _ _ _))
  have m2 : QThm S (imp (QF.and (QF.and (x =ₖ c) (y =ₖ d)) (QF.and (z =ₖ a) (w =ₖ b))) H) :=
    qsyl (qandMono l l) (qsyl (qiffMp (qandCross _ _ _ _)) (qandMono (QL.t2_08 _) (QL.t3_22 _ _)))
  qiffTrans (qiffOfBoth (r := H) (qsumsGiven x z a c y w b d) (QThm.mp (qandI m1 m2) (QL.t3_44 _ _ _))
    (qimpIffTrans (qsumsUnder hx hy hz hw ha hb hc hd) (qsumsCases hx hy hz hw ha hb hc hd))) (qorGroup _ _ _ _ _ _ _ _)
/-- ✱55·431 `⊢ :. x ↓ y ⊍ z ↓ w = a ↓ b ⊍ c ↓ d . ⊃ : x = a . y = b . z = c . w = d . ∨ . x = c . y = d . z = a . w =
    b`. PM's Dem., in `qsumsCases`, but for line (1): PM takes an equivalence for every u and v at x and y, by ✱11·1;
    here x and y have the relation that is the first sum, so that they have the second, by the extensionality of xRy
    in R (`qsumsFirst`). "Similarly" for (4) is there the exchange of a, b with c, d by ✱23·57. Nothing is asked of
    the letters: the hypothesis asserts that some φ! gives them. -/
theorem q55_431 [Reducibility S] (x z a c : Sym V k) (y w b d : Sym V l) :
    QThm S (imp (symCouple x y fun P => symCouple z w fun Q => symCouple a b fun P' => symCouple c d fun Q' =>
        P ⊍ₖ Q =ₖ P' ⊍ₖ Q')
      (.or (QF.and (QF.and (QF.and (x =ₖ a) (y =ₖ b)) (z =ₖ c)) (w =ₖ d))
        (QF.and (QF.and (QF.and (x =ₖ c) (y =ₖ d)) (z =ₖ a)) (w =ₖ b)))) := qiffMp (qsumsEq x z a c y w b d)
/-- ✱55·44 `⊢ :. x ↓ y ⊍ z ↓ w = a ↓ b ⊍ c ↓ d . ≡ : x = a . y = b . z = c . w = d . ∨ . x = c . y = d . z = a . w = b
    : ≡ : x ↓ y = a ↓ b . z ↓ w = c ↓ d . ∨ . x ↓ y = c ↓ d . z ↓ w = a ↓ b`. PM's Dem., with (1) and (2) from
    identical relations (✱23·551) where PM cites ✱55·43; the second link is ✱55·202 four times. The chain is the
    product of its two links. Nothing is asked of the letters. -/
theorem q55_44 [Reducibility S] (x z a c : Sym V k) (y w b d : Sym V l) :
    QThm S (QF.and
      (iff (symCouple x y fun P => symCouple z w fun Q => symCouple a b fun P' => symCouple c d fun Q' =>
          P ⊍ₖ Q =ₖ P' ⊍ₖ Q')
        (.or (QF.and (QF.and (QF.and (x =ₖ a) (y =ₖ b)) (z =ₖ c)) (w =ₖ d))
          (QF.and (QF.and (QF.and (x =ₖ c) (y =ₖ d)) (z =ₖ a)) (w =ₖ b))))
      (iff (.or (QF.and (QF.and (QF.and (x =ₖ a) (y =ₖ b)) (z =ₖ c)) (w =ₖ d))
          (QF.and (QF.and (QF.and (x =ₖ c) (y =ₖ d)) (z =ₖ a)) (w =ₖ b)))
        (.or (QF.and (symCouple x y fun P => symCouple a b fun Q => P =ₖ Q)
            (symCouple z w fun P => symCouple c d fun Q => P =ₖ Q))
          (QF.and (symCouple x y fun P => symCouple c d fun Q => P =ₖ Q)
            (symCouple z w fun P => symCouple a b fun Q => P =ₖ Q))))) :=
  qandI (qsumsEq x z a c y w b d) (qiffTrans (qiffSymm (qorGroup _ _ _ _ _ _ _ _)) (qiffSymm (qorIffCongr
    (qandIffCongr (qcoupleEq x a y b) (qcoupleEq z c w d)) (qandIffCongr (qcoupleEq x c y d) (qcoupleEq z a w b)))))
                                                                                  -- ✱55·431·202

/-- ∼(xRy) . ≡ . R ∩̇ x ↓ y = Λ̇ for the relation (✱55·3, Transp). -/
theorem qpairOff [Reducibility S] {H : QF V} (R : Sym V (.rel k l)) {x : Sym V k} {y : Sym V l}
    (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (iff (.neg (symHolds x R y)) (R ∩̇ₖ symPair x y =ₖ Λ̇ₖ))) :=
  qimpIffTransR (qnegUnder (qimpIffSymm (qpairMeet hx hy R))) (qiffTrans (qsym25_51 (qgivenRInter _ _)) (qnullRComm _ _))
/-- ✱55·5 for the relations. PM's Dem., line by line. -/
theorem qsubPairs [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) {x z : Sym V k} {y w : Sym V l}
    (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) (hz : QThm S (symGiven z)) (hw : QThm S (symGiven w)) :
    QThm S (iff (R ⪽ₖ symPair x y ⊍ₖ symPair z w) (.or (.or (.or (R =ₖ Λ̇ₖ) (R =ₖ symPair x y)) (R =ₖ symPair z w))
      (R =ₖ symPair x y ⊍ₖ symPair z w))) :=
  have hK := Arg.isKind (S := S) (.rel k l)
  let X := symPair x y
  let Z := symPair z w
  let P : QF V := R ⪽ₖ X ⊍ₖ Z
  let M : QF V := R ∩̇ₖ X =ₖ Λ̇ₖ
  let K : Sym V (.rel k l) := (R ∩̇ₖ ∸ₖX) ⊍ₖ X
  have s := qsym23_58 (S := S) X Z
  have b : ∀ {Y : Sym V (.rel k l)}, QThm S (Y ⪽ₖ X ⊍ₖ Z) → QThm S (imp (R =ₖ Y) P) := fun {Y} h =>
    qmprIff (qput h) (qextRSubL (X ⊍ₖ Z) R Y)
  have h1 := QThm.mp (qandI (QThm.mp (qandI (QThm.mp (qandI (b (qsym25_12 _)) (b (QThm.mp s (QL.t3_26 _ _))))
      (QL.t3_44 _ _ _)) (b (QThm.mp s (QL.t3_27 _ _)))) (QL.t3_44 _ _ _)) (b (qsym23_42 _))) (QL.t3_44 _ _ _)
                                                                                  -- ✱25·12.✱23·58·42 (1)
  have h2 : QThm S (imp (QF.and P M) (.or (R =ₖ Λ̇ₖ) (R =ₖ Z))) :=
    qsyl (qmpIff (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsym25_49 R X Z))) (qiffMp (qsubPair hR hz hw))
                                                                                  -- ✱25·49 [✱55·341] (2)
  have h3 : QThm S (imp P (.or (K =ₖ X) (K =ₖ X ⊍ₖ Z))) :=
    qsyl (qiffMpr (qsym25_43 R X Z)) (qsyl (qiffMp (qsubPair (qgivenRInter _ _) hz hw)) (QThm.mp (qandI  -- ✱25·43 [✱55·341]
      (qeqTransUnder (qmapRUnionL X (R ∩̇ₖ ∸ₖX) Λ̇ₖ)
        (qput (qsymEqTrans (qsym23_57 Λ̇ₖ X) (qsym25_24 (qgivenPair x y)))))
      (qeqTransUnder (qmapRUnionL X (R ∩̇ₖ ∸ₖX) Z) (qput (qsym23_57 Z X)))) (QL.t3_48 _ _ _ _)))  -- [✱25·24.✱23·551] (3)
  have h4 : QThm S (imp (.neg M) (K =ₖ R)) :=
    qsyl (qsyl (QThm.mp (qiffMp (QThm.mp hx (qpairOff R (QL.t2_08 _) (qput hy)))) (QL.t2_16 _ _)) (QL.t2_14 _))
      (qiffMp (QThm.mp hR (qpairPut (QL.t2_08 _) (qput hx) (qput hy))))           -- ✱55·3·36 (4)
  have h5 : QThm S (imp (QF.and P (.neg M)) (.or (R =ₖ X) (R =ₖ X ⊍ₖ Z))) :=
    have e := fun Y => qsyl (qsyl (QL.t3_27 P (.neg M)) h4) (hK.congrL K R Y)
    qmpIff (qsyl (QL.t3_26 _ _) h3) (qorUnder (e X) (e (X ⊍ₖ Z)))                  -- (3).(4) (5)
  qiffI (qcases M (qsyl h2 (qsyl (QThm.mp (qandI (QL.t2_2 _ _) (QL.t2_08 _)) (QL.t3_48 _ _ _ _)) (QL.t2_2 _ _)))
      (qsyl h5 (QThm.mp (qandI (qsyl (QThm.add _ _) (QL.t2_2 _ _)) (QL.t2_08 _)) (QL.t3_48 _ _ _ _)))) h1
                                                                                  -- (2).(5) (6) (1).(6)
/-- ✱55·5 `⊢ :. R ⪽ x ↓ y ⊍ z ↓ w . ≡ : R = Λ̇ . ∨ . R = x ↓ y . ∨ . R = z ↓ w . ∨ . R = x ↓ y ⊍ z ↓ w`. PM's Dem.,
    line by line, for the relations (`qsubPairs`); in the print its line (2) and the line before have Λ for Λ̇. R has
    the premise that some φ! gives it, for the implication from left to right, and x, y, z and w for the one from
    right to left (`not_qthm_star55_5_without_given_R`, `not_qthm_star55_5_without_given_x`,
    `not_qthm_star55_5_without_given_y`, `not_qthm_star55_5_without_given_z`, `not_qthm_star55_5_without_given_w`). -/
theorem q55_5 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) {x z : Sym V k} {y w : Sym V l}
    (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) (hz : QThm S (symGiven z)) (hw : QThm S (symGiven w)) :
    QThm S (iff (symCouple x y fun P => symCouple z w fun Q => R ⪽ₖ P ⊍ₖ Q)
      (.or (.or (.or (R =ₖ Λ̇ₖ) (symCouple x y fun P => R =ₖ P)) (symCouple z w fun P => R =ₖ P))
        (symCouple x y fun P => symCouple z w fun Q => R =ₖ P ⊍ₖ Q))) :=
  have e := Kind.ext_eqR (Arg.isKind (S := S) (.rel k l)) R
  have f := qextRSubR (S := S) R
  qiffTrans (qcouple2 hx hy hz hw (G := fun P Q => R ⪽ₖ P ⊍ₖ Q) (fun Q => (qmapRUnionL Q).ext f)
      fun P => (qmapRUnionR P).ext f)
    (qiffTrans (qsubPairs hR hx hy hz hw) (qiffSymm (qorIffCongr (qorIffCongr (qorIffCongr (QL.t4_2 _)
      (qcouple hx hy e)) (qcouple hz hw e)) (qcouple2 hx hy hz hw (G := fun P Q => R =ₖ P ⊍ₖ Q)
        (fun Q => (qmapRUnionL Q).ext e) fun P => (qmapRUnionR P).ext e))))
/-- ✱55·51 `⊢ :. R ⪽ x ↓ y ⊍ S . ⊃ : xRy . ∨ . R ⪽ S`. PM's Dem., line by line. PM's S is `T`. Nothing is asked of the
    letters. -/
theorem q55_51 [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) (T : Sym V (.rel k l)) :
    QThm S (imp (symCouple x y fun P => R ⪽ₖ P ⊍ₖ T) (.or (symHolds x R y) (R ⪽ₖ T))) :=
  let N : QF V := symCouple x y fun P => R ⪽ₖ P ⊍ₖ T
  have g : QThm S (imp N (QF.and (symGiven x) (symGiven y))) := qcoupleGiven x y _
  have hx := qsyl g (QL.t3_26 _ _)
  have hy := qsyl g (QL.t3_27 _ _)
  have h : QThm S (imp N (R ⪽ₖ symPair x y ⊍ₖ T)) := qmpIff (QL.t2_08 _) (qcoupleUnder hx hy
    ((qmapRUnionL T).ext (qextRSubR R)))
  have a : QThm S (imp (QF.and N (.neg (symHolds x R y))) (R ⪽ₖ T)) :=
    qmpIff (qsyl (QL.t3_26 _ _) h) (qsyl (qmpIff (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qpairOff R hx hy)))
      (qsym25_49 R (symPair x y) T))                                              -- ✱55·3 (1) ✱25·49 (2)
  qsyl (QThm.mp a (QL.t3_3 _ _ _)) (QL.t2_54 _ _)                                  -- (1).(2)

/-! ## ✱55·52 to ✱55·54 -/

/-- ✱55·52 `⊢ . (ι'x ∪ ι'y) ↑ (ι'z ∪ ι'w) = x ↓ z ⊍ x ↓ w ⊍ y ↓ z ⊍ y ↓ w` [✱35·82·413] The hint, for the classes. The
    sum of four is grouped from the left (✱23·71). The four letters have the premise that some φ! gives them
    (`not_qthm_star55_52_without_given_x`, `not_qthm_star55_52_without_given_y`, `not_qthm_star55_52_without_given_z`,
    `not_qthm_star55_52_without_given_w`). -/
theorem q55_52 [Reducibility S] {x y : Sym V k} {z w : Sym V l} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
    (hz : QThm S (symGiven z)) (hw : QThm S (symGiven w)) :
    QThm S (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (ιₖ ʻₖ z) fun γ => symDesc (ιₖ ʻₖ w) fun δ =>
      symCouple x z fun P => symCouple x w fun Q => symCouple y z fun P' => symCouple y w fun Q' =>
        (α ∪ₖ β) ⇡ₖ (γ ∪ₖ δ) =ₖ P ⊍ₖ Q ⊍ₖ P' ⊍ₖ Q') :=
  have hR := Arg.isKind (S := S) (.rel k l)
  let G : Sym V (.rel k l) → QF V := fun A => symCouple x z fun P => symCouple x w fun Q => symCouple y z fun P' =>
    symCouple y w fun Q' => A =ₖ P ⊍ₖ Q ⊍ₖ P' ⊍ₖ Q'
  have hG : Kind.Ext S (Arg.el (.rel k l)) G := qextCouple fun _ => qextCouple fun _ => qextCouple fun _ =>
    qextCouple fun _ => Kind.ext_eqL hR _
  let A : Sym V (.rel k l) := (symUnit x ∪ₖ symUnit y) ⇡ₖ (symUnit z ∪ₖ symUnit w)
  have e := Kind.ext_eqR hR A
  have h1 : QThm S (iff (G A) (symCouple y z fun P' => symCouple y w fun Q' =>
      A =ₖ symPair x z ⊍ₖ symPair x w ⊍ₖ P' ⊍ₖ Q')) := qcouple2 hx hz hx hw
    (G := fun P Q => symCouple y z fun P' => symCouple y w fun Q' => A =ₖ P ⊍ₖ Q ⊍ₖ P' ⊍ₖ Q')
    (fun Q => qextCouple fun P' => qextCouple fun Q' =>
      (KMap.comp (qmapRUnionL Q') (KMap.comp (qmapRUnionL P') (qmapRUnionL Q))).ext e)
    fun P => qextCouple fun P' => qextCouple fun Q' =>
      (KMap.comp (qmapRUnionL Q') (KMap.comp (qmapRUnionL P') (qmapRUnionR P))).ext e
  have h2 := qcouple2 hy hz hy hw (G := fun P' Q' => A =ₖ symPair x z ⊍ₖ symPair x w ⊍ₖ P' ⊍ₖ Q')
    (fun Q' => (KMap.comp (qmapRUnionL Q') (qmapRUnionR _)).ext e) fun _ => (qmapRUnionR _).ext e
  QThm.mp (QThm.mp (qsym35_413 (symUnit x) (symUnit y) (symUnit z) (symUnit w)) (qiffMpr (qiffTrans h1 h2)))  -- ✱35·82·413
    (qiffMpr (qiffTrans
      (qiotaUnion hx hy (G := fun α => symDesc (ιₖ ʻₖ z) fun γ => symDesc (ιₖ ʻₖ w) fun δ => G (α ⇡ₖ (γ ∪ₖ δ)))
        (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => KMap.ext (fun α α' => Double.symArrow.2.1 α α' _) hG))
      (qiotaUnion hz hw (G := fun γ => G ((symUnit x ∪ₖ symUnit y) ⇡ₖ γ))
        (KMap.ext (fun γ γ' => Double.symArrow.2.2 _ γ γ') hG))))
/-- ✱55·521 `⊢ : x ≠ y . ≡ . x ↓ y ⪽ J` [✱55·3 . ✱50·11] x and y have the premise that some φ! gives them, for the
    implication from left to right (`not_qthm_star55_521_without_given_x`, `not_qthm_star55_521_without_given_y`).
    With the scope of x ↓ y inside the inclusion nothing is asked of them (`check_star55_521_scope`). -/
theorem q55_521 [Reducibility S] {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (iff (x ≠ₖ y) (symCouple x y fun P => P ⪽ₖ 𝐉ₖ)) :=
  qiffTrans (qiffSymm (q50_11 hx hy)) (QThm.mp (q55_3 x y 𝐉ₖ) (QL.t3_26 _ _))      -- ✱55·3.✱50·11

/-- `z ∨ a ∨ b ∨ c`, grouped from the left, with z taken off (✱4·33) -/
theorem qorFirst (z a b c : QF V) : QThm S (iff (.or (.or (.or z a) b) c) (.or z (.or (.or a b) c))) :=
  qiffTrans (qorIffCongr (QL.t4_33 _ _ _) (QL.t4_2 _)) (QL.t4_33 _ _ _)

section Fields2
variable {R : Sym V (.rel k k)} {x y : Sym V k}
/-- The relations of x ↓ y and y ↓ x, and their sum, are not null (✱55·134). -/
theorem qexPairs [Reducibility S] (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) (Z : Sym V (.rel k k)) :
    QThm S (∃̇!ₖ symPair x y ⊍ₖ Z) :=
  QThm.mp (QThm.mp (QThm.mp (QThm.mp (qandI ((Arg.isKind k).reflX hx) ((Arg.isKind k).reflX hy))
    (qiffMpr (qpairAt x x y y))) (QL.t2_2 _ _)) (qiffMpr (qsym23_34 _ Z x y))) (qexHolds _ x y)
/-- ∃̇! of the relation of x ↓ y (✱55·134) -/
theorem qexPairOf [Reducibility S] (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (∃̇!ₖ symPair x y) :=
  QThm.mp (QThm.mp (qandI ((Arg.isKind k).reflX hx) ((Arg.isKind k).reflX hy)) (qiffMpr (qpairAt x x y y))) (qexHolds _ x y)
/-- ✱55·5 with ∃̇!R for the relations: line (1) of PM's Dem. of ✱55·53. -/
theorem qsubPairsEx [Reducibility S] (hR : QThm S (symGiven R)) (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (iff (QF.and (∃̇!ₖ R) (R ⪽ₖ symPair x y ⊍ₖ symPair y x))
      (.or (.or (R =ₖ symPair x y) (R =ₖ symPair y x)) (R =ₖ symPair x y ⊍ₖ symPair y x))) :=
  have s := qiffTrans (qsubPairs hR hx hy hy hx) (qorFirst _ _ _ _)                 -- ✱55·5
  have n : QThm S (iff (∃̇!ₖ R) (R ≠ₖ Λ̇ₖ)) := QThm.mp hR (qsym25_54Under (QL.t2_08 _))
  have p : ∀ {Z : Sym V (.rel k k)}, QThm S (∃̇!ₖ Z) → QThm S (imp (R =ₖ Z) (∃̇!ₖ R)) := fun {Z} h =>
    qmprIff (qput h) (qextRNonempty R Z)
  qiffI (qsyl (qandMono (qiffMp n) (qsyl (qiffMp s) (QL.t2_53 _ _))) (QL.t3_35 _ _))
    (qcomp (QThm.mp (qandI (QThm.mp (qandI (p (qexPairOf hx hy)) (p (qexPairOf hy hx))) (QL.t3_44 _ _ _))
      (p (qexPairs hx hy _))) (QL.t3_44 _ _ _)) (qsyl (QThm.add _ _) (qiffMpr s)))
/-- ∼(xRx) is extensional in x. -/
theorem qextDiag [Reducibility S] (R : Sym V (.rel k k)) : Kind.Ext S (Arg.el k) fun x => .neg (symHolds x R x) :=
  qextNeg fun x x' => qimpIffTrans (qextHoldsL R x x x') (qextHoldsR R x' x x')
/-- PM's Dem. of ✱55·53 for the classes and relations, at R, x and y that predicative functions give. -/
theorem qfieldPairs [Reducibility S] (hR : QThm S (symGiven R)) (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (imp (x ≠ₖ y) (iff (QF.and (symFldCls R =ₖ symUnit x ∪ₖ symUnit y) (R ⪽ₖ 𝐉ₖ))
      (QF.and (∃̇!ₖ R) (R ⪽ₖ symPair x y ⊍ₖ symPair y x)))) :=
  let X := symPair x y
  let Y := symPair y x
  let U := symUnit x ∪ₖ symUnit y
  let F : QF V := symFldCls R =ₖ U
  have f2 : QThm S (symFldCls X =ₖ U) := QThm.mp hx (qpairFld (QL.t2_08 _) (qput hy))  -- ✱55·15 (2)
  have f2' : QThm S (symFldCls Y =ₖ U) :=
    qsymEqTrans (QThm.mp hy (qpairFld (QL.t2_08 _) (qput hx))) (qsym22_57 _ _)
  have f3 : QThm S (symFldCls (X ⊍ₖ Y) =ₖ U) := qsymEqTrans (qsym33_262 X Y) (qsymEqTrans ((qmapUnionL _).put f2)
    (qsymEqTrans ((qmapUnionR _).put f2') (qsym22_56 (qgivenUnion _ _))))          -- (2).✱33·262 (3)
  have j : ∀ {u v : Sym V k}, QThm S (symGiven u) → QThm S (symGiven v) → QThm S (imp (u ≠ₖ v) (symPair u v ⪽ₖ 𝐉ₖ)) :=
    fun {_ _} gu gv => qsyl (qiffMpr (q50_11 gu gv)) (qiffMpr (QThm.mp gu (qpairSub (QL.t2_08 _) (qput gv) 𝐉ₖ)))
                                                                                  -- ✱55·521 (4)
  have f5 : QThm S (imp (x ≠ₖ y) (X ⊍ₖ Y ⪽ₖ 𝐉ₖ)) := qsyl (qcomp (j hx hy) (qsyl (qiffMp (qiffNeg (qsym13_16 x y)))
    (j hy hx))) (qiffMp (qsym23_59 X Y 𝐉ₖ))                                        -- [✱23·59] (5)
  have c : ∀ {Z : Sym V (.rel k k)}, QThm S (symFldCls Z =ₖ U) → QThm S (imp (R =ₖ Z) F) := fun {Z} h =>
    qeqTransUnder (qkfunField.2 R Z) (qput h)
  have f6 : QThm S (imp (x ≠ₖ y) (imp (QF.and (∃̇!ₖ R) (R ⪽ₖ X ⊍ₖ Y)) (QF.and F (R ⪽ₖ 𝐉ₖ)))) :=
    QThm.mp (qcomp (qsyl (QL.t3_27 _ _) (qsyl (qiffMp (qsubPairsEx hR hx hy)) (QThm.mp (qandI (QThm.mp (qandI (c f2)
        (c f2')) (QL.t3_44 _ _ _)) (c f3)) (QL.t3_44 _ _ _))))
      (qsyl (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) f5)) (qsym23_44 R _ _))) (QL.t3_3 _ _ _)
                                                                                  -- (1).(2).(3).(4).(5) (6)
  have f7 : QThm S (imp F (R ⪽ₖ symPair x x ⊍ₖ X ⊍ₖ Y ⊍ₖ symPair y y)) :=
    qmpIff (qsyl (qmprIff (qput (qsym22_42 U)) (qextSubL U (symFldCls R) U)) (qiffMpr (qsym35_91 R U)))  -- ✱35·91
      (qput (QThm.mp (qsym35_413 _ _ _ _) (qextRSubR R _ _)))                      -- [✱55·52] (7)
  have o : ∀ {u : Sym V k}, QThm S (symGiven u) → QThm S (imp (R ⪽ₖ 𝐉ₖ) (R ∩̇ₖ symPair u u =ₖ Λ̇ₖ)) := fun {_} gu =>
    qsyl (qsyl (qiffMp (q50_24 R)) (Kind.all_at (qextDiag R) gu))
      (qiffMp (QThm.mp gu (qpairOff R (QL.t2_08 _) (qput gu))))                    -- ✱50·24 [✱55·3.Transp] (8)
  have a1 : QThm S (iff (R ⪽ₖ symPair x x ⊍ₖ X ⊍ₖ Y ⊍ₖ symPair y y) (R ⪽ₖ symPair y y ⊍ₖ (symPair x x ⊍ₖ (X ⊍ₖ Y)))) :=
    QThm.mp (qsymEqTrans (qsym23_57 _ _) ((qmapRUnionR _).put (qsym23_7 _ X Y))) (qextRSubR R _ _)
  have f9 : QThm S (imp (QF.and F (R ⪽ₖ 𝐉ₖ)) (R ⪽ₖ X ⊍ₖ Y)) :=
    qmpIff (qmpIff (qsyl (QL.t3_26 _ _) (qsyl f7 (qiffMp a1))) (qsyl (QL.t3_27 _ _) (qsyl (o hy) (qsym25_49 R _ _))))
      (qsyl (QL.t3_27 _ _) (qsyl (o hx) (qsym25_49 R _ _)))                        -- (7).(8).✱25·49 (9)
  have ne : QThm S (∃!ₖ U) := QThm.mp (QThm.mp (QThm.mp ((Arg.isKind k).reflX hx) (QL.t2_2 _ _))
    (qiffMpr (qmemCouple x x y))) (Kind.ex_at (qextMem U) hx)                      -- ✱51·161
  have f10 : QThm S (imp F (∃̇!ₖ R)) :=
    qsyl (qmprIff (qput ne) (Kind.ext_ex (fun _ => qextMemCls _) (symFldCls R) U)) (qiffMp (qsym33_24 R))
                                                                                  -- ✱33·24.✱51·161 (10)
  qiffUnder (qput (qcomp (qsyl (QL.t3_26 _ _) f10) f9)) f6                         -- (9).(10) (11) (6).(11)
/-- The propositional end of ✱55·54: `q ⊃ ∼r . p ⊃ r . ⊃ : p ∨ q . r . ≡ . p` (✱5·71, ✱4·71) -/
theorem qdropCase {H p q r : QF V} (h1 : QThm S (imp q (.neg r))) (h2 : QThm S (imp H (imp p r))) :
    QThm S (imp H (iff (QF.and (.or p q) r) p)) :=
  qimpIffTransL (QThm.mp h1 (QL.t5_71 _ _ _)) (qimpIffSymm (qsyl h2 (qiffMp (QL.t4_71 _ _))))
/-- PM's Dem. of ✱55·54 likewise. -/
theorem qfieldAsym [Reducibility S] (hR : QThm S (symGiven R)) (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (imp (x ≠ₖ y) (iff (QF.and (symFldCls R =ₖ symUnit x ∪ₖ symUnit y) (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ))
      (.or (R =ₖ symPair x y) (R =ₖ symPair y x)))) :=
  have hK := Arg.isKind (S := S) (.rel k k)
  let X := symPair x y
  let Y := symPair y x
  let F : QF V := symFldCls R =ₖ symUnit x ∪ₖ symUnit y
  let M : QF V := R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ
  have m : KMap S fun P : Sym V (.rel k k) => P ∩̇ₖ P̆ₖ := fun P P' =>
    qeqTransUnder (qmapRInterL P̆ₖ P P') (qsyl (qkfunConv.2 P P') (qmapRInterR P' _ _))
  have cX : QThm S (X̆ₖ =ₖ Y) := qsymEqSymm (qpairConv y x)                         -- ✱55·14
  have cY : QThm S (Y̆ₖ =ₖ X) := qsymEqSymm (qpairConv x y)
  have h1 : QThm S (iff M (QF.and (R ⪽ₖ 𝐉ₖ) M)) :=
    qiffTrans (QThm.mp (q50_46 R) (qiffMp (QL.t4_71 _ _))) (QL.t4_3 _ _)            -- ✱50·46.✱4·71 (1)
  have h2 : QThm S (imp (x ≠ₖ y) (iff (QF.and F M) (QF.and (.or (.or (R =ₖ X) (R =ₖ Y)) (R =ₖ X ⊍ₖ Y)) M))) :=
    qimpIffTransL (qiffTrans (qandCongrR _ h1) (qiffSymm (QL.t4_32 _ _ _))) (qimpIffTransR
      (qsyl (qfieldPairs hR hx hy) (QL.t4_36 _ _ _))                              -- (1).✱55·53
      (qandCongrL _ (qsubPairsEx hR hx hy)))                                      -- [✱55·5·134] (2)
  have dX : QThm S (imp (x ≠ₖ y) (X ∩̇ₖ X̆ₖ =ₖ Λ̇ₖ)) := qmprIff (qsyl (QL.t2_2 _ _) (qiffMpr (qpairsApart hx hy y x)))
    (qput (QThm.mp ((qmapRInterR X).put cX) (hK.congrL _ _ Λ̇ₖ)))                   -- ✱55·32 [✱55·14]
  have dY : QThm S (imp (x ≠ₖ y) (Y ∩̇ₖ Y̆ₖ =ₖ Λ̇ₖ)) := qmprIff (qsyl (QThm.add _ _) (qiffMpr (qpairsApart hy hx x y)))
    (qput (QThm.mp ((qmapRInterR Y).put cY) (hK.congrL _ _ Λ̇ₖ)))
  have e : ∀ {Z : Sym V (.rel k k)}, QThm S (imp (x ≠ₖ y) (Z ∩̇ₖ Z̆ₖ =ₖ Λ̇ₖ)) → QThm S (imp (x ≠ₖ y) (imp (R =ₖ Z) M)) :=
    fun {Z} h => QThm.mp (qeqTransUnder (qsyl (QL.t3_27 _ _) (m R Z)) (qsyl (QL.t3_26 _ _) h)) (QL.t3_3 _ _ _)
  have h3 : QThm S (imp (x ≠ₖ y) (imp (.or (R =ₖ X) (R =ₖ Y)) M)) :=
    qsyl (qcomp (e dX) (e dY)) (QL.t3_44 _ _ _)                                    -- (3)
  have s : QThm S ((X ⊍ₖ Y) ∩̇ₖ (X ⊍ₖ Y)̆ₖ =ₖ X ⊍ₖ Y) :=
    have c : QThm S ((X ⊍ₖ Y)̆ₖ =ₖ X ⊍ₖ Y) := qsymEqTrans (qsym31_15 X Y) (qsymEqTrans ((qmapRUnionL _).put cX)
      (qsymEqTrans ((qmapRUnionR _).put cY) (qsym23_57 Y X)))                      -- ✱55·14.✱31·15·33
    qsymEqTrans ((qmapRInterR _).put c) (QThm.mp (qsym23_42 _)
      (qiffMp (QThm.mp (qgivenRUnion X Y) (qsym23_621 _ (QL.t2_08 _)))))           -- [✱23·5]
  have h4 : QThm S (imp (R =ₖ X ⊍ₖ Y) (.neg M)) := qmprIff
    (qput (QThm.mp (qexPairs hx hy Y) (qiffMp (QThm.mp (qgivenRUnion X Y) (qsym25_54Under (QL.t2_08 _))))))
    (qnegUnder (qsyl (qeqTransUnder (m R (X ⊍ₖ Y)) (qput s)) (hK.congrL _ _ Λ̇ₖ)))   -- [✱55·134] (4)
  qimpIffTrans h2 (qdropCase h4 h3)                                               -- (3).(4).✱4·71.✱5·71 (5) (2).(5)
end Fields2

/-- What holds for all values of the apparent variables R, x and y holds under (∃φ) . R = φ! and the like of x and y, for
    a G extensional in each. -/
theorem qlift3 {G : Sym V m → Sym V k → Sym V l → QF V}
    (h1 : ∀ x y, Kind.Ext S (Arg.el m) fun R => G R x y)
    (h2 : ∀ R y, Kind.Ext S (Arg.el k) fun x => G R x y) (h3 : ∀ R x, Kind.Ext S (Arg.el l) (G R x))
    (h : ∀ ρ φ θ, QThm S (G (Arg.app m ρ) (Arg.app k φ) (Arg.app l θ))) (R : Sym V m) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (QF.and (symGiven R) (QF.and (symGiven x) (symGiven y))) (G R x y)) :=
  QThm.mp (qgivenImp (G := fun R => imp (QF.and (symGiven x) (symGiven y)) (G R x y))
      (Kind.ext_imp (Kind.ext_const _) (h1 x y))
    (fun ρ => qliftUnder (h2 _) (h3 _) (h ρ) (QL.t3_26 _ _) (QL.t3_27 _ _)) R) (QL.t3_31 _ _ _)
section Lifted
variable (R : Sym V (.rel k k)) (x y : Sym V k)
/-- ŷ(y = x) ∪ ẑ(z = y) and x ↓ y ⊍ y ↓ x, for the relations, are functions of x, and of y, that preserve identity. -/
theorem qmapPairs [Reducibility S] : (∀ y : Sym V k, KMap S fun x : Sym V k => symPair x y ⊍ₖ symPair y x) ∧
    ∀ x : Sym V k, KMap S fun y : Sym V k => symPair x y ⊍ₖ symPair y x :=
  ⟨fun y x x' => qeqTransUnder (qsyl (qmapPairL y x x') (qmapRUnionL _ _ _)) (qsyl (qmapPairR y x x') (qmapRUnionR _ _ _)),
    fun x y y' => qeqTransUnder (qsyl (qmapPairR x y y') (qmapRUnionL _ _ _)) (qsyl (qmapPairL x y y') (qmapRUnionR _ _ _))⟩
/-- `qfieldPairs` for any letters, under the hypothesis that predicative functions give them; -/
theorem qfieldPairsH [Reducibility S] : QThm S (imp (QF.and (symGiven R) (QF.and (symGiven x) (symGiven y)))
    (imp (x ≠ₖ y) (iff (QF.and (symFldCls R =ₖ symUnit x ∪ₖ symUnit y) (R ⪽ₖ 𝐉ₖ))
      (QF.and (∃̇!ₖ R) (R ⪽ₖ symPair x y ⊍ₖ symPair y x))))) :=
  have hC := Arg.isKind (S := S) (.cls k)
  have g := fun φ => (Arg.isKind (S := S) k).red_p φ
  qlift3 (G := fun R x y => imp (x ≠ₖ y) (iff (QF.and (symFldCls R =ₖ symUnit x ∪ₖ symUnit y) (R ⪽ₖ 𝐉ₖ))
      (QF.and (∃̇!ₖ R) (R ⪽ₖ symPair x y ⊍ₖ symPair y x))))
    (fun _ _ => Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff (Kind.ext_and (qkfunField.ext (Kind.ext_eqL hC _))
      (qextRSubL _)) (Kind.ext_and qextRNonempty (qextRSubL _))))
    (fun R y => Kind.ext_imp (qextNe y) (Kind.ext_iff (Kind.ext_and (KMap.ext (qmapCouple y).1 (Kind.ext_eqR hC _))
      (Kind.ext_const _)) (Kind.ext_and (Kind.ext_const _) (KMap.ext (qmapPairs.1 y) (qextRSubR R)))))
    (fun R x => Kind.ext_imp (qextNeR x) (Kind.ext_iff (Kind.ext_and (KMap.ext (qmapCouple x).2 (Kind.ext_eqR hC _))
      (Kind.ext_const _)) (Kind.ext_and (Kind.ext_const _) (KMap.ext (qmapPairs.2 x) (qextRSubR R)))))
    (fun ρ φ θ => qfieldPairs ((Arg.isKind (.rel k k)).red_p ρ) (g φ) (g θ)) R x y
/-- and `qfieldAsym` likewise. -/
theorem qfieldAsymH [Reducibility S] : QThm S (imp (QF.and (symGiven R) (QF.and (symGiven x) (symGiven y)))
    (imp (x ≠ₖ y) (iff (QF.and (symFldCls R =ₖ symUnit x ∪ₖ symUnit y) (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ))
      (.or (R =ₖ symPair x y) (R =ₖ symPair y x))))) :=
  have hC := Arg.isKind (S := S) (.cls k)
  have hR := Arg.isKind (S := S) (.rel k k)
  have g := fun φ => (Arg.isKind (S := S) k).red_p φ
  have m : KMap S fun P : Sym V (.rel k k) => P ∩̇ₖ P̆ₖ := fun P P' =>
    qeqTransUnder (qmapRInterL P̆ₖ P P') (qsyl (qkfunConv.2 P P') (qmapRInterR P' _ _))
  qlift3 (G := fun R x y => imp (x ≠ₖ y) (iff (QF.and (symFldCls R =ₖ symUnit x ∪ₖ symUnit y) (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ))
      (.or (R =ₖ symPair x y) (R =ₖ symPair y x))))
    (fun _ _ => Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff (Kind.ext_and (qkfunField.ext (Kind.ext_eqL hC _))
      (m.ext (Kind.ext_eqL hR _))) (qextOr (Kind.ext_eqL hR _) (Kind.ext_eqL hR _))))
    (fun R y => Kind.ext_imp (qextNe y) (Kind.ext_iff (Kind.ext_and (KMap.ext (qmapCouple y).1 (Kind.ext_eqR hC _))
      (Kind.ext_const _)) (qextOr ((qmapPairL y).ext (Kind.ext_eqR hR R)) ((qmapPairR y).ext (Kind.ext_eqR hR R)))))
    (fun R x => Kind.ext_imp (qextNeR x) (Kind.ext_iff (Kind.ext_and (KMap.ext (qmapCouple x).2 (Kind.ext_eqR hC _))
      (Kind.ext_const _)) (qextOr ((qmapPairR x).ext (Kind.ext_eqR hR R)) ((qmapPairL x).ext (Kind.ext_eqR hR R)))))
    (fun ρ φ θ => qfieldAsym (hR.red_p ρ) (g φ) (g θ)) R x y
/-- C'R = ι'x ∪ ι'y asserts that predicative functions give R, x and y, -/
theorem qfieldSideGiven [Reducibility S] : QThm S (imp
    (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)
    (QF.and (symGiven R) (QF.and (symGiven x) (symGiven y)))) :=
  qcomp (qfieldGiven R _) (qdescOut _ fun _ => qiota2Given x y _)
/-- and is, under that hypothesis, the identity of the classes. -/
theorem qfieldSide [Reducibility S] : QThm S (imp (QF.and (symGiven R) (QF.and (symGiven x) (symGiven y)))
    (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)
      (symFldCls R =ₖ symUnit x ∪ₖ symUnit y))) :=
  have hC := Arg.isKind (S := S) (.cls k)
  qimpIffTrans (qrelField.atUnder (QL.t3_26 _ _) (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL hC _))
    (qiotaUnionUnder (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (Kind.ext_eqR hC _))
end Lifted

/-- ✱55·53 `⊢ :. x ≠ y . ⊃ : C'R = ι'x ∪ ι'y . R ⪽ J . ≡ . ∃̇!R . R ⪽ x ↓ y ⊍ y ↓ x`. PM's Dem., for the relations and
    the classes (`qfieldPairs`). Line (1) wants ✱55·134 too, which PM does not cite. In line (6) R ⪽ J is got from (5)
    by ✱23·44, not case by case, and in (9) the four terms of (7) are put in order by ✱23·57·7, which PM leaves out.
    Nothing is asked of the letters: each member of the equivalence asserts that some φ! gives them. -/
theorem q55_53 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (x ≠ₖ y) (iff
      (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ) (R ⪽ₖ 𝐉ₖ))
      (QF.and (∃̇!ₖ R) (symCouple x y fun P => symCouple y x fun Q => R ⪽ₖ P ⊍ₖ Q)))) :=
  let H : QF V := QF.and (symGiven R) (QF.and (symGiven x) (symGiven y))
  have hx : QThm S (imp H (symGiven x)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
  have hy : QThm S (imp H (symGiven y)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
  have f := qextRSubR (S := S) R
  have b : QThm S (imp H (iff (symCouple x y fun P => symCouple y x fun Q => R ⪽ₖ P ⊍ₖ Q)
      (R ⪽ₖ symPair x y ⊍ₖ symPair y x))) := qcouple2Under hx hy hy hx (G := fun P Q => R ⪽ₖ P ⊍ₖ Q)
    (fun Q => (qmapRUnionL Q).ext f) fun P => (qmapRUnionR P).ext f
  qiffOfBothH (r := H) (qsyl (QL.t3_26 _ _) (qfieldSideGiven R x y)) (qandMono (qnonemptyRGiven R) (qcoupleGiven x y _))
    (QThm.mp (qimpIffTrans (qsyl (QL.t3_26 _ _) (Kind.qimpAndIffCongr (qfieldSide R x y) (qput (QL.t4_2 _))))
      (qimpIffTrans (QThm.mp (qfieldPairsH R x y) (QL.t3_31 _ _ _))
        (qsyl (QL.t3_26 _ _) (qimpIffSymm (Kind.qimpAndIffCongr (qput (QL.t4_2 _)) b))))) (QL.t3_3 _ _ _))
/-- ✱55·54 `⊢ :: x ≠ y . ⊃ :. C'R = ι'x ∪ ι'y . R ∩̇ R̆ = Λ̇ . ≡ : R = x ↓ y . ∨ . R = y ↓ x`. PM's Dem., line by
    line, for the relations and the classes (`qfieldAsym`). Nothing is asked of the letters: each member of the
    equivalence asserts that some φ! gives them. -/
theorem q55_54 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (x ≠ₖ y) (iff
      (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)
        (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ))
      (.or (symCouple x y fun P => R =ₖ P) (symCouple y x fun P => R =ₖ P)))) :=
  let H : QF V := QF.and (symGiven R) (QF.and (symGiven x) (symGiven y))
  have hx : QThm S (imp H (symGiven x)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
  have hy : QThm S (imp H (symGiven y)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
  qiffOfBothH (r := H) (qsyl (QL.t3_26 _ _) (qfieldSideGiven R x y))
    (QThm.mp (qandI (qeqCoupleGiven R x y) (qsyl (qeqCoupleGiven R y x) (qandMono (QL.t2_08 _) (QL.t3_22 _ _))))
      (QL.t3_44 _ _ _))
    (QThm.mp (qimpIffTrans (qsyl (QL.t3_26 _ _) (Kind.qimpAndIffCongr (qfieldSide R x y) (qput (QL.t4_2 _))))
      (qimpIffTrans (QThm.mp (qfieldAsymH R x y) (QL.t3_31 _ _ _)) (qsyl (QL.t3_26 _ _)
        (qimpIffSymm (qorUnder (qeqCoupleUnder R hx hy) (qeqCoupleUnder R hy hx)))))) (QL.t3_3 _ _ _))

/-! ## ✱55·57 to ✱55·621 -/

section Products
variable {H : QF V} {x : Sym V k} {y : Sym V l}
/-- `R | (x ↓ y) = R⃗'x ↑ ι'y` for the relations and classes, if H implies that a predicative function gives x: ✱37·81 and
    ✱53·301. -/
theorem qprodPairL [Reducibility S] (R : Sym V (.rel m k)) (hx : QThm S (imp H (symGiven x))) (y : Sym V l) :
    QThm S (imp H (R ❘ₖ symPair x y =ₖ symRefCls R x ⇡ₖ symUnit y)) :=
  qeqTransUnder (qput (qsym37_81 R _ _)) (qsyl (qimgUnit R hx) (Double.symArrow.2.1 _ _ _))
/-- `(x ↓ y) | T = ι'x ↑ T⃖'y` likewise, T⃖'y being ẑ(yTz): ✱37·8. -/
theorem qprodPairR [Reducibility S] (x : Sym V k) (hy : QThm S (imp H (symGiven y))) (T : Sym V (.rel l n)) :
    QThm S (imp H (symPair x y ❘ₖ T =ₖ symUnit x ⇡ₖ symRelCls T y)) :=
  have e : QThm S (symRefCls T̆ₖ y =ₖ symRelCls T y) := qsymEqI ((qkfunReferents T̆ₖ).1 y) ((qkfunRelata T).1 y) fun _ =>
    qiffTrans (qmemReferents T̆ₖ _ y) (qiffTrans (qsym31_11 T y _) (qiffSymm (qmemRelata T y _)))
  qeqTransUnder (qput (qsym37_8 _ _ T)) (qsyl (qeqTransUnder (qimgUnit T̆ₖ hy) (qput e)) (Double.symArrow.2.2 _ _ _))
/-- `R | (x ↓ y) | T = R⃗'x ↑ T⃖'y` likewise: ✱55·571 and ✱37·81. -/
theorem qprodPairBoth [Reducibility S] (R : Sym V (.rel m k)) (hx : QThm S (imp H (symGiven x)))
    (hy : QThm S (imp H (symGiven y))) (T : Sym V (.rel l n)) :
    QThm S (imp H (R ❘ₖ symPair x y ❘ₖ T =ₖ symRefCls R x ⇡ₖ symRelCls T y)) :=
  qeqTransUnder (qput (qsym34_21 R _ T)) (qeqTransUnder (qsyl (qprodPairR x hy T) (Double.symRProd.2.2 R _ _))
    (qeqTransUnder (qput (qsym37_81 R _ _)) (qsyl (qimgUnit R hx) (Double.symArrow.2.1 _ _ _))))
/-- ẑ(yT̆z) = ẑ(zTy): S⃖ is S⃗ for the converse. -/
theorem qrelClsConv [Reducibility S] (T : Sym V (.rel n l)) (y : Sym V l) :
    QThm S (symRelCls T̆ₖ y =ₖ symRefCls T y) := qsymEqI ((qkfunRelata T̆ₖ).1 y) ((qkfunReferents T).1 y) fun _ =>
  qiffTrans (qmemRelata T̆ₖ y _) (qiffTrans (qsym31_11 T _ y) (qiffSymm (qmemReferents T _ y)))
end Products

/-- ✱55·57 `⊢ . R | (x ↓ y) = R⃗'x ↑ ι'y` [✱37·81 . ✱55·1 . ✱53·301] The hint, for the relation (`qprodPairL`). x and
    y have the premise of ✱55·1 (`not_qthm_star55_57_without_given_x`, `not_qthm_star55_57_without_given_y`). Nothing
    is asked of R. -/
theorem q55_57 [Reducibility S] (R : Sym V (.rel m k)) {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l}
    (hy : QThm S (symGiven y)) :
    QThm S (symCouple x y fun P => symDesc (R⃗ₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => R ❘ₖ P =ₖ α ⇡ₖ β) :=
  have hR := Arg.isKind (S := S) (.rel m l)
  QThm.mp (QThm.mp (QThm.mp hx (qprodPairL R (QL.t2_08 _) y)) (qiffMpr (((qrelReferents R).is hx).at2 (qrelIota.is hy)
      (G := fun α β => R ❘ₖ symPair x y =ₖ α ⇡ₖ β) (fun β => KMap.ext (fun α α' => Double.symArrow.2.1 α α' β)
        (Kind.ext_eqR hR _)) fun α => KMap.ext (fun β β' => Double.symArrow.2.2 α β β') (Kind.ext_eqR hR _))))
    (qiffMpr (qcouple hx hy (G := fun P => symDesc (R⃗ₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => R ❘ₖ P =ₖ α ⇡ₖ β)
      (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ =>
        KMap.ext (fun P P' => Double.symRProd.2.2 R P P') (Kind.ext_eqL hR _))))
/-- ✱55·571 `⊢ . (x ↓ y) | S = ι'x ↑ S⃖'y`. No hint in the print; ✱37·8 and ✱53·301 (`qprodPairR`). PM's S is `T`. x
    and y have the premise of ✱55·1 (`not_qthm_star55_571_without_given_x`, `not_qthm_star55_571_without_given_y`). -/
theorem q55_571 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y))
    (T : Sym V (.rel l n)) :
    QThm S (symCouple x y fun P => symDesc (ιₖ ʻₖ x) fun α => symDesc (T⃖ₖ ʻₖ y) fun β => P ❘ₖ T =ₖ α ⇡ₖ β) :=
  have hR := Arg.isKind (S := S) (.rel k n)
  QThm.mp (QThm.mp (QThm.mp hy (qprodPairR x (QL.t2_08 _) T)) (qiffMpr ((qrelIota.is hx).at2 ((qrelRelata T).is hy)
      (G := fun α β => symPair x y ❘ₖ T =ₖ α ⇡ₖ β) (fun β => KMap.ext (fun α α' => Double.symArrow.2.1 α α' β)
        (Kind.ext_eqR hR _)) fun α => KMap.ext (fun β β' => Double.symArrow.2.2 α β β') (Kind.ext_eqR hR _))))
    (qiffMpr (qcouple hx hy (G := fun P => symDesc (ιₖ ʻₖ x) fun α => symDesc (T⃖ₖ ʻₖ y) fun β => P ❘ₖ T =ₖ α ⇡ₖ β)
      (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ =>
        KMap.ext (fun P P' => Double.symRProd.2.1 P P' T) (Kind.ext_eqL hR _))))
/-- R | P | T is a function of P that preserves identity. -/
theorem qmapProdBoth [Reducibility S] (R : Sym V (.rel m k)) (T : Sym V (.rel l n)) :
    KMap S fun P : Sym V (.rel k l) => R ❘ₖ P ❘ₖ T := fun P P' =>
  qsyl (Double.symRProd.2.2 R P P') (Double.symRProd.2.1 _ _ T)
/-- ✱55·572 `⊢ . R | (x ↓ y) | S = R⃗'x ↑ S⃖'y` [✱55·571 . ✱37·81] The hint, for the relation, with ✱34·21, which PM
    leaves out (`qprodPairBoth`). R | P | S is (R | P) | S. PM's S is `T`. x and y have the premise of ✱55·1
    (`not_qthm_star55_572_without_given_x`, `not_qthm_star55_572_without_given_y`). -/
theorem q55_572 [Reducibility S] (R : Sym V (.rel m k)) {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l}
    (hy : QThm S (symGiven y)) (T : Sym V (.rel l n)) :
    QThm S (symCouple x y fun P => symDesc (R⃗ₖ ʻₖ x) fun α => symDesc (T⃖ₖ ʻₖ y) fun β => R ❘ₖ P ❘ₖ T =ₖ α ⇡ₖ β) :=
  have hR := Arg.isKind (S := S) (.rel m n)
  QThm.mp (QThm.mp (QThm.mp hx (qprodPairBoth R (QL.t2_08 _) (qput hy) T)) (qiffMpr (((qrelReferents R).is hx).at2
      ((qrelRelata T).is hy) (G := fun α β => R ❘ₖ symPair x y ❘ₖ T =ₖ α ⇡ₖ β)
      (fun β => KMap.ext (fun α α' => Double.symArrow.2.1 α α' β) (Kind.ext_eqR hR _))
      fun α => KMap.ext (fun β β' => Double.symArrow.2.2 α β β') (Kind.ext_eqR hR _))))
    (qiffMpr (qcouple hx hy
      (G := fun P => symDesc (R⃗ₖ ʻₖ x) fun α => symDesc (T⃖ₖ ʻₖ y) fun β => R ❘ₖ P ❘ₖ T =ₖ α ⇡ₖ β)
      (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => (qmapProdBoth R T).ext (Kind.ext_eqL hR _))))
/-- T̆⃖'y and T⃗'y enter into the same extensional propositions (✱32·24). -/
theorem qrelataConvAt [Reducibility S] (T : Sym V (.rel n l)) {y : Sym V l} (hy : QThm S (symGiven y))
    {G : Sym V (.cls n) → QF V} (hG : Kind.Ext S (Arg.el (.cls n)) G) :
    QThm S (iff (symDesc (T̆ₖ⃖ₖ ʻₖ y) G) (symDesc (T⃗ₖ ʻₖ y) G)) :=
  qiffTrans (((qrelRelata T̆ₖ).is hy).at hG) (qiffTrans (QThm.mp (qrelClsConv T y) (hG _ _))
    (qiffSymm (((qrelReferents T).is hy).at hG)))
/-- ✱55·573 `⊢ . R | (x ↓ y) | S̆ = R⃗'x ↑ S⃗'y` [✱55·572 S̆/S] With (S̆)⃖ = S⃗, which PM leaves out
    (`qrelataConvAt`). PM's S is `T`. x and y have the premise of ✱55·1 (`not_qthm_star55_573_without_given_x`,
    `not_qthm_star55_573_without_given_y`). -/
theorem q55_573 [Reducibility S] (R : Sym V (.rel m k)) {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l}
    (hy : QThm S (symGiven y)) (T : Sym V (.rel n l)) :
    QThm S (symCouple x y fun P => symDesc (R⃗ₖ ʻₖ x) fun α => symDesc (T⃗ₖ ʻₖ y) fun β => R ❘ₖ P ❘ₖ T̆ₖ =ₖ α ⇡ₖ β) :=
  QThm.mp (q55_572 R hx hy T̆ₖ) (qcoupleMono (G := fun P => symDesc (R⃗ₖ ʻₖ x) fun α => symDesc (T̆ₖ⃖ₖ ʻₖ y) fun β =>
      R ❘ₖ P ❘ₖ T̆ₖ =ₖ α ⇡ₖ β) fun P => qdescMono _ fun φ => qiffMp (qrelataConvAt T hy
    (G := fun β => R ❘ₖ P ❘ₖ T̆ₖ =ₖ Arg.app (.cls m) φ ⇡ₖ β)
    (KMap.ext (fun β β' => Double.symArrow.2.2 _ β β') (Kind.ext_eqR (Arg.isKind (.rel m n)) _))))

section Values
variable {H : QF V} {x : Sym V k} {y : Sym V l}
/-- G({(ια)(Φα)} ↑ {(ιβ)(Ψβ)}) . ≡ . G(α ↑ β) under H, if under H the descriptions are α and β in every extensional
    proposition. -/
theorem qcoupleOfUnder [Reducibility S] {Φ : Sym V (.cls k) → QF V} {Ψ : Sym V (.cls l) → QF V} {α : Sym V (.cls k)}
    {β : Sym V (.cls l)}
    (a : ∀ {G : Sym V (.cls k) → QF V}, Kind.Ext S (Arg.el (.cls k)) G → QThm S (imp H (iff (symDesc Φ G) (G α))))
    (b : ∀ {G : Sym V (.cls l) → QF V}, Kind.Ext S (Arg.el (.cls l)) G → QThm S (imp H (iff (symDesc Ψ G) (G β))))
    {G : Sym V (.rel k l) → QF V} (hG : Kind.Ext S (Arg.el (.rel k l)) G) :
    QThm S (imp H (iff (symCoupleOf Φ Ψ G) (G (α ⇡ₖ β)))) :=
  qimpIffTrans (a (G := fun α => symDesc Ψ fun β => G (α ⇡ₖ β)) (Kind.ext_desc _ fun _ =>
      KMap.ext (fun α α' => Double.symArrow.2.1 α α' _) hG))
    (b (G := fun β => G (α ⇡ₖ β)) (KMap.ext (fun β β' => Double.symArrow.2.2 _ β β') hG))
/-- G({(ια)(Φα)} ↑ {(ιβ)(Ψβ)}) is extensional in Z if G is, for every relation in the place of ↑ and its two sides. -/
theorem qextCoupleVia {j : Arg} {Φ : Sym V (.cls k) → QF V} {Ψ : Sym V (.cls l) → QF V}
    {F : Sym V j → Sym V (.rel k l) → QF V} (h : ∀ P, Kind.Ext S (Arg.el j) fun Z => F Z P) :
    Kind.Ext S (Arg.el j) fun Z => symCoupleOf Φ Ψ (F Z) :=
  Kind.ext_desc (F := fun α Z => symDesc Ψ fun β => F Z (α ⇡ₖ β)) Φ fun _ => Kind.ext_desc Ψ fun _ => h _
/-- ι'R'x is ŷ(yRx) under H, if H implies E!R'x: ✱53·31. -/
theorem qvalueUnder [Reducibility S] (R : Sym V (.rel m k)) (hE : QThm S (imp H (symE (R ʻₖ x))))
    {G : Sym V (.cls m) → QF V} (hG : Kind.Ext S (Arg.el (.cls m)) G) :
    QThm S (imp H (iff (symDesc (symFnVia ιₖ (fun u => u) (R ʻₖ x)) G) (G (symRefCls R x)))) :=
  qEOut hE fun θ => qsyl (QL.t3_27 _ _) (qimpIffTrans (qrelIota.viaUnder (R ʻₖ x) θ hG)
    (qsyl (qunitReferents R x θ) (hG _ _)))
end Values
/-- ✱55·58 `⊢ : E!R'x . ⊃ . R | (x ↓ y) = (R'x) ↓ y` [✱55·57 . ✱53·31 . ✱55·1] The hint, for the relation and the
    classes. y has the premise of ✱55·1 (`not_qthm_star55_58_without_given`). Nothing is asked of x, since E!R'x
    asserts that some φ! gives it. -/
theorem q55_58 [Reducibility S] (R : Sym V (.rel m k)) (x : Sym V k) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (imp (symE (R ʻₖ x)) (symCouple x y fun P =>
      symCoupleOf (symFnVia ιₖ (fun u => u) (R ʻₖ x)) (ιₖ ʻₖ y) fun Q => R ❘ₖ P =ₖ Q)) :=
  have hR := Arg.isKind (S := S) (.rel m l)
  have hx : QThm S (imp (symE (R ʻₖ x)) (symGiven x)) := qfnGiven R x
  have e : ∀ A : Sym V (.rel m l), QThm S (imp (symE (R ʻₖ x)) (iff
      (symCoupleOf (symFnVia ιₖ (fun u => u) (R ʻₖ x)) (ιₖ ʻₖ y) fun Q => A =ₖ Q) (A =ₖ symRefCls R x ⇡ₖ symUnit y))) :=
    fun A => qcoupleOfUnder (qvalueUnder R (QL.t2_08 _)) (qiotaUnder (qput hy)) (Kind.ext_eqR hR A)  -- ✱53·31
  qmprIff (qmprIff (qprodPairL R hx y) (e _)) (qcoupleUnder hx (qput hy) (G := fun P =>
      symCoupleOf (symFnVia ιₖ (fun u => u) (R ʻₖ x)) (ιₖ ʻₖ y) fun Q => R ❘ₖ P =ₖ Q)
    (qextCoupleVia fun _ =>
      KMap.ext (fun P P' => Double.symRProd.2.2 R P P') (Kind.ext_eqL hR _)))      -- ✱55·57
/-- ✱55·581 `⊢ : E!S̆'y . ⊃ . (x ↓ y) | S = x ↓ (S̆'y)`. No hint in the print; as ✱55·58, by ✱37·8 and ✱53·31. PM's S
    is `T`. x has the premise of ✱55·1 (`not_qthm_star55_581_without_given`). Nothing is asked of y. -/
theorem q55_581 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (y : Sym V l) (T : Sym V (.rel l n)) :
    QThm S (imp (symE (T̆ₖ ʻₖ y)) (symCouple x y fun P =>
      symCoupleOf (ιₖ ʻₖ x) (symFnVia ιₖ (fun u => u) (T̆ₖ ʻₖ y)) fun Q => P ❘ₖ T =ₖ Q)) :=
  have hR := Arg.isKind (S := S) (.rel k n)
  have hy : QThm S (imp (symE (T̆ₖ ʻₖ y)) (symGiven y)) := qfnGiven T̆ₖ y
  have e : ∀ A : Sym V (.rel k n), QThm S (imp (symE (T̆ₖ ʻₖ y)) (iff
      (symCoupleOf (ιₖ ʻₖ x) (symFnVia ιₖ (fun u => u) (T̆ₖ ʻₖ y)) fun Q => A =ₖ Q)
        (A =ₖ symUnit x ⇡ₖ symRefCls T̆ₖ y))) :=
    fun A => qcoupleOfUnder (qiotaUnder (qput hx)) (qvalueUnder T̆ₖ (QL.t2_08 _)) (Kind.ext_eqR hR A)  -- ✱53·31
  have p : QThm S (imp (symE (T̆ₖ ʻₖ y)) (symPair x y ❘ₖ T =ₖ symUnit x ⇡ₖ symRefCls T̆ₖ y)) :=
    qeqTransUnder (qput (qsym37_8 _ _ T)) (qsyl (qimgUnit T̆ₖ hy) (Double.symArrow.2.2 _ _ _))
  qmprIff (qmprIff p (e _)) (qcoupleUnder (qput hx) hy (G := fun P =>
      symCoupleOf (ιₖ ʻₖ x) (symFnVia ιₖ (fun u => u) (T̆ₖ ʻₖ y)) fun Q => P ❘ₖ T =ₖ Q)
    (qextCoupleVia fun _ =>
      KMap.ext (fun P P' => Double.symRProd.2.1 P P' T) (Kind.ext_eqL hR _)))      -- ✱55·571
/-- `R | (x ↓ y) | T = ŷ(yRx) ↑ ẑ(zT̆y)` for the relation, if H implies that predicative functions give x and y. -/
theorem qprodPairValue [Reducibility S] {H : QF V} (R : Sym V (.rel m k)) {x : Sym V k} (hx : QThm S (imp H (symGiven x)))
    {y : Sym V l} (hy : QThm S (imp H (symGiven y))) (T : Sym V (.rel l n)) :
    QThm S (imp H (R ❘ₖ symPair x y ❘ₖ T =ₖ symRefCls R x ⇡ₖ symRefCls T̆ₖ y)) :=
  qeqTransUnder (qput (qsym34_21 R _ T)) (qeqTransUnder (qsyl (qeqTransUnder (qput (qsym37_8 _ _ T))
      (qsyl (qimgUnit T̆ₖ hy) (Double.symArrow.2.2 _ _ _))) (Double.symRProd.2.2 R _ _))
    (qeqTransUnder (qput (qsym37_81 R _ _)) (qsyl (qimgUnit R hx) (Double.symArrow.2.1 _ _ _))))
/-- ✱55·582 `⊢ : E!R'x . E!S̆'y . ⊃ . R | (x ↓ y) | S = (R'x) ↓ (S̆'y)` [✱55·58·581] From ✱55·572 and ✱53·31 for the
    relation and the classes, not from the two propositions cited, of which ✱55·58 would be wanted at S̆'y, a
    description, in the place of y. PM's S is `T`. Nothing is asked of the letters. -/
theorem q55_582 [Reducibility S] (R : Sym V (.rel m k)) (x : Sym V k) (y : Sym V l) (T : Sym V (.rel l n)) :
    QThm S (imp (QF.and (symE (R ʻₖ x)) (symE (T̆ₖ ʻₖ y))) (symCouple x y fun P =>
      symCoupleOf (symFnVia ιₖ (fun u => u) (R ʻₖ x)) (symFnVia ιₖ (fun u => u) (T̆ₖ ʻₖ y)) fun Q => R ❘ₖ P ❘ₖ T =ₖ Q)) :=
  let H : QF V := QF.and (symE (R ʻₖ x)) (symE (T̆ₖ ʻₖ y))
  have hR := Arg.isKind (S := S) (.rel m n)
  have hx : QThm S (imp H (symGiven x)) := qsyl (QL.t3_26 _ _) (qfnGiven R x)
  have hy : QThm S (imp H (symGiven y)) := qsyl (QL.t3_27 _ _) (qfnGiven T̆ₖ y)
  have e : ∀ A : Sym V (.rel m n), QThm S (imp H (iff
      (symCoupleOf (symFnVia ιₖ (fun u => u) (R ʻₖ x)) (symFnVia ιₖ (fun u => u) (T̆ₖ ʻₖ y)) fun Q => A =ₖ Q)
        (A =ₖ symRefCls R x ⇡ₖ symRefCls T̆ₖ y))) :=
    fun A => qcoupleOfUnder (qvalueUnder R (QL.t3_26 _ _)) (qvalueUnder T̆ₖ (QL.t3_27 _ _)) (Kind.ext_eqR hR A)
  qmprIff (qmprIff (qprodPairValue R hx hy T) (e _)) (qcoupleUnder hx hy (G := fun P =>
      symCoupleOf (symFnVia ιₖ (fun u => u) (R ʻₖ x)) (symFnVia ιₖ (fun u => u) (T̆ₖ ʻₖ y)) fun Q => R ❘ₖ P ❘ₖ T =ₖ Q)
    (qextCoupleVia fun _ => (qmapProdBoth R T).ext (Kind.ext_eqL hR _)))
/-- `R | (x ↓ y) | T̆ = ŷ(yRx) ↑ ẑ(zTy)` likewise; ✱31·33 for T̆̆. -/
theorem qprodPairConv [Reducibility S] {H : QF V} (R : Sym V (.rel m k)) {x : Sym V k} (hx : QThm S (imp H (symGiven x)))
    {y : Sym V l} (hy : QThm S (imp H (symGiven y))) (T : Sym V (.rel n l)) :
    QThm S (imp H (R ❘ₖ symPair x y ❘ₖ T̆ₖ =ₖ symRefCls R x ⇡ₖ symRefCls T y)) :=
  qeqTransUnder (qprodPairBoth R hx hy T̆ₖ) (qput (QThm.mp (qrelClsConv T y) (Double.symArrow.2.2 _ _ _)))
/-- ✱55·583 `⊢ : E!R'x . E!S'y . ⊃ . R | (x ↓ y) | S̆ = (R'x) ↓ (S'y)` [✱55·582 S̆/S] As ✱55·582, from ✱55·573. PM's S
    is `T`. Nothing is asked of the letters. -/
theorem q55_583 [Reducibility S] (R : Sym V (.rel m k)) (x : Sym V k) (y : Sym V l) (T : Sym V (.rel n l)) :
    QThm S (imp (QF.and (symE (R ʻₖ x)) (symE (T ʻₖ y))) (symCouple x y fun P =>
      symCoupleOf (symFnVia ιₖ (fun u => u) (R ʻₖ x)) (symFnVia ιₖ (fun u => u) (T ʻₖ y)) fun Q => R ❘ₖ P ❘ₖ T̆ₖ =ₖ Q)) :=
  let H : QF V := QF.and (symE (R ʻₖ x)) (symE (T ʻₖ y))
  have hR := Arg.isKind (S := S) (.rel m n)
  have hx : QThm S (imp H (symGiven x)) := qsyl (QL.t3_26 _ _) (qfnGiven R x)
  have hy : QThm S (imp H (symGiven y)) := qsyl (QL.t3_27 _ _) (qfnGiven T y)
  have e : ∀ A : Sym V (.rel m n), QThm S (imp H (iff
      (symCoupleOf (symFnVia ιₖ (fun u => u) (R ʻₖ x)) (symFnVia ιₖ (fun u => u) (T ʻₖ y)) fun Q => A =ₖ Q)
        (A =ₖ symRefCls R x ⇡ₖ symRefCls T y))) :=
    fun A => qcoupleOfUnder (qvalueUnder R (QL.t3_26 _ _)) (qvalueUnder T (QL.t3_27 _ _)) (Kind.ext_eqR hR A)
  qmprIff (qmprIff (qprodPairConv R hx hy T) (e _)) (qcoupleUnder hx hy (G := fun P =>
      symCoupleOf (symFnVia ιₖ (fun u => u) (R ʻₖ x)) (symFnVia ιₖ (fun u => u) (T ʻₖ y)) fun Q => R ❘ₖ P ❘ₖ T̆ₖ =ₖ Q)
    (qextCoupleVia fun _ => (qmapProdBoth R T̆ₖ).ext (Kind.ext_eqL hR _)))

/-- G{A'(x ↓ y)} . ≡ . G(FP), P being the relation, under H, if H implies that predicative functions give x and y, for an A
    that belongs to F and an extensional G. -/
theorem KRel.atCoupleUnder [Reducibility S] {H : QF V} {A : Sym V (.rel m (.rel k l))} {F : Sym V (.rel k l) → Sym V m}
    (h : KRel S A F) {x : Sym V k} (hx : QThm S (QF.imp H (symGiven x))) {y : Sym V l} (hy : QThm S (QF.imp H (symGiven y)))
    {G : Sym V m → QF V} (hG : Kind.Ext S (Arg.el m) G) :
    QThm S (QF.imp H (iff (symDesc (symFnCouple A x y) G) (G (F (symPair x y))))) :=
  qdescPutUnder hG (qput (h.1.1 _)) fun χ => qimpIffTransR (qcoupleUnder hx hy (qextHoldsR A (Arg.app m χ)))
    (h.val (Arg.app m χ) (qgivenPair x y))
/-- ✱55·6 `⊢ . (R ‖ S̆)'(z ↓ w) = R⃗'z ↑ S⃗'w` [✱55·573 . ✱43·112] PM's S is `T`. z and w have the premise of ✱55·1
    (`not_qthm_star55_6_without_given_z`, `not_qthm_star55_6_without_given_w`). -/
theorem q55_6 [Reducibility S] (R : Sym V (.rel m k)) (T : Sym V (.rel n l)) {z : Sym V k} (hz : QThm S (symGiven z))
    {w : Sym V l} (hw : QThm S (symGiven w)) :
    QThm S (symDesc (symFnCouple (R ‖ₖ T̆ₖ) z w) fun P => symDesc (R⃗ₖ ʻₖ z) fun α => symDesc (T⃗ₖ ʻₖ w) fun β =>
      P =ₖ α ⇡ₖ β) :=
  have hR := Arg.isKind (S := S) (.rel m n)
  QThm.mp (QThm.mp (QThm.mp hz (qprodPairConv R (QL.t2_08 _) (qput hw) T)) (qiffMpr (((qrelReferents R).is hz).at2
      ((qrelReferents T).is hw) (G := fun α β => R ❘ₖ symPair z w ❘ₖ T̆ₖ =ₖ α ⇡ₖ β)
      (fun β => KMap.ext (fun α α' => Double.symArrow.2.1 α α' β) (Kind.ext_eqR hR _))
      fun α => KMap.ext (fun β β' => Double.symArrow.2.2 α β β') (Kind.ext_eqR hR _))))  -- ✱55·573
    (qiffMpr (((qrelPar R T̆ₖ).atCouple hz hw).at (G := fun P => symDesc (R⃗ₖ ʻₖ z) fun α => symDesc (T⃗ₖ ʻₖ w) fun β =>
      P =ₖ α ⇡ₖ β) (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL hR _)))  -- ✱43·112
/-- ✱55·61 `⊢ : E!R'z . E!S'w . ⊃ . (R ‖ S̆)'(z ↓ w) = (R'z) ↓ (S'w)` [✱55·583 . ✱43·112] PM's S is `T`. Nothing is
    asked of the letters. -/
theorem q55_61 [Reducibility S] (R : Sym V (.rel m k)) (T : Sym V (.rel n l)) (z : Sym V k) (w : Sym V l) :
    QThm S (imp (QF.and (symE (R ʻₖ z)) (symE (T ʻₖ w))) (symDesc (symFnCouple (R ‖ₖ T̆ₖ) z w) fun P =>
      symCoupleOf (symFnVia ιₖ (fun u => u) (R ʻₖ z)) (symFnVia ιₖ (fun u => u) (T ʻₖ w)) fun Q => P =ₖ Q)) :=
  let H : QF V := QF.and (symE (R ʻₖ z)) (symE (T ʻₖ w))
  have hR := Arg.isKind (S := S) (.rel m n)
  have hz : QThm S (imp H (symGiven z)) := qsyl (QL.t3_26 _ _) (qfnGiven R z)
  have hw : QThm S (imp H (symGiven w)) := qsyl (QL.t3_27 _ _) (qfnGiven T w)
  qmprIff (qmprIff (qprodPairConv R hz hw T) (qcoupleOfUnder (qvalueUnder R (QL.t3_26 _ _))
      (qvalueUnder T (QL.t3_27 _ _)) (Kind.ext_eqR hR (R ❘ₖ symPair z w ❘ₖ T̆ₖ))))   -- ✱55·583
    ((qrelPar R T̆ₖ).atCoupleUnder hz hw (G := fun P =>                            -- ✱43·112
      symCoupleOf (symFnVia ιₖ (fun u => u) (R ʻₖ z)) (symFnVia ιₖ (fun u => u) (T ʻₖ w)) fun Q => P =ₖ Q)
      (qextCoupleVia fun _ => Kind.ext_eqL hR _))

/-- `p . q . ∨ . r . s : ≡ . p`, if q and ∼s, all under H -/
theorem qonlyFirst {H p q r s : QF V} (h1 : QThm S (imp H q)) (h2 : QThm S (imp H (.neg s))) :
    QThm S (imp H (iff (.or (QF.and p q) (QF.and r s)) p)) :=
  qiffUnder (qsyl (qcomp (qput (QL.t3_26 p q)) (qsyl (qsyl h2 (QThm.mp (QL.t3_27 r s) (QL.t2_16 _ _))) (QL.t2_21 _ p)))
      (QL.t3_44 _ _ _)) (qsyl h1 (qsyl (QL.t3_21 _ _) (QThm.mp (QL.t2_2 _ _) (QL.t2_05 _ _ _))))
/-- A'Y = X from uAY . ≡ᵤ . u = X, under H, if H implies that a predicative function gives X (✱30·3). -/
theorem qvalueIs [Reducibility S] {H : QF V} {A : Sym V (.rel m n)} {Y : Sym V n} {X : Sym V m}
    (hX : QThm S (imp H (symGiven X))) (h : ∀ χ, QThm S (imp H (iff (symHolds (Arg.app m χ) A Y) (Arg.app m χ =ₖ X)))) :
    QThm S (imp H (symDesc (A ʻₖ Y) fun u => u =ₖ X)) :=
  qmprIff (qreflUnder hX) (qdescPutUnder (Kind.ext_eqL (Arg.isKind m) X) hX h)
/-- ✱55·62 `⊢ : z ≠ w . S = x ↓ z ⊍ y ↓ w . ⊃ . S'z = x . S'w = y`. PM's Dem., line by line; for (1) ✱23·34 is wanted
    beside ✱55·13, which together are ✱55·4. PM's S is `T`. Nothing is asked of the letters: the hypothesis asserts
    that some φ! gives them. -/
theorem q55_62 [Reducibility S] (T : Sym V (.rel k l)) (x y : Sym V k) (z w : Sym V l) :
    QThm S (imp (QF.and (z ≠ₖ w) (symCouple x z fun P => symCouple y w fun Q => T =ₖ P ⊍ₖ Q))
      (QF.and (symDesc (T ʻₖ z) fun u => u =ₖ x) (symDesc (T ʻₖ w) fun u => u =ₖ y))) :=
  let N : QF V := symCouple x z fun P => symCouple y w fun Q => T =ₖ P ⊍ₖ Q
  let H : QF V := QF.and (z ≠ₖ w) N
  have n : QThm S (imp H (z ≠ₖ w)) := QL.t3_26 _ _
  have s := fun u v => qsyl (QL.t3_27 (z ≠ₖ w) N) (qsumAt T x y z w u v)
  have g := qsyl (QL.t3_27 (z ≠ₖ w) N) (qeqSumGiven T x y z w)
  have g1 := qsyl g (QL.t3_26 _ _)
  have g2 := qsyl g (QL.t3_27 _ _)
  have hz := qsyl g1 (QL.t3_27 _ _)
  have hw := qsyl g2 (QL.t3_27 _ _)
  qcomp (qvalueIs (qsyl g1 (QL.t3_26 _ _)) fun _ => qimpIffTrans (s _ z) (qonlyFirst (qreflUnder hz) n))
                                                                                  -- ✱55·13 (1).✱13·15 (2)
    (qvalueIs (qsyl g2 (QL.t3_26 _ _)) fun _ => qimpIffTrans (s _ w) (qimpIffTransL (QL.t4_31 _ _)
      (qonlyFirst (qreflUnder hw) (qsyl n (qiffMp (qiffNeg (qsym13_16 z w)))))))    -- Similarly (3) (2).(3).✱30·3
/-- ✱55·621 `⊢ : x ≠ y . S = x ↓ z ⊍ y ↓ w . ⊃ . S̆'x = z . S̆'y = w` [Proof as in ✱55·62] With ✱31·11. PM's S is `T`.
    Nothing is asked of the letters. -/
theorem q55_621 [Reducibility S] (T : Sym V (.rel k l)) (x y : Sym V k) (z w : Sym V l) :
    QThm S (imp (QF.and (x ≠ₖ y) (symCouple x z fun P => symCouple y w fun Q => T =ₖ P ⊍ₖ Q))
      (QF.and (symDesc (T̆ₖ ʻₖ x) fun u => u =ₖ z) (symDesc (T̆ₖ ʻₖ y) fun u => u =ₖ w))) :=
  let N : QF V := symCouple x z fun P => symCouple y w fun Q => T =ₖ P ⊍ₖ Q
  let H : QF V := QF.and (x ≠ₖ y) N
  have n : QThm S (imp H (x ≠ₖ y)) := QL.t3_26 _ _
  have s : ∀ (u : Sym V k) (v : Sym V l), QThm S (imp H (iff (symHolds v T̆ₖ u)
      (.or (QF.and (v =ₖ z) (u =ₖ x)) (QF.and (v =ₖ w) (u =ₖ y))))) := fun u v =>
    qimpIffTransL (qsym31_11 T u v) (qimpIffTransR (qsyl (QL.t3_27 (x ≠ₖ y) N) (qsumAt T x y z w u v))
      (qorIffCongr (QL.t4_3 _ _) (QL.t4_3 _ _)))
  have g := qsyl (QL.t3_27 (x ≠ₖ y) N) (qeqSumGiven T x y z w)
  have g1 := qsyl g (QL.t3_26 _ _)
  have g2 := qsyl g (QL.t3_27 _ _)
  have hx := qsyl g1 (QL.t3_26 _ _)
  have hy := qsyl g2 (QL.t3_26 _ _)
  qcomp (qvalueIs (qsyl g1 (QL.t3_27 _ _)) fun _ => qimpIffTrans (s x _) (qonlyFirst (qreflUnder hx) n))
    (qvalueIs (qsyl g2 (QL.t3_27 _ _)) fun _ => qimpIffTrans (s y _) (qimpIffTransL (QL.t4_31 _ _)
      (qonlyFirst (qreflUnder hy) (qsyl n (qiffMp (qiffNeg (qsym13_16 x y)))))))

/-! ## ✱55·63 to ✱55·64: propositions that belong to ✱43 -/

section Par
variable (P R : Sym V (.rel k l)) (Q T : Sym V (.rel m n))
/-- `x{P | (y ↓ z) | Q}w . ≡ . xPy . zQw`, for y and z that predicative functions give. -/
theorem qparAt [Reducibility S] {y : Sym V l} (hy : QThm S (symGiven y)) {z : Sym V m} (hz : QThm S (symGiven z))
    (x : Sym V k) (w : Sym V n) :
    QThm S (iff (symHolds x (P ❘ₖ symPair y z ❘ₖ Q) w) (QF.and (symHolds x P y) (symHolds z Q w))) :=
  calc symHolds x (P ❘ₖ symPair y z ❘ₖ Q) w
      ≡ symEx (fun v => symEx fun u => QF.and (QF.and (u =ₖ y) (v =ₖ z)) (QF.and (symHolds x P u) (symHolds v Q w))) :=
        qiffTrans (qsym34_1 _ Q x w) (q10_11_281 fun _ => qiffTrans (qandCongrL _ (qsym34_1 P _ x _)) (qiffTrans
          (qiffSymm (qex_and_perm _ _)) (q10_11_281 fun _ => qiffTrans (qandCongrL _ (qiffTrans
            (qandCongrR _ (qpairAt _ y _ z)) (QL.t4_3 _ _))) (QL.t4_32 _ _ _))))   -- ✱34·1 [✱55·13
    _ ≡ QF.and (symHolds x P y) (symHolds z Q w) := qiffTrans (q11_23 _) (QThm.mp hy (qsym13_22Under
        (ψ := fun u v => QF.and (symHolds x P u) (symHolds v Q w))
        (.ofExt (Kind.ext_and (qextHoldsR P x) (Kind.ext_const _))
          fun _ => Kind.ext_and (Kind.ext_const _) (qextHoldsL Q w))
        (QL.t2_08 _) (qput hz)))                                                  -- .✱13·22]
/-- `P ‖ Q = R ‖ T . ⊃ : xPy . zQw . ≡ . xRy . zTw`, for y and z that predicative functions give. -/
theorem qparPairs [Reducibility S] {y : Sym V l} (hy : QThm S (symGiven y)) {z : Sym V m} (hz : QThm S (symGiven z))
    (x : Sym V k) (w : Sym V n) :
    QThm S (imp (P ‖ₖ Q =ₖ R ‖ₖ T) (iff (QF.and (symHolds x P y) (symHolds z Q w))
      (QF.and (symHolds x R y) (symHolds z T w)))) :=
  let X : Sym V (.rel k n) := P ❘ₖ symPair y z ❘ₖ Q
  have g := qgivenPair (S := S) y z
  have a : QThm S (symHolds X (P ‖ₖ Q) (symPair y z)) := QThm.mp ((Arg.isKind (.rel k n)).reflX (qgivenRProd _ _))
    (qiffMpr ((qrelPar P Q).val X g))
  have b : QThm S (imp (P ‖ₖ Q =ₖ R ‖ₖ T) (X =ₖ R ❘ₖ symPair y z ❘ₖ T)) :=
    qsyl (qmpIff (qput a) (qextHoldsAny X (symPair y z) _ _)) (qiffMp ((qrelPar R T).val X g))  -- ✱43·112
  qimpIffTransL (qiffSymm (qparAt P Q hy hz x w)) (qimpIffTransR (qsyl b (qextHoldsAny x w _ _)) (qparAt R T hy hz x w))
variable {P R Q T}
/-- P ‖ Q = R ‖ T, if P = R and Q = T. -/
theorem qparMap [Reducibility S] : QThm S (imp (QF.and (P =ₖ R) (Q =ₖ T)) (P ‖ₖ Q =ₖ R ‖ₖ T)) :=
  qsymEqRH (qgivenRProd _ _) (qgivenRProd _ _) fun _ θ =>
    let X := Arg.app (V := V) (.rel l m) θ
    have g := (Arg.isKind (S := S) (.rel l m)).red_p θ
    qimpIffTransL ((qrelPar P Q).val _ g) (qimpIffTransR (qsyl (qeqTransUnder
        (qsyl (qsyl (QL.t3_26 _ _) (Double.symRProd.2.1 P R X)) (Double.symRProd.2.1 _ _ Q))
        (qsyl (QL.t3_27 _ _) (Double.symRProd.2.2 (R ❘ₖ X) Q T)))
      ((Arg.isKind (.rel k n)).congrR _ _ _)) (qiffSymm ((qrelPar R T).val _ g)))
/-- `p . q ≡ r . s : q . s : ⊃ : p ≡ r` (✱4·73) -/
theorem qdropPair (p q r s : QF V) : QThm S (imp (QF.and (iff (QF.and p q) (QF.and r s)) (QF.and q s)) (iff p r)) :=
  qimpIffTrans (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (QL.t4_73 p q)) (qimpIffTrans (QL.t3_26 _ _)
    (qimpIffSymm (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (QL.t4_73 r s))))
/-- PM's Dem. of ✱55·63, if H implies that predicative functions give P and R, and the hypothesis. -/
theorem qparLeft [Reducibility S] {H : QF V} (hP : QThm S (imp H (symGiven P))) (hR : QThm S (imp H (symGiven R)))
    (h : QThm S (imp H (P ‖ₖ Q =ₖ R ‖ₖ T))) (e : QThm S (imp H (∃̇!ₖ Q ∩̇ₖ T))) : QThm S (imp H (P =ₖ R)) :=
  qsyl (qcomp (QL.t2_08 _) e) (qexR fun ζ => qexR fun ω =>
    qrelEqUnder (qsyl (QL.t3_26 _ _) hP) (qsyl (QL.t3_26 _ _) hR) fun φ θ => qsyl
      (qandMono (qsyl h (qparPairs P R Q T ((Arg.isKind l).red_p θ) ((Arg.isKind m).red_p ζ) (Arg.app k φ) (Arg.app n ω)))
        (qiffMp (qsym23_33 Q T _ _))) (qdropPair _ _ _ _))                        -- [✱4·73] (1) (1).✱10·11.✱11·35 (2)
/-- The same for ✱55·631. -/
theorem qparRight [Reducibility S] {H : QF V} (hQ : QThm S (imp H (symGiven Q))) (hT : QThm S (imp H (symGiven T)))
    (h : QThm S (imp H (P ‖ₖ Q =ₖ R ‖ₖ T))) (e : QThm S (imp H (∃̇!ₖ P ∩̇ₖ R))) : QThm S (imp H (Q =ₖ T)) :=
  qsyl (qcomp (QL.t2_08 _) e) (qexR fun ξ => qexR fun η =>
    qrelEqUnder (qsyl (QL.t3_26 _ _) hQ) (qsyl (QL.t3_26 _ _) hT) fun φ θ => qsyl
      (qandMono (qimpIffTransL (QL.t4_3 _ _) (qimpIffTransR (qsyl h (qparPairs P R Q T ((Arg.isKind l).red_p η)
          ((Arg.isKind m).red_p φ) (Arg.app k ξ) (Arg.app n θ))) (QL.t4_3 _ _)))
        (qiffMp (qsym23_33 P R _ _))) (qdropPair _ _ _ _))
end Par
/-- ✱55·63 `⊢ : ∃̇!Q ∩̇ S . P ‖ Q = R ‖ S . ⊃ . P = R`. PM's Dem. (`qparLeft`), with ✱10·23 used twice in place of
    ✱11·35. PM's S is `T`. P and R have the premise that some φ! gives them, which PM does not print
    (`not_qthm_star55_63_without_given_P`, `not_qthm_star55_63_without_given_R`). Nothing is asked of Q and S. -/
theorem q55_63 [Reducibility S] {P R : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (hR : QThm S (symGiven R))
    (Q T : Sym V (.rel m n)) : QThm S (imp (QF.and (∃̇!ₖ Q ∩̇ₖ T) (P ‖ₖ Q =ₖ R ‖ₖ T)) (P =ₖ R)) :=
  qparLeft (qput hP) (qput hR) (QL.t3_27 _ _) (QL.t3_26 _ _)
/-- ✱55·631 `⊢ : ∃̇!P ∩̇ R . P ‖ Q = R ‖ S . ⊃ . Q = S` [Proof as in ✱55·63] PM's S is `T`. Q and S have the premise
    that some φ! gives them, which PM does not print (`not_qthm_star55_631_without_given_Q`,
    `not_qthm_star55_631_without_given_S`). Nothing is asked of P and R. -/
theorem q55_631 [Reducibility S] (P R : Sym V (.rel k l)) {Q T : Sym V (.rel m n)} (hQ : QThm S (symGiven Q))
    (hT : QThm S (symGiven T)) : QThm S (imp (QF.and (∃̇!ₖ P ∩̇ₖ R) (P ‖ₖ Q =ₖ R ‖ₖ T)) (Q =ₖ T)) :=
  qparRight (qput hQ) (qput hT) (QL.t3_27 _ _) (QL.t3_26 _ _)
/-- ✱55·632 `⊢ : P ‖ Q = R ‖ S . ∃̇!P . ∃̇!Q . ⊃ . ∃̇!P ∩̇ R . ∃̇!Q ∩̇ S`. PM's Dem.; its lines up to [✱55·13.✱13·22]
    are `qparPairs`. PM's S is `T`. Nothing is asked of the letters. -/
theorem q55_632 [Reducibility S] (P R : Sym V (.rel k l)) (Q T : Sym V (.rel m n)) :
    QThm S (imp (QF.and (QF.and (P ‖ₖ Q =ₖ R ‖ₖ T) (∃̇!ₖ P)) (∃̇!ₖ Q)) (QF.and (∃̇!ₖ P ∩̇ₖ R) (∃̇!ₖ Q ∩̇ₖ T))) :=
  let E : QF V := P ‖ₖ Q =ₖ R ‖ₖ T
  have a : ∀ ξ η ζ ω, QThm S (imp (QF.and (QF.and E (symHolds (Arg.app m ζ) Q (Arg.app n ω)))
      (symHolds (Arg.app k ξ) P (Arg.app l η))) (QF.and (∃̇!ₖ P ∩̇ₖ R) (∃̇!ₖ Q ∩̇ₖ T))) := fun ξ η ζ ω =>
    let H : QF V := QF.and (QF.and E (symHolds (Arg.app m ζ) Q (Arg.app n ω))) (symHolds (Arg.app k ξ) P (Arg.app l η))
    have hP : QThm S (imp H (symHolds (Arg.app k ξ) P (Arg.app l η))) := QL.t3_27 _ _
    have hQ : QThm S (imp H (symHolds (Arg.app m ζ) Q (Arg.app n ω))) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
    have b := qmpIff (qcomp hP hQ) (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qparPairs P R Q T
      ((Arg.isKind l).red_p η) ((Arg.isKind m).red_p ζ) (Arg.app k ξ) (Arg.app n ω)))  -- ✱55·13.✱43·112.✱34·1.✱13·22
    qcomp (qsyl (qsyl (qcomp hP (qsyl b (QL.t3_26 _ _))) (qiffMpr (qsym23_33 P R _ _))) (qexHolds _ _ _))
      (qsyl (qsyl (qcomp hQ (qsyl b (QL.t3_27 _ _))) (qiffMpr (qsym23_33 Q T _ _))) (qexHolds _ _ _))  -- [✱4·7]
  qexR fun ζ => qexR fun ω => qsyl (qcomp (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _))
    (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qexR fun ξ => qexR fun η => a ξ η ζ ω)
/-- One half of ✱55·64: `P ‖ Q = R ‖ T . ∃̇!P . ∃̇!Q . ⊃ . P = R . Q = T`. -/
theorem qparSame [Reducibility S] (P R : Sym V (.rel k l)) (Q T : Sym V (.rel m n)) :
    QThm S (imp (QF.and (QF.and (P ‖ₖ Q =ₖ R ‖ₖ T) (∃̇!ₖ P)) (∃̇!ₖ Q)) (QF.and (P =ₖ R) (Q =ₖ T))) :=
  have c := q55_632 (S := S) P R Q T                                              -- ✱55·632
  have g : ∀ {i j : Arg} (A B : Sym V (.rel i j)), QThm S (imp (∃̇!ₖ A ∩̇ₖ B) (symGiven B)) := fun A B =>
    QThm.mp (q10_11 fun _ => QThm.mp (q10_11 fun _ => qsyl (qsyl (qiffMp (qsym23_33 A B _ _)) (QL.t3_27 _ _))
      (qholdsGivenM _ B _)) (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _))
  have e := qsyl (QL.t3_26 (QF.and (P ‖ₖ Q =ₖ R ‖ₖ T) (∃̇!ₖ P)) (∃̇!ₖ Q)) (QL.t3_26 _ _)
  qcomp (qparLeft (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qnonemptyRGiven P)) (qsyl (qsyl c (QL.t3_26 _ _)) (g P R)) e
      (qsyl c (QL.t3_27 _ _)))                                                    -- ✱55·63
    (qparRight (qsyl (QL.t3_27 _ _) (qnonemptyRGiven Q)) (qsyl (qsyl c (QL.t3_27 _ _)) (g Q T)) e
      (qsyl c (QL.t3_26 _ _)))                                                    -- ✱55·631
/-- ✱55·64 `⊢ :. ∃̇!P . ∃̇!Q . ∨ . ∃̇!R . ∃̇!S : ⊃ : P ‖ Q = R ‖ S . ≡ . P = R . Q = S` [✱55·63·631·632] The hint, for
    one term of the hypothesis (`qparSame`) and then for the other with P, Q and R, S exchanged. PM's S is `T`.
    Nothing is asked of the letters: ∃̇!P asserts that some φ! gives P. -/
theorem q55_64 [Reducibility S] (P R : Sym V (.rel k l)) (Q T : Sym V (.rel m n)) :
    QThm S (imp (.or (QF.and (∃̇!ₖ P) (∃̇!ₖ Q)) (QF.and (∃̇!ₖ R) (∃̇!ₖ T)))
      (iff (P ‖ₖ Q =ₖ R ‖ₖ T) (QF.and (P =ₖ R) (Q =ₖ T)))) :=
  let E : QF V := P ‖ₖ Q =ₖ R ‖ₖ T
  have r : ∀ {a b c : QF V}, QThm S (imp (QF.and (QF.and E a) b) c) → QThm S (imp (QF.and a b) (imp E c)) := fun h =>
    QThm.mp (qsyl (qiffMp (qiffTrans (QL.t4_3 _ _) (qiffSymm (QL.t4_32 _ _ _)))) h) (QL.t3_3 _ _ _)
  have a := r (qparSame P R Q T)
  have b : QThm S (imp (QF.and (∃̇!ₖ R) (∃̇!ₖ T)) (imp E (QF.and (P =ₖ R) (Q =ₖ T)))) :=
    r (qsyl (qandMono (qandMono ((Arg.isKind _).symm _ _) (QL.t2_08 _)) (QL.t2_08 _)) (qsyl (qparSame R P T Q)
      (qandMono ((Arg.isKind _).symm _ _) ((Arg.isKind _).symm _ _))))
  qiffUnder (QThm.mp (qandI a b) (QL.t3_44 _ _ _)) (qput qparMap)

/-! ## The notions for terms -/

/-- For terms x ↓ y is ι'x ↑ ι'y and x↓ is R̂ŷ(R = x ↓ y), in the notation of the earlier files but for ι. -/
theorem check_star55_01 {a b : Ty} (x : V a) (y : V b) (G : (V a → V b → QF V) → QF V) :
    @symCouple V (.ind a) (.ind b) x y G = descCls (fun α =>
      symHolds (k := .cls (.ind a)) (l := .ind a) α ιₖ x) (fun α =>
      descCls (fun β => symHolds (k := .cls (.ind b)) (l := .ind b) β ιₖ y) fun β => G (α ⇡ β)) ∧
    @symDownL V (.ind a) (.ind b) x = fun R y => @symCouple V (.ind a) (.ind b) x y fun P => relEq R P := ⟨rfl, rfl⟩
/-- ✱55·13 and the first link of ✱55·202 for terms: nothing is asked of them, and ✱55·132 holds without a premise. -/
theorem check_star55_terms [Reducibility S] {a b : Ty} (x z : V a) (y w : V b) :
    QThm S (iff (@symCouple V (.ind a) (.ind b) x y fun P => relHolds z P w) (QF.and (ident z x) (ident w y))) ∧
    QThm S (iff (@symCouple V (.ind a) (.ind b) x y fun P => @symCouple V (.ind a) (.ind b) z w fun Q => relEq P Q)
      (QF.and (ident x z) (ident y w))) ∧
    QThm S (@symCouple V (.ind a) (.ind b) x y fun P => relHolds x P y) :=
  ⟨q55_13 (k := .ind a) (l := .ind b) z x w y,
    QThm.mp (q55_202 (k := .ind a) (l := .ind b) x z y w) (QL.t3_26 _ _),
    q55_132 (k := .ind a) (l := .ind b) (Arg.given_ind x) (Arg.given_ind y)⟩
/-- Where a and b are terms every ψ(a, b) has the property that ✱55·41 and ✱55·42 ask of it: ✱13·12 for each. -/
theorem check_star55_41_terms [Reducibility S] {a b : Ty} (ψ : V a → V b → QF V) (x : V a) (y : V b) :
    PairExt (k := .ind a) (l := .ind b) S ψ x y := .ofExt (Kind.ext_ind _) fun _ => Kind.ext_ind _
/-- R = x ↓ y ⊍ x ↓ y, for the sum of the relation with itself. -/
theorem qtwiceSum [Reducibility S] {x : Sym V k} {y : Sym V l} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (symCouple x y fun P => symCouple x y fun Q => symPair x y ⊍ₖ symPair x y =ₖ P ⊍ₖ Q) :=
  have hR := Arg.isKind (S := S) (.rel k l)
  have e := Kind.ext_eqR hR (symPair x y ⊍ₖ symPair x y)
  QThm.mp (hR.reflX (qgivenRUnion _ _)) (qiffMpr (qcouple2 hx hy hx hy (G := fun P Q =>
      symPair x y ⊍ₖ symPair x y =ₖ P ⊍ₖ Q)
    (fun Q => (qmapRUnionL Q).ext e) fun P => (qmapRUnionR P).ext e))
/-- Where predicative functions give x and y, ✱55·41 for every R, with x and y for z and w, gives one half of what it
    asks of ψ there: that ψ(x, y) implies ψ(a, b), if a = x and b = y; -/
theorem check_star55_41_needed [Reducibility S] {x : Sym V k} {y : Sym V l} (hx : QThm S (symGiven x))
    (hy : QThm S (symGiven y)) {ψ : Sym V k → Sym V l → QF V}
    (h : ∀ R : Sym V (.rel k l), QThm S (imp (symCouple x y fun P => symCouple x y fun Q => R =ₖ P ⊍ₖ Q)
      (iff (symAll fun a => symAll fun b => imp (symHolds a R b) (ψ a b)) (QF.and (ψ x y) (ψ x y))))) (φ : V k.ty)
        (θ : V l.ty) :
    QThm S (imp (QF.and (Arg.app k φ =ₖ x) (Arg.app l θ =ₖ y)) (imp (ψ x y) (ψ (Arg.app k φ) (Arg.app l θ)))) :=
  let R : Sym V (.rel k l) := symPair x y ⊍ₖ symPair x y
  qsyl (qsyl (QL.t2_2 _ _) (qiffMpr (qpairsAt (Arg.app k φ) x x (Arg.app l θ) y y))) (QThm.mp (qsyl
    (qsyl (QL.t2_08 _) (qsyl (qiffMp (QL.t4_24 _)) (qiffMpr (QThm.mp (qtwiceSum hx hy) (h R)))))
    (q11_1 (fun φ θ => imp (symHolds (Arg.app k φ) R (Arg.app l θ)) (ψ (Arg.app k φ) (Arg.app l θ))) φ θ))
      (QL.t2_04 _ _ _))

/-- and ✱55·42 gives the other half, that ψ(a, b) implies ψ(x, y). So for such x and y the two propositions cannot
    both be had for less. -/
theorem check_star55_42_needed [Reducibility S] {x : Sym V k} {y : Sym V l} (hx : QThm S (symGiven x))
    (hy : QThm S (symGiven y)) {ψ : Sym V k → Sym V l → QF V}
    (h : ∀ R : Sym V (.rel k l), QThm S (imp (symCouple x y fun P => symCouple x y fun Q => R =ₖ P ⊍ₖ Q)
      (iff (symEx fun a => symEx fun b => QF.and (symHolds a R b) (ψ a b)) (.or (ψ x y) (ψ x y))))) (φ : V k.ty)
    (θ : V l.ty) :
    QThm S (imp (QF.and (Arg.app k φ =ₖ x) (Arg.app l θ =ₖ y)) (imp (ψ (Arg.app k φ) (Arg.app l θ)) (ψ x y))) :=
  let R : Sym V (.rel k l) := symPair x y ⊍ₖ symPair x y
  QThm.mp (qsyl (qcomp (qsyl (QL.t3_26 _ _) (qsyl (QL.t2_2 _ _) (qiffMpr (qpairsAt (Arg.app k φ) x x
      (Arg.app l θ) y y))))
      (QL.t3_27 _ _)) (qsyl (q11_36 (fun φ θ => QF.and (symHolds (Arg.app k φ) R (Arg.app l θ))
        (ψ (Arg.app k φ) (Arg.app l θ))) φ θ)
      (qsyl (qiffMp (QThm.mp (qtwiceSum hx hy) (h R))) (qiffMpr (QL.t4_25 _))))) (QL.t3_3 _ _ _)

/-- ψ(x, y) implies ψ(a, b) if a = x and b = y, for a and b of the forms `Arg.app k ξ` and `Arg.app l η`: one half of
    `PairExt`. -/
def PairHalf (S : Sys V) (ψ : Sym V k → Sym V l → QF V) (x : Sym V k) (y : Sym V l) : Prop :=
  ∀ φ θ, QThm S (QF.imp (QF.and (Arg.app k φ =ₖ x) (Arg.app l θ =ₖ y)) (imp (ψ x y) (ψ (Arg.app k φ) (Arg.app l θ))))
/-- ✱13·21 with that half alone, at an x and a y that are φ!'s themselves: such an x is one of the values of the
    apparent variable a, so that ψ(x, y) follows by ✱11·1. -/
theorem qsym13_21Half [Reducibility S] {ψ : Sym V k → Sym V l → QF V} {ξ : V k.ty} {η : V l.ty}
    (e : PairHalf S ψ (Arg.app k ξ) (Arg.app l η)) :
    QThm S (iff (symAll fun z => symAll fun w => imp (QF.and (z =ₖ Arg.app k ξ) (w =ₖ Arg.app l η)) (ψ z w))
      (ψ (Arg.app k ξ) (Arg.app l η))) :=
  qiffI (qsyl (q11_1 (fun φ θ => imp (QF.and (Arg.app k φ =ₖ Arg.app k ξ) (Arg.app l θ =ₖ Arg.app l η))
      (ψ (Arg.app k φ) (Arg.app l θ))) ξ η)
      (QThm.mp (qandI ((Arg.isKind k).reflX ((Arg.isKind k).red_p ξ)) ((Arg.isKind l).reflX ((Arg.isKind l).red_p η)))
        (QL.t2_27 _ _)))
    (qsyl (QL.t2_08 _) (QThm.mp (q10_11 fun φ => QThm.mp (q10_11 fun θ => QThm.mp (e φ θ) (QL.t2_04 _ _ _))
      (qiffMp (q10_21 _ _))) (qiffMp (q10_21 _ _))))
/-- ✱55·41 where x, y, z and w are themselves φ!'s: that half is enough. That a φ! gives each of them is not
    enough for this (`not_qthm_star55_41_with_half`). -/
theorem check_star55_41_half [Reducibility S] (R : Sym V (.rel k l)) {ξ ζ : V k.ty} {η ω : V l.ty}
    {ψ : Sym V k → Sym V l → QF V} (h1 : PairHalf S ψ (Arg.app k ξ) (Arg.app l η))
    (h2 : PairHalf S ψ (Arg.app k ζ) (Arg.app l ω)) :
    QThm S (imp (symCouple (Arg.app k ξ) (Arg.app l η) fun P => symCouple (Arg.app k ζ) (Arg.app l ω) fun Q =>
        R =ₖ P ⊍ₖ Q)
      (iff (symAll fun a => symAll fun b => imp (symHolds a R b) (ψ a b))
        (QF.and (ψ (Arg.app k ξ) (Arg.app l η)) (ψ (Arg.app k ζ) (Arg.app l ω))))) :=
  qimpIffTrans (Kind.qimpAll fun _ => Kind.qimpAll fun _ => qsyl (qsumAt R _ _ _ _ _ _) (QL.t4_84 _ _ _))
    (qput (qiffTrans (q10_11_271 fun _ => q10_11_271 fun _ => qiffSymm (QL.t4_77 _ _ _)) (qiffTrans (qiffSymm (q11_31 _ _))
      (qandIffCongr (qsym13_21Half h1) (qsym13_21Half h2)))))

/-! Two other scopes of x ↓ y. -/

/-- ✱55·13 with the whole proposition as the scope of x ↓ y, [x ↓ y] : z(x ↓ y)w . ≡ . z = x . w = y, says exactly that
    predicative functions give x and y. So with this scope it would need the premise of ✱55·1. -/
theorem check_star55_13_scope [Reducibility S] (z x : Sym V k) (w y : Sym V l) :
    QThm S (iff (symCouple x y fun P => iff (symHolds z P w) (QF.and (z =ₖ x) (w =ₖ y)))
      (QF.and (symGiven x) (symGiven y))) :=
  qiffSymm (qcoupleIff (Kind.ext_iff (qextHoldsAny z w) (Kind.ext_const _)) (QL.t2_08 _)
    (qsyl (qcomp (QL.t2_08 _) (qput (qpairAt z x w y))) (QL.t5_1 _ _)))
/-- ✱55·521 with the scope of x ↓ y inside the inclusion, x ≠ y . ≡ : z(x ↓ y)w . ⊃_{z,w} . zJw: nothing is asked of x
    and y. -/
theorem check_star55_521_scope [Reducibility S] (x y : Sym V k) : QThm S (iff (x ≠ₖ y)
    (symAll fun z => symAll fun w => imp (symCouple x y fun P => symHolds z P w) (symHolds z 𝐉ₖ w))) :=
  let C : V k.ty → V k.ty → QF V := fun φ θ => symCouple x y fun P => symHolds (Arg.app k φ) P (Arg.app k θ)
  let A : QF V := symAll fun z => symAll fun w => imp (symCouple x y fun P => symHolds z P w) (symHolds z 𝐉ₖ w)
  have h1 : ∀ φ θ, QThm S (imp (x ≠ₖ y) (imp (C φ θ) (symHolds (Arg.app k φ) 𝐉ₖ (Arg.app k θ)))) := fun φ θ =>
    have c : QThm S (imp (QF.and (QF.and (Arg.app k φ =ₖ x) (Arg.app k θ =ₖ y)) (Arg.app k φ =ₖ Arg.app k θ)) (x =ₖ y)) :=
      qeqTransUnder (qeqTransUnder (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) ((Arg.isKind k).symm _ _)) (QL.t3_27 _ _))
        (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    qimpImpTransR (QThm.mp (qsyl (qiffMp (q55_13 (S := S) (Arg.app k φ) x (Arg.app k θ) y)) (qsyl
      (QThm.mp c (QL.t3_3 _ _ _)) (QL.t2_16 _ _))) (QL.t2_04 _ _ _)) (qiffMpr (qdiversAt (S := S) φ θ))
  have h2 : ∀ φ, QThm S (imp (C φ φ) (.neg A)) := fun φ =>
    have a : QThm S (imp A (imp (C φ φ) (symHolds (Arg.app k φ) 𝐉ₖ (Arg.app k φ)))) :=
      q11_1 (fun φ θ => imp (C φ θ) (symHolds (Arg.app k φ) 𝐉ₖ (Arg.app k θ))) φ φ
    QThm.mp (qsyl (qimpImpTransR a (qiffMp (qdiversAt (S := S) φ φ))) (qsyl (QL.t2_03 _ _)
      (QThm.mp ((Arg.isKind (S := S) k).reflX ((Arg.isKind k).red_p φ)) (QL.t2_27 _ _)))) (QL.t2_03 _ _)
  have h3 : QThm S (imp (QF.and (x =ₖ y) (symGiven x)) (.neg A)) := qexR fun φ =>
    have s : QThm S (imp (QF.and (x =ₖ y) (x =ₖ Arg.app k φ)) (Arg.app k φ =ₖ x)) :=
      qsyl (QL.t3_27 _ _) ((Arg.isKind k).symm _ _)
    qsyl (qsyl (qcomp s (qeqTransUnder s (QL.t3_26 _ _)))
      (qiffMpr (q55_13 (S := S) (Arg.app k φ) x (Arg.app k φ) y))) (h2 φ)
  qiffI (q10_11_21 fun φ => q10_11_21 fun θ => h1 φ θ)
    (QThm.mp (qsyl (qcomp (QL.t2_08 _) (qeqGivenL x y)) h3) (QL.t2_03 _ _))

/-! ## What the premises are for -/

section Needed
variable {x : Sym V k} {y : Sym V l}
/-- A proposition about x ↓ y asserts that a predicative function gives x, -/
theorem qneedCoupleL [Reducibility S] {G : Sym V (.rel k l) → QF V} (h : QThm S (symCouple x y G)) :
    QThm S (symGiven x) := QThm.mp (QThm.mp h (qcoupleGiven x y G)) (QL.t3_26 _ _)
/-- and y; -/
theorem qneedCoupleR [Reducibility S] {G : Sym V (.rel k l) → QF V} (h : QThm S (symCouple x y G)) :
    QThm S (symGiven y) := QThm.mp (QThm.mp h (qcoupleGiven x y G)) (QL.t3_27 _ _)
/-- so does one about A'(x ↓ y), -/
theorem qneedSideL [Reducibility S] {A : Sym V (.rel m (.rel k l))} {G : Sym V m → QF V}
    (h : QThm S (symDesc (symFnCouple A x y) G)) : QThm S (symGiven x) :=
  QThm.mp (QThm.mp h (qsyl (Kind.descE _) (qfnCoupleGiven A x y))) (QL.t3_26 _ _)
/-- of y too; -/
theorem qneedSideR [Reducibility S] {A : Sym V (.rel m (.rel k l))} {G : Sym V m → QF V}
    (h : QThm S (symDesc (symFnCouple A x y) G)) : QThm S (symGiven y) :=
  QThm.mp (QThm.mp h (qsyl (Kind.descE _) (qfnCoupleGiven A x y))) (QL.t3_27 _ _)
/-- E!x↓'y, -/
theorem qdownLGiven [Reducibility S] (x : Sym V k) (y : Sym V l) :
    QThm S (imp (symE (((x ↓ₖ) : Sym V (.rel (.rel k l) l)) ʻₖ y)) (QF.and (symGiven x) (symGiven y))) :=
  qsyl (Arg.isKind (.rel k l)).exOf (QThm.mp (q10_11 fun _ => qsyl (qiffMp (qdownLAt _ x y)) (qcoupleGiven x y _))
    (qiffMp (q10_23 _ _)))
/-- E!↓y'x, -/
theorem qdownRGiven [Reducibility S] (x : Sym V k) (y : Sym V l) :
    QThm S (imp (symE (((↓ₖ y) : Sym V (.rel (.rel k l) k)) ʻₖ x)) (QF.and (symGiven x) (symGiven y))) :=
  qsyl (Arg.isKind (.rel k l)).exOf (QThm.mp (q10_11 fun _ => qsyl (qiffMp (qdownRAt _ x y)) (qcoupleGiven x y _))
    (qiffMp (q10_23 _ _)))
/-- and a proposition about ι'ι'x. -/
theorem qneedIotaIota [Reducibility S] {G : Sym V (.cls (.cls k)) → QF V}
    (h : QThm S (symDesc (symFnVia ιₖ (fun α => α) (ιₖ ʻₖ x)) G)) : QThm S (symGiven x) :=
  QThm.mp (QThm.mp h (qsyl (Kind.descE _) (Arg.isKind _).exOf)) (QThm.mp (q10_11 fun _ => qiotaGiven x _)
    (qiffMp (q10_23 _ _)))
/-- If w is a member of ᗡ'x↓, then a predicative function gives x, -/
theorem qcdomDownL [Reducibility S] (x : Sym V k) (w : Sym V l) :
    QThm S (imp (w ∈ₖ symCdomCls ((x ↓ₖ) : Sym V (.rel (.rel k l) l))) (symGiven x)) :=
  qsyl (qiffMp (qsym33_131 _ w)) (QThm.mp (q10_11 fun _ => qsyl (qiffMp (qdownLAt _ x w)) (qsyl (qcoupleGiven x w _)
    (QL.t3_26 _ _))) (qiffMp (q10_23 _ _)))
/-- If none gives y, then ↓y''α = ↓y'''Λ, for any y', both being Λ. -/
theorem qdownRNone [Reducibility S] (y : Sym V l) (α : Sym V (.cls k)) (y' : Sym V l) :
    QThm S (imp (.neg (symGiven y)) ((↓ₖ y) ʻʻₖ α =ₖ (↓ₖ y') ʻʻₖ Λₖ)) :=
  qeqTransUnder (qsyl (q10_11_21 fun _ => QThm.mp (qmemDownRGiven y α _) (QL.t2_16 _ _))
    (qiffMp (qsym24_15 (qsymGivenImg _ α)))) (qput (qsymEqSymm (qsym37_29 _)))
/-- The same if none gives α. -/
theorem qdownRNoneOf [Reducibility S] (y : Sym V l) (α : Sym V (.cls k)) (y' : Sym V l) :
    QThm S (imp (.neg (symGiven α)) ((↓ₖ y) ʻʻₖ α =ₖ (↓ₖ y') ʻʻₖ Λₖ)) :=
  qeqTransUnder (qsyl (q10_11_21 fun _ => QThm.mp (qsyl (qiffMp (qsym37_1 _ α _)) (QThm.mp (q10_11 fun _ =>
      qsyl (QL.t3_26 _ _) (qmemGivenR _ α)) (qiffMp (q10_23 _ _)))) (QL.t2_16 _ _))
    (qiffMp (qsym24_15 (qsymGivenImg _ α)))) (qput (qsymEqSymm (qsym37_29 _)))
/-- If none gives R, then R holds of nothing. -/
theorem qnoPairs [Reducibility S] (R : Sym V (.rel k l)) (G : Sym V k → Sym V l → QF V) :
    QThm S (imp (.neg (symGiven R)) (symAll fun X => symAll fun Y => imp (symHolds X R Y) (G X Y))) :=
  q10_11_21 fun _ => q10_11_21 fun _ => qnotGiven (qholdsGivenM _ R _)
/-- If none gives P, then P ‖ Q = Λ̇ ‖ Q; -/
theorem qparNoneL [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel m n)) :
    QThm S (imp (.neg (symGiven P)) (P ‖ₖ Q =ₖ Λ̇ₖ ‖ₖ Q)) := qsyl (qprodLNotGiven P) (Double.symRProd.2.1 _ _ _)
/-- and Q ‖ P = Q ‖ Λ̇. -/
theorem qparNoneR [Reducibility S] (Q : Sym V (.rel k l)) (P : Sym V (.rel m n)) :
    QThm S (imp (.neg (symGiven P)) (Q ‖ₖ P =ₖ Q ‖ₖ Λ̇ₖ)) := qsyl (qprodRNotGiven P) (Double.symRProd.2.2 _ _ _)
/-- If a member of B is one only if g holds, then g follows from A''B = C and ∃!C; -/
theorem qimgNeeds [Reducibility S] {A : Sym V (.rel k l)} {B : Sym V (.cls l)} {C : Sym V (.cls k)} {g : QF V}
    (hm : ∀ X, QThm S (imp (X ∈ₖ B) g)) (h : QThm S (A ʻʻₖ B =ₖ C)) (c : QThm S (∃!ₖ C)) : QThm S g :=
  QThm.mp (QThm.mp c (qiffMpr (QThm.mp h (qextNonempty _ _)))) (QThm.mp (q10_11 fun _ =>
      qsyl (qiffMp (qsym37_1 A B _))
    (QThm.mp (q10_11 fun _ => qsyl (QL.t3_26 _ _) (hm _)) (qiffMp (q10_23 _ _)))) (qiffMp (q10_23 _ _)))
/-- and from A | B = C and ∃̇!C, if XBY holds only if g does. -/
theorem qprodNeeds [Reducibility S] {A : Sym V (.rel k l)} {B : Sym V (.rel l m)} {C : Sym V (.rel k m)} {g : QF V}
    (hm : ∀ X Y, QThm S (imp (symHolds X B Y) g)) (h : QThm S (A ❘ₖ B =ₖ C)) (c : QThm S (∃̇!ₖ C)) : QThm S g :=
  QThm.mp (QThm.mp c (qiffMpr (QThm.mp h (qextRNonempty _ _)))) (QThm.mp (q10_11 fun φ => QThm.mp (q10_11 fun θ =>
    qsyl (qiffMp (qsym34_1 A B (Arg.app k φ) (Arg.app m θ))) (QThm.mp (q10_11 fun _ =>
      qsyl (QL.t3_27 _ _) (hm _ _)) (qiffMp (q10_23 _ _))))
    (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _)))
/-- ∃!V, if a predicative function gives something of the kind, -/
theorem qexUniv [Reducibility S] {X : Sym V k} (hX : QThm S (symGiven X)) : QThm S (∃!ₖ (𝐕ₖ : Sym V (.cls k))) :=
  QThm.mp (qsym24_104 hX) (qofMem (Kind.ext_const (∃!ₖ (𝐕ₖ : Sym V (.cls k)))) 𝐕ₖ
    (fun φ => q10_24 (fun φ => Arg.app k φ ∈ₖ 𝐕ₖ) φ) X)
/-- ∃!ι''V, -/
theorem qexUnits [Reducibility S] {X : Sym V k} (hX : QThm S (symGiven X)) :
    QThm S (∃!ₖ (ιₖ : Sym V (.rel (.cls k) k)) ʻʻₖ 𝐕ₖ) :=
  QThm.mp (qexUniv hX) (qiffMpr (qsym37_45 (fun θ => q51_12 ((Arg.isKind k).red_p θ)) 𝐕ₖ))
/-- and ∃̇!ι. -/
theorem qexIota [Reducibility S] {X : Sym V k} (hX : QThm S (symGiven X)) :
    QThm S (∃̇!ₖ (ιₖ : Sym V (.rel (.cls k) k))) :=
  QThm.mp (QThm.mp ((Arg.isKind (.cls k)).reflX (qkfunUnit.1 X)) (qiffMpr (q51_1 (symUnit X) hX))) (qexHolds _ _ _)
end Needed

/-- b = y . Ta: it is extensional at z and w, whatever T is, if w ≠ y (`qtagAtExt`), but says Ta at a and y. -/
@[reducible] def QF.symTagAt (T : Sym V k → QF V) (y : Sym V l) (a : Sym V k) (b : Sym V l) : QF V :=
  QF.and (symEq b y) (T a)
section Tag
variable {T : Sym V k → QF V} {y w : Sym V l}
/-- It is false at z and w, if w ≠ y; -/
theorem qtagAtOff (ne : QThm S (w ≠ₖ y)) (z : Sym V k) : QThm S (.neg (symTagAt T y z w)) :=
  QThm.mp ne (QThm.mp (QL.t3_26 _ _) (QL.t2_16 _ _))
/-- so it has there what ✱55·42 asks, -/
theorem qtagAtExt [Reducibility S] (ne : QThm S (w ≠ₖ y)) (z : Sym V k) : PairExt S (symTagAt T y) z w := fun φ θ =>
  qsyl (qcomp (qsyl (qmprIff (qput ne) (qsyl (QL.t3_27 _ _) (qextNe y (Arg.app l θ) w)))
    (QThm.mp (QL.t3_26 _ (T (Arg.app k φ))) (QL.t2_16 _ _))) (qput (qtagAtOff ne z))) (QL.t5_21 _ _)
/-- and its negation too. -/
theorem qtagAtExtNeg [Reducibility S] (ne : QThm S (w ≠ₖ y)) (z : Sym V k) :
    PairExt S (fun a b => .neg (symTagAt T y a b)) z w := fun φ θ => qsyl (qtagAtExt ne z φ θ) (qiffMp (QL.t4_11 _ _))
/-- If aRy for every a = x, and (∃a, b) . aRb . b = y . Ta implies Tx or something false, then a = x . Ta implies
    Tx. -/
theorem qtagHalf [Reducibility S] (hy : QThm S (symGiven y)) {R : Sym V (.rel k l)} {φ θ : V k.ty} {D : QF V}
    (r : ∀ η, QThm S (imp (QF.and (Arg.app k φ =ₖ Arg.app k θ) (Arg.app l η =ₖ y)) (symHolds (Arg.app k φ) R
      (Arg.app l η))))
    (h : QThm S (imp (symEx fun a => symEx fun b => QF.and (symHolds a R b) (symTagAt T y a b)) D))
    (d : QThm S (imp D (T (Arg.app k θ)))) :
    QThm S (imp (Arg.app k θ =ₖ Arg.app k φ) (imp (T (Arg.app k φ)) (T (Arg.app k θ)))) :=
  have a : QThm S (symEx fun b => b =ₖ y) := QThm.mp hy (q10_11_28 fun _ => (Arg.isKind l).symm _ _)
  have b : QThm S (imp (QF.and (Arg.app k φ =ₖ Arg.app k θ) (T (Arg.app k φ)))
      (symEx fun b => QF.and (symHolds (Arg.app k φ) R b) (symTagAt T y (Arg.app k φ) b))) :=
    qsyl (qcomp (QL.t2_08 _) (qput a)) (qsyl (qiffMpr (q10_35 _ _)) (q10_11_28 fun η => qcomp
      (qsyl (qandMono (QL.t3_26 _ _) (QL.t2_08 _)) (r η)) (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _)
        (QL.t3_27 _ _)))))
  qsyl ((Arg.isKind k).symm _ _) (QThm.mp (qsyl b (qsyl (q10_24 (fun φ => symEx fun b =>
    QF.and (symHolds (Arg.app k φ) R b) (symTagAt T y (Arg.app k φ) b)) φ) (qsyl h d))) (QL.t3_3 _ _ _))
/-- (∃a, b) . aRb . ψ(a, b) from ✱55·41 for ∼ψ: it implies ψ(x, y) ∨ ψ(z, w). -/
theorem qfromAll {R : Sym V (.rel k l)} {ψ : Sym V k → Sym V l → QF V} {p q : QF V}
    (h : QThm S (iff (symAll fun a => symAll fun b => imp (symHolds a R b) (.neg (ψ a b))) (QF.and (.neg p)
      (.neg q)))) :
    QThm S (imp (symEx fun a => symEx fun b => QF.and (symHolds a R b) (ψ a b)) (.or p q)) :=
  have e : QThm S (iff (.neg (symEx fun a => symEx fun b => QF.and (symHolds a R b) (ψ a b)))
      (symAll fun a => symAll fun b => imp (symHolds a R b) (.neg (ψ a b)))) :=
    qiffTrans (q10_252 _) (q10_11_271 fun _ => q10_51 _ _)
  qsyl (QL.t2_12 _) (qsyl (qiffMp (qiffNeg (qiffTrans e h))) (qiffMp (QL.t4_57 _ _)))
end Tag

section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- V, of individuals and of classes of individuals -/
local notation "V₁" => (𝐕ₖ : Sym tagModel.den cl)
local notation "V₂" => (𝐕ₖ : Sym tagModel.den (Arg.cls cl))
/-- the one individual of `tagModel` -/
@[reducible] def oneInd : Sym tagModel.den (.ind .ind) := ()

/-- ✱55·1 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_1_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symCouple x V₁ fun P => symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ V₁) fun β => P =ₖ α ⇡ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (qthm_withRed (h taggedCls)))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_1_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symCouple V₁ y fun P => symDesc (ιₖ ʻₖ V₁) fun α => symDesc (ιₖ ʻₖ y) fun β => P =ₖ α ⇡ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (qthm_withRed (h taggedCls)))

/-- ✱55·11 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_11_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (QF.and (QF.and
        (symDesc ((x ↓ₖ) ʻₖ V₁) fun P => symDesc ((↓ₖ V₁) ʻₖ x) fun Q => P =ₖ Q)
        (symDesc ((↓ₖ V₁) ʻₖ x) fun P => symCouple x V₁ fun Q => P =ₖ Q))
        (symCouple x V₁ fun P => symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ V₁) fun β => P =ₖ α ⇡ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (QThm.mp (qthm_withRed (h taggedCls)) (QL.t3_27 _ _)))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_11_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (QF.and (QF.and
        (symDesc ((V₁ ↓ₖ) ʻₖ y) fun P => symDesc ((↓ₖ y) ʻₖ V₁) fun Q => P =ₖ Q)
        (symDesc ((↓ₖ y) ʻₖ V₁) fun P => symCouple V₁ y fun Q => P =ₖ Q))
        (symCouple V₁ y fun P => symDesc (ιₖ ʻₖ V₁) fun α => symDesc (ιₖ ʻₖ y) fun β => P =ₖ α ⇡ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (QThm.mp (qthm_withRed (h taggedCls)) (QL.t3_27 _ _)))

/-- ✱55·12 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_12_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symE ((x ↓ₖ) ʻₖ V₁)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qthm_withRed (h taggedCls)) (qdownLGiven _ _)) (QL.t3_26 _ _))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_12_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symE ((V₁ ↓ₖ) ʻₖ y)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qthm_withRed (h taggedCls)) (qdownLGiven _ _)) (QL.t3_27 _ _))

/-- ✱55·121 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_121_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symE ((↓ₖ V₁) ʻₖ x)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qthm_withRed (h taggedCls)) (qdownRGiven _ _)) (QL.t3_26 _ _))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_121_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symE ((↓ₖ y) ʻₖ V₁)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qthm_withRed (h taggedCls)) (qdownRGiven _ _)) (QL.t3_27 _ _))

/-- ✱55·132 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_132_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symCouple x V₁ fun P => symHolds x P V₁) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (qthm_withRed (h taggedCls)))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_132_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symCouple V₁ y fun P => symHolds V₁ P y) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (qthm_withRed (h taggedCls)))

/-- ✱55·134 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_134_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symCouple x V₁ fun P => ∃̇!ₖ P) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (qthm_withRed (h taggedCls)))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_134_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symCouple V₁ y fun P => ∃̇!ₖ P) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (qthm_withRed (h taggedCls)))

/-- ✱55·14 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_14_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symCouple x V₁ fun P => symDesc (symFnCouple 𝐂𝐧𝐯ₖ V₁ x) fun Q => P =ₖ Q) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (qthm_withRed (h taggedCls)))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_14_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symCouple V₁ y fun P => symDesc (symFnCouple 𝐂𝐧𝐯ₖ y V₁) fun Q => P =ₖ Q) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (qthm_withRed (h taggedCls)))

/-- ✱55·15 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_15_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (QF.and (QF.and
        (symDesc (symFnCouple 𝐃ₖ x V₂) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
        (symDesc (symFnCouple ᗡₖ x V₂) fun α => symDesc (ιₖ ʻₖ V₂) fun β => α =ₖ β))
        (symDesc (symFnCouple 𝐂ₖ x V₂) fun α => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ V₂) fun γ =>
          α =ₖ β ∪ₖ γ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedSideL (QThm.mp (qthm_withRed (h taggedCls)) (QL.t3_27 _ _)))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_15_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (QF.and (QF.and
        (symDesc (symFnCouple 𝐃ₖ V₂ y) fun α => symDesc (ιₖ ʻₖ V₂) fun β => α =ₖ β)
        (symDesc (symFnCouple ᗡₖ V₂ y) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β))
        (symDesc (symFnCouple 𝐂ₖ V₂ y) fun α => symDesc (ιₖ ʻₖ V₂) fun β => symDesc (ιₖ ʻₖ y) fun γ =>
          α =ₖ β ∪ₖ γ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedSideR (QThm.mp (qthm_withRed (h taggedCls)) (QL.t3_27 _ _)))

/-- ✱55·161 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_161_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symCouple x V₁ fun P => symDesc (ιₖ̆ₖ ʻₖ fun R => QF.and
        (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
        (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ V₁) fun β => α =ₖ β)) fun Q => P =ₖ Q) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (qthm_withRed (h taggedCls)))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_161_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symCouple V₁ y fun P => symDesc (ιₖ̆ₖ ʻₖ fun R => QF.and
        (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ V₁) fun β => α =ₖ β)
        (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β)) fun Q => P =ₖ Q) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (qthm_withRed (h taggedCls)))

/-- ✱55·17 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_17_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symCouple x V₁ fun P => symDesc (fun R => symDesc (symFnVia 𝐃ₖ⃖ₖ (fun α => α) (ιₖ ʻₖ x)) fun κ =>
        symDesc (symFnVia ᗡₖ⃖ₖ (fun β => β) (ιₖ ʻₖ V₁)) fun μ => symHolds R ιₖ̆ₖ (κ ∩ₖ μ)) fun Q => P =ₖ Q) :=
          fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (qthm_withRed (h taggedCls)))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_17_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symCouple V₁ y fun P => symDesc (fun R => symDesc (symFnVia 𝐃ₖ⃖ₖ (fun α => α) (ιₖ ʻₖ V₁)) fun κ =>
        symDesc (symFnVia ᗡₖ⃖ₖ (fun β => β) (ιₖ ʻₖ y)) fun μ => symHolds R ιₖ̆ₖ (κ ∩ₖ μ)) fun Q => P =ₖ Q) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (qthm_withRed (h taggedCls)))

/-- ✱55·2 is not a theorem for every Lean function x of a class, in any system: at y = z = V its second member is
    true. -/
theorem not_qthm_star55_2_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple x V₁ fun P => symCouple x V₁ fun Q => P =ₖ Q) (V₁ =ₖ 𝐕ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (QThm.mp ((Arg.isKind _).reflX qgivenUniv) (qiffMpr (qthm_withRed
      (h taggedCls)))))

/-- ✱55·201 is not a theorem for every Lean function z of a class, in any system: as ✱55·2. -/
theorem not_qthm_star55_201_without_given (S : Sys tagModel.den) :
    ¬ ∀ z : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple V₁ z fun P => symCouple V₁ z fun Q => P =ₖ Q) (V₁ =ₖ 𝐕ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (QThm.mp ((Arg.isKind _).reflX qgivenUniv) (qiffMpr (qthm_withRed
      (h taggedCls)))))

/-- ✱55·21 is not a theorem for every Lean function x of a class, in any system: ᗡ'x↓ has then no members. -/
theorem not_qthm_star55_21_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (QF.and
        (symDesc (ᗡₖ ʻₖ ((x ↓ₖ) : Sym tagModel.den (.rel (.rel (.cls cl) (.ind .ind)) (.ind .ind)))) fun β => β =ₖ 𝐕ₖ)
        (symDesc (ᗡₖ ʻₖ ((↓ₖ x) : Sym tagModel.den (.rel (.rel (.ind .ind) (.cls cl)) (.ind .ind)))) fun β =>
          β =ₖ 𝐕ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qmprIff (QL.t2_08 _) (qput (QThm.mp ((qrelCdom.is
      (qgivenDownL taggedCls)).outL .id (QThm.mp (qthm_withRed (h taggedCls)) (QL.t3_26 _ _)))
      (qextMemCls oneInd _ _))) |> fun e => QThm.mp (qsym24_104 (Arg.given_ind (a := .ind) oneInd)) e)
    (qcdomDownL taggedCls _))

/-- ✱55·224 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_224_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (𝐃ₖ ʻₖ (x ↓ₖ)) fun κ => symDesc (𝐃ₖ ʻₖ (↓ₖ V₁)) fun μ =>
        symDesc (symFnCouple ιₖ x V₁) fun ν => κ ∩ₖ μ =ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qthm_withRed (h taggedCls)) (qdescOut _ fun _ => qdescOut _ fun _ =>
      qsyl (Kind.descE _) (qfnCoupleGiven ιₖ _ _))) (QL.t3_26 _ _))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_224_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symDesc (𝐃ₖ ʻₖ (V₁ ↓ₖ)) fun κ => symDesc (𝐃ₖ ʻₖ (↓ₖ y)) fun μ =>
        symDesc (symFnCouple ιₖ V₁ y) fun ν => κ ∩ₖ μ =ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qthm_withRed (h taggedCls)) (qdescOut _ fun _ => qdescOut _ fun _ =>
      qsyl (Kind.descE _) (qfnCoupleGiven ιₖ _ _))) (QL.t3_27 _ _))

/-- ✱55·24 is not a theorem for every Lean function x of a class, in any system. -/
theorem not_qthm_star55_24_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls (.ind .ind))) (x : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (ιₖ ʻₖ x) fun β => ṡʻ((x ↓ₖ) ʻʻₖ α) =ₖ β ⇡ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h 𝐕ₖ taggedCls)))

/-- ✱55·241 is not a theorem for every Lean function x of a class, in any system. -/
theorem not_qthm_star55_241_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls (.ind .ind))) (x : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (ιₖ ʻₖ x) fun β => ṡʻ((↓ₖ x) ʻʻₖ α) =ₖ α ⇡ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h 𝐕ₖ taggedCls)))

/-- ✱55·25 is not a theorem for every Lean function x of a class, in any system, although α has members. -/
theorem not_qthm_star55_25_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls (.ind .ind))) (x : Sym tagModel.den (.cls cl)),
      QThm S (imp (∃!ₖ α) (symDesc (symFnVia ιₖ (fun β => β) (ιₖ ʻₖ x)) fun γ => 𝐃ₖ ʻʻₖ (x ↓ₖ) ʻʻₖ α =ₖ γ)) :=
        fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedIotaIota (QThm.mp (qexUniv (Arg.given_ind (a := .ind) oneInd)) (qthm_withRed
      (h 𝐕ₖ taggedCls))))

/-- ✱55·251 is not a theorem for every Lean function x of a class, in any system, although α has members. -/
theorem not_qthm_star55_251_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls (.ind .ind))) (x : Sym tagModel.den (.cls cl)),
      QThm S (imp (∃!ₖ α) (symDesc (symFnVia ιₖ (fun β => β) (ιₖ ʻₖ x)) fun γ => ᗡₖ ʻʻₖ (↓ₖ x) ʻʻₖ α =ₖ γ)) :=
        fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedIotaIota (QThm.mp (qexUniv (Arg.given_ind (a := .ind) oneInd)) (qthm_withRed
      (h 𝐕ₖ taggedCls))))

/-- ✱55·26 is not a theorem for every Lean function x of a class, in any system: at α = V, ι''α has members. -/
theorem not_qthm_star55_26_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls (.ind .ind))) (x : Sym tagModel.den (.cls cl)),
      QThm S (ᗡₖ ʻʻₖ (x ↓ₖ) ʻʻₖ α =ₖ ιₖ ʻʻₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qimgNeeds (qmemDownLGiven taggedCls _) (qthm_withRed (h 𝐕ₖ taggedCls)) (qexUnits
      (Arg.given_ind (a := .ind) oneInd)))

/-- ✱55·261 is not a theorem for every Lean function x of a class, in any system: at α = V, ι''α has members. -/
theorem not_qthm_star55_261_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls (.ind .ind))) (x : Sym tagModel.den (.cls cl)),
      QThm S (𝐃ₖ ʻʻₖ (↓ₖ x) ʻʻₖ α =ₖ ιₖ ʻʻₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qimgNeeds (qmemDownRGiven taggedCls _) (qthm_withRed (h 𝐕ₖ taggedCls)) (qexUnits
      (Arg.given_ind (a := .ind) oneInd)))

/-- ✱55·262 is not a theorem for every Lean function x of a class, in any system, although predicative functions
    give the other letters: if none gives x, then ↓x''V = ↓V''Λ; -/
theorem not_qthm_star55_262_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (imp ((↓ₖ x) ʻʻₖ (𝐕ₖ : Sym tagModel.den (.cls (.ind .ind))) =ₖ (↓ₖ V₂) ʻʻₖ (Λₖ : Sym tagModel.den (.cls
        (.ind .ind)))) ((𝐕ₖ : Sym tagModel.den (.cls (.ind .ind))) =ₖ (Λₖ : Sym tagModel.den (.cls
        (.ind .ind))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls)) (QThm.mp (QThm.mp (qsym24_1 (k := .ind .ind) ())
      (qiffMp (qiffNeg (qsym13_16 _ _)))) (QL.t2_21 _ _)) (qdownRNone _ _ _))

/-- nor for every y, although they do; -/
theorem not_qthm_star55_262_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (imp ((↓ₖ V₂) ʻʻₖ (Λₖ : Sym tagModel.den (.cls (.ind .ind))) =ₖ (↓ₖ y) ʻʻₖ (𝐕ₖ : Sym tagModel.den (.cls
        (.ind .ind)))) ((Λₖ : Sym tagModel.den (.cls (.ind .ind))) =ₖ (𝐕ₖ : Sym tagModel.den (.cls
        (.ind .ind))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls)) (QThm.mp (qsym24_1 (k := .ind .ind) ())
      (QL.t2_21 _ _)) (qsyl (qdownRNone _ _ _) ((Arg.isKind _).symm _ _)))

/-- nor for every α, although they do: if none gives α, then ↓V''α = ↓V''Λ; -/
theorem not_qthm_star55_262_without_given_alpha (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl),
      QThm S (imp ((↓ₖ V₁) ʻʻₖ α =ₖ (↓ₖ V₁) ʻʻₖ (Λₖ : Sym tagModel.den (.cls cl))) (α =ₖ (Λₖ : Sym tagModel.den
        (.cls cl)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls)) (qeqGivenL _ _) (qdownRNoneOf _ _ _))

/-- nor for every β, although they do. -/
theorem not_qthm_star55_262_without_given_beta (S : Sys tagModel.den) :
    ¬ ∀ β : Sym tagModel.den (.cls cl),
      QThm S (imp ((↓ₖ V₁) ʻʻₖ (Λₖ : Sym tagModel.den (.cls cl)) =ₖ (↓ₖ V₁) ʻʻₖ β) ((Λₖ : Sym tagModel.den
        (.cls cl)) =ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls)) (qeqGivenR _ _) (qsyl (qdownRNoneOf _ _ _)
      ((Arg.isKind _).symm _ _)))

/-- ✱55·28 is not a theorem for every Lean function x of a class, in any system: at y = z = V. -/
theorem not_qthm_star55_28_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (QF.and
        (iff (symDesc (symFnCouple ᗡₖ x V₁) fun α => symDesc (symFnCouple ᗡₖ x V₁) fun β => α =ₖ β) (V₁ =ₖ 𝐕ₖ))
        (iff (V₁ =ₖ 𝐕ₖ) (symCouple x V₁ fun P => symCouple x V₁ fun Q => P =ₖ Q))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (QThm.mp ((Arg.isKind _).reflX qgivenUniv) (qiffMp (QThm.mp (qthm_withRed
      (h taggedCls)) (QL.t3_27 _ _)))))

/-- ✱55·281 is not a theorem for every Lean function x of a class, in any system: as ✱55·28. -/
theorem not_qthm_star55_281_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (QF.and
        (iff (symDesc (symFnCouple 𝐃ₖ V₁ x) fun α => symDesc (symFnCouple 𝐃ₖ V₁ x) fun β => α =ₖ β) (V₁ =ₖ 𝐕ₖ))
        (iff (V₁ =ₖ 𝐕ₖ) (symCouple V₁ x fun P => symCouple V₁ x fun Q => P =ₖ Q))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (QThm.mp ((Arg.isKind _).reflX qgivenUniv) (qiffMp (QThm.mp (qthm_withRed
      (h taggedCls)) (QL.t3_27 _ _)))))

/-- ✱55·282 is not a theorem for every Lean function x of a class, in any system: as ✱55·28. -/
theorem not_qthm_star55_282_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (QF.and
        (iff (symDesc (symFnCouple 𝐂ₖ x V₂) fun α => symDesc (symFnCouple 𝐂ₖ x V₂) fun β => α =ₖ β) (V₂ =ₖ 𝐕ₖ))
        (iff (V₂ =ₖ 𝐕ₖ) (symCouple x V₂ fun P => symCouple x V₂ fun Q => P =ₖ Q))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (QThm.mp ((Arg.isKind _).reflX qgivenUniv) (qiffMp (QThm.mp (qthm_withRed
      (h taggedCls)) (QL.t3_27 _ _)))))

/-- ✱55·283 is not a theorem for every Lean function x of a class, in any system: as ✱55·28. -/
theorem not_qthm_star55_283_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (QF.and
        (iff (symDesc (symFnCouple 𝐂ₖ V₂ x) fun α => symDesc (symFnCouple 𝐂ₖ V₂ x) fun β => α =ₖ β) (V₂ =ₖ 𝐕ₖ))
        (iff (V₂ =ₖ 𝐕ₖ) (symCouple V₂ x fun P => symCouple V₂ x fun Q => P =ₖ Q))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (QThm.mp ((Arg.isKind _).reflX qgivenUniv) (qiffMp (QThm.mp (qthm_withRed
      (h taggedCls)) (QL.t3_27 _ _)))))

/-- ✱55·29 is not a theorem for every Lean function x of a class, in any system: ᗡ | (x↓) holds of nothing if none
    gives x, and ι does. -/
theorem not_qthm_star55_29_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (ᗡₖ ❘ₖ (x ↓ₖ) =ₖ (ιₖ : Sym tagModel.den (.rel (.cls (.ind .ind)) (.ind .ind)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qprodNeeds (fun R o => qsyl (qiffMp (qdownLAt R taggedCls o)) (qsyl (qcoupleGiven _ _ _)
      (QL.t3_26 _ _))) (qthm_withRed (h taggedCls)) (qexIota (Arg.given_ind (a := .ind) oneInd)))

/-- ✱55·291 is not a theorem for every Lean function x of a class, in any system: as ✱55·29. -/
theorem not_qthm_star55_291_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (𝐃ₖ ❘ₖ (↓ₖ x) =ₖ (ιₖ : Sym tagModel.den (.rel (.cls (.ind .ind)) (.ind .ind)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qprodNeeds (fun R o => qsyl (qiffMp (qdownRAt R o taggedCls)) (qsyl (qcoupleGiven _ _ _)
      (QL.t3_27 _ _))) (qthm_withRed (h taggedCls)) (qexIota (Arg.given_ind (a := .ind) oneInd)))

/-- ✱55·32 is not a theorem for every Lean function x of a class, in any system, although predicative functions
    give the other letters: if none gives x, then x ≠ z; -/
theorem not_qthm_star55_32_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple x V₂ fun P => symCouple V₂ V₂ fun Q =>
        P ∩̇ₖ Q =ₖ Λ̇ₖ) (.or (x ≠ₖ V₂) (V₂ ≠ₖ V₂))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls))) (qsyl (qcouple2Given _ _ _ _ _) (qsyl
      (QL.t3_26 _ _) (QL.t3_26 _ _))) (qsyl (QThm.mp (qeqGivenL _ _) (QL.t2_16 _ _)) (QL.t2_2 _ _)))

/-- nor for every y, although they do; -/
theorem not_qthm_star55_32_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple V₂ y fun P => symCouple V₂ V₂ fun Q =>
        P ∩̇ₖ Q =ₖ Λ̇ₖ) (.or (V₂ ≠ₖ V₂) (y ≠ₖ V₂))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls))) (qsyl (qcouple2Given _ _ _ _ _) (qsyl
      (QL.t3_26 _ _) (QL.t3_27 _ _))) (qsyl (QThm.mp (qeqGivenL _ _) (QL.t2_16 _ _)) (QThm.add _ _)))

/-- nor for every z, although they do; -/
theorem not_qthm_star55_32_without_given_z (S : Sys tagModel.den) :
    ¬ ∀ z : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple V₂ V₂ fun P => symCouple z V₂ fun Q =>
        P ∩̇ₖ Q =ₖ Λ̇ₖ) (.or (V₂ ≠ₖ z) (V₂ ≠ₖ V₂))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls))) (qsyl (qcouple2Given _ _ _ _ _) (qsyl
      (QL.t3_27 _ _) (QL.t3_26 _ _))) (qsyl (QThm.mp (qeqGivenR _ _) (QL.t2_16 _ _)) (QL.t2_2 _ _)))

/-- nor for every w, although they do. -/
theorem not_qthm_star55_32_without_given_w (S : Sys tagModel.den) :
    ¬ ∀ w : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple V₂ V₂ fun P => symCouple V₂ w fun Q =>
        P ∩̇ₖ Q =ₖ Λ̇ₖ) (.or (V₂ ≠ₖ V₂) (V₂ ≠ₖ w))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls))) (qsyl (qcouple2Given _ _ _ _ _) (qsyl
      (QL.t3_27 _ _) (QL.t3_27 _ _))) (qsyl (QThm.mp (qeqGivenR _ _) (QL.t2_16 _ _)) (QThm.add _ _)))

/-- ✱55·341 is not a theorem for every Lean function R of two classes, in any system, although predicative
    functions give the other letters: if none gives R, then R ⪽ x ↓ y; -/
theorem not_qthm_star55_341_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (iff (symCouple V₁ V₁ fun P => R ⪽ₖ P) (.or (R =ₖ Λ̇ₖ) (symCouple V₁ V₁ fun P => R =ₖ P))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMp (qthm_withRed (h taggedRel))) (QThm.mp (qandI (qeqGivenL _ _)
      (qcoupleOut fun P => qeqGivenL _ P)) (QL.t3_44 _ _ _))
    (qsyl (qnoPairs taggedRel _) (qiffMpr (qcouple qgivenUniv qgivenUniv (qextRSubR _)))))

/-- nor for every x, although they do: at R = Λ̇; -/
theorem not_qthm_star55_341_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple x V₂ fun P => (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) ⪽ₖ P) (.or
        ((Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ Λ̇ₖ) (symCouple x V₂ fun P =>
        (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ P))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (QThm.mp (QThm.mp ((Arg.isKind _).reflX qgivenRNull) (QL.t2_2 _ _))
      (qiffMpr (qthm_withRed (h taggedCls)))))

/-- nor for every y, although they do. -/
theorem not_qthm_star55_341_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple V₂ y fun P => (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) ⪽ₖ P) (.or
        ((Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ Λ̇ₖ) (symCouple V₂ y fun P =>
        (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ P))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (QThm.mp (QThm.mp ((Arg.isKind _).reflX qgivenRNull) (QL.t2_2 _ _))
      (qiffMpr (qthm_withRed (h taggedCls)))))

/-- ✱55·35 is not a theorem for every Lean function R of two classes, in any system: at x = y = V and S = x ↓ y,
    the relation, if none gives R. -/
theorem not_qthm_star55_35_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (iff (QF.and (symCouple V₁ V₁ fun P => R ∩̇ₖ P =ₖ Λ̇ₖ) (symCouple V₁ V₁ fun P =>
        R ⊍ₖ P =ₖ symPair V₁ V₁))
        (QF.and (symHolds V₁ (symPair V₁ V₁) V₁) (symCouple V₁ V₁ fun P => R =ₖ symPair V₁ V₁ ∩̇ₖ ∸ₖP))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMp (qthm_withRed (h taggedRel))) (qsyl (QL.t3_27 _ _) (qcoupleOut
      fun _ => qeqGivenL _ _)) (qcomp
    (qsyl (qsyl (qnoPairs taggedRel _) (qiffMpr (qsym25_39 _ _))) (qiffMpr (qcouple qgivenUniv qgivenUniv
      ((qmapRInterR taggedRel).ext (Kind.ext_eqL (Arg.isKind _) _)))))
    (qsyl (qsyl (qnoPairs taggedRel _) (qiffMp (QThm.mp (qgivenPair _ _) (qsym23_62 taggedRel (QL.t2_08 _)))))
      (qiffMpr (qcouple qgivenUniv qgivenUniv ((qmapRUnionR taggedRel).ext (Kind.ext_eqL (Arg.isKind _) _)))))))

/-- ✱55·4 is not a theorem for every Lean function x of a class, in any system, although predicative functions
    give the other letters: the second term of the sum is true at a = z and b = w; -/
theorem not_qthm_star55_4_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple x V₂ fun P => symCouple V₂ V₂ fun Q => symHolds V₂ (P ⊍ₖ Q) V₂)
        (.or (QF.and (V₂ =ₖ x) (V₂ =ₖ V₂)) (QF.and (V₂ =ₖ V₂) (V₂ =ₖ V₂)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (QThm.mp (qandI ((Arg.isKind _).reflX qgivenUniv)
      ((Arg.isKind _).reflX qgivenUniv)) (QThm.add _ _)) (qiffMpr (qthm_withRed (h taggedCls)))) (qsyl
      (qcouple2Given _ _ _ _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))

/-- nor for every y, although they do; -/
theorem not_qthm_star55_4_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple V₂ y fun P => symCouple V₂ V₂ fun Q => symHolds V₂ (P ⊍ₖ Q) V₂)
        (.or (QF.and (V₂ =ₖ V₂) (V₂ =ₖ y)) (QF.and (V₂ =ₖ V₂) (V₂ =ₖ V₂)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (QThm.mp (qandI ((Arg.isKind _).reflX qgivenUniv)
      ((Arg.isKind _).reflX qgivenUniv)) (QThm.add _ _)) (qiffMpr (qthm_withRed (h taggedCls)))) (qsyl
      (qcouple2Given _ _ _ _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))))

/-- nor for every z, although they do; -/
theorem not_qthm_star55_4_without_given_z (S : Sys tagModel.den) :
    ¬ ∀ z : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple V₂ V₂ fun P => symCouple z V₂ fun Q => symHolds V₂ (P ⊍ₖ Q) V₂)
        (.or (QF.and (V₂ =ₖ V₂) (V₂ =ₖ V₂)) (QF.and (V₂ =ₖ z) (V₂ =ₖ V₂)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (QThm.mp (qandI ((Arg.isKind _).reflX qgivenUniv)
      ((Arg.isKind _).reflX qgivenUniv)) (QL.t2_2 _ _)) (qiffMpr (qthm_withRed (h taggedCls)))) (qsyl
      (qcouple2Given _ _ _ _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))

/-- nor for every w, although they do. -/
theorem not_qthm_star55_4_without_given_w (S : Sys tagModel.den) :
    ¬ ∀ w : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple V₂ V₂ fun P => symCouple V₂ w fun Q => symHolds V₂ (P ⊍ₖ Q) V₂)
        (.or (QF.and (V₂ =ₖ V₂) (V₂ =ₖ V₂)) (QF.and (V₂ =ₖ V₂) (V₂ =ₖ w)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (QThm.mp (qandI ((Arg.isKind _).reflX qgivenUniv)
      ((Arg.isKind _).reflX qgivenUniv)) (QL.t2_2 _ _)) (qiffMpr (qthm_withRed (h taggedCls)))) (qsyl
      (qcouple2Given _ _ _ _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))

/-- ✱55·41 is not a theorem for every Lean function φ of two classes, in any system, although predicative functions
    give x, y, z and w and φ has its condition at z and w: what is left out is the condition at x and y, that φ(a, b)
    and φ(x, y) are equivalent if a = x and b = y; -/
theorem not_qthm_star55_41_without_ext_first (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den, PairExt
      (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ 𝐕ₖ 𝐕ₖ →
      ∀ (θ : tagModel.den (Ty.pred1 .ind)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (symCouple (Arg.app cl θ) Λₖ fun P => symCouple 𝐕ₖ 𝐕ₖ fun Q => R =ₖ P ⊍ₖ Q)
        (iff (symAll fun a => symAll fun b => imp (symHolds a R b) (ψ a b)) (QF.and (ψ (Arg.app cl θ) Λₖ)
          (ψ 𝐕ₖ 𝐕ₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  have ne : QThm (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (V₁ ≠ₖ Λₖ) :=
    QThm.mp (qsym24_1 (k := .ind .ind) ()) (qiffMp (qiffNeg (qsym13_16 _ _)))
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ =>
    have c : QThm (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (symCouple (Arg.app cl θ) Λₖ fun P =>
      symCouple 𝐕ₖ 𝐕ₖ fun Q =>
        (symPair (Arg.app cl θ) Λₖ ⊍ₖ symPair 𝐕ₖ 𝐕ₖ) =ₖ P ⊍ₖ Q) := QThm.mp ((Arg.isKind (.rel cl cl)).reflX
          (qgivenRUnion _ _))
      (qiffMpr (qcouple2 ((Arg.isKind cl).red_p θ) qgivenNull qgivenUniv qgivenUniv
        (G := fun P Q => (symPair (Arg.app cl θ) Λₖ ⊍ₖ symPair 𝐕ₖ 𝐕ₖ) =ₖ P ⊍ₖ Q)
        (fun Q => (qmapRUnionL Q).ext (Kind.ext_eqR (Arg.isKind (.rel cl cl)) _))
        fun P => (qmapRUnionR P).ext (Kind.ext_eqR (Arg.isKind (.rel cl cl)) _)))
    qtagHalf (k := cl) (l := cl) (T := tagExpr) (y := Λₖ) (φ := φ) (θ := θ) qgivenNull
      (fun _ => qsyl (QL.t2_2 _ _) (qiffMpr (qpairsAt _ (Arg.app cl θ) 𝐕ₖ _ Λₖ 𝐕ₖ)))
      (qfromAll (QThm.mp c (qthm_withRed (h (fun a b => .neg (symTagAt (l := cl) tagExpr Λₖ a b))
        (qtagAtExtNeg ne _) θ (symPair (Arg.app cl θ) Λₖ ⊍ₖ symPair 𝐕ₖ 𝐕ₖ)))))
      (QThm.mp (qandI (QL.t3_27 _ _) (QThm.mp (qtagAtOff ne _) (QL.t2_21 _ _))) (QL.t3_44 _ _ _)))

/-- nor if φ has its condition at x and y, and what is left out is the condition at z and w. -/
theorem not_qthm_star55_41_without_ext_second (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den, PairExt
      (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ 𝐕ₖ 𝐕ₖ →
      ∀ (θ : tagModel.den (Ty.pred1 .ind)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (symCouple 𝐕ₖ 𝐕ₖ fun P => symCouple (Arg.app cl θ) Λₖ fun Q => R =ₖ P ⊍ₖ Q)
        (iff (symAll fun a => symAll fun b => imp (symHolds a R b) (ψ a b)) (QF.and (ψ 𝐕ₖ 𝐕ₖ) (ψ
          (Arg.app cl θ) Λₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  have ne : QThm (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (V₁ ≠ₖ Λₖ) :=
    QThm.mp (qsym24_1 (k := .ind .ind) ()) (qiffMp (qiffNeg (qsym13_16 _ _)))
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ =>
    have c : QThm (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (symCouple 𝐕ₖ 𝐕ₖ fun P =>
      symCouple (Arg.app cl θ) Λₖ fun Q =>
        (symPair 𝐕ₖ 𝐕ₖ ⊍ₖ symPair (Arg.app cl θ) Λₖ) =ₖ P ⊍ₖ Q) := QThm.mp ((Arg.isKind (.rel cl cl)).reflX
          (qgivenRUnion _ _))
      (qiffMpr (qcouple2 qgivenUniv qgivenUniv ((Arg.isKind cl).red_p θ) qgivenNull
        (G := fun P Q => (symPair 𝐕ₖ 𝐕ₖ ⊍ₖ symPair (Arg.app cl θ) Λₖ) =ₖ P ⊍ₖ Q)
        (fun Q => (qmapRUnionL Q).ext (Kind.ext_eqR (Arg.isKind (.rel cl cl)) _))
        fun P => (qmapRUnionR P).ext (Kind.ext_eqR (Arg.isKind (.rel cl cl)) _)))
    qtagHalf (k := cl) (l := cl) (T := tagExpr) (y := Λₖ) (φ := φ) (θ := θ) qgivenNull
      (fun _ => qsyl (QThm.add _ _) (qiffMpr (qpairsAt _ 𝐕ₖ (Arg.app cl θ) _ 𝐕ₖ Λₖ)))
      (qfromAll (QThm.mp c (qthm_withRed (h (fun a b => .neg (symTagAt (l := cl) tagExpr Λₖ a b))
        (qtagAtExtNeg ne _) θ (symPair 𝐕ₖ 𝐕ₖ ⊍ₖ symPair (Arg.app cl θ) Λₖ)))))
      (QThm.mp (qandI (QThm.mp (qtagAtOff ne _) (QL.t2_21 _ _)) (QL.t3_27 _ _)) (QL.t3_44 _ _ _)))

/-- ∼p ∨ p if a, as a Lean expression, is the value of a predicative function, and ∼(∼p ∨ p) if it is not, as V is
    not: a Lean function of a that tells V from the φ! that gives it. -/
@[reducible] def QF.symIfApp (a _b : Sym tagModel.den cl) : QF tagModel.den :=
  let t : QF tagModel.den := .or (.neg (.atom "φ" [])) (.atom "φ" [])
  match a () with
  | .app1 .. => t
  | .atom .. | .app2 .. | .neg _ | .or .. | .all _ => .neg t
/-- One half of the condition (`PairHalf`) is not enough for ✱55·41 at every x, y, z and w that predicative functions
    give: with V for each of the four it is not a theorem for every R, for a Lean function φ that has the half there. -/
theorem not_qthm_star55_41_with_half (S : Sys tagModel.den) :
    PairHalf (⟨S.compr, true, S.style⟩ : Sys tagModel.den) symIfApp V₁ V₁ ∧ ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (imp (symCouple V₁ V₁ fun P => symCouple V₁ V₁ fun Q => R =ₖ P ⊍ₖ Q)
        (iff (symAll fun a => symAll fun b => imp (symHolds a R b) (symIfApp a b))
          (QF.and (symIfApp V₁ V₁) (symIfApp V₁ V₁)))) :=
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  have t : QThm (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (.or (.neg (.atom "φ" [])) (.atom "φ" [])) := QL.t2_1 _
  ⟨fun _ _ => qput (QThm.mp t (QL.t2_02 _ _)), fun h =>
    have g := QThm.mp (QThm.mp (q10_11 fun _ => q10_11 fun _ => QThm.mp t (QL.t2_02 _ _))
      (qiffMp (QThm.mp (qtwiceSum (k := cl) (l := cl) qgivenUniv qgivenUniv)
        (qthm_withRed (h (symPair 𝐕ₖ 𝐕ₖ ⊍ₖ symPair 𝐕ₖ 𝐕ₖ)))))) (QL.t3_26 _ _)
    not_qthm_of_countermodel tagModel (by rfl) g⟩

/-- ✱55·42 is not a theorem for every Lean function φ of two classes, in any system, although predicative functions
    give x, y, z and w and φ has its condition at z and w: what is left out is the condition at x and y, that φ(a, b)
    and φ(x, y) are equivalent if a = x and b = y; -/
theorem not_qthm_star55_42_without_ext_first (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den, PairExt
      (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ 𝐕ₖ 𝐕ₖ →
      ∀ (θ : tagModel.den (Ty.pred1 .ind)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (symCouple (Arg.app cl θ) Λₖ fun P => symCouple 𝐕ₖ 𝐕ₖ fun Q => R =ₖ P ⊍ₖ Q)
        (iff (symEx fun a => symEx fun b => QF.and (symHolds a R b) (ψ a b)) (.or (ψ (Arg.app cl θ) Λₖ)
          (ψ 𝐕ₖ 𝐕ₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  have ne : QThm (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (V₁ ≠ₖ Λₖ) :=
    QThm.mp (qsym24_1 (k := .ind .ind) ()) (qiffMp (qiffNeg (qsym13_16 _ _)))
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ =>
    have c : QThm (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (symCouple (Arg.app cl θ) Λₖ fun P =>
      symCouple 𝐕ₖ 𝐕ₖ fun Q =>
        (symPair (Arg.app cl θ) Λₖ ⊍ₖ symPair 𝐕ₖ 𝐕ₖ) =ₖ P ⊍ₖ Q) := QThm.mp ((Arg.isKind (.rel cl cl)).reflX
          (qgivenRUnion _ _))
      (qiffMpr (qcouple2 ((Arg.isKind cl).red_p θ) qgivenNull qgivenUniv qgivenUniv
        (G := fun P Q => (symPair (Arg.app cl θ) Λₖ ⊍ₖ symPair 𝐕ₖ 𝐕ₖ) =ₖ P ⊍ₖ Q)
        (fun Q => (qmapRUnionL Q).ext (Kind.ext_eqR (Arg.isKind (.rel cl cl)) _))
        fun P => (qmapRUnionR P).ext (Kind.ext_eqR (Arg.isKind (.rel cl cl)) _)))
    qtagHalf (k := cl) (l := cl) (T := tagExpr) (y := Λₖ) (φ := φ) (θ := θ) qgivenNull
      (fun _ => qsyl (QL.t2_2 _ _) (qiffMpr (qpairsAt _ (Arg.app cl θ) 𝐕ₖ _ Λₖ 𝐕ₖ)))
      (qiffMp (QThm.mp c (qthm_withRed (h (symTagAt (l := cl) tagExpr Λₖ) (qtagAtExt ne _) θ (symPair
        (Arg.app cl θ) Λₖ ⊍ₖ symPair 𝐕ₖ 𝐕ₖ)))))
      (QThm.mp (qandI (QL.t3_27 _ _) (QThm.mp (qtagAtOff ne _) (QL.t2_21 _ _))) (QL.t3_44 _ _ _)))

/-- nor if φ has its condition at x and y, and what is left out is the condition at z and w. -/
theorem not_qthm_star55_42_without_ext_second (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den, PairExt
      (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ 𝐕ₖ 𝐕ₖ →
      ∀ (θ : tagModel.den (Ty.pred1 .ind)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (symCouple 𝐕ₖ 𝐕ₖ fun P => symCouple (Arg.app cl θ) Λₖ fun Q => R =ₖ P ⊍ₖ Q)
        (iff (symEx fun a => symEx fun b => QF.and (symHolds a R b) (ψ a b)) (.or (ψ 𝐕ₖ 𝐕ₖ) (ψ
          (Arg.app cl θ) Λₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  have ne : QThm (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (V₁ ≠ₖ Λₖ) :=
    QThm.mp (qsym24_1 (k := .ind .ind) ()) (qiffMp (qiffNeg (qsym13_16 _ _)))
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ =>
    have c : QThm (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (symCouple 𝐕ₖ 𝐕ₖ fun P =>
      symCouple (Arg.app cl θ) Λₖ fun Q =>
        (symPair 𝐕ₖ 𝐕ₖ ⊍ₖ symPair (Arg.app cl θ) Λₖ) =ₖ P ⊍ₖ Q) := QThm.mp ((Arg.isKind (.rel cl cl)).reflX
          (qgivenRUnion _ _))
      (qiffMpr (qcouple2 qgivenUniv qgivenUniv ((Arg.isKind cl).red_p θ) qgivenNull
        (G := fun P Q => (symPair 𝐕ₖ 𝐕ₖ ⊍ₖ symPair (Arg.app cl θ) Λₖ) =ₖ P ⊍ₖ Q)
        (fun Q => (qmapRUnionL Q).ext (Kind.ext_eqR (Arg.isKind (.rel cl cl)) _))
        fun P => (qmapRUnionR P).ext (Kind.ext_eqR (Arg.isKind (.rel cl cl)) _)))
    qtagHalf (k := cl) (l := cl) (T := tagExpr) (y := Λₖ) (φ := φ) (θ := θ) qgivenNull
      (fun _ => qsyl (QThm.add _ _) (qiffMpr (qpairsAt _ 𝐕ₖ (Arg.app cl θ) _ 𝐕ₖ Λₖ)))
      (qiffMp (QThm.mp c (qthm_withRed (h (symTagAt (l := cl) tagExpr Λₖ) (qtagAtExt ne _) θ
        (symPair 𝐕ₖ 𝐕ₖ ⊍ₖ symPair (Arg.app cl θ) Λₖ)))))
      (QThm.mp (qandI (QThm.mp (qtagAtOff ne _) (QL.t2_21 _ _)) (QL.t3_27 _ _)) (QL.t3_44 _ _ _)))

/-- ✱55·43 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter: at z = c and w = d; -/
theorem not_qthm_star55_43_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (QF.and
        (iff (symCouple x V₂ fun P => symCouple V₂ V₂ fun Q => symCouple x V₂ fun P' => symCouple V₂ V₂ fun Q' =>
          P ⊍ₖ Q =ₖ P' ⊍ₖ Q') (QF.and (V₂ =ₖ 𝐕ₖ) (V₂ =ₖ 𝐕ₖ)))
        (iff (QF.and (V₂ =ₖ 𝐕ₖ) (V₂ =ₖ 𝐕ₖ)) (symCouple V₂ V₂ fun P => symCouple V₂ V₂ fun Q => P =ₖ Q))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qandI ((Arg.isKind _).reflX qgivenUniv)
      ((Arg.isKind _).reflX qgivenUniv)) (qiffMpr (QThm.mp (qthm_withRed (h taggedCls)) (QL.t3_26 _ _)))) (qsyl
      (qcoupleGiven _ _ _) (QL.t3_26 _ _)))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_43_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (QF.and
        (iff (symCouple V₂ y fun P => symCouple V₂ V₂ fun Q => symCouple V₂ y fun P' => symCouple V₂ V₂ fun Q' =>
          P ⊍ₖ Q =ₖ P' ⊍ₖ Q') (QF.and (V₂ =ₖ 𝐕ₖ) (V₂ =ₖ 𝐕ₖ)))
        (iff (QF.and (V₂ =ₖ 𝐕ₖ) (V₂ =ₖ 𝐕ₖ)) (symCouple V₂ V₂ fun P => symCouple V₂ V₂ fun Q => P =ₖ Q))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qandI ((Arg.isKind _).reflX qgivenUniv)
      ((Arg.isKind _).reflX qgivenUniv)) (qiffMpr (QThm.mp (qthm_withRed (h taggedCls)) (QL.t3_26 _ _)))) (qsyl
      (qcoupleGiven _ _ _) (QL.t3_27 _ _)))

/-- ✱55·5 is not a theorem for every Lean function R of two classes, in any system, although predicative functions
    give the other letters: as ✱55·341; -/
theorem not_qthm_star55_5_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (iff (symCouple V₁ V₁ fun P => symCouple V₁ V₁ fun Q => R ⪽ₖ P ⊍ₖ Q)
        (.or (.or (.or (R =ₖ Λ̇ₖ) (symCouple V₁ V₁ fun P => R =ₖ P)) (symCouple V₁ V₁ fun P => R =ₖ P))
          (symCouple V₁ V₁ fun P => symCouple V₁ V₁ fun Q => R =ₖ P ⊍ₖ Q))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMp (qthm_withRed (h taggedRel))) (QThm.mp (qandI (QThm.mp (qandI
      (QThm.mp (qandI (qeqGivenL _ _) (qcoupleOut fun P => qeqGivenL _ P)) (QL.t3_44 _ _ _))
      (qcoupleOut fun P => qeqGivenL _ P)) (QL.t3_44 _ _ _)) (qcoupleOut fun _ => qcoupleOut fun _ =>
        qeqGivenL _ _)) (QL.t3_44 _ _ _))
    (qsyl (qnoPairs taggedRel _) (qiffMpr (qcouple2 qgivenUniv qgivenUniv qgivenUniv qgivenUniv (G := fun P Q =>
      taggedRel ⪽ₖ P ⊍ₖ Q)
      (fun Q => (qmapRUnionL Q).ext (qextRSubR _)) fun P => (qmapRUnionR P).ext (qextRSubR _)))))

/-- nor for every x, although they do: at R = Λ̇; -/
theorem not_qthm_star55_5_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple x V₂ fun P => symCouple V₂ V₂ fun Q =>
        (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) ⪽ₖ P ⊍ₖ Q)
        (.or (.or (.or ((Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ Λ̇ₖ) (symCouple x V₂ fun P =>
          (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ P)) (symCouple V₂ V₂ fun P =>
          (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ P))
          (symCouple x V₂ fun P => symCouple V₂ V₂ fun Q => (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl)
            (.cls cl))) =ₖ P ⊍ₖ Q))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (QThm.mp (QThm.mp (QThm.mp ((Arg.isKind _).reflX qgivenRNull)
      (QL.t2_2 _ _)) (QL.t2_2 _ _)) (QL.t2_2 _ _))
    (qiffMpr (qthm_withRed (h taggedCls)))) (qsyl (qcouple2Given _ _ _ _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))

/-- nor for every y, although they do; -/
theorem not_qthm_star55_5_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple V₂ y fun P => symCouple V₂ V₂ fun Q =>
        (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) ⪽ₖ P ⊍ₖ Q)
        (.or (.or (.or ((Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ Λ̇ₖ) (symCouple V₂ y fun P =>
          (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ P)) (symCouple V₂ V₂ fun P =>
          (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ P))
          (symCouple V₂ y fun P => symCouple V₂ V₂ fun Q => (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl)
            (.cls cl))) =ₖ P ⊍ₖ Q))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (QThm.mp (QThm.mp (QThm.mp ((Arg.isKind _).reflX qgivenRNull)
      (QL.t2_2 _ _)) (QL.t2_2 _ _)) (QL.t2_2 _ _))
    (qiffMpr (qthm_withRed (h taggedCls)))) (qsyl (qcouple2Given _ _ _ _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))))

/-- nor for every z, although they do; -/
theorem not_qthm_star55_5_without_given_z (S : Sys tagModel.den) :
    ¬ ∀ z : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple V₂ V₂ fun P => symCouple z V₂ fun Q =>
        (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) ⪽ₖ P ⊍ₖ Q)
        (.or (.or (.or ((Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ Λ̇ₖ) (symCouple V₂ V₂ fun P =>
          (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ P)) (symCouple z V₂ fun P =>
          (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ P))
          (symCouple V₂ V₂ fun P => symCouple z V₂ fun Q => (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl)
            (.cls cl))) =ₖ P ⊍ₖ Q))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (QThm.mp (QThm.mp (QThm.mp ((Arg.isKind _).reflX qgivenRNull)
      (QL.t2_2 _ _)) (QL.t2_2 _ _)) (QL.t2_2 _ _))
    (qiffMpr (qthm_withRed (h taggedCls)))) (qsyl (qcouple2Given _ _ _ _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))

/-- nor for every w, although they do. -/
theorem not_qthm_star55_5_without_given_w (S : Sys tagModel.den) :
    ¬ ∀ w : Sym tagModel.den (.cls cl),
      QThm S (iff (symCouple V₂ V₂ fun P => symCouple V₂ w fun Q =>
        (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) ⪽ₖ P ⊍ₖ Q)
        (.or (.or (.or ((Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ Λ̇ₖ) (symCouple V₂ V₂ fun P =>
          (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ P)) (symCouple V₂ w fun P =>
          (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) (.cls cl))) =ₖ P))
          (symCouple V₂ V₂ fun P => symCouple V₂ w fun Q => (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl)
            (.cls cl))) =ₖ P ⊍ₖ Q))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (QThm.mp (QThm.mp (QThm.mp ((Arg.isKind _).reflX qgivenRNull)
      (QL.t2_2 _ _)) (QL.t2_2 _ _)) (QL.t2_2 _ _))
    (qiffMpr (qthm_withRed (h taggedCls)))) (qsyl (qcouple2Given _ _ _ _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))

/-- ✱55·52 is not a theorem for every Lean function x of a class, in any system, although predicative functions
    give the other letters; -/
theorem not_qthm_star55_52_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ V₂) fun β => symDesc (ιₖ ʻₖ V₂) fun γ =>
        symDesc (ιₖ ʻₖ V₂) fun δ =>
        symCouple x V₂ fun P => symCouple x V₂ fun Q => symCouple V₂ V₂ fun P' => symCouple V₂ V₂ fun Q' =>
          (α ∪ₖ β) ⇡ₖ (γ ∪ₖ δ) =ₖ P ⊍ₖ Q ⊍ₖ P' ⊍ₖ Q') := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))

/-- nor for every y, although they do; -/
theorem not_qthm_star55_52_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ V₂) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (ιₖ ʻₖ V₂) fun γ =>
        symDesc (ιₖ ʻₖ V₂) fun δ =>
        symCouple V₂ V₂ fun P => symCouple V₂ V₂ fun Q => symCouple y V₂ fun P' => symCouple y V₂ fun Q' =>
          (α ∪ₖ β) ⇡ₖ (γ ∪ₖ δ) =ₖ P ⊍ₖ Q ⊍ₖ P' ⊍ₖ Q') := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qdescOut _ fun _ => qiotaGiven _ _))

/-- nor for every z, although they do; -/
theorem not_qthm_star55_52_without_given_z (S : Sys tagModel.den) :
    ¬ ∀ z : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ V₂) fun α => symDesc (ιₖ ʻₖ V₂) fun β => symDesc (ιₖ ʻₖ z) fun γ =>
        symDesc (ιₖ ʻₖ V₂) fun δ =>
        symCouple V₂ z fun P => symCouple V₂ V₂ fun Q => symCouple V₂ z fun P' => symCouple V₂ V₂ fun Q' =>
          (α ∪ₖ β) ⇡ₖ (γ ∪ₖ δ) =ₖ P ⊍ₖ Q ⊍ₖ P' ⊍ₖ Q') := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qdescOut _ fun _ => qdescOut _ fun _ =>
      qiotaGiven _ _))

/-- nor for every w, although they do. -/
theorem not_qthm_star55_52_without_given_w (S : Sys tagModel.den) :
    ¬ ∀ w : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ V₂) fun α => symDesc (ιₖ ʻₖ V₂) fun β => symDesc (ιₖ ʻₖ V₂) fun γ =>
        symDesc (ιₖ ʻₖ w) fun δ =>
        symCouple V₂ V₂ fun P => symCouple V₂ w fun Q => symCouple V₂ V₂ fun P' => symCouple V₂ w fun Q' =>
          (α ∪ₖ β) ⇡ₖ (γ ∪ₖ δ) =ₖ P ⊍ₖ Q ⊍ₖ P' ⊍ₖ Q') := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qdescOut _ fun _ => qdescOut _ fun _ =>
      qdescOut _ fun _ => qiotaGiven _ _))

/-- ✱55·521 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter: if none gives x, then x ≠ y; -/
theorem not_qthm_star55_521_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (x ≠ₖ V₂) (symCouple x V₂ fun P => P ⪽ₖ 𝐉ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h taggedCls))) (qsyl (qcoupleGiven _ _ _)
      (QL.t3_26 _ _)) (QThm.mp (qeqGivenL _ _) (QL.t2_16 _ _)))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_521_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (iff (V₂ ≠ₖ y) (symCouple V₂ y fun P => P ⪽ₖ 𝐉ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h taggedCls))) (qsyl (qcoupleGiven _ _ _)
      (QL.t3_27 _ _)) (QThm.mp (qeqGivenR _ _) (QL.t2_16 _ _)))

/-- ✱55·57 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_57_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symCouple x V₁ fun P => symDesc ((Λ̇ₖ : Sym tagModel.den (.rel cl (.cls cl)))⃗ₖ ʻₖ x) fun α =>
        symDesc (ιₖ ʻₖ V₁) fun β => (Λ̇ₖ : Sym tagModel.den (.rel cl (.cls cl))) ❘ₖ P =ₖ α ⇡ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (qthm_withRed (h taggedCls)))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_57_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symCouple V₁ y fun P => symDesc ((Λ̇ₖ : Sym tagModel.den (.rel cl cl))⃗ₖ ʻₖ V₁) fun α =>
        symDesc (ιₖ ʻₖ y) fun β => (Λ̇ₖ : Sym tagModel.den (.rel cl cl)) ❘ₖ P =ₖ α ⇡ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (qthm_withRed (h taggedCls)))

/-- ✱55·571 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_571_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symCouple x V₁ fun P => symDesc (ιₖ ʻₖ x) fun α =>
        symDesc ((Λ̇ₖ : Sym tagModel.den (.rel cl cl))⃖ₖ ʻₖ V₁) fun β =>
        P ❘ₖ (Λ̇ₖ : Sym tagModel.den (.rel cl cl)) =ₖ α ⇡ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (qthm_withRed (h taggedCls)))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_571_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symCouple V₁ y fun P => symDesc (ιₖ ʻₖ V₁) fun α =>
        symDesc ((Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) cl))⃖ₖ ʻₖ y) fun β =>
        P ❘ₖ (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) cl)) =ₖ α ⇡ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (qthm_withRed (h taggedCls)))

/-- ✱55·572 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_572_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symCouple x V₁ fun P => symDesc ((Λ̇ₖ : Sym tagModel.den (.rel cl (.cls cl)))⃗ₖ ʻₖ x) fun α =>
        symDesc ((Λ̇ₖ : Sym tagModel.den (.rel cl cl))⃖ₖ ʻₖ V₁) fun β =>
        (Λ̇ₖ : Sym tagModel.den (.rel cl (.cls cl))) ❘ₖ P ❘ₖ (Λ̇ₖ : Sym tagModel.den (.rel cl cl)) =ₖ α ⇡ₖ β) :=
          fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (qthm_withRed (h taggedCls)))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_572_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symCouple V₁ y fun P => symDesc ((Λ̇ₖ : Sym tagModel.den (.rel cl cl))⃗ₖ ʻₖ V₁) fun α =>
        symDesc ((Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) cl))⃖ₖ ʻₖ y) fun β =>
        (Λ̇ₖ : Sym tagModel.den (.rel cl cl)) ❘ₖ P ❘ₖ (Λ̇ₖ : Sym tagModel.den (.rel (.cls cl) cl)) =ₖ α ⇡ₖ β) :=
          fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (qthm_withRed (h taggedCls)))

/-- ✱55·573 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_573_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symCouple x V₁ fun P => symDesc ((Λ̇ₖ : Sym tagModel.den (.rel cl (.cls cl)))⃗ₖ ʻₖ x) fun α =>
        symDesc ((Λ̇ₖ : Sym tagModel.den (.rel cl cl))⃗ₖ ʻₖ V₁) fun β =>
        (Λ̇ₖ : Sym tagModel.den (.rel cl (.cls cl))) ❘ₖ P ❘ₖ (Λ̇ₖ : Sym tagModel.den
          (.rel cl cl))̆ₖ =ₖ α ⇡ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (qthm_withRed (h taggedCls)))

/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star55_573_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symCouple V₁ y fun P => symDesc ((Λ̇ₖ : Sym tagModel.den (.rel cl cl))⃗ₖ ʻₖ V₁) fun α =>
        symDesc ((Λ̇ₖ : Sym tagModel.den (.rel cl (.cls cl)))⃗ₖ ʻₖ y) fun β =>
        (Λ̇ₖ : Sym tagModel.den (.rel cl cl)) ❘ₖ P ❘ₖ (Λ̇ₖ : Sym tagModel.den (.rel cl
          (.cls cl)))̆ₖ =ₖ α ⇡ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (qthm_withRed (h taggedCls)))

/-- ✱55·58 is not a theorem for every Lean function y of a class, in any system, although E!R'x: at R = I and x =
    V. -/
theorem not_qthm_star55_58_without_given (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (imp (symE ((𝐈ₖ : Sym tagModel.den (.rel cl cl)) ʻₖ 𝐕ₖ)) (symCouple V₁ y fun P =>
        symCoupleOf (symFnVia ιₖ (fun u => u) ((𝐈ₖ : Sym tagModel.den (.rel cl cl)) ʻₖ 𝐕ₖ)) (ιₖ ʻₖ y) fun Q =>
          (𝐈ₖ : Sym tagModel.den (.rel cl cl)) ❘ₖ P =ₖ Q)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (QThm.mp (QThm.mp (q50_14 qgivenUniv) (Kind.descE _)) (qthm_withRed
      (h taggedCls))))

/-- ✱55·581 is not a theorem for every Lean function x of a class, in any system, although E!S̆'y: at S = I and y
    = V. -/
theorem not_qthm_star55_581_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (imp (symE ((𝐈ₖ : Sym tagModel.den (.rel cl cl))̆ₖ ʻₖ 𝐕ₖ)) (symCouple x V₁ fun P =>
        symCoupleOf (ιₖ ʻₖ x) (symFnVia ιₖ (fun u => u) ((𝐈ₖ : Sym tagModel.den (.rel cl cl))̆ₖ ʻₖ 𝐕ₖ)) fun Q =>
          P ❘ₖ (𝐈ₖ : Sym tagModel.den (.rel cl cl)) =ₖ Q)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (QThm.mp (QThm.mp ((Arg.isKind cl).descIs (Φ := (𝐈ₖ : Sym tagModel.den
      (.rel cl cl))̆ₖ ʻₖ 𝐕ₖ) qgivenUniv fun _ => qiffTrans (qsym31_11 𝐈ₖ 𝐕ₖ _)
      (qiffTrans (q50_1 _ _) (qsym13_16 _ _))) (Kind.descE _)) (qthm_withRed (h taggedCls))))

/-- ✱55·6 is not a theorem for every Lean function z of a class, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star55_6_without_given_z (S : Sys tagModel.den) :
    ¬ ∀ z : Sym tagModel.den (.cls cl),
      QThm S (symDesc (symFnCouple ((Λ̇ₖ : Sym tagModel.den (.rel cl (.cls cl))) ‖ₖ (Λ̇ₖ : Sym tagModel.den
        (.rel cl cl))̆ₖ) z V₁) fun P => symDesc ((Λ̇ₖ : Sym tagModel.den (.rel cl (.cls cl)))⃗ₖ ʻₖ z) fun α =>
        symDesc ((Λ̇ₖ : Sym tagModel.den (.rel cl cl))⃗ₖ ʻₖ V₁) fun β =>
        P =ₖ α ⇡ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedSideL (qthm_withRed (h taggedCls)))

/-- nor for every w, although one gives the other letter. -/
theorem not_qthm_star55_6_without_given_w (S : Sys tagModel.den) :
    ¬ ∀ w : Sym tagModel.den (.cls cl),
      QThm S (symDesc (symFnCouple ((Λ̇ₖ : Sym tagModel.den (.rel cl cl)) ‖ₖ (Λ̇ₖ : Sym tagModel.den (.rel cl
        (.cls cl)))̆ₖ) V₁ w) fun P => symDesc ((Λ̇ₖ : Sym tagModel.den (.rel cl cl))⃗ₖ ʻₖ V₁) fun α =>
        symDesc ((Λ̇ₖ : Sym tagModel.den (.rel cl (.cls cl)))⃗ₖ ʻₖ w) fun β =>
        P =ₖ α ⇡ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedSideR (qthm_withRed (h taggedCls)))

/-- ✱55·63 is not a theorem for every Lean function P of two classes, in any system, although a predicative
    function gives the other letter: if none gives P, then P ‖ Q = Λ̇ ‖ Q; -/
theorem not_qthm_star55_63_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl),
      QThm S (imp (QF.and (∃̇!ₖ (𝐕̇ₖ : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) ∩̇ₖ (𝐕̇ₖ : Sym tagModel.den
        (.rel (.ind .ind) (.ind .ind)))) (P ‖ₖ (𝐕̇ₖ : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) =ₖ
        (Λ̇ₖ : Sym tagModel.den (.rel cl cl)) ‖ₖ (𝐕̇ₖ : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))))) (P =ₖ
        (Λ̇ₖ : Sym tagModel.den (.rel cl cl)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel)) (qeqGivenL _ _) (qcomp (qput (QThm.mp (QThm.mp
      (qandI (qsym25_104 (Arg.given_ind (a := .ind) oneInd) (Arg.given_ind (a := .ind) oneInd)) (qsym25_104
      (Arg.given_ind (a := .ind) oneInd) (Arg.given_ind (a := .ind) oneInd))) (qiffMpr (qsym23_33 _ _ _ _)))
      (qexHolds _ oneInd oneInd)))
    (qparNoneL taggedRel _)))

/-- nor for every R, although one gives the other letter. -/
theorem not_qthm_star55_63_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (imp (QF.and (∃̇!ₖ (𝐕̇ₖ : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) ∩̇ₖ (𝐕̇ₖ : Sym tagModel.den
        (.rel (.ind .ind) (.ind .ind)))) ((Λ̇ₖ : Sym tagModel.den (.rel cl cl)) ‖ₖ (𝐕̇ₖ : Sym tagModel.den (.rel
        (.ind .ind) (.ind .ind))) =ₖ R ‖ₖ (𝐕̇ₖ : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))))
        ((Λ̇ₖ : Sym tagModel.den (.rel cl cl)) =ₖ R)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel)) (qeqGivenR _ _) (qcomp (qput (QThm.mp (QThm.mp
      (qandI (qsym25_104 (Arg.given_ind (a := .ind) oneInd) (Arg.given_ind (a := .ind) oneInd)) (qsym25_104
      (Arg.given_ind (a := .ind) oneInd) (Arg.given_ind (a := .ind) oneInd))) (qiffMpr (qsym23_33 _ _ _ _)))
      (qexHolds _ oneInd oneInd)))
    (qsyl (qparNoneL taggedRel _) ((Arg.isKind _).symm _ _))))

/-- ✱55·631 is not a theorem for every Lean function Q of two classes, in any system, although a predicative
    function gives the other letter: as ✱55·63; -/
theorem not_qthm_star55_631_without_given_Q (S : Sys tagModel.den) :
    ¬ ∀ Q : Sym tagModel.den (.rel cl cl),
      QThm S (imp (QF.and (∃̇!ₖ (𝐕̇ₖ : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) ∩̇ₖ (𝐕̇ₖ : Sym tagModel.den
        (.rel (.ind .ind) (.ind .ind)))) ((𝐕̇ₖ : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) ‖ₖ Q =ₖ
        (𝐕̇ₖ : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) ‖ₖ (Λ̇ₖ : Sym tagModel.den (.rel cl cl)))) (Q =ₖ
        (Λ̇ₖ : Sym tagModel.den (.rel cl cl)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel)) (qeqGivenL _ _) (qcomp (qput (QThm.mp (QThm.mp
      (qandI (qsym25_104 (Arg.given_ind (a := .ind) oneInd) (Arg.given_ind (a := .ind) oneInd)) (qsym25_104
      (Arg.given_ind (a := .ind) oneInd) (Arg.given_ind (a := .ind) oneInd))) (qiffMpr (qsym23_33 _ _ _ _)))
      (qexHolds _ oneInd oneInd)))
    (qparNoneR _ taggedRel)))

/-- nor for every S, although one gives the other letter. -/
theorem not_qthm_star55_631_without_given_S (S : Sys tagModel.den) :
    ¬ ∀ T : Sym tagModel.den (.rel cl cl),
      QThm S (imp (QF.and (∃̇!ₖ (𝐕̇ₖ : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) ∩̇ₖ (𝐕̇ₖ : Sym tagModel.den
        (.rel (.ind .ind) (.ind .ind)))) ((𝐕̇ₖ : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) ‖ₖ
        (Λ̇ₖ : Sym tagModel.den (.rel cl cl)) =ₖ (𝐕̇ₖ : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) ‖ₖ T))
        ((Λ̇ₖ : Sym tagModel.den (.rel cl cl)) =ₖ T)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel)) (qeqGivenR _ _) (qcomp (qput (QThm.mp (QThm.mp
      (qandI (qsym25_104 (Arg.given_ind (a := .ind) oneInd) (Arg.given_ind (a := .ind) oneInd)) (qsym25_104
      (Arg.given_ind (a := .ind) oneInd) (Arg.given_ind (a := .ind) oneInd))) (qiffMpr (qsym23_33 _ _ _ _)))
      (qexHolds _ oneInd oneInd)))
    (qsyl (qparNoneR _ taggedRel) ((Arg.isKind _).symm _ _))))

end CounterModels
end PM

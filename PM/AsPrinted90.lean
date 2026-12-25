import PM.AsPrinted
import PM.Star95
import PM.Star97
/-!
  Six lines of Dem.s of ✱91 to ✱97 in the print of 1910, as PM/AsPrinted.lean has the places of ✱14 to ✱74. The false
  statements of ✱93 to ✱97 are at the ends of PM/Star93.lean to PM/Star97.lean.

  | Place (1910) | Printed | Wanted | Here |
  |---|---|---|---|
  | ✱91·33, line (1) of Dem. (p. 592) | Potid'P | Potid'R | `check_star91_33_line_1` |
  | ✱93·36, last link of Dem. (p. 614) | R | P | `check_star93_36_last_link`, `check_star93_36_last_line` |
  | ✱95·21, line (2) of Dem. (p. 628) | S' \| R \| Q' | S' \| R \| T' | `check_star95_21_line_2` |
  | ✱95·302, line (1) of Dem. (p. 629) | ᗡ'Q at the end | D'Q, under Hp | `check_star95_302_line_1` |
  | ✱95·7, line (4) of Dem. (p. 636) | ᗡ'S − ᗡ'R | D'S − ᗡ'R | `check_star95_7_line_4` |
  | ✱97·231, line (1) of Dem. (p. 659) | a real x | (x) | `check_star97_231_line_1` |

  In these lines P of ✱91·33, R of ✱93·36 and Q' of ✱95·21 are real letters that no hypothesis of the line binds. The
  authors' errata correct these three. In ✱93·36 the four lines before the last have R for P in the same way.

  Line (1) of ✱95·302 is printed without a hypothesis. It is refuted here for letters that meet the hypothesis of the
  proposition, so that "Hp" would not mend it. The Dem. of ✱95·303 is "Proof as in ✱95·302". In ✱95·7 the difference ᗡ'S
  − ᗡ'R has a meaning only if R and S relate things of one type, and it is taken so. Line (5) has the same wrong term:
  it says that two classes have no common member, which is true, but not what the line after it needs. PM's S is `T` in
  Lean, where S names the system. The propositions themselves are theorems (`q91_33` and so on).
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k : Arg}

/-- Line (1) of the Dem. of ✱91·33 as the print has it (p. 592): `I ↾ C'R ∈ Potid'P`. -/
@[reducible] def QF.printed91_33_line_1 (P R : Sym V (.rel k k)) : QF V :=
  symDesc (𝐂ₖ ʻₖ R) fun γ => symPotid P fun lam => 𝐈ₖ ↾ₖ γ ∈ₖ lam
/-- The first and the last member of the chain of equivalences of the Dem. of ✱93·36 as the print has it (p. 614), under
    its Hp: `P ∈ 1 → Cls . ⊃ : y ∈ s'gen'P . ≡ . y ∈ R̆_✱''B⃗'R`. -/
@[reducible] def QF.printed93_36_last_line (P R : Sym V (.rel k k)) (y : Sym V k) : QF V := imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
  (iff (y ∈ₖ sʻ𝐠𝐞𝐧ʻP) (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => y ∈ₖ R✱ₖ̆ₖ ʻʻₖ α))
/-- The last link of that chain as the print has it, from the last member but one to the last, under the Hp: `P ∈ 1 → Cls
    . ⊃ : (∃x) . x ∈ B⃗'P . xR_✱y . ≡ . y ∈ R̆_✱''B⃗'R`. -/
@[reducible] def QF.printed93_36_last_link (P R : Sym V (.rel k k)) (y : Sym V k) : QF V := imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
  (iff (symEx fun x => QF.and (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => x ∈ₖ α) (symHolds x R✱ₖ y))
    (symDesc (𝐁ₖ⃗ₖ ʻₖ R) fun α => y ∈ₖ R✱ₖ̆ₖ ʻʻₖ α))
/-- X ∈ Pot'P ∪ ι'I. -/
@[reducible] def QF.inPotOrI (P X : Sym V (.rel k k)) : QF V :=
  symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => X ∈ₖ lam ∪ₖ κ
/-- Line (2) of the Dem. of ✱95·21 as the print has it (p. 628): `S ∈ Pot'P ∪ ι'I . T ∈ Pot'Q ∪ ι'I . M = S | R | T . ⊃
    . (∃S', T') . S' ∈ Pot'P ∪ ι'I . T' ∈ Pot'Q ∪ ι'I . P | M | Q = S' | R | Q'`. -/
@[reducible] def QF.printed95_21_line_2 (P Q R M T U Q' : Sym V (.rel k k)) : QF V := imp
  (QF.and (QF.and (QF.inPotOrI P T) (QF.inPotOrI Q U)) (M =ₖ T ❘ₖ R ❘ₖ U))
  (symEx fun T' => symEx fun U' => QF.and (QF.and (QF.inPotOrI P T') (QF.inPotOrI Q U'))
    (P ❘ₖ M ❘ₖ Q =ₖ T' ❘ₖ R ❘ₖ Q'))
/-- Line (1) of the Dem. of ✱95·302 as the print has it (p. 629), under the hypothesis of the proposition: `ᗡ'Q ⊂ D'Q
    . ᗡ'R ⊂ D'Q . ⊃ : T ∈ Potid'Q . ⊃ . ᗡ'(R | T) ⊂ ᗡ'Q`. The print has no hypothesis. -/
@[reducible] def QF.printed95_302_line_1 (R Q T : Sym V (.rel k k)) : QF V := imp
  (QF.and (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)
    (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
  (imp (symPotid Q fun lam => T ∈ₖ lam) (symDesc (ᗡₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (ᗡₖ ʻₖ Q) fun β => α ⊂ₖ β))
/-- Line (4) of the Dem. of ✱95·7 as the print has it (p. 636), with its Hp: `R, S ∈ 1 → 1 . ᗡ'R ⊂ D'S . ᗡ'S ⊂ D'R . ⊃
    . D'R − ᗡ'S sm ᗡ'R − R̆''ᗡ'S . ᗡ'S − S̆''ᗡ'R sm ᗡ'S − ᗡ'R`. -/
@[reducible] def QF.printed95_7_line_4 (R T : Sym V (.rel k k)) : QF V := imp
  (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ T) fun β =>
    α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
  (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ T) fun β => symDesc (ᗡₖ ʻₖ R) fun γ =>
      symHolds (α −ₖ β) 𝐬𝐦ₖ (γ −ₖ R̆ₖ ʻʻₖ β))
    (symDesc (ᗡₖ ʻₖ T) fun β => symDesc (ᗡₖ ʻₖ R) fun γ => symHolds (β −ₖ T̆ₖ ʻʻₖ γ) 𝐬𝐦ₖ (β −ₖ γ)))
/-- Line (1) of the Dem. of ✱97·231 as the print has it (p. 659), with a real x: `R⃡''C'R ∈ 0 ∪ 1 . ≡ : x ∈ C'R . ⊃ .
    C'R ⊂ R⃗'x ∪ ι'x ∪ R⃖'x`. -/
@[reducible] def QF.printed97_231_line_1 (R : Sym V (.rel k k)) (x : Sym V k) : QF V := iff
  (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc 𝟎ₖ fun κ => R⃡ₖ ʻʻₖ α ∈ₖ κ ∪ₖ 𝟏ₖ)
  (imp (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (R⃗ₖ ʻₖ x) fun β =>
    symDesc (ιₖ ʻₖ x) fun γ => symDesc (R⃖ₖ ʻₖ x) fun δ => α ⊂ₖ β ∪ₖ γ ∪ₖ δ))

/-- (FX)R(EX) is extensional in X, if F and E preserve identity. -/
theorem qextHoldsBoth [Reducibility S] {j l m : Arg} (R : Sym V (.rel l m)) {F : Sym V j → Sym V l}
    {E : Sym V j → Sym V m} (hF : KMap S F) (hE : KMap S E) :
    Kind.Ext S (Arg.el j) fun X => symHolds (F X) R (E X) := fun X Y =>
  qimpIffTrans (hF.ext (qextHoldsL R (E X)) X Y) (hE.ext (qextHoldsR R (F Y)) X Y)
section Lines
variable {x y z : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) (hz : QThm S (symGiven z))
  (hne : QThm S (y ≠ₖ x)) (hzx : QThm S (z ≠ₖ x)) (hzy : QThm S (z ≠ₖ y))
include hx in
/-- Line (1) of ✱91·33 as printed fails for P = Λ̇ and R = x ↓ x: C'Λ̇ has no member. -/
theorem refute91_33 [Reducibility S] : QThm S (.neg (QF.printed91_33_line_1 Λ̇ₖ (symPair x x))) :=
  let R := symPair x x
  let A := QF.printed91_33_line_1 Λ̇ₖ R
  have e : Kind.Ext S (Arg.el (.rel k k)) fun X : Sym V (.rel k k) => symPotid Λ̇ₖ fun lam => X ∈ₖ lam := qextMemDesc _
  have m : QThm S (imp A (symPotid Λ̇ₖ fun lam => 𝐈ₖ ↾ₖ symFldCls R ∈ₖ lam)) :=
    qiffMp ((qrelField.is (qgivenPair x x)).at (qkfunLimIdent.ext e))
  have h : QThm S (imp A (symHolds x (𝐈ₖ ↾ₖ symFldCls R) x)) := qlimIn (qput (QThm.mp ((Arg.isKind k).reflX hx)
    (qiffMpr (q50_1 _ _)))) (qfieldLeft (qpairHas (qput hx) (qput hx)))
  have f : QThm S (imp A (x ∈ₖ symFldCls Λ̇ₖ)) := qsubTake (qpotidField m) (qfieldLeft h)
  QThm.mp (qabsurd (H := A) (A := A) (qsyl (QL.t3_26 _ _) (qexOut (qsyl f (qiffMp (qsym33_132 _ x))) fun φ =>
    qorOut (QL.t3_27 _ _)
      (qclash (QL.t3_27 _ _) (qput (qsym25_105 hx ((Arg.isKind k).red_p φ))))
      (qclash (QL.t3_27 _ _) (qput (qsym25_105 ((Arg.isKind k).red_p φ) hx)))))) (QL.t2_01 _)
include hx hy hne in
/-- In ✱93·36 as printed, for P = Λ̇ and R = x ↓ y, the last member of the chain is true, y being reached by R_✱ from x,
    with which R begins. The first is false, since s'gen'Λ̇ has no member, and so is the last but one, since B⃗'Λ̇ has
    none. So the first and the last are not equivalent, and the last link fails. -/
theorem refute93_36 [Reducibility S] : QThm S (.neg (QF.printed93_36_last_line Λ̇ₖ (symPair x y) y)) ∧
    QThm S (.neg (QF.printed93_36_last_link Λ̇ₖ (symPair x y) y)) :=
  let R := symPair x y
  have gR : QThm S (symGiven R) := qgivenPair _ _
  have r : ∀ {H : QF V}, QThm S (imp H (symHolds x R y)) := qpairHas (qput hx) (qput hy)
  have b : QThm S (x ∈ₖ symBegCls R) := QThm.mp gR (qsyl (qcomp (qdomHas r) (qput (qfalseBy (qcdomOut (QL.t2_08 _)
    fun _ => qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qpairAt _ _ _ _))) (QL.t3_27 _ _)) (qneTurn hne))))
      (qiffMpr (qsym22_32 _ _ _)))
  have m : QThm S (y ∈ₖ R✱ₖ̆ₖ ʻʻₖ symBegCls R) := QThm.mp gR (qsyl (qcomp (qput b)
    (qconvIn (qancStep (qancSelf (qfieldLeft r)) r))) (qimgHas _ y x _))
  have last := QThm.mp m (qiffMpr ((qrelBeg.is gR).at ((qmapImg _).ext (qextMemCls y))))
  -- B⃗'Λ̇ has no member
  have none : ∀ {H C : QF V} {z : Sym V k}, QThm S (imp H (z ∈ₖ symBegCls Λ̇ₖ)) → QThm S (imp H C) := fun h =>
    qdomOut (qmeetL h) fun _ => qclash (QL.t3_27 _ _) (qput (qrnone _ _))
  have n : QThm S (.neg (y ∈ₖ sʻ𝐠𝐞𝐧ʻΛ̇ₖ)) := QThm.mp (qabsurd (H := y ∈ₖ sʻ𝐠𝐞𝐧ʻΛ̇ₖ) (A := y ∈ₖ sʻ𝐠𝐞𝐧ʻΛ̇ₖ)
    (qexOut (qsyl (qeqTake (qput (QThm.mp (QThm.mp qnullOne.1 (q93_36 Λ̇ₖ)) (qiffMp ((qrelBeg.is qgivenRNull).at
      (G := fun α => sʻ𝐠𝐞𝐧ʻΛ̇ₖ =ₖ Λ̇ₖ✱ₖ̆ₖ ʻʻₖ α) ((qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _)))))) (QL.t3_27 _ _))
        (qiffMp (qsym37_1 _ _ y))) fun _ => none (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))) (QL.t2_01 _)
  let E := symEx fun x => QF.and (symDesc (𝐁ₖ⃗ₖ ʻₖ Λ̇ₖ) fun α => x ∈ₖ α) (symHolds x R✱ₖ y)
  have e : QThm S (.neg E) := QThm.mp (qexOut (H := E) (QL.t2_08 _) fun _ => none (qmpIff (qsyl (QL.t3_27 _ _)
    (QL.t3_26 _ _)) (qput ((qrelBeg.is qgivenRNull).at (qextMemCls _))))) (QL.t2_01 _)
  ⟨qnotImp qnullOne.1 (qnotIffR n last), qnotImp qnullOne.1 (qnotIffR e last)⟩
include hx in
/-- Line (2) of ✱95·21 as printed fails for P = Q = R = x ↓ x, S = T = I and Q' = Λ̇: P | M | Q relates x to x, and S' |
    R | Λ̇ relates nothing. -/
theorem refute95_21 [Reducibility S] : let P := symPair x x
    QThm S (.neg (QF.printed95_21_line_2 P P P (𝐈ₖ ❘ₖ P ❘ₖ 𝐈ₖ) 𝐈ₖ 𝐈ₖ Λ̇ₖ)) :=
  let P := symPair x x
  let M := 𝐈ₖ ❘ₖ P ❘ₖ 𝐈ₖ
  have gP : QThm S (symGiven P) := qgivenPair _ _
  have p : ∀ {H : QF V}, QThm S (imp H (symHolds x P x)) := qpairHas (qput hx) (qput hx)
  have i : ∀ {H : QF V}, QThm S (imp H (symHolds x 𝐈ₖ x)) := qput (QThm.mp ((Arg.isKind k).reflX hx)
    (qiffMpr (q50_1 _ _)))
  have m : ∀ {H : QF V}, QThm S (imp H (symHolds x (P ❘ₖ M ❘ₖ P) x)) :=
    qprodIn (qprodIn p (qprodIn (qprodIn i p) i)) p
  have b : QThm S (QF.inPotOrI P 𝐈ₖ) := qfactorBase gP
  qnotImp (qandI (qandI b b) ((Arg.isKind (.rel k k)).reflX (qgivenRProd _ _)))
    (qfalseBy (qexOut (QL.t2_08 _) fun _ => qexOut (QL.t3_27 _ _) fun _ =>
      qprodOut (qrEqTake (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) m) fun _ => qclash (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
        (qput (qrnone _ _))) (qrnone x x))
include hx hy hne in
/-- Line (1) of ✱95·302 as printed fails for Q = x ↓ y ⊍ y ↓ y, R = x ↓ x and T = I ↾ C'Q, though ᗡ'Q ⊂ D'Q and ᗡ'R ⊂
    D'Q. -/
theorem refute95_302 [Reducibility S] : let Q := symPair x y ⊍ₖ symPair y y
    QThm S (.neg (QF.printed95_302_line_1 (symPair x x) Q (𝐈ₖ ↾ₖ symFldCls Q))) :=
  let Q := symPair x y ⊍ₖ symPair y y
  let R := symPair x x
  let I := (𝐈ₖ : Sym V (.rel k k)) ↾ₖ symFldCls Q
  have gQ : QThm S (symGiven Q) := qgivenRUnion _ _
  have gR : QThm S (symGiven R) := qgivenPair _ _
  have xy : ∀ {H : QF V}, QThm S (imp H (symHolds x Q y)) :=
    qsyl (qsyl (qpairHas (qput hx) (qput hy)) (QL.t2_2 _ _)) (qiffMpr (qsym23_34 _ _ _ _))
  have yy : ∀ {H : QF V}, QThm S (imp H (symHolds y Q y)) :=
    qsyl (qsyl (qpairHas (qput hy) (qput hy)) (qorIn _ _)) (qiffMpr (qsym23_34 _ _ _ _))
  -- what Q relates to w is y
  have to : ∀ (a w : Sym V k), QThm S (imp (symHolds a Q w) (w =ₖ y)) := fun _ _ =>
    qorOut (qiffMp (qsym23_34 _ _ _ _)) (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qpairAt _ _ _ _))) (QL.t3_27 _ _))
      (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qpairAt _ _ _ _))) (QL.t3_27 _ _))
  have hQ : QThm S (symCdomCls Q ⊂ₖ symDomCls Q) := q10_11 fun _ => qcdomOut (QL.t2_08 _) fun _ =>
    qextPut (G := fun X => X ∈ₖ symDomCls Q) (qextMem _) (qsyl (QL.t3_27 _ _) (to _ _)) (qdomHas yy)
  have hR : QThm S (symCdomCls R ⊂ₖ symDomCls Q) := q10_11 fun _ => qcdomOut (QL.t2_08 _) fun _ =>
    qextPut (G := fun X => X ∈ₖ symDomCls Q) (qextMem _) (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qpairAt _ _ _ _)))
      (QL.t3_27 _ _)) (qdomHas xy)
  have n {A B : Sym V (.rel k k)} (a : QThm S (symGiven A)) (b : QThm S (symGiven B))
      (s : QThm S (symCdomCls A ⊂ₖ symDomCls B)) :
      QThm S (symDesc (ᗡₖ ʻₖ A) fun α => symDesc (𝐃ₖ ʻₖ B) fun β => α ⊂ₖ β) :=
    QThm.mp gQ (qsubNaming qrelCdom qrelDom (qput a) (qput b) (qput s))
  have xx : ∀ {H : QF V}, QThm S (imp H (x ∈ₖ symCdomCls (R ❘ₖ I))) := qcdomHas (qprodIn (qpairHas (qput hx) (qput hx))
    (qlimIn (qput (QThm.mp ((Arg.isKind k).reflX hx) (qiffMpr (q50_1 _ _)))) (qfieldLeft xy)))
  qnotImp (qandI (n gQ gQ hQ) (n gR gQ hR)) (qnotImp (qpotidSelf gQ) (qfalseBy
    (qcdomOut (qsubTake (qsubNamed qrelCdom qrelCdom (QL.t2_08 _)) xx) fun _ => qsyl (QL.t3_27 _ _) (to _ _))
    (qneTurn hne)))
include hx hy hne in
/-- Line (4) of ✱95·7 as printed fails for R = x ↓ y and S = y ↓ x: ᗡ'S − S̆''ᗡ'R is Λ, and ᗡ'S − ᗡ'R has the member
    x. -/
theorem refute95_7 [Reducibility S] : QThm S (.neg (QF.printed95_7_line_4 (symPair x y) (symPair y x))) :=
  let R := symPair x y
  let T := symPair y x
  have gR : QThm S (symGiven R) := qgivenPair _ _
  have gT : QThm S (symGiven T) := qgivenPair _ _
  -- a member of ᗡ'(u ↓ v) is v
  have to : ∀ {H : QF V} (u v w : Sym V k), QThm S (imp H (w ∈ₖ symCdomCls (symPair u v))) → QThm S (imp H (w =ₖ v)) :=
    fun _ _ _ h => qcdomOut h fun _ => qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qpairAt _ _ _ _))) (QL.t3_27 _ _)
  have s : ∀ {u v : Sym V k}, QThm S (symGiven u) → QThm S (symGiven v) →
      QThm S (symDesc (ᗡₖ ʻₖ symPair u v) fun α => symDesc (𝐃ₖ ʻₖ symPair v u) fun β => α ⊂ₖ β) := fun {u v} gu gv =>
    QThm.mp gR (qsubNaming qrelCdom qrelDom (qput (qgivenPair _ _)) (qput (qgivenPair _ _)) (qput (q10_11 fun _ =>
      qextPut (G := fun X => X ∈ₖ symDomCls (symPair v u)) (qextMem _) (to u v _ (QL.t2_08 _))
        (qdomHas (qpairHas (qput gv) (qput gu))))))
  let β := symCdomCls T
  let γ := symCdomCls R
  let B := symDesc (ᗡₖ ʻₖ T) fun β => symDesc (ᗡₖ ʻₖ R) fun γ => symHolds (β −ₖ T̆ₖ ʻʻₖ γ) 𝐬𝐦ₖ (β −ₖ γ)
  have p : QThm S (imp B (symHolds (β −ₖ T̆ₖ ʻʻₖ γ) 𝐬𝐦ₖ (β −ₖ γ))) := qiffMp ((qrelCdom.is gT).at2 (qrelCdom.is gR)
    (G := fun β γ => symHolds (β −ₖ T̆ₖ ʻʻₖ γ) 𝐬𝐦ₖ (β −ₖ γ))
    (fun _ => qextHoldsBoth 𝐬𝐦ₖ (qmapDiffL _) (qmapDiffL _))
    (fun β => qextHoldsBoth 𝐬𝐦ₖ ((qmapDiffR β).comp (qmapImg _)) (qmapDiffR β)))
  -- the class on the left is null
  have e : QThm S (β −ₖ T̆ₖ ʻʻₖ γ =ₖ Λₖ) := QThm.mp gR (qsymEqH (qgivenInter _ _) qgivenNull fun φ => qiffIn
    (have w := qsyl (QL.t3_27 (S := S) (symGiven R) _) (qiffMp (qsym22_32 β (T̆ₖ ʻʻₖ γ) (Arg.app k φ)))
     qclash (qsyl (qexIn (G := fun Y => QF.and (Y ∈ₖ γ) (symHolds (Arg.app k φ) T̆ₖ Y))
        (Kind.ext_and (qextMem _) (qextHoldsR _ _)) (qput hy) (qcomp (qcdomHas (qpairHas (qput hx) (qput hy)))
          (qconvIn (qextPut (G := fun X => symHolds y T X) (qextHoldsR T y) (to y x _ (qsyl w (QL.t3_26 _ _)))
            (qpairHas (qput hy) (qput hx)))))) (qiffMpr (qsym37_1 _ _ _))) (qsyl w (QL.t3_27 _ _)))
    (qclash (QL.t3_27 _ _) (qput (qsym24_105 _))))
  have m : QThm S (x ∈ₖ β −ₖ γ) := QThm.mp gR (qsyl (qcomp (qcdomHas (qpairHas (qput hy) (qput hx)))
    (qput (qfalseBy (to x y x (QL.t2_08 _)) (qneTurn hne)))) (qiffMpr (qsym22_32 _ _ _)))
  qnotImp (qandI (qandI (qandI (qpairOne x y) (qpairOne y x)) (s hx hy)) (s hy hx)) (qfalseBy (qsyl (QL.t3_27 _ _)
    (qeqTake (qsyl (qextGet (G := fun α => symHolds α 𝐬𝐦ₖ (β −ₖ γ)) (qextHoldsL 𝐬𝐦ₖ _) (qput e) p)
      (qsyl (qsimTurn _ _) (qiffMp (q73_47 _)))) (qput m))) (qsym24_105 x))
include hx hy hz hne hzx hzy in
/-- Line (1) of ✱97·231 as printed fails for R = x ↓ y ⊍ x ↓ z at x: all of C'R is x or has R to it from x, but y and z
    have no R between them. -/
theorem refute97_231 [Reducibility S] : QThm S (.neg (QF.printed97_231_line_1 (symPair x y ⊍ₖ symPair x z) x)) :=
  let R := symPair x y ⊍ₖ symPair x z
  have hK := Arg.isKind (S := S) (V := V) k
  have gR : QThm S (symGiven R) := qgivenRUnion _ _
  have xy : ∀ {H : QF V}, QThm S (imp H (symHolds x R y)) :=
    qsyl (qsyl (qpairHas (qput hx) (qput hy)) (QL.t2_2 _ _)) (qiffMpr (qsym23_34 _ _ _ _))
  have xz : ∀ {H : QF V}, QThm S (imp H (symHolds x R z)) :=
    qsyl (qsyl (qpairHas (qput hx) (qput hz)) (qorIn _ _)) (qiffMpr (qsym23_34 _ _ _ _))
  -- what R relates to anything is x
  have fr : ∀ (a w : Sym V k), QThm S (imp (symHolds a R w) (a =ₖ x)) := fun _ _ =>
    qorOut (qiffMp (qsym23_34 _ _ _ _)) (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qpairAt _ _ _ _))) (QL.t3_26 _ _))
      (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qpairAt _ _ _ _))) (QL.t3_26 _ _))
  have s : QThm S (symFldCls R ⊂ₖ symRefCls R x ∪ₖ symUnit x ∪ₖ symRelCls R x) := q10_11 fun φ =>
    qexOut (qiffMp (qsym33_132 _ _)) fun _ => qorOut (QL.t3_27 _ _)
      (qjoinL (qjoinR (qsyl (qsyl (QL.t3_27 _ _) (fr _ _)) (qiffMpr (qmemUnit _ _)))))
      (qjoinR (qsyl (qextGet (G := fun X => symHolds X R (Arg.app k φ)) (qextHoldsL R _)
        (qsyl (QL.t3_27 _ _) (fr _ _)) (QL.t3_27 _ _)) (qiffMpr (qmemRelata _ _ _))))
  have right : QThm S (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (R⃗ₖ ʻₖ x) fun β =>
      symDesc (ιₖ ʻₖ x) fun γ => symDesc (R⃖ₖ ʻₖ x) fun δ => α ⊂ₖ β ∪ₖ γ ∪ₖ δ) := QThm.mp s (qiffMpr (qiffTrans
    ((qrelField.is gR).at (G := fun α => symDesc (R⃗ₖ ʻₖ x) fun β =>
      symDesc (ιₖ ʻₖ x) fun γ => symDesc (R⃖ₖ ʻₖ x) fun δ => α ⊂ₖ β ∪ₖ γ ∪ₖ δ)
      (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => qextSubL _))
      (((qrelReferents R).is hx).at3 (qrelIota.is hx) ((qrelRelata R).is hx)
        (G := fun β γ δ => symFldCls R ⊂ₖ β ∪ₖ γ ∪ₖ δ)
        (fun _ _ => ((qmapUnionL _).comp (qmapUnionL _)).ext (qextSubR _))
        (fun _ _ => ((qmapUnionL _).comp (qmapUnionR _)).ext (qextSubR _))
        fun _ _ => (qmapUnionR _).ext (qextSubR _))))
  let F := fun x y : Sym V k => imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α) (symDesc (𝐂ₖ ʻₖ R) fun α => y ∈ₖ α))
    (.or (.or (x =ₖ y) (symHolds x R y)) (symHolds y R x))
  have eC : Kind.Ext S (Arg.el k) fun x => symDesc (𝐂ₖ ʻₖ R) fun α => x ∈ₖ α := qextMemDesc _
  have e2 : ∀ x, Kind.Ext S (Arg.el k) (F x) := fun x => Kind.ext_imp (Kind.ext_and (Kind.ext_const _) eC)
    (qextOr (qextOr (Kind.ext_eqR hK x) (qextHoldsR R x)) (qextHoldsL R x))
  have e1 : Kind.Ext S (Arg.el k) fun x => symAll (F x) := Kind.ext_all fun _ =>
    Kind.ext_imp (Kind.ext_and eC (Kind.ext_const _))
      (qextOr (qextOr (Kind.ext_eqL hK _) (qextHoldsL R _)) (qextHoldsR R _))
  -- of y and z one would have R to the other
  have left := qsyl (qsyl (qiffMp (q97_23 gR)) (Kind.all_at e1 hz)) (Kind.all_at (e2 z) hy)
  qnotIffR (qfalseBy (qorOut (qimpMpH (qcomp (qsyl (qfieldRight xz) (qiffMpr (qinField R z)))
      (qsyl (qfieldRight xy) (qiffMpr (qinField R y)))) left)
    (qorOut (QL.t3_27 _ _) (qclash (QL.t3_27 _ _) (qput hzy)) (qsyl (QL.t3_27 _ _) (fr _ _)))
    (qclash (qsyl (QL.t3_27 _ _) (fr _ _)) (qput hne))) hzx) (qput right)
end Lines

/-- Line (1) of the Dem. of ✱91·33 is false in the print of 1910: take Λ̇ for P and Λ ↓ Λ for R. The authors' errata
    have Potid'R, and so the line holds (`qpotidSelf`). -/
theorem check_star91_33_line_1 [Reducibility S] :
    QThm S (.neg (QF.printed91_33_line_1 Λ̇ₖ (symPair (Λₖ : Sym V (.cls k)) Λₖ))) := refute91_33 qgivenNull
/-- In the Dem. of ✱93·36 the print of 1910 has R for P: take Λ̇ for P, Λ ↓ V for R and V for y. Under Hp the first and
    the last member of the printed chain are not equivalent then. The authors' errata have P. With P for R they are
    (`q93_36`). -/
theorem check_star93_36_last_line [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ
    QThm S (.neg (QF.printed93_36_last_line Λ̇ₖ (symPair x y) y)) := (refute93_36 qgivenNull qgivenUniv qunivNotNull).1
/-- The last link of that chain is false in the print of 1910, at the same values. -/
theorem check_star93_36_last_link [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ
    QThm S (.neg (QF.printed93_36_last_link Λ̇ₖ (symPair x y) y)) := (refute93_36 qgivenNull qgivenUniv qunivNotNull).2
/-- Line (2) of the Dem. of ✱95·21 is false in the print of 1910, where it has Q' for T' at the end: take Λ ↓ Λ for P, Q
    and R, I for S and T, and Λ̇ for Q'. The authors' errata have T'. -/
theorem check_star95_21_line_2 [Reducibility S] : let P := symPair (Λₖ : Sym V (.cls k)) Λₖ
    QThm S (.neg (QF.printed95_21_line_2 P P P (𝐈ₖ ❘ₖ P ❘ₖ 𝐈ₖ) 𝐈ₖ 𝐈ₖ Λ̇ₖ)) := refute95_21 qgivenNull
/-- Line (1) of the Dem. of ✱95·302 is false in the print of 1910, with the hypothesis of the proposition too: take Λ ↓
    V ⊍ V ↓ V for Q, Λ ↓ Λ for R and I ↾ C'Q for T. With D'Q for the last ᗡ'Q it is `q95_302`. -/
theorem check_star95_302_line_1 [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ
    let Q := symPair x y ⊍ₖ symPair y y
    QThm S (.neg (QF.printed95_302_line_1 (symPair x x) Q (𝐈ₖ ↾ₖ symFldCls Q))) :=
  refute95_302 qgivenNull qgivenUniv qunivNotNull
/-- Line (4) of the Dem. of ✱95·7 is false in the print of 1910: take Λ ↓ V for R and V ↓ Λ for S. -/
theorem check_star95_7_line_4 [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ
    QThm S (.neg (QF.printed95_7_line_4 (symPair x y) (symPair y x))) := refute95_7 qgivenNull qgivenUniv qunivNotNull
/-- Line (1) of the Dem. of ✱97·231 is false in the print of 1910, where its x is real: take Λ, V and ι'Λ, three classes
    of classes, Λ ↓ V ⊍ Λ ↓ ι'Λ for R, and Λ for x. Put ⊃_x for ⊃ in its right member and the line holds; line (2) of
    the Dem. has the reverse inclusion, and so the equality of `q97_231`. -/
theorem check_star97_231_line_1 [Reducibility S] :
    let x : Sym V (.cls (.cls (.cls k))) := Λₖ; let y : Sym V (.cls (.cls (.cls k))) := 𝐕ₖ
    let z : Sym V (.cls (.cls (.cls k))) := symUnit Λₖ
    QThm S (.neg (QF.printed97_231_line_1 (symPair x y ⊍ₖ symPair x z) x)) :=
  have N : QThm S ((Λₖ : Sym V (.cls (.cls k))) ∈ₖ symUnit Λₖ) := QThm.mp ((Arg.isKind _).reflX qgivenNull)
    (qiffMpr (qmemUnit _ _))
  refute97_231 qgivenNull qgivenUniv (qkfunUnit.1 _) qunivNotNull
    (qfalseBy (qeqTake (QL.t2_08 _) (qput N)) (qsym24_105 _))
    (qfalseBy (qsyl (qeqTake (qturnUnder (QL.t2_08 _)) (qput (qsym24_104 qgivenUniv))) (qiffMp (qmemUnit _ _)))
      qunivNotNull)
end PM

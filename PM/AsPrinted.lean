import PM.Star82
/-!
  Twenty places of ✱14 to ✱74 in the print of 1910 are examined. Counterexamples are given under the stated readings and
  hypotheses, including a step taken alone at ✱34·6 and the strict reading of the dots at ✱55·42. For each place the
  formula is a definition here (`QF.printed…`), with the letters that the print has, so that it can be compared with the
  page, and a theorem refutes it at particular values of the letters. ✱82 and ✱85 have the like at the end of
  PM/Star82.lean and PM/Star85.lean, and line (3) of ✱74·84 at the end of PM/Star74.lean. Six lines of Dem.s of ✱91 to
  ✱97 are in PM/AsPrinted90.lean, and the false statements of ✱93 to ✱97 at the ends of PM/Star93.lean to
  PM/Star97.lean.

  Of a proposition the formula is the statement. Of a line of a Dem. it is the line as an implication from the
  hypothesis that it is printed under, or the step between it and the line before it or after it. At ✱34·6 the line is
  true, and the step from it to the next is false. The line of ✱55·42 is false by the strict rule for dots alone, and
  docs/FIDELITY.md does not count it. At ✱34·12 the braces after x̂ẑ lack z, against the convention of ✱11 (p. 157) and
  ✱21·01 (p. 211), and the formula is read here as constant in z. The other seventeen are false by a letter or a sign.

  | Place (1910) | Printed | Wanted | Here |
  |---|---|---|---|
  | ✱14·111, last line of Dem. (p. 184) | x = c, twice | x = b in the first | `check_star14_111_last_line` |
  | ✱20·703, line (2) of Dem. (p. 208) | g!{φ!ẑ, ψ!ẑ} | g!{ẑ(φ!z), ẑ(ψ!z)} | `check_star20_703_line_2` |
  | ✱23·81 (p. 228) | ∸R ⪽ ∸S | ∸S ⪽ ∸R | `check_star23_81_as_printed` |
  | ✱25·37 (p. 242) | zRw | zSw | `check_star25_37_as_printed` |
  | ✱25·412 (p. 242) | R ⪽ Q | S ⪽ Q | `check_star25_412_as_printed` |
  | ✱32·24, line (1) of Dem. (p. 258) | αR⃖x, α(gs'R)x | y for x | `check_star32_24_line_1` |
  | ✱34·12, read as constant in z (p. 270) | S⃗'x | S⃗'z | `check_star34_12_as_printed` |
  | ✱34·36, line (2) of Dem. (p. 273) | ᗡ'P | ᗡ'Q | `check_star34_36_line_2` |
  | ✱34·6, the step from the fourth line of Dem. (p. 275) | xRz . zSy | xRz . zRy | `check_star34_6_fourth_line` |
  | ✱35·89 (p. 289) | (β ↑ γ) for the product | (α ↑ γ) | `check_star35_89_as_printed` |
  | ✱37·68, last line of Dem. (p. 308) | R''z | R''γ | `check_star37_68_last_line` |
  | ✱40·69, line (1) of Dem. (p. 329) | p'P⃗''α | p'P⃖''α | `check_star40_69_line_1` |
  | ✱43·491 (p. 342) | α ↿ R | β ↿ R | `check_star43_491_as_printed` |
  | ✱54·41, line (3) of Dem. (p. 378) | β ⊂ α : | β ⊂ α . ⊃ : | `check_star54_41_line_3` |
  | ✱55·42, the line of ✱4·4 in Dem., by the rule for dots (p. 390) | (∃a, b) : | (∃a, b) :. | `check_star55_42_line_of_star4_4` |
  | ✱60·53, last line of Dem. (p. 410) | γ ∈ p'Cl''κ | β ∈ p'Cl''κ | `check_star60_53_last_line` |
  | ✱71·25, first line and line (2) of Dem. (p. 453) | xRy . xRz; x(R \| S)u . x(R \| S)v | ySx . zSx; u(R \| S)x . v(R \| S)x | `check_star71_25_first_line`, `check_star71_25_line_2` |
  | ✱72·243, line (2) of Dem. (p. 467) | ψ(R'w) | φ(R'w) | `check_star72_243_line_2` |
  | ✱73·511 (p. 485) | β ⊂ ᗡ'R | α ⊂ ᗡ'R | `check_star73_511_as_printed` |
  | ✱74·511 (p. 494) | P̆ ↾ β | β ↿ P̆ | `check_star74_511_as_printed` |

  With the slip mended every one of these propositions is a theorem of the chapter files (`q14_111` and so on), some
  with a premise that PM does not print. Which of the slips the authors' lists of errata correct, and which the second
  edition, is in docs/FIDELITY.md. Three lines that no theorem of the chapters states are proved here as they are when
  mended: `check_star20_703_line_2_mended`, `check_star54_41_line_3_mended` and
  `check_star55_42_line_of_star4_4_mended`.

  Other places of these chapters have no meaning as printed, by the theory of types, so that there is nothing to refute:
  ✱21·111 (p. 213), ✱22·84 and ✱22·85 (p. 224), ✱37·67, line (3) of Dem. (p. 308), ✱72·16, line (1) of Dem. (p. 465),
  and ✱72·23 (p. 466). The types of this repository do not admit them either. A formula with a sign for classes where
  one for relations is wanted, or with ≡ between classes, has no meaning either. docs/FIDELITY.md has those places.

  Types. As printed, ✱34·12 requires that the domain and the converse domain of R | S be of one type, line (2) of
  ✱34·36 the same of Q, line (2) of ✱72·243 of R, and ✱74·511 of P. The definitions take them so. Otherwise there is
  no meaning.

  The values. Λ and V, the null-class and the universal class, stand for two different things in most of the theorems.
  Where the things are classes, that there are any needs no premise, and where they are classes of classes, that Λ and V
  differ needs none (`qunivNotNull`). ✱54·41 needs three things, and has Λ, V and ι'Λ. ✱14·111 is for any two terms p
  and q that differ, and ✱20·703 for any two predicative functions that have the same extension and differ. There
  the difference is a hypothesis.

  `check_star14_111_second_edition` and `check_star55_42_line_of_star4_4_mended` use no axiom of reducibility. The other
  check theorems are proved from it, as those on ✱82 and ✱85 are. PM's S is `T` in Lean, where S names the system.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg}

/-! ## Steps of a refutation -/
section Steps
variable {A B C : QF V}
/-- A is refuted if it implies C, which is refuted. -/
theorem qfalseBy (h : QThm S (imp A C)) (hC : QThm S (.neg C)) : QThm S (.neg A) :=
  QThm.mp hC (QThm.mp h (QL.t2_16 _ _))
/-- `∼(∼A)`, if A (✱2·12). -/
theorem qnotNot (h : QThm S A) : QThm S (.neg (.neg A)) := QThm.mp h (QL.t2_12 _)
/-- `A ⊃ B` is refuted if A is proved and B is refuted. -/
theorem qnotImp (hA : QThm S A) (hB : QThm S (.neg B)) : QThm S (.neg (imp A B)) := qrefuteImp hA (QL.t2_08 _) hB
/-- `A ≡ B` is refuted if A is proved and B is refuted. -/
theorem qnotIffL (hA : QThm S A) (hB : QThm S (.neg B)) : QThm S (.neg (iff A B)) :=
  qfalseBy (QL.t3_26 _ _) (qnotImp hA hB)
/-- `A ≡ B` is refuted if A is refuted and B is proved. -/
theorem qnotIffR (hA : QThm S (.neg A)) (hB : QThm S B) : QThm S (.neg (iff A B)) :=
  qfalseBy (QL.t3_27 _ _) (qnotImp hB hA)
/-- What is proved from a class of things of the kind k is proved: there is such a class. -/
theorem qsomeClass [Reducibility S] (h : V (Arg.cls k).ty → QThm S C) : QThm S C :=
  QThm.mp (Kind.exists_pred1 (a := k.ty)) (QThm.mp (q10_11 fun φ => qput (h φ)) (qiffMp (q10_23 _ _)))
/-- (ιz)(Φz) is x, if Φz and z = x are equivalent for every z and some φ! gives x. -/
theorem qisOf [Reducibility S] {Φ : Sym V k → QF V} {x : Sym V k} (hx : QThm S (symGiven x))
    (h : ∀ χ, QThm S (iff (Φ (Arg.app k χ)) (Arg.app k χ =ₖ x))) : KIs S Φ x := (Arg.isKind k).descIs hx h
variable {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) (hne : QThm S (y ≠ₖ x))
include hx hy in
/-- x ↓ y holds of x and y. -/
theorem qpairTrue [Reducibility S] : QThm S (symHolds x (symPair x y) y) :=
  QThm.mp (qandI ((Arg.isKind _).reflX hx) ((Arg.isKind _).reflX hy)) (qiffMpr (qpairAt x x y y))
include hne in
/-- `x ≠ y`, from `y ≠ x`. -/
theorem qneTurn [Reducibility S] : QThm S (x ≠ₖ y) := QThm.mp hne (qiffMp (qiffNeg (qsym13_16 _ _)))
include hx in
/-- I'x is x. -/
theorem qidentIs [Reducibility S] : KIs S (𝐈ₖ ʻₖ x) x := qisOf hx fun _ => q50_1 _ x
end Steps

/-! ## ✱14 and ✱20 -/
/-- The last line of the Dem. of ✱14·111 as the print of 1910 has it (p. 184): `[(ιx)(ψx)] . f{(ιx)(φx), (ιx)(ψx)} . ≡
    :. (∃b, c) : φx . ≡ₓ . x = c : ψx . ≡ₓ . x = c : f(b, c)`. -/
@[reducible] def QF.printed14_111_last_line {α : Ty} (φ ψ : V α → QF V) (f : V α → V α → QF V) : QF V := iff
  (desc2r φ ψ f)
  (ex2 fun b c => QF.and (fiff φ fun x => ident x c) (QF.and (fiff ψ fun x => ident x c) (f b c)))
/-- The same line as the second edition has it (1925, p. 176): `(∃b, c) : φx . ≡ₓ . x = c : ψx . ≡ₓ . x = b : f(b,
    c)`. -/
@[reducible] def QF.printed14_111_second_edition {α : Ty} (φ ψ : V α → QF V) (f : V α → V α → QF V) : QF V := iff
  (desc2r φ ψ f)
  (ex2 fun b c => QF.and (fiff φ fun x => ident x c) (QF.and (fiff ψ fun x => ident x b) (f b c)))
/-- Line (2) of the Dem. of ✱20·703 as the print has it (p. 208): `Hp (1) . ⊃ : f{ẑ(φ!z), ẑ(ψ!z)} . ≡_{φ,ψ} . g!{φ!ẑ,
    ψ!ẑ}`, where Hp (1) is `f{χ!ẑ, θ!ẑ} . ≡_{χ,θ} . g!{χ!ẑ, θ!ẑ}`. -/
@[reducible] def QF.printed20_703_line_2 {a b : Ty} (f : V (Ty.pred1 a) → V (Ty.pred1 b) → QF V)
    (g : V (Ty.pred2 (Ty.pred1 a) (Ty.pred1 b))) : QF V := imp
  (fiff2 f fun χ θ => .app2 g χ θ)
  (fiff2 (fun φ ψ => cls (pf φ) fun χ => cls (pf ψ) fun θ => f χ θ) fun φ ψ => .app2 g φ ψ)
section Terms
variable {α : Ty} (p q : V α)
/-- `f{(ιx)(x = p), (ιx)(x = q)}`, where f(b, c) is `b = p . c = q`. -/
theorem qtwoDescs : QThm S (desc2r (fun x => ident x p) (fun x => ident x q) fun b c =>
    QF.and (ident b p) (ident c q)) :=
  have r : ∀ x : V α, QThm S (fiff (fun z => ident z x) fun z => ident z x) := fun _ => q10_11 fun _ => QL.t4_2 _
  QThm.mp (QThm.mp (QThm.mp (qandI (r p) (qandI (r q) (qandI (q13_15 p) (q13_15 q))))
    (q10_24 (fun c => QF.and (fiff (fun x => ident x p) fun x => ident x p) (QF.and
      (fiff (fun x => ident x q) fun x => ident x c) (QF.and (ident p p) (ident c q)))) q))
    (q10_24 (fun b => ex fun c => QF.and (fiff (fun x => ident x p) fun x => ident x b) (QF.and
      (fiff (fun x => ident x q) fun x => ident x c) (QF.and (ident b p) (ident c q)))) p))
    (qiffMpr (q14_111 _ _ _))
/-- Fa under H, if `x = a . ≡ₓ . Fx` under H. -/
theorem qtakeIdent {H : QF V} {a : V α} {F : V α → QF V} (h : QThm S (imp H (fiff (fun x => ident x a) F))) :
    QThm S (imp H (F a)) := qimpMpH (qput (q13_15 a)) (qsyl (qsyl h (q10_1 _ a)) (QL.t3_26 _ _))
/-- The last line of the Dem. of ✱14·111 is false in the print of 1910, if p and q are two different terms: take x = p
    for φx, x = q for ψx, and `b = p . c = q` for f(b, c). Then the line before it holds, and the line gives p = q.
    With x = b for its first x = c it is `q14_111`. -/
theorem check_star14_111_last_line [Reducibility S] : QThm S (imp (nident p q) (.neg
    (QF.printed14_111_last_line (fun x => ident x p) (fun x => ident x q) fun b c =>
      QF.and (ident b p) (ident c q)))) :=
  have h : QThm S (imp (QF.printed14_111_last_line (fun x => ident x p) (fun x => ident x q) fun b c =>
      QF.and (ident b p) (ident c q)) (ident p q)) :=
    qsyl (qimpMpH (qput (qtwoDescs p q)) (QL.t3_26 _ _)) (qexOut (QL.t2_08 _) fun _ =>
    qexOut (QL.t3_27 _ _) fun c => qsyl (qcomp (qtakeIdent (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
        (qtakeIdent (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))) (q13_172 c p q))
  QThm.mp h (QL.t2_16 _ _)
/-- The same line is false in the second edition too, with the same values. It has x = b for the second x = c of the
    line, where the first has to be changed. -/
theorem check_star14_111_second_edition : QThm S (imp (nident p q) (.neg
    (QF.printed14_111_second_edition (fun x => ident x p) (fun x => ident x q) fun b c =>
      QF.and (ident b p) (ident c q)))) :=
  have h : QThm S (imp (QF.printed14_111_second_edition (fun x => ident x p) (fun x => ident x q) fun b c =>
      QF.and (ident b p) (ident c q)) (ident p q)) :=
    qsyl (qimpMpH (qput (qtwoDescs p q)) (QL.t3_26 _ _)) (qexOut (QL.t2_08 _) fun _ =>
    qexOut (QL.t3_27 _ _) fun c => qsyl (qcomp (qtakeIdent (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
        (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))) (q13_17 p c q))
  QThm.mp h (QL.t2_16 _ _)
end Terms
/-- Line (2) of the Dem. of ✱20·703 is false in the print of 1910, if φ! and χ! are two different predicative
    functions with the same extension: take `x = φ!` for f(x, y). There is a g! that is equivalent to f, as Hp (1)
    asks, and for it the line fails at χ!. That they differ is the hypothesis `nident χ φ`. A function with both
    arguments, `x = φ! . y = φ!`, would serve as well. -/
theorem check_star20_703_line_2 [Reducibility S] {a : Ty} (φ χ : V (Ty.pred1 a)) :
    let f : V (Ty.pred1 a) → V (Ty.pred1 a) → QF V := fun x _ => ident x φ
    QThm S (imp (QF.and (fiff (pf φ) (pf χ)) (nident χ φ)) (ex fun g => .neg (QF.printed20_703_line_2 f g))) :=
  let f : V (Ty.pred1 a) → V (Ty.pred1 a) → QF V := fun x _ => ident x φ
  let H : QF V := QF.and (fiff (pf φ) (pf χ)) (nident χ φ)
  qexOut (H := H) (qput (q12_11 f)) fun g =>
    let K : QF V := QF.and H (fiff2 f fun χ θ => .app2 g χ θ)
    let L : QF V := fiff2 (fun φ ψ => cls (pf φ) fun χ => cls (pf ψ) fun θ => f χ θ) fun φ ψ => .app2 g φ ψ
    -- the line gives g!(χ!, φ!), since χ! has the extension of φ!
    have h1 : QThm S (imp (QF.and K L) (.app2 g χ φ)) := qimpMpH
      (qsyl (qweak (qweak (qsyl (QL.t3_26 _ _) (qcomp (QL.t2_08 _) (qput (QThm.mp (QThm.mp (qandI
        (q10_11 fun _ => QL.t4_2 _) (q13_15 φ)) (q10_24 (fun θ => QF.and (fiff (fun x => .app1 θ x) (pf φ)) (f φ θ)) φ))
          (QL.t2_08 (cls (pf φ) fun θ => f φ θ))))))))
        (q10_24 (fun x => QF.and (fiff (fun z => .app1 x z) (pf χ)) (cls (pf φ) fun θ => f x θ)) φ))
      (qsyl (qsyl (QL.t3_27 _ _) (qsyl (q10_1 _ χ) (q10_1 _ φ))) (QL.t3_26 _ _))
    -- Hp (1) denies it, since χ! is not φ!
    have h2 : QThm S (imp (QF.and K L) (.neg (.app2 g χ φ))) := qmpIff
      (qweak (qweak (QL.t3_27 _ _)))
      (qnegUnder (qweak (qsyl (QL.t3_27 _ _) (qsyl (q10_1 _ χ) (q10_1 _ φ)))))
    qsyl (qsyl (qcomp (QL.t3_27 _ _) (qrefute h1 h2)) (qiffMpr (QL.t4_61 _ _)))
      (q10_24 (fun g => .neg (QF.printed20_703_line_2 f g)) g)
/-- Line (2) of the Dem. of ✱20·703 with the classes ẑ(φ!z) and ẑ(ψ!z) for the arguments of g!, as its line (3) has
    it. -/
theorem check_star20_703_line_2_mended [Reducibility S] {a b : Ty} (f : V (Ty.pred1 a) → V (Ty.pred1 b) → QF V)
    (g : V (Ty.pred2 (Ty.pred1 a) (Ty.pred1 b))) : QThm S (imp (fiff2 f fun χ θ => .app2 g χ θ)
      (fiff2 (fun φ ψ => cls (pf φ) fun χ => cls (pf ψ) fun θ => f χ θ)
        fun φ ψ => cls (pf φ) fun χ => cls (pf ψ) fun θ => .app2 g χ θ)) :=
  q10_11_21 fun φ => q10_11_21 fun ψ => qsyl (q10_11_27 fun χ =>
    Kind.kind_cls.el_congrH (pf ψ) (fun θ => f χ θ) fun θ => .app2 g χ θ) (Kind.kind_cls.el_congrH (pf φ) _ _)

/-! ## ✱23 to ✱35 -/
/-- ✱23·81 as the print of 1910 has it (p. 228): `R ⪽ S . ≡ . ∸R ⪽ ∸S`. -/
@[reducible] def QF.printed23_81 (R T : Sym V (.rel k l)) : QF V := iff (R ⪽ₖ T) (∸ₖR ⪽ₖ ∸ₖT)
/-- ✱25·37 as the print has it (p. 242): `R ∩̇ S = Λ̇ . ≡ :. xRy . zRw . ⊃_{x,y,z,w} : x ≠ z . ∨ . y ≠ w`. -/
@[reducible] def QF.printed25_37 (R T : Sym V (.rel k l)) : QF V := iff (R ∩̇ₖ T =ₖ Λ̇ₖ)
  (symAll fun x => symAll fun y => symAll fun z => symAll fun w =>
    imp (QF.and (symHolds x R y) (symHolds z R w)) (.or (x ≠ₖ z) (y ≠ₖ w)))
/-- ✱25·412 as the print has it (p. 242): `Q ⪽ P . R ⪽ Q . ⊃ . (P ∸ Q) ⊍ (Q ∸ S) = P ∸ S`. -/
@[reducible] def QF.printed25_412 (P Q R T : Sym V (.rel k l)) : QF V := imp (QF.and (Q ⪽ₖ P) (R ⪽ₖ Q))
  ((P ∩̇ₖ ∸ₖQ) ⊍ₖ (Q ∩̇ₖ ∸ₖT) =ₖ P ∩̇ₖ ∸ₖT)
/-- The equivalence of the third and the fourth member of line (1) of the Dem. of ✱32·24 as the print has them (p.
    258): `α = x̂(yRx) . ≡ . αR⃖x`. -/
@[reducible] def QF.printed32_24_line_1 (R : Sym V (.rel k k)) (α : Sym V (.cls k)) (x y : Sym V k) : QF V :=
  iff (α =ₖ fun x => symHolds y R x) (symHolds α R⃖ₖ x)
/-- And that of the third and the last: `α = x̂(yRx) . ≡ . α(gs'R)x`. -/
@[reducible] def QF.printed32_24_line_1_end (R : Sym V (.rel k k)) (α : Sym V (.cls k)) (x y : Sym V k) : QF V :=
  iff (α =ₖ fun x => symHolds y R x) (symDesc (𝐠𝐬ₖ ʻₖ R) fun A => symHolds α A x)
/-- ✱34·12 as the print has it (p. 270): `R | S = x̂ẑ{∃!(R⃖'x ∩ S⃗'x)}`. The braces lack z, contrary to the convention
    of ✱11 (p. 157), and are read here as constant in z. -/
@[reducible] def QF.printed34_12 (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) : QF V :=
  R ❘ₖ T =ₖ fun x _ => symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (T⃗ₖ ʻₖ x) fun δ => ∃!ₖ γ ∩ₖ δ
/-- Line (2) of the Dem. of ✱34·36 as the print has it (p. 273): `z ∈ ᗡ'(P | Q) . ⊃ : z ∈ ᗡ'P`. -/
@[reducible] def QF.printed34_36_line_2 (P : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (z : Sym V l) : QF V :=
  imp (symDesc (ᗡₖ ʻₖ (P ❘ₖ Q)) fun γ => z ∈ₖ γ) (symDesc (ᗡₖ ʻₖ P) fun γ => z ∈ₖ γ)
/-- The step from the fourth line of the Dem. of ✱34·6, as the print has it (p. 275), to the fifth: `(∃z) . xRz . zSy
    : (∃z) . xSz . zSy : ⊃ : xR²y . xS²y`. -/
@[reducible] def QF.printed34_6_fourth_line (R T : Sym V (.rel k k)) (x y : Sym V k) : QF V := imp
  (QF.and (symEx fun z => QF.and (symHolds x R z) (symHolds z T y))
    (symEx fun z => QF.and (symHolds x T z) (symHolds z T y)))
  (QF.and (symHolds x (R ❘ₖ R) y) (symHolds x (T ❘ₖ T) y))
/-- ✱35·89 as the print has it (p. 289): `∃!β . ⊃ . (α ↑ β) | (β ↑ γ) = (β ↑ γ) : ∼∃!β . ⊃ . (α ↑ β) | (β ↑ γ) = Λ̇`.
    -/
@[reducible] def QF.printed35_89 (α β : Sym V (.cls k)) (γ : Sym V (.cls m)) : QF V := QF.and
  (imp (∃!ₖ β) (((α ⇡ₖ β) ❘ₖ (β ⇡ₖ γ)) =ₖ (β ⇡ₖ γ))) (imp (.neg (∃!ₖ β)) (((α ⇡ₖ β) ❘ₖ (β ⇡ₖ γ)) =ₖ Λ̇ₖ))
section Relations
/-- ✱23·81 is false in the print of 1910: take Λ̇ for R and V̇ for S. -/
theorem check_star23_81_as_printed [Reducibility S] :
    QThm S (.neg (QF.printed23_81 (Λ̇ₖ : Sym V (.rel (.cls k) (.cls l))) 𝐕̇ₖ)) :=
  have u := qsym25_104 (S := S) (qgivenNull (V := V) (k := k)) (qgivenNull (V := V) (k := l))
  have n := qsym25_105 (S := S) (qgivenNull (V := V) (k := k)) (qgivenNull (V := V) (k := l))
  qnotIffL (qsym25_12 _) (qfalseBy (qsyl (qrSubTake (QL.t2_08 _) (qput (QThm.mp n
    (qiffMpr (qsym23_35 Λ̇ₖ qgivenNull qgivenNull))))) (qiffMp (qsym23_35 𝐕̇ₖ qgivenNull qgivenNull))) (qnotNot u))
/-- ✱25·37 is false in the print of 1910: take V̇ for R and Λ̇ for S. -/
theorem check_star25_37_as_printed [Reducibility S] :
    QThm S (.neg (QF.printed25_37 (𝐕̇ₖ : Sym V (.rel (.cls k) (.cls l))) Λ̇ₖ)) :=
  have g := fun {i : Arg} (φ : V i.ty) => (Arg.isKind (S := S) (V := V) i).red_p φ
  have r := fun {i : Arg} (φ : V i.ty) => (Arg.isKind (S := S) (V := V) i).refl φ
  qsomeClass (k := k) fun φ => qsomeClass (k := l) fun θ => qnotIffL
    (QThm.mp (q10_11 fun φ => q10_11 fun θ => qput (qsym25_105 (g φ) (g θ))) (qiffMpr (qsym25_39 _ _)))
    (qfalseBy (qsyl (qsyl (qsyl (q10_1 _ φ) (q10_1 _ θ)) (qsyl (q10_1 _ φ) (q10_1 _ θ)))
        (qimpMpH (qput (qandI (qsym25_104 (g φ) (g θ)) (qsym25_104 (g φ) (g θ)))) (QL.t2_08 _)))
      (QThm.mp (qandI (qnotNot (r φ)) (qnotNot (r θ))) (qiffMp (QL.t4_56 _ _))))
/-- ✱25·412 is false in the print of 1910: take V̇ for P and S, and Λ̇ for Q and R. -/
theorem check_star25_412_as_printed [Reducibility S] :
    let N : Sym V (.rel (.cls k) (.cls l)) := Λ̇ₖ
    QThm S (.neg (QF.printed25_412 𝐕̇ₖ N N 𝐕̇ₖ)) :=
  have gk := qgivenNull (S := S) (V := V) (k := k)
  have gl := qgivenNull (S := S) (V := V) (k := l)
  have u := qsym25_104 (S := S) gk gl
  have n := qsym25_105 (S := S) gk gl
  qnotImp (qandI (qsym25_12 _) (qsym23_42 _)) (qfalseBy (qsyl (qrEqTake (QL.t2_08 _) (qput (QThm.mp (QThm.mp (QThm.mp
      (qandI u (QThm.mp n (qiffMpr (qsym23_35 _ gk gl)))) (qiffMpr (qsym23_33 _ _ _ _))) (QL.t2_2 _ _))
        (qiffMpr (qsym23_34 _ _ _ _))))) (qsyl (qsyl (qiffMp (qsym23_33 _ _ _ _)) (QL.t3_27 _ _))
      (qiffMp (qsym23_35 _ gk gl)))) (qnotNot u))
/-- ✱35·89 is false in the print of 1910: take Λ for α, and V for β and γ. -/
theorem check_star35_89_as_printed [Reducibility S] :
    let α : Sym V (.cls (.cls k)) := Λₖ; let β : Sym V (.cls (.cls k)) := 𝐕ₖ
    let γ : Sym V (.cls (.cls l)) := 𝐕ₖ
    QThm S (.neg (QF.printed35_89 α β γ)) :=
  have gk := qgivenNull (S := S) (V := V) (k := k)
  have gl := qgivenNull (S := S) (V := V) (k := l)
  have ik := qsym24_104 (S := S) gk
  have il := qsym24_104 (S := S) gl
  qfalseBy (QL.t3_26 _ _) (qnotImp (QThm.mp ik (qexIn (H := _) (qextMem _) (qput gk) (QL.t2_08 _)))
    (qfalseBy (qsyl (qrEqTake (qturnUnder (QL.t2_08 _)) (qput (QThm.mp (qandI ik il) (qiffMpr (qsym35_103 _ _ _ _)))))
      (qsyl (qiffMp (qsym34_1 _ _ _ _)) (qexOut (H := symEx fun z => QF.and
        (symHolds (Λₖ : Sym V (.cls k)) ((Λₖ : Sym V (.cls (.cls k))) ⇡ₖ (𝐕ₖ : Sym V (.cls (.cls k)))) z)
          (symHolds z ((𝐕ₖ : Sym V (.cls (.cls k))) ⇡ₖ (𝐕ₖ : Sym V (.cls (.cls l)))) (Λₖ : Sym V (.cls l))))
        (QL.t2_08 _) fun _ => qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
          (qsyl (qiffMp (qsym35_103 _ _ _ _)) (QL.t3_26 _ _)))))
      (qsym24_105 _)))
variable {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) (hne : QThm S (y ≠ₖ x))
include hx hy hne in
/-- The step of ✱32·24 that cites ✱32·101, and the equivalence of the third member and the last, fail for any two
    different things x and y of one kind, with I for R and ι'y for α. -/
theorem refute32_24 [Reducibility S] : QThm S (.neg (QF.printed32_24_line_1 𝐈ₖ (symUnit y) x y)) ∧
    QThm S (.neg (QF.printed32_24_line_1_end 𝐈ₖ (symUnit y) x y)) :=
  have a : QThm S (symUnit y =ₖ symRelCls (𝐈ₖ : Sym V (.rel k k)) y) := qsymEqI (qkfunUnit.1 y) ((qkfunRelata 𝐈ₖ).1 y)
    fun _ => qiffTrans (qmemUnit _ y) (qiffTrans (qiffTrans (qsym13_16 _ y) (qiffSymm (q50_1 y _)))
      (qiffSymm (qmemRelata 𝐈ₖ y _)))
  have b : QThm S (.neg (symHolds (symUnit y) (𝐈ₖ : Sym V (.rel k k))⃖ₖ x)) := qfalseBy
    (qsyl (qeqTake (qiffMp ((qrelRelata 𝐈ₖ).val _ hx))
        (qput (QThm.mp ((Arg.isKind _).reflX hy) (qiffMpr (qmemUnit y y)))))
      (qsyl (qiffMp (qmemRelata 𝐈ₖ x y)) (qiffMp (q50_1 x y)))) (qneTurn hne)
  ⟨qnotIffL a b, qnotIffL a (qfalseBy (qiffMp ((qrelRelataOf.is qgivenIdent).at (qextHoldsAny _ _))) b)⟩
include hx hy hne in
/-- ✱34·12 as printed, read as constant in z, fails for any two different things x and y of one kind. -/
theorem refute34_12 [Reducibility S] : QThm S (.neg (QF.printed34_12 (symPair x x) (symPair x y))) :=
  let R := symPair x x
  let T := symPair x y
  let D : Sym V (.rel k k) := fun x _ => symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (T⃗ₖ ʻₖ x) fun δ => ∃!ₖ γ ∩ₖ δ
  -- if D holds of X and anything, then X has R to some W that has S to X
  have out := qofHolds (S := S) (G := fun X _ => symEx fun W => QF.and (symHolds X R W) (symHolds W T X))
    (fun _ => Kind.ext_ex fun _ => Kind.ext_and (qextHoldsL R _) (qextHoldsR T _)) (fun _ => Kind.ext_const _) D
    (fun φ θ => qsyl (qsyl (qcomp (qholdsGivenM _ _ _) (QL.t2_08 _)) (QThm.mp (qsyl ((Arg.isRel k k).holdsRed
        (Arg.isKind k) (Arg.isKind k) D φ θ) (QL.t3_26 _ _)) (QL.t3_31 _ _ _)))
      (qsyl (qiffMp (((qrelRelata R).is ((Arg.isKind k).red_p φ)).at2 ((qrelReferents T).is ((Arg.isKind k).red_p φ))
          (fun δ => (qmapInterL δ).ext qextNonempty) fun γ => (qmapInterR γ).ext qextNonempty))
        (q10_11_28 fun _ => qsyl (qiffMp (qsym22_33 _ _ _)) (qcomp (qsyl (QL.t3_26 _ _) (qiffMp (qmemRelata R _ _)))
          (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents T _ _))))))) x y
  qfalseBy (qsyl (qsyl (qrEqTake (QL.t2_08 _) (qput (QThm.mp (qpairTrue hx hy)
      (qprodIn (qput (qpairTrue hx hx)) (QL.t2_08 _))))) out) (qexOut (H := symEx fun W => QF.and (symHolds x R W)
        (symHolds W T x)) (QL.t2_08 _) fun _ => qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
          (qsyl (qiffMp (qpairAt _ _ _ _)) (QL.t3_27 _ _)))) (qneTurn hne)
include hx hy hne in
/-- Line (2) of ✱34·36 as printed fails for any two different things x and y of one kind. -/
theorem refute34_36 [Reducibility S] : QThm S (.neg (QF.printed34_36_line_2 (symPair x x) (symPair x y) y)) :=
  qnotImp (QThm.mp (QThm.mp (qpairTrue hx hy) (qcdomHas (qprodIn (qput (qpairTrue hx hx)) (QL.t2_08 _))))
      (qiffMpr (qinCdom _ _)))
    (qfalseBy (qsyl (qiffMp (qinCdom _ _)) (qcdomOut (QL.t2_08 _) fun _ => qsyl (QL.t3_27 _ _)
      (qsyl (qiffMp (qpairAt _ _ _ _)) (QL.t3_27 _ _)))) hne)
include hx hy hne in
/-- The step from the fourth line of ✱34·6 as printed fails for any two different things x and y of one kind. -/
theorem refute34_6 [Reducibility S] :
    QThm S (.neg (QF.printed34_6_fourth_line (symPair x y) (symPair x y ⊍ₖ symPair y x) x x)) :=
  have a : QThm S (symHolds x (symPair x y ⊍ₖ symPair y x) y) :=
    QThm.mp (qpairTrue hx hy) (qsyl (QL.t2_2 _ _) (qiffMpr (qsym23_34 _ _ _ _)))
  have b : QThm S (symHolds y (symPair x y ⊍ₖ symPair y x) x) :=
    QThm.mp (qpairTrue hy hx) (qsyl (qorIn _ _) (qiffMpr (qsym23_34 _ _ _ _)))
  have p := fun {R : Sym V (.rel k k)} (h : QThm S (symHolds x R y)) =>
    QThm.mp (QThm.mp b (qprodIn (qput h) (QL.t2_08 _))) (qiffMp (qsym34_1 R _ x x))
  qnotImp (qandI (p (qpairTrue hx hy)) (p a)) (qfalseBy (qsyl (QL.t3_26 _ _) (qsyl (qiffMp (qsym34_1 _ _ _ _))
    (qexOut (H := symEx fun z => QF.and (symHolds x (symPair x y) z) (symHolds z (symPair x y) x)) (QL.t2_08 _) fun _ =>
      qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (qiffMp (qpairAt _ _ _ _)) (QL.t3_27 _ _))))) (qneTurn hne))
/-- In line (1) of the Dem. of ✱32·24, as the print of 1910 has it, the step that cites ✱32·101 fails, and so does the
    equivalence of the third member and the last: take I for R, Λ for x, V for y and ι'V for α. Then α is x̂(yRx), and
    neither αR⃖x nor α(gs'R)x. The final step, which cites ✱32·211, holds. With y for that x both members are right
    (`q32_24`). -/
theorem check_star32_24_line_1 [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ
    QThm S (.neg (QF.printed32_24_line_1 𝐈ₖ (symUnit y) x y)) ∧
      QThm S (.neg (QF.printed32_24_line_1_end 𝐈ₖ (symUnit y) x y)) := refute32_24 qgivenNull qgivenUniv qunivNotNull
/-- ✱34·12 as the print of 1910 has it lacks z in the braces. Read as constant in z, the equality is false: take Λ ↓ Λ
    for R and Λ ↓ V for S. Then R | S has the couple Λ ↓ V, and R⃖'Λ ∩ S⃗'Λ has no member. -/
theorem check_star34_12_as_printed [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ
    QThm S (.neg (QF.printed34_12 (symPair x x) (symPair x y))) := refute34_12 qgivenNull qgivenUniv qunivNotNull
/-- Line (2) of the Dem. of ✱34·36 is false in the print of 1910: take Λ ↓ Λ for P, Λ ↓ V for Q and V for z. With Q
    for its last P it is the second factor of `q34_36`. -/
theorem check_star34_36_line_2 [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ
    QThm S (.neg (QF.printed34_36_line_2 (symPair x x) (symPair x y) y)) :=
  refute34_36 qgivenNull qgivenUniv qunivNotNull
/-- The fourth line of the Dem. of ✱34·6 does not give the fifth in the print of 1910: take Λ ↓ V for R, Λ ↓ V ⊍ V ↓ Λ
    for S, and Λ for x and y. With R for its first S the step is ✱34·5. -/
theorem check_star34_6_fourth_line [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ
    QThm S (.neg (QF.printed34_6_fourth_line (symPair x y) (symPair x y ⊍ₖ symPair y x) x x)) :=
  refute34_6 qgivenNull qgivenUniv qunivNotNull
end Relations

/-! ## ✱37 to ✱43 -/
/-- The last line of the Dem. of ✱37·68 as the print of 1910 has it (p. 308): `Hp . ⊃ . x̂{(∃z) . z ∈ γ . x = R'z} =
    R''z`. The last z is no apparent variable. As a member of γ it could not stand after R''. It is taken here as a
    real variable for a class, and written ζ. -/
@[reducible] def QF.printed37_68_last_line (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (R : Sym V (.rel k m))
    (γ ζ : Sym V (.cls m)) : QF V := imp
  (symAll fun z => imp (z ∈ₖ γ) (symDesc (symFnVia P (fun y => y) (Q ʻₖ z)) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v))
  ((fun x => symEx fun z => QF.and (z ∈ₖ γ) (symDesc (R ʻₖ z) fun u => x =ₖ u)) =ₖ R ʻʻₖ ζ)
/-- Line (1) of the Dem. of ✱40·69 as the print has it (p. 329): `∃!C'P ∩ p'P⃖''α . ⊃ . ∃̇!P . ∃!p'P⃗''α`. -/
@[reducible] def QF.printed40_69_line_1 (P : Sym V (.rel k k)) (α : Sym V (.cls k)) : QF V := imp
  (symDesc (𝐂ₖ ʻₖ P) fun γ => ∃!ₖ γ ∩ₖ pʻP⃖ₖ ʻʻₖ α) (QF.and (∃̇!ₖ P) (∃!ₖ pʻP⃗ₖ ʻʻₖ α))
/-- ✱43·491 as the print has it (p. 342): `s'ᗡ''λ ⊂ β . ⊃ . (❘R) ↾ λ = {❘(α ↿ R)} ↾ λ`. -/
@[reducible] def QF.printed43_491 (R : Sym V (.rel l m)) (lam : Sym V (.cls (.rel k l))) (α β : Sym V (.cls l)) :
    QF V := imp (sʻᗡₖ ʻʻₖ lam ⊂ₖ β) (symProdR R ↾ₖ lam =ₖ symProdR (α ↿ₖ R) ↾ₖ lam)
section Images
variable {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) (hne : QThm S (y ≠ₖ x))
include hx in
/-- The last line of ✱37·68 as printed fails for any thing x that some φ! gives. -/
theorem refute37_68 [Reducibility S] : QThm S (.neg (QF.printed37_68_last_line 𝐈ₖ 𝐈ₖ 𝐈ₖ (symUnit x) Λₖ)) :=
  have hK := Arg.isKind (S := S) (V := V) k
  let D : Sym V (.cls k) := fun x' => symEx fun z => QF.and (z ∈ₖ symUnit x) (symDesc (𝐈ₖ ʻₖ z) fun u => x' =ₖ u)
  have eD : Kind.Ext S (Arg.el k) D := Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _)
    (Kind.ext_desc (F := fun u x' => x' =ₖ u) _ fun _ => Kind.ext_eqL hK _)
  have xD : QThm S (x ∈ₖ D) := QThm.mp (QThm.mp (qandI (QThm.mp (hK.reflX hx) (qiffMpr (qmemUnit x x)))
      (QThm.mp (hK.reflX hx) (qiffMpr ((qidentIs hx).at (Kind.ext_eqR hK x)))))
    (qexIn (H := _) (G := fun z => QF.and (z ∈ₖ symUnit x) (symDesc (𝐈ₖ ʻₖ z) fun u => x =ₖ u))
      (Kind.ext_and (qextMem _) (qextValue 𝐈ₖ _)) (qput hx) (QL.t2_08 _))) (qiffMpr (qsym20_3 eD hx))
  qnotImp (q10_11 fun φ => qput (have g := hK.red_p φ
      have i := qidentIs (S := S) g
      have v : KIs S (symFnVia 𝐈ₖ (fun y => y) (𝐈ₖ ʻₖ Arg.app k φ)) (Arg.app k φ) := qisOf g fun χ =>
        qiffTrans (i.at (qextHoldsR 𝐈ₖ (Arg.app k χ))) (q50_1 _ _)
      QThm.mp (hK.reflX g) (qiffMpr (v.at2 i (fun Y => Kind.ext_eqL hK Y) fun X => Kind.ext_eqR hK X))))
    (qfalseBy (qeqTake (qeqTransUnder (QL.t2_08 _) (qput (qsym37_29 𝐈ₖ))) (qput xD)) (qsym24_105 x))
include hx hy hne in
/-- Line (1) of ✱40·69 as printed fails for any two different things x and y of one kind. -/
theorem refute40_69 [Reducibility S] : QThm S (.neg (QF.printed40_69_line_1 (symPair x y) (symUnit x))) :=
  let P := symPair x y
  have xx := QThm.mp ((Arg.isKind _).reflX hx) (qiffMpr (qmemUnit x x))
  have p := qpairTrue hx hy
  have m : QThm S (y ∈ₖ pʻP⃖ₖ ʻʻₖ symUnit x) := QThm.mp (QThm.mp (q10_11 fun φ =>
      qextPut (G := fun X => symHolds X P y) (qextHoldsL P y) (qiffMp (qmemUnit (Arg.app k φ) x)) (qput p))
        (qiffMpr (qsym20_3 (ψ := fun y => symAll fun x' => imp (x' ∈ₖ symUnit x) (symHolds x' P y))
          (Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_const _) (qextHoldsR P _)) hy)))
    (qeqTake (qput (qsymEqSymm (q40_53 P (symUnit x)))) (QL.t2_08 _))
  qnotImp (QThm.mp (qandI (QThm.mp p (qexHolds P x y)) (QThm.mp m (qexIn (qextMem _) (qput hy) (QL.t2_08 _))))
      (qiffMpr (q40_69 P (symUnit x))))
    (qfalseBy (qsyl (QL.t3_27 _ _) (qexOut (H := ∃!ₖ pʻP⃗ₖ ʻʻₖ symUnit x) (QL.t2_08 _) fun φ =>
      qsyl (qimpMpH (qput xx) (qsyl (qsyl (qeqTake (qput (q40_51 P (symUnit x))) (QL.t3_27 _ _))
          (qiffMp (qsym20_3 (ψ := fun x' => symAll fun y => imp (y ∈ₖ symUnit x) (symHolds x' P y))
            (Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_const _) (qextHoldsL P _)) ((Arg.isKind k).red_p φ))))
          (Kind.all_at (Kind.ext_imp (qextMem _) (qextHoldsR P _)) hx)))
        (qsyl (qiffMp (qpairAt _ _ _ _)) (QL.t3_27 _ _)))) (qneTurn hne))
include hx in
/-- ✱43·491 as printed fails for any thing x that some φ! gives. -/
theorem refute43_491 [Reducibility S] :
    QThm S (.neg (QF.printed43_491 (symPair x x) (symUnit (symPair x x)) Λₖ 𝐕ₖ)) :=
  let R := symPair x x
  let N := R ❘ₖ R
  have p := qpairTrue hx hx
  have gR := qgivenPair (S := S) x x
  have RR := QThm.mp ((Arg.isKind (.rel k k)).reflX gR) (qiffMpr (qmemUnit R R))
  -- R | R is what ❘R relates to R; so it would be R | (Λ ↿ R), which holds of nothing
  have a : QThm S (symHolds N (symProdR R ↾ₖ symUnit R) R) := QThm.mp (qandI (QThm.mp ((Arg.isKind (.rel k k)).reflX
    (qgivenRProd R R)) (qiffMpr ((qrelProdR R).val N gR))) RR) (qiffMpr (qsym35_101 _ _ _ _))
  qnotImp (qsym24_11 _) (qfalseBy (qsyl (qrEqTake (qsyl (qrEqTake (QL.t2_08 _) (qput a))
      (qsyl (qsyl (qiffMp (qsym35_101 _ _ _ _)) (QL.t3_26 _ _)) (qiffMp ((qrelProdR (Λₖ ↿ₖ R)).val N gR))))
        (qput (QThm.mp p (qprodIn (qput p) (QL.t2_08 _))))) (qsyl (qiffMp (qsym34_1 _ _ _ _))
      (qexOut (H := symEx fun z => QF.and (symHolds x R z) (symHolds z (Λₖ ↿ₖ R) x)) (C := .neg (x =ₖ x)) (QL.t2_08 _)
        fun _ => qclash (qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qsym35_1 _ _ _ _))) (QL.t3_26 _ _))
          (qput (qsym24_105 _))))) (qnotNot ((Arg.isKind k).reflX hx)))
/-- The last line of the Dem. of ✱37·68 is false in the print of 1910. Its last z is real, and is taken for a class,
    as R'' asks: take I for P, Q and R, ι'Λ for γ, and Λ for that z. With γ for it the line is ✱37·6 (`q37_68`). -/
theorem check_star37_68_last_line [Reducibility S] :
    QThm S (.neg (QF.printed37_68_last_line 𝐈ₖ 𝐈ₖ 𝐈ₖ (symUnit (Λₖ : Sym V (.cls k))) Λₖ)) := refute37_68 qgivenNull
/-- Line (1) of the Dem. of ✱40·69 is false in the print of 1910: take Λ ↓ V for P and ι'Λ for α. With ← for its last
    arrow it is one half of `q40_69`. -/
theorem check_star40_69_line_1 [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ
    QThm S (.neg (QF.printed40_69_line_1 (symPair x y) (symUnit x))) := refute40_69 qgivenNull qgivenUniv qunivNotNull
/-- ✱43·491 is false in the print of 1910: take Λ ↓ Λ for R, the class of this R alone for λ, V for β and Λ for α.
    `not_qthm_star43_491_printed` (PM/Star43.lean) has a counter-model for individuals. -/
theorem check_star43_491_as_printed [Reducibility S] :
    let R := symPair (Λₖ : Sym V (.cls k)) (Λₖ : Sym V (.cls k))
    QThm S (.neg (QF.printed43_491 R (symUnit R) Λₖ 𝐕ₖ)) := refute43_491 qgivenNull
end Images

/-! ## ✱54 to ✱60 -/
/-- Line (3) of the Dem. of ✱54·41 as the print of 1910 has it (p. 378): `(∃x, y) . α = ι'x ∪ ι'y . x ≠ y . ⊃ :. β ⊂ α
    : β = Λ . ∨ . β ∈ 1 . ∨ . β ∈ 2`. What follows the first ⊃ is a product, of which β ⊂ α is the first factor. -/
@[reducible] def QF.printed54_41_line_3 (α β : Sym V (.cls k)) : QF V := imp
  (symEx fun x => symEx fun y => QF.and (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ y) fun δ => α =ₖ γ ∪ₖ δ) (x ≠ₖ y))
  (QF.and (β ⊂ₖ α) (.or (.or (β =ₖ Λₖ) (β ∈ₖ 𝟏ₖ)) (β ∈ₖ 𝟐ₖ)))
/-- The line [✱4·4] of the Dem. of ✱55·42 as the print has it (p. 390): `(∃a, b) : a = x . b = y . φ(a, b) : ∨ : a = z
    . b = w . φ(a, b)`. The two dots after (∃a, b) carry it as far as the two before ∨, so that the last a and b are
    real. -/
@[reducible] def QF.printed55_42_line_of_star4_4 (x z a : Sym V k) (y w b : Sym V l) (φ : Sym V k → Sym V l → QF V) :
    QF V := .or (symEx fun a => symEx fun b => QF.and (QF.and (a =ₖ x) (b =ₖ y)) (φ a b))
  (QF.and (QF.and (a =ₖ z) (b =ₖ w)) (φ a b))
/-- The line before it: `(∃a, b) :. a = x . b = y . ∨ . a = z . b = w : φ(a, b)`. -/
@[reducible] def QF.before55_42 (x z : Sym V k) (y w : Sym V l) (φ : Sym V k → Sym V l → QF V) : QF V :=
  symEx fun a => symEx fun b => QF.and (.or (QF.and (a =ₖ x) (b =ₖ y)) (QF.and (a =ₖ z) (b =ₖ w))) (φ a b)
/-- The line after it: `(∃a, b) . a = x . b = y . φ(a, b) . ∨ . (∃a, b) . a = z . b = w . φ(a, b)`. -/
@[reducible] def QF.after55_42 (x z : Sym V k) (y w : Sym V l) (φ : Sym V k → Sym V l → QF V) : QF V :=
  .or (symEx fun a => symEx fun b => QF.and (QF.and (a =ₖ x) (b =ₖ y)) (φ a b))
    (symEx fun a => symEx fun b => QF.and (QF.and (a =ₖ z) (b =ₖ w)) (φ a b))
/-- The last two members of the Dem. of ✱60·53 as the print has them (p. 410): `γ ∈ κ . ⊃_γ . β ∈ Cl'γ : ≡ : γ ∈
    p'Cl''κ`. -/
@[reducible] def QF.printed60_53_last_line (β γ : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))) : QF V := iff
  (symAll fun γ => imp (γ ∈ₖ κ) (symDesc (𝐂𝐥ₖ ʻₖ γ) fun μ => β ∈ₖ μ)) (γ ∈ₖ pʻ𝐂𝐥ₖ ʻʻₖ κ)
section Couples
variable {x y z : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) (hne : QThm S (y ≠ₖ x))
include hx hy hne in
/-- Line (3) of ✱54·41 as printed fails for any three different things x, y and z of one kind. -/
theorem refute54_41 [Reducibility S] (hz : QThm S (symGiven z)) (hzx : QThm S (z ≠ₖ x)) (hzy : QThm S (z ≠ₖ y)) :
    QThm S (.neg (QF.printed54_41_line_3 (symUnit x ∪ₖ symUnit y) (symUnit z))) :=
  let α := symUnit x ∪ₖ symUnit y
  have hC := Arg.isKind (S := S) (V := V) (.cls k)
  have g : QThm S (symGiven α) := qgivenUnion _ _
  have h1 : QThm S (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ y) fun δ => α =ₖ γ ∪ₖ δ) :=
    QThm.mp (hC.reflX g) (qiffMpr (qiotaUnion hx hy (Kind.ext_eqR hC α)))
  qnotImp (QThm.mp (QThm.mp (qandI h1 (qneTurn hne)) (qexIn (H := _)
        (G := fun y => QF.and (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ y) fun δ => α =ₖ γ ∪ₖ δ) (x ≠ₖ y))
        (Kind.ext_and (Kind.ext_desc (F := fun γ y => symDesc (ιₖ ʻₖ y) fun δ => α =ₖ γ ∪ₖ δ) _ fun _ => qextValue ιₖ _)
          (qextNeR x)) (qput hy) (QL.t2_08 _)))
      (qexIn (H := _) (G := fun x => symEx fun y => QF.and (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ y) fun δ =>
          α =ₖ γ ∪ₖ δ) (x ≠ₖ y)) (Kind.ext_ex fun _ => Kind.ext_and (qextValue ιₖ _) (qextNe _)) (qput hx)
        (QL.t2_08 _)))
    (qfalseBy (qsyl (QL.t3_26 _ _) (qsyl (qsubTake (QL.t2_08 _) (qput (QThm.mp ((Arg.isKind k).reflX hz)
      (qiffMpr (qmemUnit z z))))) (qiffMp (qmemCouple z x y)))) (QThm.mp (qandI hzx hzy) (qiffMp (QL.t4_56 _ _))))
include hy hne in
/-- The line [✱4·4] of ✱55·42 as printed is equivalent neither to the line before it nor to the line after it, for any
    two different things x and y of one kind: with x and x for x and y, y and y for z and w, x for the real a and b,
    and `a = y . b = y` for φ(a, b). -/
theorem refute55_42 [Reducibility S] :
    let φ : Sym V k → Sym V k → QF V := fun a b => QF.and (a =ₖ y) (b =ₖ y)
    QThm S (.neg (iff (QF.before55_42 x y x y φ) (QF.printed55_42_line_of_star4_4 x y x x y x φ))) ∧
      QThm S (.neg (iff (QF.printed55_42_line_of_star4_4 x y x x y x φ) (QF.after55_42 x y x y φ))) :=
  let φ : Sym V k → Sym V k → QF V := fun a b => QF.and (a =ₖ y) (b =ₖ y)
  have hK := Arg.isKind (S := S) (V := V) k
  have r := hK.reflX hy
  have yy : QThm S (φ y y) := qandI r r
  have no : QThm S (.neg (QF.printed55_42_line_of_star4_4 x y x x y x φ)) := qfalseBy
    (qorOut (H := QF.printed55_42_line_of_star4_4 x y x x y x φ)
      (QL.t2_08 _) (qexOut (QL.t3_27 _ _) fun a => qexOut (QL.t3_27 _ _) fun b =>
        have w := fun (H : QF V) => QL.t3_27 (S := S) H (QF.and (QF.and (Arg.app k a =ₖ x) (Arg.app k b =ₖ x))
          (φ (Arg.app k a) (Arg.app k b)))
        qeqTransUnder (qturnUnder (qsyl (w _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))
          (qsyl (w _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
      (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))) (qneTurn hne)
  -- (∃a, b) . F(a, b) if F(y, y)
  have some : ∀ {F : Sym V k → Sym V k → QF V}, (∀ a, Kind.Ext S (Arg.el k) (F a)) →
      (∀ b, Kind.Ext S (Arg.el k) fun a => F a b) → QThm S (F y y) → QThm S (symEx fun a => symEx fun b => F a b) :=
    fun e2 e1 h => QThm.mp (QThm.mp h (qexIn (H := _) (e2 y) (qput hy) (QL.t2_08 _)))
      (qexIn (H := _) (Kind.ext_ex fun _ => e1 _) (qput hy) (QL.t2_08 _))
  have eL := fun c : Sym V k => Kind.ext_eqL hK c
  have eC := fun A : QF V => Kind.ext_const (S := S) (el := Arg.el k) A
  ⟨qnotIffL (some (F := fun a b => QF.and (.or (QF.and (a =ₖ x) (b =ₖ x)) (QF.and (a =ₖ y) (b =ₖ y))) (φ a b))
      (fun _ => Kind.ext_and (qextOr (Kind.ext_and (eC _) (eL _)) (Kind.ext_and (eC _) (eL _)))
        (Kind.ext_and (eC _) (eL _)))
      (fun _ => Kind.ext_and (qextOr (Kind.ext_and (eL _) (eC _)) (Kind.ext_and (eL _) (eC _)))
        (Kind.ext_and (eL _) (eC _)))
      (qandI (QThm.mp yy (qorIn _ _)) yy)) no,
    qnotIffR no (QThm.mp (some (F := fun a b => QF.and (QF.and (a =ₖ y) (b =ₖ y)) (φ a b))
      (fun _ => Kind.ext_and (Kind.ext_and (eC _) (eL _)) (Kind.ext_and (eC _) (eL _)))
      (fun _ => Kind.ext_and (Kind.ext_and (eL _) (eC _)) (Kind.ext_and (eL _) (eC _))) (qandI yy yy)) (qorIn _ _))⟩
end Couples
section Parts
variable {x y : Sym V (.cls k)} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
include hx hy in
/-- The last line of ✱60·53 as printed fails for any two classes x and y of which the second is not contained in the
    first. -/
theorem refute60_53 [Reducibility S] (h : QThm S (.neg (y ⊂ₖ x))) :
    QThm S (.neg (QF.printed60_53_last_line x y (symUnit x))) :=
  qnotIffL (q10_11 fun φ => qextPut (H := _) (G := fun γ => symDesc (𝐂𝐥ₖ ʻₖ γ) fun μ => x ∈ₖ μ) (qextValue 𝐂𝐥ₖ _)
      (qiffMp (qmemUnit (Arg.app (.cls k) φ) x)) (qput (QThm.mp (qsym22_42 x) (qiffMpr (q60_2 hx hx)))))
    (qfalseBy (qsyl (qcomp (qiffMpr (q60_53 (symUnit x) hy)) (qput (QThm.mp (QThm.mp ((Arg.isKind (.cls k)).reflX hx)
      (qiffMpr (qmemUnit x x))) (q40_12 (symUnit x) x)))) (qsym22_44 _ _ _)) h)
end Parts
/-- Line (3) of the Dem. of ✱54·41 is false in the print of 1910: take ι'Λ ∪ ι'V for α, and for β the class whose one
    member is ι'Λ. Here Λ, V and ι'Λ are three classes of classes. -/
theorem check_star54_41_line_3 [Reducibility S] :
    let x : Sym V (.cls (.cls (.cls k))) := Λₖ; let y : Sym V (.cls (.cls (.cls k))) := 𝐕ₖ
    let z : Sym V (.cls (.cls (.cls k))) := symUnit Λₖ
    QThm S (.neg (QF.printed54_41_line_3 (symUnit x ∪ₖ symUnit y) (symUnit z))) :=
  have N : QThm S ((Λₖ : Sym V (.cls (.cls k))) ∈ₖ symUnit Λₖ) := QThm.mp ((Arg.isKind _).reflX qgivenNull)
    (qiffMpr (qmemUnit _ _))
  refute54_41 qgivenNull qgivenUniv qunivNotNull (qkfunUnit.1 _)
    (qfalseBy (qeqTake (QL.t2_08 _) (qput N)) (qsym24_105 _))
    (qfalseBy (qsyl (qeqTake (qturnUnder (QL.t2_08 _)) (qput (qsym24_104 qgivenUniv))) (qiffMp (qmemUnit _ _)))
      qunivNotNull)
/-- Line (3) of the Dem. of ✱54·41 with "β ⊂ α . ⊃ :" for "β ⊂ α :", as the line before it has: ✱54·101 and ✱54·41. -/
theorem check_star54_41_line_3_mended [Reducibility S] (α : Sym V (.cls k)) {β : Sym V (.cls k)}
    (hβ : QThm S (symGiven β)) : QThm S (imp
      (symEx fun x => symEx fun y =>
        QF.and (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ y) fun δ => α =ₖ γ ∪ₖ δ) (x ≠ₖ y))
      (imp (β ⊂ₖ α) (.or (.or (β =ₖ Λₖ) (β ∈ₖ 𝟏ₖ)) (β ∈ₖ 𝟐ₖ)))) :=
  qsyl (qsyl (q10_11_28 fun _ => q10_11_28 fun _ => QL.t3_22 _ _) (qiffMpr (q54_101 α))) (q54_41 α hβ)
/-- The line [✱4·4] of the Dem. of ✱55·42 as printed is false by the strict rule for dots (p. 10), where the line
    before it and the line after it are true: take Λ for x and y, V for z and w, Λ for the a and b that are left real,
    and `a = V . b = V` for φ(a, b). -/
theorem check_star55_42_line_of_star4_4 [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let z : Sym V (.cls (.cls k)) := 𝐕ₖ
    let φ : Sym V (.cls (.cls k)) → Sym V (.cls (.cls k)) → QF V := fun a b => QF.and (a =ₖ z) (b =ₖ z)
    QThm S (.neg (iff (QF.before55_42 x z x z φ) (QF.printed55_42_line_of_star4_4 x z x x z x φ))) ∧
      QThm S (.neg (iff (QF.printed55_42_line_of_star4_4 x z x x z x φ) (QF.after55_42 x z x z φ))) :=
  refute55_42 qgivenUniv qunivNotNull
/-- The line [✱4·4] of the Dem. of ✱55·42 with "(∃a, b) :." for "(∃a, b) :", so that the scope reaches to the end: it
    is equivalent to the line before it, by ✱4·4, and to the line after it, by ✱11·41. -/
theorem check_star55_42_line_of_star4_4_mended (x z : Sym V k) (y w : Sym V l) (φ : Sym V k → Sym V l → QF V) :
    QThm S (iff (QF.before55_42 x z y w φ) (symEx fun a => symEx fun b => .or
      (QF.and (QF.and (a =ₖ x) (b =ₖ y)) (φ a b)) (QF.and (QF.and (a =ₖ z) (b =ₖ w)) (φ a b)))) ∧
    QThm S (iff (symEx fun a => symEx fun b => .or
      (QF.and (QF.and (a =ₖ x) (b =ₖ y)) (φ a b)) (QF.and (QF.and (a =ₖ z) (b =ₖ w)) (φ a b)))
      (QF.after55_42 x z y w φ)) :=
  ⟨q10_11_281 fun _ => q10_11_281 fun _ => qandOrL _ _ _, qiffSymm (q11_41 _ _)⟩
/-- The last line of the Dem. of ✱60·53 is false in the print of 1910: take Λ for β, ι'Λ for κ, and V for the γ that
    is left real. With β for it the line is `q60_53`. -/
theorem check_star60_53_last_line [Reducibility S] :
    let β : Sym V (.cls (.cls k)) := Λₖ
    QThm S (.neg (QF.printed60_53_last_line β 𝐕ₖ (symUnit β))) :=
  refute60_53 qgivenNull qgivenUniv (qfalseBy (qiffMpr (qsym24_13 qgivenUniv)) qunivNotNull)

/-! ## ✱71 to ✱74 -/
/-- The first line of the Dem. of ✱71·25 as the print of 1910 has it (p. 453): `Hp . ⊃ : xRy . xRz . ⊃ . y = z`, where
    Hp is `R, S ∈ 1 → Cls`. -/
@[reducible] def QF.printed71_25_first_line (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (x : Sym V k)
    (y z : Sym V l) : QF V := imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
  (imp (QF.and (symHolds x R y) (symHolds x R z)) (y =ₖ z))
/-- Line (2) of that Dem. as the print has it: `Hp . ⊃ : x(R | S)u . x(R | S)v . ⊃ . u = v`. -/
@[reducible] def QF.printed71_25_line_2 (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (x : Sym V k)
    (u v : Sym V m) : QF V := imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
  (imp (QF.and (symHolds x (R ❘ₖ T) u) (symHolds x (R ❘ₖ T) v)) (u =ₖ v))
/-- Line (2) of the Dem. of ✱72·243 as the print has it (p. 467): `Hp . ⊃ :. w ∈ ᗡ'R . ψw . ≡_w . ψ(R'w) : ⊃ : ψ(R̆'z)
    . ≡_z . φz . z ∈ D'R`, where Hp is `R ∈ 1 → 1`. -/
@[reducible] def QF.printed72_243_line_2 (R : Sym V (.rel k k)) (φ ψ : Sym V k → QF V) : QF V := imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
  (imp (symAll fun w => iff (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => w ∈ₖ γ) (ψ w)) (symDesc (R ʻₖ w) ψ))
    (symAll fun z => iff (symDesc (R̆ₖ ʻₖ z) ψ) (QF.and (φ z) (symDesc (𝐃ₖ ʻₖ R) fun γ => z ∈ₖ γ))))
/-- ✱73·511 as the print has it (p. 485): `R ∈ Cls → 1 . β ⊂ ᗡ'R . ⊃ . R⃗''α sm α`. -/
@[reducible] def QF.printed73_511 (R : Sym V (.rel k l)) (α β : Sym V (.cls l)) : QF V := imp
  (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (symHolds (R⃗ₖ ʻʻₖ α) 𝐬𝐦ₖ α)
/-- The first equivalence of ✱74·511 as the print has it (p. 494): `P⃖'x ⊂ β . ⊃ : E!(P̆ ↾ β)'x . ≡ . E!P̆'x`. The
    formula has a meaning only where P relates things of one kind. -/
@[reducible] def QF.printed74_511 (P : Sym V (.rel k k)) (β : Sym V (.cls k)) (x : Sym V k) : QF V := imp
  (symDesc (P⃖ₖ ʻₖ x) fun γ => γ ⊂ₖ β) (iff (symE ((P̆ₖ ↾ₖ β) ʻₖ x)) (symE (P̆ₖ ʻₖ x)))
/-- The second equivalence: `P⃖'x ⊂ β . ⊃ : E!P̆'x . ≡ . P̆'x = (P̆ ↾ β)'x`. -/
@[reducible] def QF.printed74_511_end (P : Sym V (.rel k k)) (β : Sym V (.cls k)) (x : Sym V k) : QF V := imp
  (symDesc (P⃖ₖ ʻₖ x) fun γ => γ ⊂ₖ β)
  (iff (symE (P̆ₖ ʻₖ x)) (symDesc (P̆ₖ ʻₖ x) fun u => symDesc ((P̆ₖ ↾ₖ β) ʻₖ x) fun v => u =ₖ v))
section Correlates
variable {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) (hne : QThm S (y ≠ₖ x))
include hx in
/-- x ↓ x ⊍ x ↓ y is in 1 → Cls: its referents are all x. -/
theorem qoneOfTwo [Reducibility S] : QThm S (symPair x x ⊍ₖ symPair x y ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) :=
  have e : ∀ φ θ, QThm S (imp (symHolds (Arg.app k φ) (symPair x x ⊍ₖ symPair x y) (Arg.app k θ)) (Arg.app k φ =ₖ x)) :=
    fun _ _ => qsyl (qiffMp (qpairsAt _ _ _ _ _ _)) (qorOut (QL.t2_08 _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
  QThm.mp ((Arg.isKind _).reflX hx) (qoneMake (H := x =ₖ x) (qgivenRUnion _ _) fun φ ψ θ =>
    qeqTransUnder (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (e φ θ)))
      (qturnUnder (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (e ψ θ)))))
include hx hy hne in
/-- The first line and line (2) of ✱71·25 as printed fail for any two different things x and y of one kind. -/
theorem refute71_25 [Reducibility S] : let R := symPair x x ⊍ₖ symPair x y
    QThm S (.neg (QF.printed71_25_first_line R R x x y)) ∧ QThm S (.neg (QF.printed71_25_line_2 R R x x y)) :=
  have one := qoneOfTwo (S := S) (y := y) hx
  have a := QThm.mp (qpairTrue hx hx) (qsyl (QL.t2_2 _ _) (qiffMpr (qsym23_34 _ (symPair x y) _ _)))
  have b := QThm.mp (qpairTrue hx hy) (qsyl (qorIn _ _) (qiffMpr (qsym23_34 (symPair x x) _ _ _)))
  have n := qneTurn hne
  have p := fun {u : Sym V k} (h : QThm S (symHolds x (symPair x x ⊍ₖ symPair x y) u)) =>
    QThm.mp h (qprodIn (qput a) (QL.t2_08 _))
  ⟨qnotImp (qandI one one) (qnotImp (qandI a b) n), qnotImp (qandI one one) (qnotImp (qandI (p a) (p b)) n)⟩
include hx hy hne in
/-- Both equivalences of ✱74·511 as printed fail for any two different things x and y of one kind. -/
theorem refute74_511 [Reducibility S] : QThm S (.neg (QF.printed74_511 (symPair x y) (symUnit y) x)) ∧
    QThm S (.neg (QF.printed74_511_end (symPair x y) (symUnit y) x)) :=
  let P := symPair x y
  have hK := Arg.isKind (S := S) (V := V) k
  have hyp : QThm S (symDesc (P⃖ₖ ʻₖ x) fun γ => γ ⊂ₖ symUnit y) :=
    QThm.mp (q10_11 fun _ => qsyl (qiffMp (qmemRelata P x _)) (qsyl (qiffMp (qpairAt _ _ _ _)) (qsyl (QL.t3_27 _ _)
      (qiffMpr (qmemUnit _ y))))) (qiffMpr (((qrelRelata P).is hx).at (qextSubL _)))
  have i : KIs S (P̆ₖ ʻₖ x) y := qisOf hy fun _ => qiffTrans (qsym31_11 P x _) (qiffTrans (qpairAt _ _ _ _)
    (qiffI (QL.t3_27 _ _) (qcomp (qput (hK.reflX hx)) (QL.t2_08 _))))
  -- nothing has P̆ ↾ ι'y to x, since x is not y
  have no : QThm S (.neg (symE ((P̆ₖ ↾ₖ symUnit y) ʻₖ x))) := qfalseBy (qsyl (hK.exOf) (qexOut (QL.t2_08 _) fun φ =>
    qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qsym35_101 P̆ₖ (symUnit y) (Arg.app k φ) x))) (qsyl (QL.t3_27 _ _)
      (qiffMp (qmemUnit x y))))) (qneTurn hne)
  ⟨qnotImp hyp (qnotIffR no i.exists1), qnotImp hyp (qnotIffL i.exists1 (qfalseBy Kind.descEqEx2 no))⟩
include hx hy hne in
/-- ✱73·511 as printed fails for any two different things x and y of one kind. -/
theorem refute73_511 [Reducibility S] :
    QThm S (.neg (QF.printed73_511 (Λ̇ₖ : Sym V (.rel l k)) (symUnit x ∪ₖ symUnit y) Λₖ)) :=
  let R : Sym V (.rel l k) := Λ̇ₖ
  let α := symUnit x ∪ₖ symUnit y
  have hC := Arg.isKind (S := S) (V := V) (.cls (.cls l))
  have xx := QThm.mp ((Arg.isKind k).reflX hx) (qiffMpr (qmemUnit x x))
  have yy := QThm.mp ((Arg.isKind k).reflX hy) (qiffMpr (qmemUnit y y))
  -- R⃗'z is Λ for every z, so that Λ is the one member of R⃗''α
  have nul : ∀ χ : V k.ty, QThm S (symRefCls R (Arg.app k χ) =ₖ Λₖ) := fun χ => QThm.mp (q10_11 fun φ =>
    qfalseBy (qiffMp (qmemReferents R _ _)) (qsym25_105 ((Arg.isKind l).red_p φ) ((Arg.isKind k).red_p χ)))
      (qiffMp (qsym24_15 ((qkfunReferents R).1 _)))
  have all : ∀ φ : V (Arg.cls l).ty, QThm S (imp (Arg.app (.cls l) φ ∈ₖ R⃗ₖ ʻʻₖ α) (Arg.app (.cls l) φ =ₖ Λₖ)) :=
    fun _ => qsyl (qiffMp ((qrelReferents R).mem _ α)) (qexOut (QL.t2_08 _) fun χ =>
      qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qput (nul χ)))
  have cd : QThm S (symDesc (ᗡₖ ʻₖ R) fun γ => (Λₖ : Sym V (.cls k)) ⊂ₖ γ) :=
    QThm.mp (qsym24_12 _) (qiffMpr ((qrelCdom.is qgivenRNull).at (qextSubR _)))
  have many : QThm S (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) := QThm.mp ((Arg.isKind k).reflX hx) (qmanyMake (H := x =ₖ x) qgivenRNull
    fun φ θ _ => qclash (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qput (qsym25_105 ((Arg.isKind l).red_p φ) ((Arg.isKind k).red_p θ))))
  qnotImp (qandI many cd) (qfalseBy (qsyl (qiffMp (q73_1 _ α)) (qexOut (QL.t2_08 _) fun ρ =>
    let T := Arg.app (V := V) (.rel (.cls l) k) ρ
    let H := QF.and (symEx fun R' : Sym V (.rel (.cls l) k) => QF.and (QF.and (R' ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (symDesc (𝐃ₖ ʻₖ R') fun γ => R⃗ₖ ʻʻₖ α =ₖ γ)) (symDesc (ᗡₖ ʻₖ R') fun γ => α =ₖ γ))
      (QF.and (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ T) fun γ =>
      R⃗ₖ ʻʻₖ α =ₖ γ)) (symDesc (ᗡₖ ʻₖ T) fun γ => α =ₖ γ))
    have w : QThm S (imp H _) := QL.t3_27 _ _
    have gT := (Arg.isKind (S := S) (V := V) (.rel (.cls l) k)).red_p ρ
    have hd : QThm S (imp H (R⃗ₖ ʻʻₖ α =ₖ symDomCls T)) := qsyl (qsyl w (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
      (qiffMp ((qrelDom.is gT).at (Kind.ext_eqR hC _)))
    have hc : QThm S (imp H (α =ₖ symCdomCls T)) := qsyl (qsyl w (QL.t3_27 _ _))
      (qiffMp ((qrelCdom.is gT).at (Kind.ext_eqR (Arg.isKind (.cls k)) _)))
    -- a correlator of the two classes would relate Λ to each member of α
    have to : ∀ {z : Sym V k}, QThm S (z ∈ₖ α) → QThm S (imp H (symHolds (Λₖ : Sym V (.cls l)) T z)) := fun {z} hz =>
      qcdomOut (qeqTake hc (qput hz)) fun φ =>
        qextGet (G := fun γ => symHolds γ T z) (qextHoldsL T z)
          (qsyl (qeqTake (qturnUnder (qweak hd)) (qdomHas (QL.t3_27 _ _))) (all φ)) (QL.t3_27 _ _)
    qmanyOut (qoneR (qsyl w (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))) (to (QThm.mp xx (qjoinL (QL.t2_08 _))))
      (to (QThm.mp yy (qjoinR (QL.t2_08 _)))))) (qneTurn hne))
end Correlates
/-- The first line of the Dem. of ✱71·25 is false in the print of 1910, where the authors' errata have `ySx . zSx` for
    `xRy . xRz`: take Λ ↓ Λ ⊍ Λ ↓ V for R and S, Λ for x and y, and V for z. With the many-one hypothesis, and ✱71·171
    for ✱71·17, the printed lines prove ✱71·251. -/
theorem check_star71_25_first_line [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ; let R := symPair x x ⊍ₖ symPair x y
    QThm S (.neg (QF.printed71_25_first_line R R x x y)) := (refute71_25 qgivenNull qgivenUniv qunivNotNull).1
/-- Line (2) of the Dem. of ✱71·25 is false in the print of 1910, with the same values. The authors' errata have `u(R
    | S)x . v(R | S)x` for `x(R | S)u . x(R | S)v`, and the line is then `q71_25`. -/
theorem check_star71_25_line_2 [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ; let R := symPair x x ⊍ₖ symPair x y
    QThm S (.neg (QF.printed71_25_line_2 R R x x y)) := (refute71_25 qgivenNull qgivenUniv qunivNotNull).2
/-- Line (2) of the Dem. of ✱72·243 is false in the print of 1910: take I for R, `x = x` for φx and `x ≠ x` for ψx.
    With φ for its second ψ it is one half of `q72_243`, under the premises there on φ and ψ. -/
theorem check_star72_243_line_2 [Reducibility S] :
    QThm S (.neg (QF.printed72_243_line_2 (𝐈ₖ : Sym V (.rel (.cls k) (.cls k))) (fun x => x =ₖ x) fun x => x ≠ₖ x)) :=
  have hK := Arg.isKind (S := S) (V := V) (.cls k)
  have hn : Kind.Ext S (Arg.el (.cls k)) fun x : Sym V (.cls k) => x ≠ₖ x := fun X Y =>
    qnegUnder (qsyl (qcomp (qreflUnder (qeqGivenL X Y)) (qreflUnder (qeqGivenR X Y))) (QL.t5_1 _ _))
  qsomeClass (k := k) fun φ =>
    have g := fun φ => hK.red_p φ
    have r := fun φ => hK.refl φ
    have conv : KIs S ((𝐈ₖ : Sym V (.rel (.cls k) (.cls k)))̆ₖ ʻₖ Arg.app (.cls k) φ) (Arg.app (.cls k) φ) :=
      qisOf (g φ) fun _ => qiffTrans (qsym31_11 𝐈ₖ _ _) (qiffTrans (q50_1 _ _) (qsym13_16 _ _))
    have inD : QThm S (symDesc (𝐃ₖ ʻₖ (𝐈ₖ : Sym V (.rel (.cls k) (.cls k)))) fun γ => Arg.app (.cls k) φ ∈ₖ γ) :=
      QThm.mp (QThm.mp (QThm.mp (r φ) (qiffMpr (q50_1 _ _))) (qdomHas (QL.t2_08 _))) (qiffMpr (qinDom 𝐈ₖ _))
    qnotImp (QThm.mp (qandI qidentOne.1 qidentOne.2) (qiffMpr (q71_103 _)))
      (qnotImp (q10_11 fun θ => QThm.mp (qandI (qfalseBy (QL.t3_27 _ _) (qnotNot (r θ)))
        (qfalseBy (qiffMp ((qidentIs (g θ)).at hn)) (qnotNot (r θ)))) (QL.t5_21 _ _))
      (qfalseBy (q10_1 _ φ) (qnotIffR (qfalseBy (qiffMp (conv.at hn)) (qnotNot (r φ))) (qandI (r φ) inD))))
/-- ✱73·511 is false in the print of 1910: take Λ̇ for R, Λ for β, and ι'Λ ∪ ι'V, which has two members, for α. Then
    R⃗''α has the one member Λ. -/
theorem check_star73_511_as_printed [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ
    QThm S (.neg (QF.printed73_511 (Λ̇ₖ : Sym V (.rel l (.cls (.cls k)))) (symUnit x ∪ₖ symUnit y) Λₖ)) :=
  refute73_511 qgivenNull qgivenUniv qunivNotNull
/-- ✱74·511 is false in the print of 1910, in both its equivalences, where P relates things of one kind: take Λ ↓ V
    for P, Λ for x and ι'V for β. Then P̆'x is V, and nothing has P̆ ↾ β to x. Where P relates things of two kinds the
    printed form has no meaning. -/
theorem check_star74_511_as_printed [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ
    QThm S (.neg (QF.printed74_511 (symPair x y) (symUnit y) x)) ∧
      QThm S (.neg (QF.printed74_511_end (symPair x y) (symUnit y) x)) :=
  refute74_511 qgivenNull qgivenUniv qunivNotNull
end PM

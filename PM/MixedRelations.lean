import PM.Star31
/-!
  Relations whose arguments are of mixed kinds: a class and an individual, a class and a relation, an
  individual and a relation, two classes, and a relation of a class to an individual beside a relation.
  ✱32, ✱33 and ✱37 define such relations: R⃗ (✱32·01) relates a class to a term, D (✱33·01) a class to a
  relation, F (✱33·04) a term to a relation, R_∈ (✱37·02) a class to a class, and sg (✱32·03) a relation of a class
  to a term, R⃗, to a relation, R.

  PM prints ✱21·01 and ✱21·02 for x̂ŷψ(x, y), and ✱21·08 and ✱21·081 for R̂Ŝψ(R, S). Among the definitions of ✱20
  and ✱21 there is none for α̂ŷψ(α, y) and the like, which ✱32·01 uses. The definitions here are ✱21·08 and
  ✱21·081 with those arguments:
    f{α̂ŷψ(α, y)} . = : (∃φ) : ψ(α, y) . ≡_{α,y} . φ!(α, y) : f{φ!(α̂, ŷ)}    `QF.relCI Ψ f`
    α{φ!(α̂, ŷ)}y . = . φ!(α, y)                                            `QF.relCIApp φ α y`
  in which a class is eliminated from φ!(…) by ✱20·01, a relation R by ✱21·01, a relation A of a class to an
  individual by ✱21·08 read at those arguments (`relCI`), and an individual stands as it is, the argument written
  first having the larger scope (as in PM/Star21.lean for ✱21·08). This is a reading: ✱20·701, ✱21·705, ✱21·702 and
  ✱20·703 give the analogue of ✱12·11 for the first four kinds of pair in the table below, in that order (✱21·702 as
  printed has g!(R, x); g!(x, R) is proved from ✱12·11 with ✱11·2 before and after the elimination of R, `qrelIRRed`; for
  the fifth kind it is proved in `qrelAR21_3`, by ✱20·703's lines with ✱12·11), p. 213
  says that ✱21·07 to ✱21·083 "merely extend to relations, with as little modification as possible, the definitions
  already given for other symbols", and p. 209 that "precisely similar reasoning extends this result to classes of
  classes, classes of classes of classes, etc." No rule and no primitive is added: every definition of a symbol is
  a macro, and the other three definitions (`Sym.Equiv`, `Sym.Ext`, `RelCIExt`) name premises about what is
  derivable in S.

  The letters in the names say the kinds of the two arguments, in order: C a class, I an individual (a term of
  any type), R a relation. `CI-R` is written A (a relation of a class to an individual), so sg is a relation `AR`.
    kinds                         f{α̂ŷψ(α, y)}    α{…}y           φ!(α, y)
    class, individual             `relCI`          `relCIHolds`    `relCIApp`       ✱32·01, ✱32·02
    class, relation               `relCR`          `relCRHolds`    `relCRApp`       ✱33·01 to ✱33·03
    individual, relation          `relIR`          `relIRHolds`    `relIRApp`       ✱33·04
    class, class                  `relCC`          `relCCHolds`    `relCCApp`       ✱37·02
    A, relation                   `relAR`          `relARHolds`    `relARApp`       ✱32·03, ✱32·04

  What is proved.
  - ✱21·3 for each of the five, `qrelCI21_3` and so on, for a defining expression that is extensional in each of
    its class and relation arguments (`qrelAR21_3` also has the premise that the real A is extensional in its
    class). The steps of ✱21·3's hint (✱10·43, ✱10·35 and ✱12·11) are the same for all, so they are proved once,
    `qmixed21_3`, with the elimination of the two arguments as a parameter; each case supplies ✱10·1 at its
    arguments and its analogue of ✱12·11.
  - ✱30·3, ✱30·4 and ✱20·57 for a description of a class (`qcls30_3`; `qcls30_4`, whose condition is extensional;
    `qcls20_57`, whose context is).
  - For A = α̂ŷψ(α, y) as an incomplete symbol in its own right, analogues of propositions of ✱21, ✱14·21, and
    ✱30·3 and ✱30·4 for a description (ιA)(ΦA). ✱21·43 is `qrelCI21_43`, for two relations extensional in the
    class; the others are proved for any incomplete symbol that is eliminated as ✱21·08 eliminates one
    (`namespace Sym`), each under those of these premises that its statement has: that the formal equivalence of
    the defining expressions is reflexive, symmetrical and transitive; that a real X is formally equivalent to some
    φ! (the analogue of ✱12·11, or of ✱12·1 for a symbol with one argument; for A this is `qrelCIRed`, for ψ(α, y)
    extensional in α); and that an expression or condition of X is extensional. So they serve further cases: the
    identity of relations of a class to a relation (✱33·5) and of classes of relations (✱33·6) is `Sym.eq` at
    those. An equivalence of two extensional expressions of X that is proved for every φ! holds for a real X too, with
    no premise about X, when each of the two gives that X is formally equivalent to some φ! (`Sym.iff_of_apparent`); f{X}
    itself does (`Sym.red_el`).

  Names: a lemma named after a number of ✱20, ✱21 or ✱30 is the analogue of that number; none is a numbered
  proposition of PM. The premise that an expression is extensional is `ClsExt` for an expression of a class,
  `RelExt` for one of a relation, and `RelCIExt` for one of A. PM says that "every proposition about a class
  expresses an extensional property of the determining function of the class" (p. 200, after ✱20·11), and that
  "every proposition about a relation expresses an extensional property of the determining function" (p. 213,
  after ✱21·11). `clsExpr_ext` and `relExpr_ext` prove the premise for the expressions that `ClsExpr` and
  `RelExpr` build.
-/
namespace PM
open QF

namespace QF
variable {V : Ty → Type}

/-! ## The definitions -/

/-- φ!(α, y), a predicative function φ of a class and an individual: ✱20·01 for α with context φ!(χ!ẑ, y). -/
@[reducible] def relCIApp {a b : Ty} (φ : V (Ty.pred2 (Ty.pred1 a) b)) (α : V a → QF V) (y : V b) : QF V :=
  cls α fun χ => .app2 φ χ y
/-- ✱21·08 for a class and an individual: `f{α̂ŷψ(α, y)} . = : (∃φ) : ψ(α, y) . ≡_{α,y} . φ!(α, y) : f{φ!(α̂, ŷ)}`. -/
@[reducible] def relCI {a b : Ty} (Ψ : (V a → QF V) → V b → QF V) (f : V (Ty.pred2 (Ty.pred1 a) b) → QF V) : QF V :=
  ex (τ := Ty.pred2 (Ty.pred1 a) b) fun φ =>
    QF.and (clsAll fun α => .all fun y => iff (Ψ α y) (relCIApp φ α y)) (f φ)
/-- `α{α̂ŷψ(α, y)}y`: ✱21·081 with ✱21·08, the relation with the smallest scope. -/
@[reducible] def relCIHolds {a b : Ty} (α : V a → QF V) (Ψ : (V a → QF V) → V b → QF V) (y : V b) : QF V :=
  relCI Ψ fun φ => relCIApp φ α y

/-- φ!(α, R), a predicative function φ of a class and a relation: ✱20·01 for α, then ✱21·01 for R. -/
@[reducible] def relCRApp {a b c : Ty} (φ : V (Ty.pred2 (Ty.pred1 c) (Ty.pred2 a b))) (α : V c → QF V)
    (R : V a → V b → QF V) : QF V :=
  cls α fun χ => rel R fun θ => .app2 φ χ θ
/-- ✱21·08 for a class and a relation. -/
@[reducible] def relCR {a b c : Ty} (Ψ : (V c → QF V) → (V a → V b → QF V) → QF V)
    (f : V (Ty.pred2 (Ty.pred1 c) (Ty.pred2 a b)) → QF V) : QF V :=
  ex (τ := Ty.pred2 (Ty.pred1 c) (Ty.pred2 a b)) fun φ =>
    QF.and (clsAll fun α => relAll fun R => iff (Ψ α R) (relCRApp φ α R)) (f φ)
/-- `α{α̂R̂ψ(α, R)}R`: ✱21·081 with ✱21·08, the relation with the smallest scope. -/
@[reducible] def relCRHolds {a b c : Ty} (α : V c → QF V) (Ψ : (V c → QF V) → (V a → V b → QF V) → QF V)
    (R : V a → V b → QF V) : QF V :=
  relCR Ψ fun φ => relCRApp φ α R

/-- φ!(x, R), a predicative function φ of an individual and a relation: ✱21·01 for R. -/
@[reducible] def relIRApp {a b c : Ty} (φ : V (Ty.pred2 c (Ty.pred2 a b))) (x : V c) (R : V a → V b → QF V) : QF V :=
  rel R fun θ => .app2 φ x θ
/-- ✱21·08 for an individual and a relation. -/
@[reducible] def relIR {a b c : Ty} (Ψ : V c → (V a → V b → QF V) → QF V)
    (f : V (Ty.pred2 c (Ty.pred2 a b)) → QF V) : QF V :=
  ex (τ := Ty.pred2 c (Ty.pred2 a b)) fun φ =>
    QF.and (.all fun x => relAll fun R => iff (Ψ x R) (relIRApp φ x R)) (f φ)
/-- `x{x̂R̂ψ(x, R)}R`: ✱21·081 with ✱21·08, the relation with the smallest scope. -/
@[reducible] def relIRHolds {a b c : Ty} (x : V c) (Ψ : V c → (V a → V b → QF V) → QF V)
    (R : V a → V b → QF V) : QF V :=
  relIR Ψ fun φ => relIRApp φ x R

/-- φ!(α, β), a predicative function φ of two classes: ✱20·01 for α, then for β. -/
@[reducible] def relCCApp {a b : Ty} (φ : V (Ty.pred2 (Ty.pred1 a) (Ty.pred1 b))) (α : V a → QF V)
    (β : V b → QF V) : QF V :=
  cls α fun χ => cls β fun θ => .app2 φ χ θ
/-- ✱21·08 for two classes. -/
@[reducible] def relCC {a b : Ty} (Ψ : (V a → QF V) → (V b → QF V) → QF V)
    (f : V (Ty.pred2 (Ty.pred1 a) (Ty.pred1 b)) → QF V) : QF V :=
  ex (τ := Ty.pred2 (Ty.pred1 a) (Ty.pred1 b)) fun φ =>
    QF.and (clsAll fun α => clsAll fun β => iff (Ψ α β) (relCCApp φ α β)) (f φ)
/-- `α{α̂β̂ψ(α, β)}β`: ✱21·081 with ✱21·08, the relation with the smallest scope. -/
@[reducible] def relCCHolds {a b : Ty} (α : V a → QF V) (Ψ : (V a → QF V) → (V b → QF V) → QF V)
    (β : V b → QF V) : QF V :=
  relCC Ψ fun φ => relCCApp φ α β

/-- φ!(A, R), a predicative function φ of a relation A of a class to an individual and a relation R: ✱21·08 for
    A (`relCI`), then ✱21·01 for R. -/
@[reducible] def relARApp {a b c d : Ty} (φ : V (Ty.pred2 (Ty.pred2 (Ty.pred1 c) d) (Ty.pred2 a b)))
    (A : (V c → QF V) → V d → QF V) (R : V a → V b → QF V) : QF V :=
  relCI A fun χ => rel R fun θ => .app2 φ χ θ
/-- ✱21·08 for a relation A of a class to an individual and a relation R. (A), A apparent, ranges over the
    relations α̂ŷφ!(α, y), as (R) in ✱21·07 ranges over x̂ŷφ!(x, y). -/
@[reducible] def relAR {a b c d : Ty} (Ψ : ((V c → QF V) → V d → QF V) → (V a → V b → QF V) → QF V)
    (f : V (Ty.pred2 (Ty.pred2 (Ty.pred1 c) d) (Ty.pred2 a b)) → QF V) : QF V :=
  ex (τ := Ty.pred2 (Ty.pred2 (Ty.pred1 c) d) (Ty.pred2 a b)) fun φ =>
    QF.and (.all (τ := Ty.pred2 (Ty.pred1 c) d) fun χ => relAll fun R =>
      iff (Ψ (relCIApp χ) R) (relARApp φ (relCIApp χ) R)) (f φ)
/-- `A{ÂR̂ψ(A, R)}R`: ✱21·081 with ✱21·08, the relation with the smallest scope. -/
@[reducible] def relARHolds {a b c d : Ty} (A : (V c → QF V) → V d → QF V)
    (Ψ : ((V c → QF V) → V d → QF V) → (V a → V b → QF V) → QF V) (R : V a → V b → QF V) : QF V :=
  relAR Ψ fun φ => relARApp φ A R

/-- `α̂ŷψ(α, y) = α̂ŷχ(α, y)`: ✱13·01 between predicative functions, with ✱21·08 applied to the relation written first,
    and then to the other (as `relEq`). -/
@[reducible] def relCIEq {a b : Ty} (Ψ Χ : (V a → QF V) → V b → QF V) : QF V :=
  relCI Ψ fun φ => relCI Χ fun θ => ident φ θ
/-- `[(ιA)(ΦA)] . f(ιA)(ΦA)`, A a relation of a class to an individual: ✱21·072 with A for R. -/
@[reducible] def descCI {a b : Ty} (Φ G : ((V a → QF V) → V b → QF V) → QF V) : QF V :=
  ex (τ := Ty.pred2 (Ty.pred1 a) b) fun θ =>
    QF.and (.all (τ := Ty.pred2 (Ty.pred1 a) b) fun χ => iff (Φ (relCIApp χ)) (relCIEq (relCIApp χ) (relCIApp θ)))
      (G (relCIApp θ))
/-- `E!(ιA)(ΦA)`: the analogue of ✱14·02, as `exists1Rel` is for relations between individuals. -/
@[reducible] def exists1CI {a b : Ty} (Φ : ((V a → QF V) → V b → QF V) → QF V) : QF V :=
  ex (τ := Ty.pred2 (Ty.pred1 a) b) fun θ =>
    .all (τ := Ty.pred2 (Ty.pred1 a) b) fun χ => iff (Φ (relCIApp χ)) (relCIEq (relCIApp χ) (relCIApp θ))
end QF

variable {V : Ty → Type} {S : Sys V} {a b c d : Ty}

/-! ## Extensionality -/

/-- An equivalence of two extensional expressions of a class is extensional (✱4·86, `qimpIffIffCongr`). -/
theorem clsExt_iff {F G : (V a → QF V) → QF V} (hF : ClsExt S F) (hG : ClsExt S G) :
    ClsExt S fun α => iff (F α) (G α) :=
  fun ψ χ => qimpIffIffCongr (hF ψ χ) (hG ψ χ)

/-- (x) . F(x, α) is extensional in α when each F(x, α) is (✱10·11·21, ✱10·271). -/
theorem clsExt_all {τ : Ty} {F : V τ → (V a → QF V) → QF V} (h : ∀ x, ClsExt S (F x)) :
    ClsExt S fun α => .all fun x => F x α :=
  fun ψ χ => qsyl (q10_11_21 fun x => h x ψ χ) (q10_271 _ _)

/-- (x) . F(x, R) is extensional in R when each F(x, R) is (✱10·11·21, ✱10·271). -/
theorem relExt_all {τ : Ty} {F : V τ → (V a → V b → QF V) → QF V} (h : ∀ x, RelExt S (F x)) :
    RelExt S fun R => .all fun x => F x R :=
  fun ψ χ => qsyl (q10_11_21 fun x => h x ψ χ) (q10_271 _ _)

/-! ## ✱21·3 for a relation with any two arguments -/

/-- ✱21·3, `P{ÂB̂Ψ(A, B)}Q . ≡ . Ψ(P, Q)`, for arguments A and B of any kinds. `p₁` and `p₂` give the argument that an
    apparent variable stands for (φ!ẑ for a class, φ!(x̂, ŷ) for a relation, the variable itself for an individual),
    and `el f P Q` is f(P, Q) with both arguments eliminated. The steps are those of ✱21·3's hint, as `q21_3` takes
    them: ✱10·43 at P and Q (`hat`, which is ✱11·1 at them, and ✱5·32) under (∃φ) by ✱10·11·281; ✱10·35 with p second
    (✱4·3); and the analogue of ✱12·11 (`hred`), the asserted factor dropped by ✱3·27 and ✱3·2. -/
theorem qmixed21_3 {τ₁ τ₂ : Ty} {A B : Type} (p₁ : V τ₁ → A) (p₂ : V τ₂ → B)
    (el : (V τ₁ → V τ₂ → QF V) → A → B → QF V) (Ψ : A → B → QF V) (P : A) (Q : B)
    (hat : ∀ φ : V (Ty.pred2 τ₁ τ₂),
      QThm S (imp (all2 fun χ θ => iff (Ψ (p₁ χ) (p₂ θ)) (el (fun χ θ => .app2 φ χ θ) (p₁ χ) (p₂ θ)))
        (iff (Ψ P Q) (el (fun χ θ => .app2 φ χ θ) P Q))))
    (hred : QThm S (ex (τ := Ty.pred2 τ₁ τ₂) fun φ =>
      all2 fun χ θ => iff (Ψ (p₁ χ) (p₂ θ)) (el (fun χ θ => .app2 φ χ θ) (p₁ χ) (p₂ θ)))) :
    QThm S (iff (ex (τ := Ty.pred2 τ₁ τ₂) fun φ =>
        QF.and (all2 fun χ θ => iff (Ψ (p₁ χ) (p₂ θ)) (el (fun χ θ => .app2 φ χ θ) (p₁ χ) (p₂ θ)))
          (el (fun χ θ => .app2 φ χ θ) P Q)) (Ψ P Q)) :=
  qiffTrans (q10_11_281 fun φ => qiffSymm (QThm.mp (hat φ) (qiffMp (QL.t5_32 _ _ _))))  -- [✱10·43]
    (qiffTrans (qex_and_perm _ (Ψ P Q))                                           -- [✱10·35]
      (qand_true_left hred))                                                      -- [✱12·11]

/-- The analogue of ✱12·11 for an expression Ψ(A, B): from the analogue for a generic f(A, B) (✱20·701 and the
    numbers after it, `h`), and Ψ(A, B) written as such an f at apparent arguments (`hgen`), under (A, B) and
    (∃φ) (✱10·11·27·28). -/
theorem qmixedRed {τ₁ τ₂ : Ty} {F Ψ : V τ₁ → V τ₂ → QF V} {g : V (Ty.pred2 τ₁ τ₂) → V τ₁ → V τ₂ → QF V}
    (h : QThm S (ex (τ := Ty.pred2 τ₁ τ₂) fun φ => fiff2 F (g φ))) (hgen : ∀ χ θ, QThm S (iff (Ψ χ θ) (F χ θ))) :
    QThm S (ex (τ := Ty.pred2 τ₁ τ₂) fun φ => fiff2 Ψ (g φ)) :=
  QThm.mp h (q10_11_28 fun _ => q10_11_27 fun χ => q10_11_27 fun θ =>
    qsyl (QThm.mp (hgen χ θ) (QL.t3_2 _ _)) (QL.t4_22 _ _ _))

/-- ✱21·3 for a class and an individual: `⊢ : α{α̂ŷΨ(α, y)}y . ≡ . Ψ(α, y)`, α real and Ψ(α, y) extensional in α. The
    analogue of ✱12·11 is ✱20·701. -/
theorem qrelCI21_3 [Reducibility S] (Ψ : (V a → QF V) → V b → QF V) (hΨ : ∀ y, ClsExt S fun α => Ψ α y)
    (α : V a → QF V) (y : V b) : QThm S (iff (relCIHolds α Ψ y) (Ψ α y)) :=
  qmixed21_3 pf (fun y => y) (fun f α y => cls α fun χ => f χ y) Ψ α y
    (fun φ => qsyl
      (qclsAllAtExt (fun α => .all fun y => iff (Ψ α y) (relCIApp φ α y))
        (clsExt_all fun y => clsExt_iff (hΨ y) (clsExt_cls _)) α)
      (q10_1 (fun y => iff (Ψ α y) (relCIApp φ α y)) y))
    (qmixedRed (q20_701 fun χ y => Ψ (pf χ) y) fun χ y => qclsGen (fun α => Ψ α y) (hΨ y) χ)

/-- ✱21·3 for a class and a relation: `⊢ : α{α̂R̂Ψ(α, R)}R . ≡ . Ψ(α, R)`, Ψ(α, R) extensional in α and in R. The
    analogue of ✱12·11 is ✱21·705. -/
theorem qrelCR21_3 [Reducibility S] (Ψ : (V c → QF V) → (V a → V b → QF V) → QF V)
    (h1 : ∀ R, ClsExt S fun α => Ψ α R) (h2 : ∀ α, RelExt S fun R => Ψ α R)
    (α : V c → QF V) (R : V a → V b → QF V) : QThm S (iff (relCRHolds α Ψ R) (Ψ α R)) :=
  qmixed21_3 pf pf2 (fun f α R => cls α fun χ => rel R fun θ => f χ θ) Ψ α R
    (fun φ => qsyl
      (qclsAllAtExt (fun α => relAll fun R => iff (Ψ α R) (relCRApp φ α R))
        (clsExt_all fun θ => clsExt_iff (h1 (pf2 θ)) (clsExt_cls _)) α)
      (qrelAllAtExt (fun R => iff (Ψ α R) (relCRApp φ α R))
        (relExt_iff (h2 α) (relExpr_ext (.ex fun _ => .and (.const _) (.rel fun _ => .const _)))) R))
    (qmixedRed (q21_705 fun χ θ => Ψ (pf χ) (pf2 θ)) fun χ θ =>
      qiffTrans (qclsGen (fun α => Ψ α (pf2 θ)) (h1 _) χ)
        (q10_11_281 fun χ' => qandCongrR _ (qrelGen (fun R => Ψ (pf χ') R) (h2 _) θ)))

/-- ✱21·702 with the arguments of g! in the order of those of f, (x, R): `⊢ : (∃g) : f(x, R) . ≡_{x,R} . g!(x, R)`.
    ✱12·11 for f(x, R), and ✱21·111's lines (`qelim1_2`, for the second argument: the order of the variables is
    changed by ✱11·2 before and after). -/
theorem qrelIRRed [Reducibility S] (f : V c → V (Ty.pred2 a b) → QF V) :
    QThm S (ex (τ := Ty.pred2 c (Ty.pred2 a b)) fun g =>
      fiff2 (fun x φ => rel (pf2 φ) fun χ => f x χ) (fun x φ => rel (pf2 φ) fun χ => .app2 g x χ)) :=
  QThm.mp (q12_11 f) (q10_11_28 fun g =>
    qsyl (qiffMp (q11_2 _)) (qsyl
      (qelim1_2 (fun χ φ => fiff2 (pf2 χ) (pf2 φ)) (fun χ x => f x χ) fun χ x => .app2 g x χ)
      (qiffMp (q11_2 _))))

/-- ✱21·3 for an individual and a relation: `⊢ : x{x̂R̂Ψ(x, R)}R . ≡ . Ψ(x, R)`, Ψ(x, R) extensional in R. The
    analogue of ✱12·11 is ✱21·702 (`qrelIRRed`). -/
theorem qrelIR21_3 [Reducibility S] (Ψ : V c → (V a → V b → QF V) → QF V) (hΨ : ∀ x, RelExt S fun R => Ψ x R)
    (x : V c) (R : V a → V b → QF V) : QThm S (iff (relIRHolds x Ψ R) (Ψ x R)) :=
  qmixed21_3 (fun x => x) pf2 (fun f x R => rel R fun θ => f x θ) Ψ x R
    (fun φ => qsyl (q10_1 (fun x => relAll fun R => iff (Ψ x R) (relIRApp φ x R)) x)
      (qrelAllAtExt (fun R => iff (Ψ x R) (relIRApp φ x R)) (relExt_iff (hΨ x) (relExt_rel _)) R))
    (qmixedRed (qrelIRRed fun x θ => Ψ x (pf2 θ)) fun x θ => qrelGen (fun R => Ψ x R) (hΨ x) θ)

/-- ✱21·3 for two classes: `⊢ : α{α̂β̂Ψ(α, β)}β . ≡ . Ψ(α, β)`, Ψ(α, β) extensional in α and in β. The analogue of
    ✱12·11 is ✱20·703. -/
theorem qrelCC21_3 [Reducibility S] (Ψ : (V a → QF V) → (V b → QF V) → QF V)
    (h1 : ∀ β, ClsExt S fun α => Ψ α β) (h2 : ∀ α, ClsExt S fun β => Ψ α β)
    (α : V a → QF V) (β : V b → QF V) : QThm S (iff (relCCHolds α Ψ β) (Ψ α β)) :=
  qmixed21_3 pf pf (fun f α β => cls α fun χ => cls β fun θ => f χ θ) Ψ α β
    (fun φ => qsyl
      (qclsAllAtExt (fun α => clsAll fun β => iff (Ψ α β) (relCCApp φ α β))
        (clsExt_all fun θ => clsExt_iff (h1 (pf θ)) (clsExt_cls _)) α)
      (qclsAllAtExt (fun β => iff (Ψ α β) (relCCApp φ α β))
        (clsExt_iff (h2 α) (clsExpr_ext (.ex fun _ => .and (.const _) (.cls fun _ => .const _)))) β))
    (qmixedRed (q20_703 fun χ θ => Ψ (pf χ) (pf θ)) fun χ θ =>
      qiffTrans (qclsGen (fun α => Ψ α (pf θ)) (h1 _) χ)
        (q10_11_281 fun χ' => qandCongrR _ (qclsGen (fun β => Ψ (pf χ') β) (h2 _) θ)))

/-! ## Descriptions of classes: ✱20·57, ✱30·3 and ✱30·4 -/

/-- ✱20·57 for an extensional expression G: `⊢ :. φ = (ια)(Fα) . ⊃ : Gφ . ≡ . G{(ια)(Fα)}`, the description having the
    larger scope: ✱20·57's lines (PM/Star20.lean), with ✱20·54's argument for G (`qcls54`, with ✱20·18 for G,
    `qcls20_18`) in place of ✱20·54, as `qrel21_57` is for relations. -/
theorem qcls20_57 [Reducibility S] (φ : V a → QF V) (F G : (V a → QF V) → QF V) (hG : ClsExt S G) :
    QThm S (imp (descCls F fun γ => clsEq φ γ) (iff (G φ) (descCls F G))) :=
  let A : QF V := clsAll fun α => iff (F α) (clsEq α φ)
  have h1 : QThm S (imp (descCls F fun γ => clsEq φ γ) A) := qiffMp (qdescClsEq F φ)  -- ✱14·1 . ✱20·54
  have h3 : QThm S (imp A (iff (descCls F G)
      (clsEx fun β => QF.and (clsAll fun α => iff (clsEq α φ) (clsEq α β)) (G β)))) :=
    qsyl (q10_11_21 fun θ =>
        qsyl (q10_11_27 fun θ' => QL.t4_86 (F (pf θ')) (clsEq (pf θ') φ) (clsEq (pf θ') (pf θ)))
          (qsyl (q10_271 _ _) (QL.t4_36 _ _ (G (pf θ)))))
      (q10_281 _ _)                                                               -- ✱14·1
  have h4 : QThm S (iff (clsEx fun β => QF.and (clsAll fun α => iff (clsEq α φ) (clsEq α β)) (G β)) (G φ)) :=
    qiffTrans (q10_11_281 fun θ => qandCongrL (G (pf θ))
        (qiffTrans (q20_25 φ (pf θ)) (q20_21 φ (pf θ))))                          -- ✱13·183
      (qcls54 G φ fun θ => qcls20_18 G hG (pf θ) φ)                               -- ✱20·54
  qsyl h1 (qimpIffSymm (qimpIffTransR h3 h4))

/-- ✱30·3 for a description of a class: `⊢ :. α = (ιβ)(Φβ) . ≡ : Φβ . ≡_β . β = α`, α real. With β R y for Φβ this is
    α = R'y . ≡ : β R y . ≡_β . β = α. It is `qdescClsEq` (PM/Star20.lean: ✱14·1 and ✱20·54, for ✱14·202). -/
theorem qcls30_3 [Reducibility S] (Φ : (V a → QF V) → QF V) (α : V a → QF V) :
    QThm S (iff (descCls Φ fun γ => clsEq α γ) (clsAll fun β => iff (Φ β) (clsEq β α))) :=
  qdescClsEq Φ α

/-- ✱30·4 for a description of a class: `⊢ :. E!(ιβ)(Φβ) . ⊃ : α = (ιβ)(Φβ) . ≡ . Φα`, α real, Φβ extensional:
    the lines of `qrel30_4` (PM/Star31.lean), which are not ✱14·241's, with ✱20·25 for ✱13·183 and
    `qclsAllAtExt` for ✱10·1 at α. -/
theorem qcls30_4 [Reducibility S] (Φ : (V a → QF V) → QF V) (hΦ : ClsExt S Φ) (α : V a → QF V) :
    QThm S (imp (exists1Cls Φ) (iff (descCls Φ fun γ => clsEq α γ) (Φ α))) :=
  QThm.mp (q10_11 fun θ =>
    let H : QF V := clsAll fun β => iff (Φ β) (clsEq β (pf θ))
    calc descCls Φ (fun γ => clsEq α γ)
        ≡ clsAll (fun β => iff (Φ β) (clsEq β α)) := qdescClsEq Φ α
      _ ≡[H] clsAll (fun β => iff (clsEq β (pf θ)) (clsEq β α)) :=
          qsyl (q10_11_27 fun θ' => QL.t4_86 (Φ (pf θ')) (clsEq (pf θ') (pf θ)) (clsEq (pf θ') α)) (q10_271 _ _)
      _ ≡ clsEq (pf θ) α := q20_25 (pf θ) α
      _ ≡ clsEq α (pf θ) := q20_21 _ _
      _ ≡[H] Φ α :=
          qimpIffSymm (qclsAllAtExt (fun β => iff (Φ β) (clsEq β (pf θ)))
            (clsExt_iff hΦ (clsExt_cls _)) α)) (qiffMp (q10_23 _ _))

/-! ## An incomplete symbol X eliminated as ✱21·08 eliminates one

  As read here, ✱21·08 has the same form whatever X = ÂB̂ψ(A, B) relates: f{X} is (∃φ) : X ≍ φ! : f{φ!}, where X
  ≍ Y is the formal equivalence of the defining expressions and φ! stands for the relation (or, with ✱21·082,
  the class) that a predicative φ determines. The proofs below of ✱21's propositions about f{X}, X = Y and
  (ιX)(ΦX) take two things from the kind of symbol: that ≍ is reflexive, symmetrical and transitive (`Equiv`:
  ✱4·2, ✱10·32, ✱10·301 or ✱11·371), and that X ≍ φ! for some φ (the analogue of ✱12·11, or of ✱12·1 for a symbol
  with one argument, the premises `hX` and `hY`). `p φ` is the symbol of φ!, and `q X Y` is X ≍ Y. An apparent X is
  some `p φ` (✱21·07).-/
namespace Sym
variable {τ : Ty} {E : Type}

/-- f{X}: ✱21·08. -/
@[reducible] def el (p : V τ → E) (q : E → E → QF V) (X : E) (f : V τ → QF V) : QF V :=
  ex fun φ => QF.and (q X (p φ)) (f φ)
/-- X = Y: ✱13·01 at the type of φ!, the symbol written first with the larger scope. -/
@[reducible] def eq (p : V τ → E) (q : E → E → QF V) (X Y : E) : QF V :=
  el p q X fun φ => el p q Y fun θ => ident φ θ
/-- [(ιX)(ΦX)] . G(ιX)(ΦX): ✱21·072. -/
@[reducible] def desc (p : V τ → E) (q : E → E → QF V) (Φ G : E → QF V) : QF V :=
  ex fun θ => QF.and (.all fun χ => iff (Φ (p χ)) (eq p q (p χ) (p θ))) (G (p θ))
/-- E!(ιX)(ΦX): ✱14·02. -/
@[reducible] def exists1 (p : V τ → E) (q : E → E → QF V) (Φ : E → QF V) : QF V :=
  ex fun θ => .all fun χ => iff (Φ (p χ)) (eq p q (p χ) (p θ))

/-- ≍ is reflexive, symmetrical and transitive: `⊢ . X ≍ X`, `⊢ : X ≍ Y . ⊃ . Y ≍ X`, `⊢ : X ≍ Y . Y ≍ Z . ⊃ . X
    ≍ Z`. -/
def Equiv (S : Sys V) (q : E → E → QF V) : Prop :=
  (∀ X, QThm S (q X X)) ∧ (∀ X Y, QThm S (imp (q X Y) (q Y X))) ∧
    ∀ X Y Z, QThm S (imp (QF.and (q X Y) (q Y Z)) (q X Z))
/-- The reflexivity of ≍. -/
theorem Equiv.refl {q : E → E → QF V} (hq : Equiv S q) (X : E) : QThm S (q X X) := hq.1 X
/-- The symmetry of ≍. -/
theorem Equiv.symm {q : E → E → QF V} (hq : Equiv S q) (X Y : E) : QThm S (imp (q X Y) (q Y X)) := hq.2.1 X Y
/-- The transitivity of ≍. -/
theorem Equiv.trans {q : E → E → QF V} (hq : Equiv S q) (X Y Z : E) :
    QThm S (imp (QF.and (q X Y) (q Y Z)) (q X Z)) := hq.2.2 X Y Z

/-- G is extensional: `⊢ : X ≍ Y . ⊃ : GX . ≡ . GY` (as `ClsExt`, `RelExt`). -/
def Ext (S : Sys V) (q : E → E → QF V) (G : E → QF V) : Prop :=
  ∀ X Y, QThm S (imp (q X Y) (iff (G X) (G Y)))

variable {p : V τ → E} {q : E → E → QF V}

/-- X ≍ Y . ⊃ : X ≍ Z . ≡ . Y ≍ Z (transitivity with Exp, ✱3·3, and Comp, ✱3·43). -/
theorem congrL (hq : Equiv S q) (X Y Z : E) : QThm S (imp (q X Y) (iff (q X Z) (q Y Z))) :=
  qcomp (qsyl (hq.symm X Y) (QThm.mp (hq.trans Y X Z) (QL.t3_3 _ _ _))) (QThm.mp (hq.trans X Y Z) (QL.t3_3 _ _ _))

/-- ✱21·11: a generic f{X} is extensional [✱4·86·36 . ✱10·281]. -/
theorem ext_el (hq : Equiv S q) (f : V τ → QF V) : Ext S q fun X => el p q X f :=
  fun X Y => qsyl (q10_11_21 fun φ => qsyl (congrL hq X Y (p φ)) (QL.t4_36 _ _ (f φ))) (q10_281 _ _)

/-- (∃x) . F(x, X) is extensional when each F(x, X) is (✱10·11·21, ✱10·281). -/
theorem ext_ex {σ : Ty} {F : V σ → E → QF V} (h : ∀ x, Ext S q (F x)) : Ext S q fun X => QF.ex fun x => F x X :=
  fun X Y => qsyl (q10_11_21 fun x => h x X Y) (q10_281 _ _)

/-- r . F(X) is extensional when F(X) is (✱4·36 with ✱4·3). -/
theorem ext_andR {F : E → QF V} (r : QF V) (h : Ext S q F) : Ext S q fun X => QF.and r (F X) :=
  fun X Y => qsyl (h X Y) (qandCongrRImp _ _ _)

/-- An equivalence of extensional expressions is extensional (✱4·86). -/
theorem ext_iff {F G : E → QF V} (hF : Ext S q F) (hG : Ext S q G) : Ext S q fun X => iff (F X) (G X) :=
  fun X Y => qimpIffIffCongr (hF X Y) (hG X Y)

/-- X = Y is extensional in X. -/
theorem ext_eqL (hq : Equiv S q) (Y : E) : Ext S q fun X => eq p q X Y := ext_el hq _
/-- X = Y is extensional in Y. -/
theorem ext_eqR (hq : Equiv S q) (X : E) : Ext S q fun Y => eq p q X Y :=
  ext_ex fun _ => ext_andR _ (ext_el hq _)

/-- ✱21·14 `X = Y . ⊃ . X ≍ Y`: ✱13·195 as in ✱20·14 (the factors commuted, φ = θ turned by ✱13·16), and the
    transitivity of ≍; ✱10·11·23. -/
theorem s21_14 [Reducibility S] (hq : Equiv S q) (X Y : E) : QThm S (imp (eq p q X Y) (q X Y)) :=
  have j : ∀ φ, QThm S (iff (el p q Y fun θ => ident φ θ) (q Y (p φ))) := fun φ =>
    qiffTrans (q10_11_281 fun θ =>
        qiffTrans (QL.t4_3 (q Y (p θ)) (ident φ θ)) (QThm.mp (q13_16 φ θ) (QL.t4_36 _ _ _)))
      (q13_195 (fun θ => q Y (p θ)) φ)
  QThm.mp (q10_11 fun φ => qsyl (qandR (qsyl (qiffMp (j φ)) (hq.symm _ _))) (hq.trans X (p φ) Y))
    (qiffMp (q10_23 _ _))

/-- ✱21·13 `X ≍ Y . ⊃ . X = Y`, given X ≍ φ! for some φ: then Y ≍ φ!, and ✱13·15 and ✱10·24 give the second
    elimination (as in ✱21·13). -/
theorem s21_13 (hq : Equiv S q) {X : E} (hX : QThm S (ex fun φ => q X (p φ))) (Y : E) :
    QThm S (imp (q X Y) (eq p q X Y)) :=
  have h : ∀ φ, QThm S (imp (q X (p φ)) (imp (q X Y) (QF.and (q X (p φ)) (el p q Y fun θ => ident φ θ)))) := fun φ =>
    have k : QThm S (imp (QF.and (q X (p φ)) (q X Y)) (q Y (p φ))) :=
      qsyl (QThm.mp (qandI (hq.symm X (p φ)) (QL.t2_08 (q X Y))) (QL.t3_47 _ _ _ _))
        (qsyl (hq.trans (p φ) X Y) (hq.symm _ _))
    have l : QThm S (imp (q Y (p φ)) (el p q Y fun θ => ident φ θ)) :=
      qsyl (QThm.mp (q13_15 φ) (QThm.mp (QL.t3_2 _ _) (QL.t2_04 _ _ _)))
        (q10_24 (fun θ => QF.and (q Y (p θ)) (ident φ θ)) φ)
    QThm.mp (qcomp (QL.t3_26 _ _) (qsyl k l)) (QL.t3_3 _ _ _)
  QThm.mp hX (QThm.mp (q10_11 fun φ => qsyl (h φ)
    (QThm.mp (q10_24 (fun φ => QF.and (q X (p φ)) (el p q Y fun θ => ident φ θ)) φ) (QL.t2_05 _ _ _)))
    (qiffMp (q10_23 _ _)))

/-- φ! ≍ some θ!: itself (✱10·24). -/
theorem red_p (hq : Equiv S q) (φ : V τ) : QThm S (ex fun θ => q (p φ) (p θ)) :=
  QThm.mp (hq.refl (p φ)) (q10_24 (fun θ => q (p φ) (p θ)) φ)

/-- ✱21·15 `X ≍ Y . ≡ . X = Y` [✱21·13·14]. -/
theorem s21_15 [Reducibility S] (hq : Equiv S q) {X : E} (hX : QThm S (ex fun φ => q X (p φ))) (Y : E) :
    QThm S (iff (q X Y) (eq p q X Y)) :=
  qiffI (s21_13 hq hX Y) (s21_14 hq X Y)

/-- ✱21·2 `X = X` [✱21·15 . ✱4·2]. -/
theorem s21_2 (hq : Equiv S q) {X : E} (hX : QThm S (ex fun φ => q X (p φ))) : QThm S (eq p q X X) :=
  QThm.mp (hq.refl X) (s21_13 hq hX X)

/-- Half of ✱21·21 [✱21·15 . ✱10·32]: `X = Y . ⊃ . Y = X`. -/
theorem s21_21 [Reducibility S] (hq : Equiv S q) (X : E) {Y : E} (hY : QThm S (ex fun φ => q Y (p φ))) :
    QThm S (imp (eq p q X Y) (eq p q Y X)) :=
  qsyl (s21_14 hq X Y) (qsyl (hq.symm _ _) (s21_13 hq hY X))

/-- ✱21·21 `X = Y . ≡ . Y = X`. -/
theorem s21_21_iff [Reducibility S] (hq : Equiv S q) {X Y : E} (hX : QThm S (ex fun φ => q X (p φ)))
    (hY : QThm S (ex fun φ => q Y (p φ))) : QThm S (iff (eq p q X Y) (eq p q Y X)) :=
  qiffI (s21_21 hq X hY) (s21_21 hq Y hX)

/-- ✱21·18 for an extensional expression G: `X = Y . ⊃ : GX . ≡ . GY` [✱21·11·15]. -/
theorem s21_18 [Reducibility S] (hq : Equiv S q) {G : E → QF V} (hG : Ext S q G) (X Y : E) :
    QThm S (imp (eq p q X Y) (iff (G X) (G Y))) :=
  qsyl (s21_14 hq X Y) (hG X Y)

/-- The analogue of ✱10·1 at a real X (`qrelAllAtExt`): `(φ) . G(φ!) . ⊃ . GX`. -/
theorem allAt {G : E → QF V} (hG : Ext S q G) (hq : Equiv S q) {X : E} (hX : QThm S (ex fun φ => q X (p φ))) :
    QThm S (imp (.all fun φ => G (p φ)) (G X)) :=
  QThm.mp hX (QThm.mp (q10_11 fun φ => qsyl (qsyl (hq.symm _ _) (qsyl (hG (p φ) X) (QL.t3_26 _ _)))
    (QThm.mp (q10_1 (fun φ => G (p φ)) φ) (QL.t2_06 _ _ _))) (qiffMp (q10_23 _ _)))

/-- `qrelGen`: an extensional expression of φ! is f{φ!} for the context f(χ!) = G(χ!). -/
theorem gen (hq : Equiv S q) {G : E → QF V} (hG : Ext S q G) (θ : V τ) :
    QThm S (iff (G (p θ)) (el p q (p θ) fun χ => G (p χ))) :=
  qiffI (qsyl (QThm.mp (hq.refl (p θ)) (QL.t3_2 _ _)) (q10_24 (fun χ => QF.and (q (p θ) (p χ)) (G (p χ))) θ))
    (QThm.mp (q10_11 fun χ => QThm.mp (qsyl (hG (p θ) (p χ)) (QL.t3_27 _ _)) (QL.t3_31 _ _ _))
      (qiffMp (q10_23 _ _)))

/-- ✱21·54 for an extensional expression G: `(∃φ) . φ! = X . G(φ!) . ≡ . GX`. -/
theorem s21_54 [Reducibility S] (hq : Equiv S q) {G : E → QF V} (hG : Ext S q G) {X : E}
    (hX : QThm S (ex fun φ => q X (p φ))) :
    QThm S (iff (ex fun φ => QF.and (eq p q (p φ) X) (G (p φ))) (G X)) :=
  qiffI (QThm.mp (q10_11 fun φ => QThm.mp (qsyl (s21_18 hq hG (p φ) X) (QL.t3_26 _ _)) (QL.t3_31 _ _ _))
      (qiffMp (q10_23 _ _)))
    (QThm.mp hX (QThm.mp (q10_11 fun φ =>
      have k1 : QThm S (imp (q X (p φ)) (imp (G X) (eq p q (p φ) X))) :=
        qsyl (qsyl (hq.symm _ _) (s21_13 hq (red_p hq φ) X)) (QL.t2_02 _ _)
      have k2 : QThm S (imp (q X (p φ)) (imp (G X) (G (p φ)))) := qsyl (hG X (p φ)) (QL.t3_26 _ _)
      qsyl (qsyl (qcomp k1 k2) (QL.t3_43 _ _ _))
        (QThm.mp (q10_24 (fun φ => QF.and (eq p q (p φ) X) (G (p φ))) φ) (QL.t2_05 _ _ _))) (qiffMp (q10_23 _ _))))

/-- The analogue of ✱13·183: `Z = X . ≡_Z . Z = Y : ≡ . X = Y`, as `qrel183`. -/
theorem s183 [Reducibility S] (hq : Equiv S q) {X : E} (hX : QThm S (ex fun φ => q X (p φ))) (Y : E) :
    QThm S (iff (.all fun φ => iff (eq p q (p φ) X) (eq p q (p φ) Y)) (eq p q X Y)) :=
  qiffI (qsyl (allAt (G := fun Z => iff (eq p q Z X) (eq p q Z Y)) (ext_iff (ext_eqL hq X) (ext_eqL hq Y)) hq hX)
      (qsyl (QL.t3_26 _ _) (QThm.mp (s21_2 hq hX) (QL.t2_27 _ _))))
    (q10_11_21 fun φ => s21_18 hq (ext_eqR hq (p φ)) X Y)

/-- `[(ιX)(ΦX)] . X = (ιX)(ΦX) . ≡ : ΦZ . ≡_Z . Z = X`, the description with the larger scope: ✱21·072 and ✱21·54's
    argument, as `qdescRelEq`. -/
theorem descEq [Reducibility S] (hq : Equiv S q) (Φ : E → QF V) {X : E} (hX : QThm S (ex fun φ => q X (p φ))) :
    QThm S (iff (desc p q Φ fun T => eq p q X T) (.all fun χ => iff (Φ (p χ)) (eq p q (p χ) X))) :=
  have hG : Ext S q fun T => .all fun χ => iff (Φ (p χ)) (eq p q (p χ) T) := fun X Y =>
    qsyl (q10_11_21 fun χ => qsyl (ext_eqR hq (p χ) X Y) (qiffCongrRImp _ _ _)) (q10_271 _ _)
  qiffTrans (q10_11_281 fun θ => qiffTrans (QL.t4_3 _ (eq p q X (p θ)))
      (qandCongrL _ (s21_21_iff hq hX (red_p hq θ))))
    (s21_54 hq hG hX)

/-- ✱14·21 for (ιX)(ΦX) (✱10·5, ✱3·26). -/
theorem descE (Φ G : E → QF V) : QThm S (imp (desc p q Φ G) (exists1 p q Φ)) :=
  qsyl (q10_5 (fun θ => .all fun χ => iff (Φ (p χ)) (eq p q (p χ) (p θ))) fun θ => G (p θ)) (QL.t3_26 _ _)

/-- ✱21·57 for an extensional expression G: `X = (ιX)(ΦX) . ⊃ : GX . ≡ . G{(ιX)(ΦX)}`, as `qrel21_57`. -/
theorem s21_57 [Reducibility S] (hq : Equiv S q) (Φ : E → QF V) {G : E → QF V} (hG : Ext S q G) {X : E}
    (hX : QThm S (ex fun φ => q X (p φ))) :
    QThm S (imp (desc p q Φ fun T => eq p q X T) (iff (G X) (desc p q Φ G))) :=
  let A : QF V := .all fun χ => iff (Φ (p χ)) (eq p q (p χ) X)
  have h3 : QThm S (imp A (iff (desc p q Φ G)
      (ex fun θ => QF.and (.all fun χ => iff (eq p q (p χ) X) (eq p q (p χ) (p θ))) (G (p θ))))) :=
    qsyl (q10_11_21 fun θ =>
        qsyl (q10_11_27 fun χ => QL.t4_86 (Φ (p χ)) (eq p q (p χ) X) (eq p q (p χ) (p θ)))
          (qsyl (q10_271 _ _) (QL.t4_36 _ _ (G (p θ)))))
      (q10_281 _ _)                                                               -- ✱14·1
  have h4 : QThm S (iff (ex fun θ => QF.and (.all fun χ => iff (eq p q (p χ) X) (eq p q (p χ) (p θ))) (G (p θ)))
      (G X)) :=
    qiffTrans (q10_11_281 fun θ => qandCongrL (G (p θ))
        (qiffTrans (s183 hq hX (p θ)) (s21_21_iff hq hX (red_p hq θ))))            -- ✱13·183
      (s21_54 hq hG hX)                                                           -- ✱21·54
  qsyl (qiffMp (descEq hq Φ hX)) (qimpIffSymm (qimpIffTransR h3 h4))

/-- ✱30·4: `E!(ιX)(ΦX) . ⊃ : X = (ιX)(ΦX) . ≡ . ΦX`, ΦX extensional, as `qrel30_4`. -/
theorem s30_4 [Reducibility S] (hq : Equiv S q) {Φ : E → QF V} (hΦ : Ext S q Φ) {X : E}
    (hX : QThm S (ex fun φ => q X (p φ))) :
    QThm S (imp (exists1 p q Φ) (iff (desc p q Φ fun T => eq p q X T) (Φ X))) :=
  QThm.mp (q10_11 fun θ =>
    let H : QF V := .all fun χ => iff (Φ (p χ)) (eq p q (p χ) (p θ))
    calc desc p q Φ (fun T => eq p q X T)
        ≡ .all (fun χ => iff (Φ (p χ)) (eq p q (p χ) X)) := descEq hq Φ hX
      _ ≡[H] .all (fun χ => iff (eq p q (p χ) (p θ)) (eq p q (p χ) X)) :=
          qsyl (q10_11_27 fun χ => QL.t4_86 (Φ (p χ)) (eq p q (p χ) (p θ)) (eq p q (p χ) X)) (q10_271 _ _)
      _ ≡ eq p q (p θ) X := s183 hq (red_p hq θ) X
      _ ≡ eq p q X (p θ) := s21_21_iff hq (red_p hq θ) hX
      _ ≡[H] Φ X :=
          qimpIffSymm (allAt (G := fun Z => iff (Φ Z) (eq p q Z (p θ))) (ext_iff hΦ (ext_eqL hq (p θ))) hq hX))
    (qiffMp (q10_23 _ _))

/-- What f{X} says of X itself: `f{X} . ⊃ . (∃φ) . X ≍ φ!` (✱21·08; ✱10·5, ✱3·26, as `descE`). -/
theorem red_el (X : E) (f : V τ → QF V) : QThm S (imp (el p q X f) (ex fun φ => q X (p φ))) :=
  qsyl (q10_5 (fun φ => q X (p φ)) f) (QL.t3_26 _ _)

/-- The same for an X that stands in the scope of a description, or of another symbol eliminated first: from
    `⊢ : Gφ . ⊃ . (∃θ) . X ≍ θ!` for every φ, `⊢ : (∃φ) . r φ . Gφ . ⊃ . (∃θ) . X ≍ θ!` (✱3·27, ✱10·11·23). -/
theorem red_ex {σ : Ty} (X : E) (r G : V σ → QF V) (h : ∀ x, QThm S (imp (G x) (ex fun φ => q X (p φ)))) :
    QThm S (imp (QF.ex fun x => QF.and (r x) (G x)) (ex fun φ => q X (p φ))) :=
  QThm.mp (q10_11 fun x => qsyl (QL.t3_27 _ _) (h x)) (qiffMp (q10_23 _ _))

/-- From an apparent X to a real one, with no premise about X: if FX and GX are extensional, each gives X ≍ φ! for
    some φ, and `⊢ : F(φ!) . ≡ . G(φ!)` for every φ, then `⊢ : FX . ≡ . GX`. Under (∃φ) . X ≍ φ! the equivalence
    passes from φ! to X (`ext_iff`, ✱2·27, ✱10·11·23); FX and GX each give (∃φ) . X ≍ φ! (`qiffOfUnder`). -/
theorem iff_of_apparent {F G : E → QF V} (hF : Ext S q F) (hG : Ext S q G) {X : E}
    (h : ∀ φ, QThm S (iff (F (p φ)) (G (p φ)))) (hFX : QThm S (imp (F X) (ex fun φ => q X (p φ))))
    (hGX : QThm S (imp (G X) (ex fun φ => q X (p φ)))) : QThm S (iff (F X) (G X)) :=
  qiffOfUnder (QThm.mp (q10_11 fun φ => qsyl (ext_iff hF hG X (p φ))
      (qsyl (QL.t3_27 _ _) (QThm.mp (h φ) (QL.t2_27 _ _)))) (qiffMp (q10_23 _ _))) hFX hGX

/-- ≍ for symbols with two arguments: formal equivalence over both (✱4·2 with ✱11·11, ✱10·32 under (x), ✱11·371). -/
theorem equiv_fiff2 {σ₁ σ₂ : Ty} (u : E → V σ₁ → V σ₂ → QF V) : Equiv S fun X Y => fiff2 (u X) (u Y) :=
  ⟨fun X => q11_11 fun x y => QL.t4_2 (u X x y), fun X Y => qiffMp (qfiff2Symm (u X) (u Y)),
    fun X Y Z => q11_371 (u X) (u Y) (u Z)⟩

/-- ≍ for symbols with one argument (✱4·2 with ✱10·11, ✱10·32, ✱10·301). -/
theorem equiv_fiff {σ : Ty} (u : E → V σ → QF V) : Equiv S fun X Y => fiff (u X) (u Y) :=
  ⟨fun X => q10_11 fun x => QL.t4_2 (u X x), fun X Y => qiffMp (q10_32 (u X) (u Y)),
    fun X Y Z => q10_301 (u X) (u Y) (u Z)⟩
end Sym

/-! ## Relations of a class to an individual -/

/-- X ≍ Y for relations of a class to an individual: `Ψ(α, y) . ≡_{α,y} . Χ(α, y)`. -/
@[reducible] def QF.relCIEquiv (Ψ Χ : (V a → QF V) → V b → QF V) : QF V :=
  clsAll fun α => .all fun y => iff (Ψ α y) (Χ α y)

/-- Its reflexivity, symmetry and transitivity (`Sym.equiv_fiff2`). -/
theorem relCIEquiv_equiv : Sym.Equiv S (QF.relCIEquiv (V := V) (a := a) (b := b)) :=
  Sym.equiv_fiff2 fun (Ψ : (V a → QF V) → V b → QF V) χ y => Ψ (pf χ) y

/-! Checks: the definitions above are those of `Sym` at `relCIApp` and `relCIEquiv`. -/
theorem check_relCI (Ψ : (V a → QF V) → V b → QF V) (f : V (Ty.pred2 (Ty.pred1 a) b) → QF V) :
    relCI Ψ f = Sym.el relCIApp relCIEquiv Ψ f := rfl
theorem check_relCIEq (Ψ Χ : (V a → QF V) → V b → QF V) : relCIEq Ψ Χ = Sym.eq relCIApp relCIEquiv Ψ Χ := rfl
theorem check_descCI (Φ G : ((V a → QF V) → V b → QF V) → QF V) :
    descCI Φ G = Sym.desc relCIApp relCIEquiv Φ G := rfl
theorem check_exists1CI (Φ : ((V a → QF V) → V b → QF V) → QF V) :
    exists1CI Φ = Sym.exists1 relCIApp relCIEquiv Φ := rfl

/-- GA is extensional in A, a relation of a class to an individual: `⊢ :. Ψ(α, y) . ≡_{α,y} . Χ(α, y) : ⊃ : GΨ .
    ≡ . GΧ`. -/
def RelCIExt (S : Sys V) (G : ((V a → QF V) → V b → QF V) → QF V) : Prop := Sym.Ext S relCIEquiv G

/-- ✱12·11 for Ψ(α, y), extensional in α: `⊢ : (∃φ) : Ψ(α, y) . ≡_{α,y} . φ!(α, y)` (✱20·701). -/
theorem qrelCIRed [Reducibility S] {Ψ : (V a → QF V) → V b → QF V} (hΨ : ∀ y, ClsExt S fun α => Ψ α y) :
    QThm S (ex (τ := Ty.pred2 (Ty.pred1 a) b) fun φ => relCIEquiv Ψ (relCIApp φ)) :=
  qmixedRed (q20_701 fun χ y => Ψ (pf χ) y) fun χ y => qclsGen (fun α => Ψ α y) (hΨ y) χ

/-- ✱21·43 for relations of a class to an individual: `⊢ :. A = B . ≡ : αAy . ≡_{α,y} . αBy` [✱21·15·3], A and B
    extensional in α. -/
theorem qrelCI21_43 [Reducibility S] {A B : (V a → QF V) → V b → QF V} (hA : ∀ y, ClsExt S fun α => A α y)
    (hB : ∀ y, ClsExt S fun α => B α y) :
    QThm S (iff (relCIEq A B) (clsAll fun α => .all fun y => iff (relCIHolds α A y) (relCIHolds α B y))) :=
  qiffTrans (qiffSymm (Sym.s21_15 relCIEquiv_equiv (qrelCIRed hA) B))              -- ✱21·15
    (q10_11_271 fun θ => q10_11_271 fun y =>
      qiffIffCongr (qiffSymm (qrelCI21_3 A hA (pf θ) y)) (qiffSymm (qrelCI21_3 B hB (pf θ) y)))  -- ✱21·3

/-! ## A relation of a class to an individual beside a relation -/

/-- ✱21·3 for a relation A of a class to an individual and a relation R: `⊢ : A{ÂR̂Ψ(A, R)}R . ≡ . Ψ(A, R)`, A real and
    extensional in its class (`hA`), Ψ(A, R) extensional in A and in R. The analogue of ✱12·11 is ✱20·703's proof
    (`qelim2`) with ✱12·11. -/
theorem qrelAR21_3 [Reducibility S] (Ψ : ((V c → QF V) → V d → QF V) → (V a → V b → QF V) → QF V)
    (h1 : ∀ R, RelCIExt S fun A => Ψ A R) (h2 : ∀ A, RelExt S fun R => Ψ A R)
    {A : (V c → QF V) → V d → QF V} (hA : ∀ y, ClsExt S fun α => A α y) (R : V a → V b → QF V) :
    QThm S (iff (relARHolds A Ψ R) (Ψ A R)) :=
  qmixed21_3 relCIApp pf2 (fun f A R => relCI A fun χ => rel R fun θ => f χ θ) Ψ A R
    (fun φ => qsyl
      (Sym.allAt (G := fun A => relAll fun R => iff (Ψ A R) (relARApp φ A R))
        (fun X Y => qsyl (q10_11_21 fun θ =>
          Sym.ext_iff (h1 (pf2 θ)) (Sym.ext_el relCIEquiv_equiv fun χ => rel (pf2 θ) fun θ => .app2 φ χ θ) X Y)
          (q10_271 _ _)) relCIEquiv_equiv (qrelCIRed hA))
      (qrelAllAtExt (fun R => iff (Ψ A R) (relARApp φ A R))
        (relExt_iff (h2 A) (relExpr_ext (.ex fun _ => .and (.const _) (.rel fun _ => .const _)))) R))
    (qmixedRed (QThm.mp (q12_11 fun χ θ => Ψ (relCIApp χ) (pf2 θ)) (q10_11_28 fun g =>
        qelim2 (fun χ φ => relCIEquiv (relCIApp φ) (relCIApp χ)) (fun θ ψ => fiff2 (pf2 θ) (pf2 ψ))
          (fun χ θ => Ψ (relCIApp χ) (pf2 θ)) fun χ θ => .app2 g χ θ)) fun χ θ =>
      qiffTrans (Sym.gen relCIEquiv_equiv (h1 (pf2 θ)) χ)
        (q10_11_281 fun χ' => qandCongrR _ (qrelGen (fun R => Ψ (relCIApp χ') R) (h2 _) θ)))

end PM

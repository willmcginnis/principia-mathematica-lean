import PM.Star71
import PM.KindReferents
/- ✱30 to ✱35: PM's propositions as another AI model put them in Lean, not of the maker of the one that wrote the library.
README.md in this folder says from what it worked, what of ours it saw, and what was changed in its text. The numbered propositions
are definitions of propositions here. Their proofs are not supplied. -/

namespace PM
open QF
open Arg (Sym)

variable {V : Ty → Type} {k l m n : Arg}

/- *30·01 `Rʻy = (℩x)(xRy) Df` -/
@[reducible] def b30_01 (R : Sym V (.rel k l)) (y : Sym V l) : Sym V k → QF V :=
  fun x => symHolds x R y

/- *30·01 `Rʻy = (℩x)(xRy) . ≡ . (℩x)(xRy) = (℩x)(xRy)` -/
def b30_01_eq : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (iff
      (symDesc (R ʻₖ y) fun u => symDesc (fun (x : Sym V k) => symHolds x R y) fun v => u =ₖ v)
      (symDesc (fun (x : Sym V k) => symHolds x R y) fun u =>
        symDesc (fun (x : Sym V k) => symHolds x R y) fun v => u =ₖ v))

/- *30·01 `(℩x)(xRy) = (℩x)(xRy) . ⊃ . E!(℩x)(xRy)` -/
def b30_01_only : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp
      (symDesc (fun (x : Sym V k) => symHolds x R y) fun u =>
        symDesc (fun (x : Sym V k) => symHolds x R y) fun v => u =ₖ v)
      (symE (fun (x : Sym V k) => symHolds x R y)))

/- *30·01 `∼E!Rʻy . ⊃ . ∼{[Rʻy] . φ(Rʻy)}` -/
def b30_01_fail : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (φ : Sym V k → QF V),
    QThm S (imp (QF.neg (symE (R ʻₖ y))) (QF.neg (symDesc (R ʻₖ y) φ)))

/- *30·02 `RʻSʻy = Rʻ(Sʻy) Df` -/
@[reducible] def b30_02 (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (y : Sym V m) : Sym V k → QF V :=
  fun x => symDesc (T ʻₖ y) fun z => symHolds x R z

/- *30·1 `⊢ : [Rʻy] . f(Rʻy) . ≡ . [(℩x)(xRy)] . f(℩x)(xRy)` -/
def b30_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (f : Sym V k → QF V),
    QThm S (iff (symDesc (R ʻₖ y) f) (symDesc (fun (x : Sym V k) => symHolds x R y) f))

/- *30·11 `⊢ :. [Rʻy] . f(Rʻy) . ≡ : (∃ b) : xRy . ≡_{x} . x = b : fb` -/
def b30_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (f : Sym V k → QF V),
    QThm S (iff (symDesc (R ʻₖ y) f)
      (symEx fun (b : Sym V k) =>
        QF.and (symAll fun (x : Sym V k) => iff (symHolds x R y) (x =ₖ b)) (f b)))

/- *30·12 `⊢ :: ∃!Rʻy . ⊃ :. [Rʻy] . p ∨ χ(Rʻy) . ≡ : p . ∨ . [Rʻy] . χ(Rʻy)` -/
def b30_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (p : QF V) (χ : Sym V k → QF V),
    QThm S (imp (symE (R ʻₖ y))
      (iff (symDesc (R ʻₖ y) fun u => QF.or p (χ u)) (QF.or p (symDesc (R ʻₖ y) χ))))

/- *30·12 `⊢ :: ∃!Rʻy . ⊃ :. [Rʻy] . p ∨ χ(Rʻy) . ≡ : p . ∨ . [Rʻy] . χ(Rʻy)` -/
def b30_12_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (y : Sym V l) (p : QF V)
    (χ : Sym V (.cls k) → QF V),
    QThm S (imp (symDesc (R ʻₖ y) fun u => ∃!ₖ u)
      (iff (symDesc (R ʻₖ y) fun u => QF.or p (χ u)) (QF.or p (symDesc (R ʻₖ y) χ))))

/- *30·13 `⊢ :: ∃!Rʻy . ⊃ :. [Rʻy] . ∼χ(Rʻy) . ≡ . ∼{[Rʻy] . χ(Rʻy)}` -/
def b30_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l)
    {χ : Sym V k → QF V} (hχ : Kind.Ext S (Arg.el k) χ),
    QThm S (imp (symE (R ʻₖ y))
      (iff (symDesc (R ʻₖ y) fun u => QF.neg (χ u)) (QF.neg (symDesc (R ʻₖ y) χ))))

/- *30·13 `⊢ :: ∃!Rʻy . ⊃ :. [Rʻy] . ∼χ(Rʻy) . ≡ . ∼{[Rʻy] . χ(Rʻy)}` -/
def b30_13_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (y : Sym V l)
    {χ : Sym V (.cls k) → QF V} (hχ : Kind.Ext S (Arg.el (.cls k)) χ),
    QThm S (imp (symDesc (R ʻₖ y) fun u => ∃!ₖ u)
      (iff (symDesc (R ʻₖ y) fun u => QF.neg (χ u)) (QF.neg (symDesc (R ʻₖ y) χ))))

/- *30·14 `⊢ :: ∃!Rʻy . ⊃ :. [Rʻy] . p ⊃ χ(Rʻy) . ≡ : p . ⊃ . [Rʻy] . χ(Rʻy)` -/
def b30_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (p : QF V) (χ : Sym V k → QF V),
    QThm S (imp (symE (R ʻₖ y))
      (iff (symDesc (R ʻₖ y) fun u => imp p (χ u)) (imp p (symDesc (R ʻₖ y) χ))))

/- *30·14 `⊢ :: ∃!Rʻy . ⊃ :. [Rʻy] . p ⊃ χ(Rʻy) . ≡ : p . ⊃ . [Rʻy] . χ(Rʻy)` -/
def b30_14_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (y : Sym V l) (p : QF V)
    (χ : Sym V (.cls k) → QF V),
    QThm S (imp (symDesc (R ʻₖ y) fun u => ∃!ₖ u)
      (iff (symDesc (R ʻₖ y) fun u => imp p (χ u)) (imp p (symDesc (R ʻₖ y) χ))))

/- *30·141 `⊢ :: ∃!Rʻy . ⊃ :. [Rʻy] . χ(Rʻy) ⊃ p . ≡ : [Rʻy] . χ(Rʻy) . ⊃ . p` -/
def b30_141 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (p : QF V)
    {χ : Sym V k → QF V} (hχ : Kind.Ext S (Arg.el k) χ),
    QThm S (imp (symE (R ʻₖ y))
      (iff (symDesc (R ʻₖ y) fun u => imp (χ u) p) (imp (symDesc (R ʻₖ y) χ) p)))

/- *30·141 `⊢ :: ∃!Rʻy . ⊃ :. [Rʻy] . χ(Rʻy) ⊃ p . ≡ : [Rʻy] . χ(Rʻy) . ⊃ . p` -/
def b30_141_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (y : Sym V l) (p : QF V)
    {χ : Sym V (.cls k) → QF V} (hχ : Kind.Ext S (Arg.el (.cls k)) χ),
    QThm S (imp (symDesc (R ʻₖ y) fun u => ∃!ₖ u)
      (iff (symDesc (R ʻₖ y) fun u => imp (χ u) p) (imp (symDesc (R ʻₖ y) χ) p)))

/- *30·142 `⊢ :: ∃!Rʻy . ⊃ :. [Rʻy] . p ≡ χ(Rʻy) . ≡ : p . ≡ . [Rʻy] . χ(Rʻy)` -/
def b30_142 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (p : QF V)
    {χ : Sym V k → QF V} (hχ : Kind.Ext S (Arg.el k) χ),
    QThm S (imp (symE (R ʻₖ y))
      (iff (symDesc (R ʻₖ y) fun u => iff p (χ u)) (iff p (symDesc (R ʻₖ y) χ))))

/- *30·142 `⊢ :: ∃!Rʻy . ⊃ :. [Rʻy] . p ≡ χ(Rʻy) . ≡ : p . ≡ . [Rʻy] . χ(Rʻy)` -/
def b30_142_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (y : Sym V l) (p : QF V)
    {χ : Sym V (.cls k) → QF V} (hχ : Kind.Ext S (Arg.el (.cls k)) χ),
    QThm S (imp (symDesc (R ʻₖ y) fun u => ∃!ₖ u)
      (iff (symDesc (R ʻₖ y) fun u => iff p (χ u)) (iff p (symDesc (R ʻₖ y) χ))))

/- *30·15 `⊢ :. p : [Rʻy] . χ(Rʻy) : ≡ : [Rʻy] . p . χ(Rʻy)` -/
def b30_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (p : QF V) (χ : Sym V k → QF V),
    QThm S (iff (QF.and p (symDesc (R ʻₖ y) χ)) (symDesc (R ʻₖ y) fun u => QF.and p (χ u)))

/- *30·16 `⊢ : [Rʻy] . f(Rʻy,Sʻz) . ≡ . [Sʻz] . f(Rʻy,Sʻz)` -/
def b30_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n)) (y : Sym V l) (z : Sym V n)
    (f : Sym V k → Sym V m → QF V),
    QThm S (iff
      (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ z) fun v => f u v)
      (symDesc (T ʻₖ z) fun v => symDesc (R ʻₖ y) fun u => f u v))

/- *30·17 `⊢ :. [Rʻy] . f(Rʻy,Sʻz) . ≡ : (∃ b,c) : xRy . ≡_{x} . x = b : xSz . ≡_{x} . x = c : f(b,c)` -/
def b30_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n)) (y : Sym V l) (z : Sym V n)
    (f : Sym V k → Sym V m → QF V),
    QThm S (iff
      (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ z) fun v => f u v)
      (symEx fun (b : Sym V k) =>
        symEx fun (c : Sym V m) =>
          QF.and
            (QF.and
              (symAll fun (x : Sym V k) => iff (symHolds x R y) (x =ₖ b))
              (symAll fun (x : Sym V m) => iff (symHolds x T z) (x =ₖ c)))
            (f b c)))

/- *30·18 `⊢ :. ∃!Rʻy : (z) . φ z : ⊃ . φ(Rʻy)` -/
def b30_18 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (φ : Sym V k → QF V),
    QThm S (imp (QF.and (symE (R ʻₖ y)) (symAll fun (z : Sym V k) => φ z)) (symDesc (R ʻₖ y) φ))

/- *30·18 `⊢ :. ∃!Rʻy : (z) . φ z : ⊃ . φ(Rʻy)` -/
def b30_18_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (y : Sym V l)
    (φ : Sym V (.cls k) → QF V),
    QThm S (imp
      (QF.and (symDesc (R ʻₖ y) fun u => ∃!ₖ u) (symAll fun (z : Sym V (.cls k)) => φ z))
      (symDesc (R ʻₖ y) φ))

/- *30·19 `⊢ :. Rʻy = b . ⊃ : ψ(Rʻy) . ≡ . ψ b` -/
def b30_19 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (b : Sym V k)
    {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ),
    QThm S (imp (symDesc (R ʻₖ y) fun u => u =ₖ b) (iff (symDesc (R ʻₖ y) ψ) (ψ b)))

/- *30·2 `⊢ :. E!Rʻy . ≡ : (∃ b) : xRy . ≡_{x} . x = b` -/
def b30_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (iff (symE (R ʻₖ y))
      (symEx fun (b : Sym V k) => symAll fun (x : Sym V k) => iff (symHolds x R y) (x =ₖ b)))

/- *30·21 `⊢ :: E!Rʻy . ≡ :. (∃ x) . xRy : xRy . zRy . ⊃_{x,z} . x = z` -/
def b30_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (iff (symE (R ʻₖ y))
      (QF.and (symEx fun (x : Sym V k) => symHolds x R y)
        (symAll fun (x : Sym V k) =>
          symAll fun (z : Sym V k) => imp (QF.and (symHolds x R y) (symHolds z R y)) (x =ₖ z))))

/- *30·22 `⊢ : E!Rʻy . ≡ . Rʻy = (℩x)(xRy)` -/
def b30_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (iff (symE (R ʻₖ y))
      (symDesc (R ʻₖ y) fun u => symDesc (fun (x : Sym V k) => symHolds x R y) fun v => u =ₖ v))

/- *30·22 `we do not necessarily have Rʻy = (℩x)(xRy)` -/
def b30_22_may_fail : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symEx fun (R : Sym V (.rel k l)) =>
      symEx fun (y : Sym V l) =>
        QF.neg (symDesc (R ʻₖ y) fun u => symDesc (fun (x : Sym V k) => symHolds x R y) fun v => u =ₖ v))

/- *30·22 `Rʻy = (℩x)(xRy) . ⊃ . E!Rʻy` -/
def b30_22_only : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp
      (symDesc (R ʻₖ y) fun u => symDesc (fun (x : Sym V k) => symHolds x R y) fun v => u =ₖ v)
      (symE (R ʻₖ y)))

/- *30·3 `⊢ :. x = Rʻy . ≡ : zRy . ≡_{z} . z = x` -/
def b30_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l)
    {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (iff (symDesc (R ʻₖ y) fun u => x =ₖ u)
      (symAll fun (z : Sym V k) => iff (symHolds z R y) (z =ₖ x)))

/- *30·31 `⊢ :. x = Rʻy . ≡ : xRy : zRy . ⊃_{z} . z = x` -/
def b30_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (x : Sym V k),
    QThm S (iff (symDesc (R ʻₖ y) fun u => x =ₖ u)
      (QF.and (symHolds x R y) (symAll fun (z : Sym V k) => imp (symHolds z R y) (z =ₖ x))))

/- *30·32 `⊢ : E!Rʻy . ≡ . (Rʻy)Ry` -/
def b30_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (iff (symE (R ʻₖ y)) (symDesc (R ʻₖ y) fun u => symHolds u R y))

/- *30·33 `⊢ :: E!Rʻy . ⊃ :. ψ(Rʻy) : ≡ : (∃ x) . xRy . ψ x : ≡ : xRy . ⊃_{x} . ψ x` -/
def b30_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l)
    {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ),
    QThm S (imp (symE (R ʻₖ y))
      (QF.and
        (iff (symDesc (R ʻₖ y) ψ) (symEx fun (x : Sym V k) => QF.and (symHolds x R y) (ψ x)))
        (iff
          (symEx fun (x : Sym V k) => QF.and (symHolds x R y) (ψ x))
          (symAll fun (x : Sym V k) => imp (symHolds x R y) (ψ x)))))

/- *30·34 `⊢ :. xRy . ≡_{x} . xSy : ⊃ : E!Rʻy . ≡ . E!Sʻy` -/
def b30_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp
      (symAll fun (x : Sym V k) => iff (symHolds x R y) (symHolds x T y))
      (iff (symE (R ʻₖ y)) (symE (T ʻₖ y))))

/- *30·341 `⊢ :. xRy . ≡_{x} . xSy : ⊃ : E!Rʻy . ≡ . Rʻy = Sʻy` -/
def b30_341 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp
      (symAll fun (x : Sym V k) => iff (symHolds x R y) (symHolds x T y))
      (iff (symE (R ʻₖ y)) (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v)))

/- *30·35 `⊢ :. R = S . ⊃ : E!Rʻy . ≡ . E!Sʻy` -/
def b30_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp (R =ₖ T) (iff (symE (R ʻₖ y)) (symE (T ʻₖ y))))

/- *30·36 `⊢ : E!Rʻy . R = S . ⊃ . Rʻy = Sʻy` -/
def b30_36 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp (QF.and (symE (R ʻₖ y)) (R =ₖ T))
      (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v))

/- *30·37 `⊢ : E!Rʻy . y = z . ⊃ . Rʻy = Rʻz` -/
def b30_37 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (z : Sym V l),
    QThm S (imp (QF.and (symE (R ʻₖ y)) (y =ₖ z))
      (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v))

/- *30·37 `⊢ : E!Rʻz . y = z . ⊃ . Rʻy = Rʻz` -/
def b30_37_z : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (z : Sym V l),
    QThm S (imp (QF.and (symE (R ʻₖ z)) (y =ₖ z))
      (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v))

/- *30·37 `one or other of them is essential` -/
def b30_37_needed : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symEx fun (R : Sym V (.rel k l)) =>
      symEx fun (y : Sym V l) =>
        symEx fun (z : Sym V l) =>
          QF.neg (imp (y =ₖ z) (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v)))

/- *30·37 `⊢ : Rʻy = Rʻz . ⊃ . E!Rʻy . E!Rʻz` -/
def b30_37_exists : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (z : Sym V l),
    QThm S (imp
      (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v)
      (QF.and (symE (R ʻₖ y)) (symE (R ʻₖ z))))

/- *30·37 `⊢ :. y = z . ⊃ : E!Rʻy . ≡ . E!Rʻz` -/
def b30_37_iff : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (z : Sym V l),
    QThm S (imp (y =ₖ z) (iff (symE (R ʻₖ y)) (symE (R ʻₖ z))))

/- *30·37 `if Sʻw does not exist, both sides of the implication become false` -/
def b30_37_fail : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (y : Sym V l)
    (w : Sym V m),
    QThm S (imp (QF.neg (symE (T ʻₖ w)))
      (QF.and
        (QF.neg (QF.and (symE (R ʻₖ y)) (symDesc (T ʻₖ w) fun u => y =ₖ u)))
        (QF.neg (symDesc (R ʻₖ y) fun u => symDesc (symFnVia R (fun t => t) (T ʻₖ w)) fun v => u =ₖ v))))

/- *30·37 `⊢ : ∃!Rʻy . y = Sʻw . ⊃ . Rʻy = RʻSʻw` -/
def b30_37_one : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (y : Sym V l)
    (w : Sym V m),
    QThm S (imp
      (QF.and (symE (R ʻₖ y)) (symDesc (T ʻₖ w) fun u => y =ₖ u))
      (symDesc (R ʻₖ y) fun u => symDesc (symFnVia R (fun t => t) (T ʻₖ w)) fun v => u =ₖ v))

/- *30·37 `⊢ : ∃!Rʻy . y = Sʻw . ⊃ . Rʻy = RʻSʻw` -/
def b30_37_one_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (T : Sym V (.rel l m))
    (y : Sym V l) (w : Sym V m),
    QThm S (imp
      (QF.and (symDesc (R ʻₖ y) fun u => ∃!ₖ u) (symDesc (T ʻₖ w) fun u => y =ₖ u))
      (symDesc (R ʻₖ y) fun u => symDesc (symFnVia R (fun t => t) (T ʻₖ w)) fun v => u =ₖ v))

/- *30·37 `⊢ : ∃ x!RʻTʻv . Tʻv = Sʻw . ⊃ . RʻTʻv = RʻSʻw` -/
def b30_37_two : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (U : Sym V (.rel l n))
    (v : Sym V n) (w : Sym V m),
    QThm S (imp
      (QF.and (symE (symFnVia R (fun t => t) (U ʻₖ v))) (symDesc (U ʻₖ v) fun a => symDesc (T ʻₖ w) fun b => a =ₖ b))
      (symDesc (symFnVia R (fun t => t) (U ʻₖ v)) fun a =>
        symDesc (symFnVia R (fun t => t) (T ʻₖ w)) fun b => a =ₖ b))

/- *30·37 `⊢ : ∃ x!RʻTʻv . Tʻv = Sʻw . ⊃ . RʻTʻv = RʻSʻw` -/
@[reducible] def b30_37_two_printed : String :=
  "⊢ : ∃ x!RʻTʻv . Tʻv = Sʻw . ⊃ . RʻTʻv = RʻSʻw"

/- *30·4 `⊢ :. E!Rʻy . ⊃ : a = Rʻy . ≡ . aRy` -/
def b30_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (a : Sym V k),
    QThm S (imp (symE (R ʻₖ y)) (iff (symDesc (R ʻₖ y) fun u => a =ₖ u) (symHolds a R y)))

/- *30·4 `(y) . E!Rʻy . ⊃ : (y) : a = Rʻy . ≡ . aRy` -/
def b30_4_all : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (a : Sym V k),
    QThm S (imp (symAll fun (y : Sym V l) => symE (R ʻₖ y))
      (symAll fun (y : Sym V l) => iff (symDesc (R ʻₖ y) fun u => a =ₖ u) (symHolds a R y)))

/- *30·41 `⊢ :. (y) . Rʻy = Sʻy . ≡ : (y) . E!Rʻy : R = S` -/
def b30_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)),
    QThm S (iff
      (symAll fun (y : Sym V l) => symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v)
      (QF.and (symAll fun (y : Sym V l) => symE (R ʻₖ y)) (R =ₖ T)))

/- *30·41 `(y) . Rʻy = Sʻy . ⊃ . (y) . E!Sʻy` -/
def b30_41_also : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)),
    QThm S (imp
      (symAll fun (y : Sym V l) => symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v)
      (symAll fun (y : Sym V l) => symE (T ʻₖ y)))

/- *30·42 `⊢ :. (y) . E!Rʻy . ⊃ : (y) . Rʻy = Sʻy . ≡ . R = S` -/
def b30_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)),
    QThm S (imp (symAll fun (y : Sym V l) => symE (R ʻₖ y))
      (iff
        (symAll fun (y : Sym V l) => symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v)
        (R =ₖ T)))

/- *30·5 `⊢ : E!PʻQʻz . ⊃ . E!Qʻz` -/
def b30_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (z : Sym V m),
    QThm S (imp (symE (symFnVia P (fun t => t) (Q ʻₖ z))) (symE (Q ʻₖ z)))

/- *30·501 `⊢ : φ(PʻQʻz) . ≡ . (∃ b,c) . c = Qʻz . b = Pʻc . φ b` -/
def b30_501 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (z : Sym V m)
    (φ : Sym V k → QF V),
    QThm S (iff (symDesc (symFnVia P (fun t => t) (Q ʻₖ z)) φ)
      (symEx fun (b : Sym V k) =>
        symEx fun (c : Sym V l) =>
          QF.and (QF.and (symDesc (Q ʻₖ z) fun u => c =ₖ u) (symDesc (P ʻₖ c) fun u => b =ₖ u)) (φ b)))

/- *30·51 `⊢ : b = PʻQʻz . ≡ . (∃ c) . b = Pʻc . c = Qʻz` -/
def b30_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (z : Sym V m) (b : Sym V k),
    QThm S (iff
      (symDesc (symFnVia P (fun t => t) (Q ʻₖ z)) fun u => b =ₖ u)
      (symEx fun (c : Sym V l) =>
        QF.and (symDesc (P ʻₖ c) fun u => b =ₖ u) (symDesc (Q ʻₖ z) fun u => c =ₖ u)))

/- *30·52 `⊢ : E!PʻQʻz . ≡ . (∃ b,c) . b = Pʻc . c = Qʻz` -/
def b30_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (z : Sym V m),
    QThm S (iff (symE (symFnVia P (fun t => t) (Q ʻₖ z)))
      (symEx fun (b : Sym V k) =>
        symEx fun (c : Sym V l) =>
          QF.and (symDesc (P ʻₖ c) fun u => b =ₖ u) (symDesc (Q ʻₖ z) fun u => c =ₖ u)))

/- *31·01 `Cnv = Q̂P̂{xQy . ≡_{x,y} . yPx} Df` -/
@[reducible] def b31_01 : Sym V (.rel (.rel l k) (.rel k l)) :=
  fun Q P => symAll fun x => symAll fun y => iff (symHolds x Q y) (symHolds y P x)

/- *31·02 `P̆ = x̂ŷ(yPx) Df` -/
@[reducible] def b31_02 (P : Sym V (.rel k l)) : Sym V (.rel l k) :=
  fun x y => symHolds y P x

/- *31·02 `The converse of identity is identity` -/
def b31_02_id : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symConv ((fun x y => x =ₖ y) : Sym V (.rel k k)) =ₖ ((fun x y => x =ₖ y) : Sym V (.rel k k)))

/- *31·02 `The converse of diversity is diversity` -/
def b31_02_div : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symConv ((fun x y => x ≠ₖ y) : Sym V (.rel k k)) =ₖ ((fun x y => x ≠ₖ y) : Sym V (.rel k k)))

/- *31·1 `⊢ :. Q Cnv P . ≡ : xQy . ≡_{x,y} . yPx` -/
def b31_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {Q : Sym V (.rel l k)} (hQ : QThm S (symGiven Q)),
    QThm S (iff (symHolds Q 𝐂𝐧𝐯ₖ P)
      (symAll fun (x : Sym V l) => symAll fun (y : Sym V k) => iff (symHolds x Q y) (symHolds y P x)))

/- *31·101 `⊢ : Q Cnv P . R Cnv P . ⊃ . Q = R` -/
def b31_101 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l k)) (R : Sym V (.rel l k)),
    QThm S (imp (QF.and (symHolds Q 𝐂𝐧𝐯ₖ P) (symHolds R 𝐂𝐧𝐯ₖ P)) (Q =ₖ R))

/- *31·11 `⊢ : xP̆y . ≡ . yPx` -/
def b31_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (x : Sym V l) (y : Sym V k),
    QThm S (iff (symHolds x P̆ₖ y) (symHolds y P x))

/- *31·111 `⊢ . P̆Cnv P` -/
def b31_111 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symHolds P̆ₖ 𝐂𝐧𝐯ₖ P)

/- *31·12 `⊢ . P̆ = CnvʻP` -/
def b31_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ P) fun u => P̆ₖ =ₖ u)

/- *31·13 `⊢ . E!CnvʻP` -/
def b31_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symE (𝐂𝐧𝐯ₖ ʻₖ P))

/- *31·13 `(P) . E!CnvʻP` -/
def b31_13_all : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symAll fun (P : Sym V (.rel k l)) => symE (𝐂𝐧𝐯ₖ ʻₖ P))

/- *31·131 `⊢ : x(CnvʻP)y . ≡ . yPx` -/
def b31_131 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (x : Sym V l) (y : Sym V k),
    QThm S (iff (symDesc (𝐂𝐧𝐯ₖ ʻₖ P) fun u => symHolds x u y) (symHolds y P x))

/- *31·132 `⊢ : Q Cnv P . ≡ . Q = CnvʻP . ≡ . Q = P̆` -/
def b31_132 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (Q : Sym V (.rel l k)),
    QThm S (QF.and
      (iff (symHolds Q 𝐂𝐧𝐯ₖ P) (symDesc (𝐂𝐧𝐯ₖ ʻₖ P) fun u => Q =ₖ u))
      (iff (symDesc (𝐂𝐧𝐯ₖ ʻₖ P) fun u => Q =ₖ u) (Q =ₖ P̆ₖ)))

/- *31·14 `⊢ . Cnvʻ(P ∩̇ Q) = CnvʻP ∩̇ CnvʻQ` -/
def b31_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (P ∩̇ₖ Q)) fun a =>
      symDesc (𝐂𝐧𝐯ₖ ʻₖ P) fun u => symDesc (𝐂𝐧𝐯ₖ ʻₖ Q) fun v => a =ₖ u ∩̇ₖ v)

/- *31·15 `⊢ . Cnvʻ(P ⊍ Q) = CnvʻP ⊍ CnvʻQ` -/
def b31_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (P ⊍ₖ Q)) fun a =>
      symDesc (𝐂𝐧𝐯ₖ ʻₖ P) fun u => symDesc (𝐂𝐧𝐯ₖ ʻₖ Q) fun v => a =ₖ u ⊍ₖ v)

/- *31·16 `⊢ . Cnvʻ-̇P = -̇(CnvʻP)` -/
def b31_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ ∸ₖP) fun u => symDesc (𝐂𝐧𝐯ₖ ʻₖ P) fun v => u =ₖ ∸ₖv)

/- *31·17 `⊢ :. y = P̆ʻx . ≡ : xPz . ≡_{z} . z = y` -/
def b31_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (x : Sym V k)
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (iff (symDesc (P̆ₖ ʻₖ x) fun u => y =ₖ u)
      (symAll fun (z : Sym V l) => iff (symHolds x P z) (z =ₖ y)))

/- *31·18 `⊢ :. E!P̆ʻx . ≡ : (∃ y) : xPz . ≡_{z} . z = y` -/
def b31_18 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (x : Sym V k),
    QThm S (iff (symE (P̆ₖ ʻₖ x))
      (symEx fun (y : Sym V l) => symAll fun (z : Sym V l) => iff (symHolds x P z) (z =ₖ y)))

/- *31·21 `⊢ . CnvʻΛ̇ = Λ̇` -/
def b31_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun u => u =ₖ Λ̇ₖ)

/- *31·22 `⊢ . CnvʻV̇ = V̇` -/
def b31_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (𝐕̇ₖ : Sym V (.rel k l))) fun u => u =ₖ 𝐕̇ₖ)

/- *31·23 `⊢ : P̆ = V̇ . ≡ . P = V̇` -/
def b31_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)),
    QThm S (iff (P̆ₖ =ₖ 𝐕̇ₖ) (P =ₖ 𝐕̇ₖ))

/- *31·24 `⊢ : P̆ = Λ̇ . ≡ . P = Λ̇` -/
def b31_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (iff (P̆ₖ =ₖ Λ̇ₖ) (P =ₖ Λ̇ₖ))

/- *31·32 `⊢ : P = Q . ≡ . P̆ = Q̆` -/
def b31_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)),
    QThm S (iff (P =ₖ Q) (P̆ₖ =ₖ Q̆ₖ))

/- *31·33 `⊢ . CnvʻCnvʻP = P` -/
def b31_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symDesc (symFnVia 𝐂𝐧𝐯ₖ (fun t => t) (𝐂𝐧𝐯ₖ ʻₖ P)) fun u => u =ₖ P)

/- *31·34 `⊢ : P = Q̆ . ≡ . Q = P̆` -/
def b31_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {Q : Sym V (.rel l k)} (hQ : QThm S (symGiven Q)),
    QThm S (iff (P =ₖ Q̆ₖ) (Q =ₖ P̆ₖ))

/- *31·4 `⊢ : P ⪽ Q . ≡ . P̆ ⪽ Q̆` -/
def b31_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)),
    QThm S (iff (P ⪽ₖ Q) (P̆ₖ ⪽ₖ Q̆ₖ))

/- *31·41 `⊢ : P ⪽ Q̆ . ≡ . P̆ ⪽ Q` -/
def b31_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l k)),
    QThm S (iff (P ⪽ₖ Q̆ₖ) (P̆ₖ ⪽ₖ Q))

/- *31·5 `⊢ : ∃̇!P . ≡ . ∃̇!P̆` -/
def b31_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)),
    QThm S (iff (∃̇!ₖ P) (∃̇!ₖ P̆ₖ))

/- *31·51 `⊢ : (P) . fP̆ . ≡ . (P) . fP` -/
def b31_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {f : Sym V (.rel l k) → QF V} (hf : Kind.Ext S (Arg.el (.rel l k)) f),
    QThm S (iff (symAll fun (P : Sym V (.rel k l)) => f (P̆ₖ))
      (symAll fun (P : Sym V (.rel l k)) => f P))

/- *31·52 `⊢ : (∃ P) . fP̆ . ≡ . (∃ P) . fP` -/
def b31_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {f : Sym V (.rel l k) → QF V} (hf : Kind.Ext S (Arg.el (.rel l k)) f),
    QThm S (iff (symEx fun (P : Sym V (.rel k l)) => f (P̆ₖ)) (symEx fun (P : Sym V (.rel l k)) => f P))

/- *32·01 `R⃗ = α̂ŷ{α = x̂(x R y)} Df` -/
@[reducible] def b32_01 (R : Sym V (.rel k l)) : Sym V (.rel (.cls k) l) :=
  fun α y => α =ₖ (fun x => symHolds x R y)

/- *32·02 `R⃖ = β̂x̂{β = ŷ(xRy)} Df` -/
@[reducible] def b32_02 (R : Sym V (.rel k l)) : Sym V (.rel (.cls l) k) :=
  fun β x => β =ₖ (fun y => symHolds x R y)

/- *32·03 `sg = ÂR̂(A = R⃗) Df` -/
@[reducible] def b32_03 : Sym V (.rel (.rel (.cls k) l) (.rel k l)) :=
  fun A R => A =ₖ R⃗ₖ

/- *32·04 `gs = ÂR̂(A = R⃖) Df` -/
@[reducible] def b32_04 : Sym V (.rel (.rel (.cls l) k) (.rel k l)) :=
  fun A R => A =ₖ R⃖ₖ

/- *32·04 `When Rʻy exists, R⃗ʻy is the class whose only member is Rʻy` -/
def b32_04_only : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp (symE (R ʻₖ y))
      (symAll fun (x : Sym V k) =>
        iff (symDesc (R⃗ₖ ʻₖ y) fun u => x ∈ₖ u) (symDesc (R ʻₖ y) fun u => x =ₖ u)))

/- *32·1 `⊢ : αR⃗y . ≡ . α = x̂(xRy)` -/
def b32_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {y : Sym V l} (hy : QThm S (symGiven y))
    (α : Sym V (.cls k)),
    QThm S (iff (symHolds α R⃗ₖ y) (α =ₖ (fun (x : Sym V k) => symHolds x R y)))

/- *32·101 `⊢ : βR⃖x . ≡ . β = ŷ(xRy)` -/
def b32_101 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {x : Sym V k} (hx : QThm S (symGiven x))
    (β : Sym V (.cls l)),
    QThm S (iff (symHolds β R⃖ₖ x) (β =ₖ (fun (y : Sym V l) => symHolds x R y)))

/- *32·11 `⊢ . x̂(xRy) = R⃗ʻy` -/
def b32_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (symDesc (R⃗ₖ ʻₖ y) fun u => (fun (x : Sym V k) => symHolds x R y) =ₖ u)

/- *32·111 `⊢ . ŷ(xRy) = R⃖ʻx` -/
def b32_111 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (R⃖ₖ ʻₖ x) fun u => (fun (y : Sym V l) => symHolds x R y) =ₖ u)

/- *32·12 `⊢ . E!R⃗ʻy` -/
def b32_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (symE (R⃗ₖ ʻₖ y))

/- *32·121 `⊢ . E!R⃖ʻx` -/
def b32_121 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symE (R⃖ₖ ʻₖ x))

/- *32·121 `∃!R⃗ʻy is only true if y is a term to which some other term has the relation R` -/
def b32_121_nonempty : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp (symDesc (R⃗ₖ ʻₖ y) fun u => ∃!ₖ u) (symEx fun (x : Sym V k) => symHolds x R y))

/- *32·121 `⊢ : ∃!R⃗ʻy . ⊃ . E!R⃗ʻy` -/
def b32_121_pos : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp (symDesc (R⃗ₖ ʻₖ y) fun u => ∃!ₖ u) (symE (R⃗ₖ ʻₖ y)))

/- *32·121 `⊢ : ∼∃!R⃗ʻy . ⊃ . E!R⃗ʻy` -/
def b32_121_neg : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp (symDesc (R⃗ₖ ʻₖ y) fun u => QF.neg (∃!ₖ u)) (symE (R⃗ₖ ʻₖ y)))

/- *32·13 `⊢ . R⃗ʻy = x̂(xRy)` -/
def b32_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (symDesc (R⃗ₖ ʻₖ y) fun u => u =ₖ (fun (x : Sym V k) => symHolds x R y))

/- *32·131 `⊢ . R⃖ʻx = ŷ(xRy)` -/
def b32_131 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (R⃖ₖ ʻₖ x) fun u => u =ₖ (fun (y : Sym V l) => symHolds x R y))

/- *32·131 `(y) . E!R⃗ʻy` -/
def b32_131_all : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (symAll fun (y : Sym V l) => symE (R⃗ₖ ʻₖ y))

/- *32·131 `(x) . E!R⃖ʻx` -/
def b32_131_all_left : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (symAll fun (x : Sym V k) => symE (R⃖ₖ ʻₖ x))

/- *32·131 `We do not in general have (y) . ∃!R⃗ʻy or (x) . ∃!R⃖ʻx` -/
def b32_131_empty : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symEx fun (R : Sym V (.rel k l)) =>
      QF.and
        (QF.neg (symAll fun (y : Sym V l) => symDesc (R⃗ₖ ʻₖ y) fun u => ∃!ₖ u))
        (QF.neg (symAll fun (x : Sym V k) => symDesc (R⃖ₖ ʻₖ x) fun u => ∃!ₖ u)))

/- *32·131 `∃!R⃗ʻy . ⊃ . E!R⃗ʻy, but the converse implication does not hold in general` -/
def b32_131_converse : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symEx fun (R : Sym V (.rel k l)) =>
      symEx fun (y : Sym V l) => QF.neg (imp (symE (R⃗ₖ ʻₖ y)) (symDesc (R⃗ₖ ʻₖ y) fun u => ∃!ₖ u)))

/- *32·132 `⊢ : αR⃗y . ≡ . α = R⃗ʻy . ≡ . α = x̂(xRy)` -/
def b32_132 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {y : Sym V l} (hy : QThm S (symGiven y))
    (α : Sym V (.cls k)),
    QThm S (QF.and
      (iff (symHolds α R⃗ₖ y) (symDesc (R⃗ₖ ʻₖ y) fun u => α =ₖ u))
      (iff (symDesc (R⃗ₖ ʻₖ y) fun u => α =ₖ u) (α =ₖ (fun (x : Sym V k) => symHolds x R y))))

/- *32·133 `⊢ : βR⃖x . ≡ . β = R⃖ʻx . ≡ . β = ŷ(xRy)` -/
def b32_133 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {x : Sym V k} (hx : QThm S (symGiven x))
    (β : Sym V (.cls l)),
    QThm S (QF.and
      (iff (symHolds β R⃖ₖ x) (symDesc (R⃖ₖ ʻₖ x) fun u => β =ₖ u))
      (iff (symDesc (R⃖ₖ ʻₖ x) fun u => β =ₖ u) (β =ₖ (fun (y : Sym V l) => symHolds x R y))))

/- *32·14 `⊢ : R⃗ = S⃗ . ≡ . R = S` -/
def b32_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (iff (R⃗ₖ =ₖ T⃗ₖ) (R =ₖ T))

/- *32·15 `⊢ : R⃖ = S⃖ . ≡ . R = S` -/
def b32_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (iff (R⃖ₖ =ₖ T⃖ₖ) (R =ₖ T))

/- *32·16 `⊢ : R⃗ = S⃗ . ≡ . R⃖ = S⃖ . ≡ . R = S` -/
def b32_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (QF.and (iff (R⃗ₖ =ₖ T⃗ₖ) (R⃖ₖ =ₖ T⃖ₖ)) (iff (R⃖ₖ =ₖ T⃖ₖ) (R =ₖ T)))

/- *32·16 `⊢ : x ∈ R⃗ʻy . ≡ . xRy . ≡ . y ∈ R⃖ʻx` -/
def b32_16_mem : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (QF.and
      (iff (symDesc (R⃗ₖ ʻₖ y) fun u => x ∈ₖ u) (symHolds x R y))
      (iff (symHolds x R y) (symDesc (R⃖ₖ ʻₖ x) fun u => y ∈ₖ u)))

/- *32·18 `⊢ : x ∈ R⃗ʻy . ≡ . xRy` -/
def b32_18 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (iff (symDesc (R⃗ₖ ʻₖ y) fun u => x ∈ₖ u) (symHolds x R y))

/- *32·181 `⊢ : y ∈ R⃖ʻx . ≡ . xRy` -/
def b32_181 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (iff (symDesc (R⃖ₖ ʻₖ x) fun u => y ∈ₖ u) (symHolds x R y))

/- *32·182 `⊢ : x ∈ R⃗ʻy . ≡ . y ∈ R⃖ʻx` -/
def b32_182 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (iff (symDesc (R⃗ₖ ʻₖ y) fun u => x ∈ₖ u) (symDesc (R⃖ₖ ʻₖ x) fun u => y ∈ₖ u))

/- *32·19 `⊢ : R ⪽ S . ⊃ . R⃗ʻy ⊂ S⃗ʻy . R⃖ʻx ⊂ S⃖ʻx` -/
def b32_19 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l))
    {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (imp (R ⪽ₖ T)
      (QF.and
        (symDesc (R⃗ₖ ʻₖ y) fun u => symDesc (T⃗ₖ ʻₖ y) fun v => u ⊂ₖ v)
        (symDesc (R⃖ₖ ʻₖ x) fun u => symDesc (T⃖ₖ ʻₖ x) fun v => u ⊂ₖ v)))

/- *32·2 `⊢ : A sg R . ≡ . A = R⃗` -/
def b32_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (A : Sym V (.rel (.cls k) l)),
    QThm S (iff (symHolds A 𝐬𝐠ₖ R) (A =ₖ R⃗ₖ))

/- *32·201 `⊢ : A gs R . ≡ . A = R⃖` -/
def b32_201 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (A : Sym V (.rel (.cls l) k)),
    QThm S (iff (symHolds A b32_04 R) (A =ₖ R⃖ₖ))

/- *32·21 `⊢ . R⃗ = sgʻR` -/
def b32_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐬𝐠ₖ ʻₖ R) fun u => R⃗ₖ =ₖ u)

/- *32·211 `⊢ . R⃖ = gsʻR` -/
def b32_211 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (b32_04 ʻₖ R) fun u => R⃖ₖ =ₖ u)

/- *32·22 `⊢ . E!sgʻR` -/
def b32_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symE (𝐬𝐠ₖ ʻₖ R))

/- *32·221 `⊢ . E!gsʻR` -/
def b32_221 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symE (b32_04 ʻₖ R))

/- *32·23 `⊢ . sgʻR = R⃗` -/
def b32_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐬𝐠ₖ ʻₖ R) fun u => u =ₖ R⃗ₖ)

/- *32·231 `⊢ . gsʻR = R⃖` -/
def b32_231 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (b32_04 ʻₖ R) fun u => u =ₖ R⃖ₖ)

/- *32·24 `⊢ . sgʻR̆ = gsʻR` -/
def b32_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐬𝐠ₖ ʻₖ R̆ₖ) fun u => symDesc (b32_04 ʻₖ R) fun v => u =ₖ v)

/- *32·241 `⊢ . gsʻR̆ = sgʻR` -/
def b32_241 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (b32_04 ʻₖ R̆ₖ) fun u => symDesc (𝐬𝐠ₖ ʻₖ R) fun v => u =ₖ v)

/- *32·25 `⊢ : A sg R . ≡ . A = sgʻR` -/
def b32_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (A : Sym V (.rel (.cls k) l)),
    QThm S (iff (symHolds A 𝐬𝐠ₖ R) (symDesc (𝐬𝐠ₖ ʻₖ R) fun u => A =ₖ u))

/- *32·251 `⊢ : A gs R . ≡ . A = gsʻR` -/
def b32_251 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (A : Sym V (.rel (.cls l) k)),
    QThm S (iff (symHolds A b32_04 R) (symDesc (b32_04 ʻₖ R) fun u => A =ₖ u))

/- *32·3 `⊢ . {sgʻ(R ∩̇ S)}ʻy = R⃗ʻy ∩ S⃗ʻy` -/
def b32_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (symDesc (fun (a : Sym V (.cls k)) => symDesc (𝐬𝐠ₖ ʻₖ (R ∩̇ₖ T)) fun B => symHolds a B y) fun a =>
      symDesc (R⃗ₖ ʻₖ y) fun u => symDesc (T⃗ₖ ʻₖ y) fun v => a =ₖ u ∩ₖ v)

/- *32·3 `Notice that we do not have sgʻ(R ∩̇ S) = sgʻR ∩̇ sgʻS` -/
def b32_3_fails : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symEx fun (R : Sym V (.rel k l)) =>
      symEx fun (T : Sym V (.rel k l)) =>
        QF.neg
          (symDesc (𝐬𝐠ₖ ʻₖ (R ∩̇ₖ T)) fun a =>
            symDesc (𝐬𝐠ₖ ʻₖ R) fun u => symDesc (𝐬𝐠ₖ ʻₖ T) fun v => a =ₖ u ∩̇ₖ v))

/- *32·31 `⊢ . {gsʻ(R ∩̇ S)}ʻx = R⃖ʻx ∩ R⃖ʻx` -/
def b32_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l))
    {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (fun (a : Sym V (.cls l)) => symDesc (b32_04 ʻₖ (R ∩̇ₖ T)) fun B => symHolds a B x) fun a =>
      symDesc (R⃖ₖ ʻₖ x) fun u => symDesc (T⃖ₖ ʻₖ x) fun v => a =ₖ u ∩ₖ v)

/- *32·31 `⊢ . {gsʻ(R ∩̇ S)}ʻx = R⃖ʻx ∩ R⃖ʻx` -/
def b32_31_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l))
    {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (fun (a : Sym V (.cls l)) => symDesc (b32_04 ʻₖ (R ∩̇ₖ T)) fun B => symHolds a B x) fun a =>
      symDesc (R⃖ₖ ʻₖ x) fun u => symDesc (R⃖ₖ ʻₖ x) fun v => a =ₖ u ∩ₖ v)

/- *32·32 `⊢ . {sgʻ(R ⊍ S)}ʻy = R⃗ʻy ∪ S⃗ʻy` -/
def b32_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (symDesc (fun (a : Sym V (.cls k)) => symDesc (𝐬𝐠ₖ ʻₖ (R ⊍ₖ T)) fun B => symHolds a B y) fun a =>
      symDesc (R⃗ₖ ʻₖ y) fun u => symDesc (T⃗ₖ ʻₖ y) fun v => a =ₖ u ∪ₖ v)

/- *32·33 `⊢ . {gsʻ(R ⊍ S)}ʻx = R⃖ʻx ∪ R⃖ʻx` -/
def b32_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l))
    {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (fun (a : Sym V (.cls l)) => symDesc (b32_04 ʻₖ (R ⊍ₖ T)) fun B => symHolds a B x) fun a =>
      symDesc (R⃖ₖ ʻₖ x) fun u => symDesc (T⃖ₖ ʻₖ x) fun v => a =ₖ u ∪ₖ v)

/- *32·33 `⊢ . {gsʻ(R ⊍ S)}ʻx = R⃖ʻx ∪ R⃖ʻx` -/
def b32_33_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l))
    {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (fun (a : Sym V (.cls l)) => symDesc (b32_04 ʻₖ (R ⊍ₖ T)) fun B => symHolds a B x) fun a =>
      symDesc (R⃖ₖ ʻₖ x) fun u => symDesc (R⃖ₖ ʻₖ x) fun v => a =ₖ u ∪ₖ v)

/- *32·34 `⊢ . {sgʻ(-̇R)}ʻy = -R⃗ʻy` -/
def b32_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (symDesc (fun (a : Sym V (.cls k)) => symDesc (𝐬𝐠ₖ ʻₖ ∸ₖR) fun B => symHolds a B y) fun u =>
      symDesc (R⃗ₖ ʻₖ y) fun v => u =ₖ −ₖv)

/- *32·35 `⊢ . {gsʻ(-̇R)}ʻx = -R⃖ʻx` -/
def b32_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (fun (a : Sym V (.cls l)) => symDesc (b32_04 ʻₖ ∸ₖR) fun B => symHolds a B x) fun u =>
      symDesc (R⃖ₖ ʻₖ x) fun v => u =ₖ −ₖv)

/- *32·4 `⊢ :. E!Rʻz . ≡ : ∃!R⃗ʻz : x,y ∈ R⃗ʻz . ⊃_{x,y} . x = y` -/
def b32_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (z : Sym V l),
    QThm S (iff (symE (R ʻₖ z))
      (QF.and (symDesc (R⃗ₖ ʻₖ z) fun u => ∃!ₖ u)
        (symAll fun (x : Sym V k) =>
          symAll fun (y : Sym V k) =>
            imp
              (QF.and (symDesc (R⃗ₖ ʻₖ z) fun u => x ∈ₖ u) (symDesc (R⃗ₖ ʻₖ z) fun u => y ∈ₖ u))
              (x =ₖ y))))

/- *32·41 `⊢ :. E!Sʻy . ⊃ : R⃗ʻy = S⃗ʻy . ≡ . Rʻy = Sʻy` -/
def b32_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp (symE (T ʻₖ y))
      (iff
        (symDesc (R⃗ₖ ʻₖ y) fun u => symDesc (T⃗ₖ ʻₖ y) fun v => u =ₖ v)
        (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v)))

/- *32·42 `⊢ :. R⃗ʻy = S⃗ʻy . ⊃ : E!Rʻy . ≡ . E!Sʻy` -/
def b32_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp
      (symDesc (R⃗ₖ ʻₖ y) fun u => symDesc (T⃗ₖ ʻₖ y) fun v => u =ₖ v)
      (iff (symE (R ʻₖ y)) (symE (T ʻₖ y))))

/- *33·01 `D = α̂R̂[α = x̂{(∃ y) . xRy}] Df` -/
@[reducible] def b33_01 : Sym V (.rel (.cls k) (.rel k l)) :=
  fun α R => α =ₖ (fun (x : Sym V k) => symEx fun (y : Sym V l) => symHolds x R y)

/- *33·02 `ᗡ = β̂R̂[β̂ = ŷ{(∃ x) . xRy}] Df` -/
@[reducible] def b33_02 : Sym V (.rel (.cls l) (.rel k l)) :=
  fun β R => β =ₖ (fun (y : Sym V l) => symEx fun (x : Sym V k) => symHolds x R y)

/- *33·02 `ᗡ = β̂R̂[β̂ = ŷ{(∃ x) . xRy}] Df` -/
@[reducible] def b33_02_printed : String :=
  "ᗡ = β̂R̂[β̂ = ŷ{(∃ x) . xRy}] Df"

/- *33·03 `C = γ̂R̂[γ = x̂{(∃ y) : xRy . ∨ . yRx}] Df` -/
@[reducible] def b33_03 : Sym V (.rel (.cls k) (.rel k k)) :=
  fun γ R => γ =ₖ (fun (x : Sym V k) => symEx fun (y : Sym V k) => QF.or (symHolds x R y) (symHolds y R x))

/- *33·04 `F = x̂R̂{(∃ y) : xRy . ∨ . yRx} Df` -/
@[reducible] def b33_04 : Sym V (.rel k (.rel k k)) :=
  fun x R => symEx fun (y : Sym V k) => QF.or (symHolds x R y) (symHolds y R x)

/- *33·04 `R D̆ α . ≡ . α = DʻR` -/
def b33_04_D : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (iff (symHolds R 𝐃ₖ̆ₖ α) (symDesc (𝐃ₖ ʻₖ R) fun u => α =ₖ u))

/- *33·04 `R ᗡ̆ α . ≡ . α = ᗡʻR` -/
def b33_04_revD : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S (iff (symHolds R ᗡₖ̆ₖ α) (symDesc (ᗡₖ ʻₖ R) fun u => α =ₖ u))

/- *33·04 `R C̆ α . ≡ . α = CʻR` -/
def b33_04_C : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)),
    QThm S (iff (symHolds R 𝐂ₖ̆ₖ α) (symDesc (𝐂ₖ ʻₖ R) fun u => α =ₖ u))

/- *33·1 `⊢ : αDR . ≡ . α = x̂{(∃ y) . xRy}` -/
def b33_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k)),
    QThm S (iff (symHolds α 𝐃ₖ R)
      (α =ₖ (fun (x : Sym V k) => symEx fun (y : Sym V l) => symHolds x R y)))

/- *33·101 `⊢ : βᗡR . ≡ . β = ŷ{(∃ x) . xRy}` -/
def b33_101 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (β : Sym V (.cls l)),
    QThm S (iff (symHolds β ᗡₖ R)
      (β =ₖ (fun (y : Sym V l) => symEx fun (x : Sym V k) => symHolds x R y)))

/- *33·102 `⊢ : γ CR . ≡ . γ = x̂{(∃ y) : xRy . ∨ . yRx}` -/
def b33_102 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) (γ : Sym V (.cls k)),
    QThm S (iff (symHolds γ 𝐂ₖ R)
      (γ =ₖ (fun (x : Sym V k) => symEx fun (y : Sym V k) => QF.or (symHolds x R y) (symHolds y R x))))

/- *33·103 `⊢ :. xFR . ≡ : (∃ y) : xRy . ∨ . yRx` -/
def b33_103 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k),
    QThm S (iff (symHolds x 𝐅ₖ R) (symEx fun (y : Sym V k) => QF.or (symHolds x R y) (symHolds y R x)))

/- *33·11 `⊢ . DʻR = x̂{(∃ y) . xRy}` -/
def b33_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐃ₖ ʻₖ R) fun u =>
      u =ₖ (fun (x : Sym V k) => symEx fun (y : Sym V l) => symHolds x R y))

/- *33·111 `⊢ . ᗡʻR = ŷ{(∃ x) . xRy}` -/
def b33_111 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (ᗡₖ ʻₖ R) fun u =>
      u =ₖ (fun (y : Sym V l) => symEx fun (x : Sym V k) => symHolds x R y))

/- *33·112 `⊢ . CʻR = x̂{(∃ y) : xRy . ∨ . yRx}` -/
def b33_112 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun u =>
      u =ₖ (fun (x : Sym V k) => symEx fun (y : Sym V k) => QF.or (symHolds x R y) (symHolds y R x)))

/- *33·12 `⊢ . E!DʻR` -/
def b33_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symE (𝐃ₖ ʻₖ R))

/- *33·121 `⊢ . E!ᗡʻR` -/
def b33_121 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symE (ᗡₖ ʻₖ R))

/- *33·122 `⊢ . E!CʻR` -/
def b33_122 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (symE (𝐂ₖ ʻₖ R))

/- *33·123 `⊢ : αDR . ≡ . α = DʻR` -/
def b33_123 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (iff (symHolds α 𝐃ₖ R) (symDesc (𝐃ₖ ʻₖ R) fun u => α =ₖ u))

/- *33·124 `⊢ : βᗡR . ≡ . β = ᗡʻR` -/
def b33_124 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (iff (symHolds β ᗡₖ R) (symDesc (ᗡₖ ʻₖ R) fun u => β =ₖ u))

/- *33·125 `⊢ : γ CR . ≡ . γ = CʻR` -/
def b33_125 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (γ : Sym V (.cls k)),
    QThm S (iff (symHolds γ 𝐂ₖ R) (symDesc (𝐂ₖ ʻₖ R) fun u => γ =ₖ u))

/- *33·13 `⊢ : x ∈ DʻR . ≡ . (∃ y) . xRy` -/
def b33_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k),
    QThm S (iff (symDesc (𝐃ₖ ʻₖ R) fun u => x ∈ₖ u) (symEx fun (y : Sym V l) => symHolds x R y))

/- *33·131 `⊢ : y ∈ ᗡʻR . ≡ . (∃ x) . xRy` -/
def b33_131 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (iff (symDesc (ᗡₖ ʻₖ R) fun u => y ∈ₖ u) (symEx fun (x : Sym V k) => symHolds x R y))

/- *33·132 `⊢ :. x ∈ CʻR . ≡ : (∃ y) : xRy . ∨ . yRx` -/
def b33_132 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k),
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun u => x ∈ₖ u)
      (symEx fun (y : Sym V k) => QF.or (symHolds x R y) (symHolds y R x)))

/- *33·14 `⊢ : xRy . ⊃ . x ∈ DʻR . y ∈ ᗡʻR` -/
def b33_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (imp (symHolds x R y)
      (QF.and (symDesc (𝐃ₖ ʻₖ R) fun u => x ∈ₖ u) (symDesc (ᗡₖ ʻₖ R) fun u => y ∈ₖ u)))

/- *33·15 `⊢ . R⃗ʻy ⊂ DʻR` -/
def b33_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (symDesc (R⃗ₖ ʻₖ y) fun u => symDesc (𝐃ₖ ʻₖ R) fun v => u ⊂ₖ v)

/- *33·151 `⊢ . R⃖ʻx ⊂ ᗡʻR` -/
def b33_151 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (R⃖ₖ ʻₖ x) fun u => symDesc (ᗡₖ ʻₖ R) fun v => u ⊂ₖ v)

/- *33·152 `⊢ . R⃗ʻx ∪ R⃖ʻx ⊂ CʻR` -/
def b33_152 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (R⃗ₖ ʻₖ x) fun u =>
      symDesc (R⃖ₖ ʻₖ x) fun v => symDesc (𝐂ₖ ʻₖ R) fun a => u ∪ₖ v ⊂ₖ a)

/- *33·16 `⊢ . CʻR = DʻR ∪ ᗡʻR` -/
def b33_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun a => symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ R) fun v => a =ₖ u ∪ₖ v)

/- *33·161 `⊢ . DʻR ⊂ CʻR . ᗡʻR ⊂ CʻR` -/
def b33_161 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (QF.and
      (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (𝐂ₖ ʻₖ R) fun v => u ⊂ₖ v)
      (symDesc (ᗡₖ ʻₖ R) fun u => symDesc (𝐂ₖ ʻₖ R) fun v => u ⊂ₖ v))

/- *33·17 `⊢ : xRy . ⊃ . x,y ∈ CʻR` -/
def b33_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) (y : Sym V k),
    QThm S (imp (symHolds x R y)
      (QF.and (symDesc (𝐂ₖ ʻₖ R) fun u => x ∈ₖ u) (symDesc (𝐂ₖ ʻₖ R) fun u => y ∈ₖ u)))

/- *33·18 `⊢ : DʻR = ᗡʻR . ⊃ . DʻR = CʻR` -/
def b33_18 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (imp
      (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ R) fun v => u =ₖ v)
      (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (𝐂ₖ ʻₖ R) fun v => u =ₖ v))

/- *33·181 `⊢ : ᗡʻR ⊂ DʻR . ≡ . DʻR = CʻR` -/
def b33_181 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (iff
      (symDesc (ᗡₖ ʻₖ R) fun u => symDesc (𝐃ₖ ʻₖ R) fun v => u ⊂ₖ v)
      (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (𝐂ₖ ʻₖ R) fun v => u =ₖ v))

/- *33·182 `⊢ : DʻR ⊂ ᗡʻR . ≡ . ᗡʻR = CʻR` -/
def b33_182 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (iff
      (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ R) fun v => u ⊂ₖ v)
      (symDesc (ᗡₖ ʻₖ R) fun u => symDesc (𝐂ₖ ʻₖ R) fun v => u =ₖ v))

/- *33·2 `⊢ . ᗡʻR = DʻR̆` -/
def b33_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (ᗡₖ ʻₖ R) fun u => symDesc (𝐃ₖ ʻₖ R̆ₖ) fun v => u =ₖ v)

/- *33·21 `⊢ . DʻR = ᗡʻR̆` -/
def b33_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ R̆ₖ) fun v => u =ₖ v)

/- *33·22 `⊢ . CʻR = CʻR̆` -/
def b33_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun u => symDesc (𝐂ₖ ʻₖ R̆ₖ) fun v => u =ₖ v)

/- *33·24 `⊢ : ∃!DʻR . ≡ . ∃!ᗡʻR . ≡ . ∃!CʻR . ≡ . ∃̇!R` -/
def b33_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (QF.and
      (QF.and
        (iff (symDesc (𝐃ₖ ʻₖ R) fun u => ∃!ₖ u) (symDesc (ᗡₖ ʻₖ R) fun u => ∃!ₖ u))
        (iff (symDesc (ᗡₖ ʻₖ R) fun u => ∃!ₖ u) (symDesc (𝐂ₖ ʻₖ R) fun u => ∃!ₖ u)))
      (iff (symDesc (𝐂ₖ ʻₖ R) fun u => ∃!ₖ u) (∃̇!ₖ R)))

/- *33·241 `⊢ : DʻR = Λ . ≡ . ᗡʻR = Λ . ≡ . CʻR = Λ . ≡ . R = Λ̇` -/
def b33_241 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (QF.and
      (QF.and
        (iff (symDesc (𝐃ₖ ʻₖ R) fun u => u =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ R) fun u => u =ₖ Λₖ))
        (iff (symDesc (ᗡₖ ʻₖ R) fun u => u =ₖ Λₖ) (symDesc (𝐂ₖ ʻₖ R) fun u => u =ₖ Λₖ)))
      (iff (symDesc (𝐂ₖ ʻₖ R) fun u => u =ₖ Λₖ) (R =ₖ Λ̇ₖ)))

/- *33·25 `⊢ . Dʻ(R ∩̇ S) ⊂ DʻR ∩ DʻS` -/
def b33_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (symDesc (𝐃ₖ ʻₖ (R ∩̇ₖ T)) fun a =>
      symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (𝐃ₖ ʻₖ T) fun v => a ⊂ₖ u ∩ₖ v)

/- *33·251 `⊢ . ᗡʻ(R ∩̇ S) ⊂ ᗡʻR ∩ ᗡʻS` -/
def b33_251 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (symDesc (ᗡₖ ʻₖ (R ∩̇ₖ T)) fun a =>
      symDesc (ᗡₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ T) fun v => a ⊂ₖ u ∩ₖ v)

/- *33·252 `⊢ . Cʻ(R ∩̇ S) ⊂ CʻR ∩ CʻS` -/
def b33_252 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k k)} (hT : QThm S (symGiven T)),
    QThm S (symDesc (𝐂ₖ ʻₖ (R ∩̇ₖ T)) fun a =>
      symDesc (𝐂ₖ ʻₖ R) fun u => symDesc (𝐂ₖ ʻₖ T) fun v => a ⊂ₖ u ∩ₖ v)

/- *33·26 `⊢ . Dʻ(R ⊍ S) = DʻR ∪ DʻS` -/
def b33_26 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (symDesc (𝐃ₖ ʻₖ (R ⊍ₖ T)) fun a =>
      symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (𝐃ₖ ʻₖ T) fun v => a =ₖ u ∪ₖ v)

/- *33·261 `⊢ . ᗡʻ(R ⊍ S) = ᗡʻR ∪ ᗡʻS` -/
def b33_261 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (symDesc (ᗡₖ ʻₖ (R ⊍ₖ T)) fun a =>
      symDesc (ᗡₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ T) fun v => a =ₖ u ∪ₖ v)

/- *33·262 `⊢ . Cʻ(R ⊍ S) = CʻR ∪ CʻS` -/
def b33_262 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k k)} (hT : QThm S (symGiven T)),
    QThm S (symDesc (𝐂ₖ ʻₖ (R ⊍ₖ T)) fun a =>
      symDesc (𝐂ₖ ʻₖ R) fun u => symDesc (𝐂ₖ ʻₖ T) fun v => a =ₖ u ∪ₖ v)

/- *33·263 `⊢ : R ⪽ S . ⊃ . DʻR ⊂ DʻS` -/
def b33_263 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (imp (R ⪽ₖ T) (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (𝐃ₖ ʻₖ T) fun v => u ⊂ₖ v))

/- *33·264 `⊢ : R ⪽ S . ⊃ . ᗡʻR ⊂ ᗡʻS` -/
def b33_264 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (imp (R ⪽ₖ T) (symDesc (ᗡₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ T) fun v => u ⊂ₖ v))

/- *33·265 `⊢ : R ⪽ S . ⊃ . CʻR ⊂ CʻS` -/
def b33_265 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k k)} (hT : QThm S (symGiven T)),
    QThm S (imp (R ⪽ₖ T) (symDesc (𝐂ₖ ʻₖ R) fun u => symDesc (𝐂ₖ ʻₖ T) fun v => u ⊂ₖ v))

/- *33·27 `⊢ . CʻR = Dʻ(R ⊍ R̆)` -/
def b33_27 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun u => symDesc (𝐃ₖ ʻₖ (R ⊍ₖ R̆ₖ)) fun v => u =ₖ v)

/- *33·271 `⊢ . CʻR = ᗡʻ(R ⊍ R̆)` -/
def b33_271 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ (R ⊍ₖ R̆ₖ)) fun v => u =ₖ v)

/- *33·272 `⊢ . Dʻ(R ⊍ R̆) = ᗡʻ(R ⊍ R̆) = Cʻ(R ⊍ R̆) = CʻR` -/
def b33_272 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (QF.and
      (QF.and
        (symDesc (𝐃ₖ ʻₖ (R ⊍ₖ R̆ₖ)) fun u => symDesc (ᗡₖ ʻₖ (R ⊍ₖ R̆ₖ)) fun v => u =ₖ v)
        (symDesc (ᗡₖ ʻₖ (R ⊍ₖ R̆ₖ)) fun u => symDesc (𝐂ₖ ʻₖ (R ⊍ₖ R̆ₖ)) fun v => u =ₖ v))
      (symDesc (𝐂ₖ ʻₖ (R ⊍ₖ R̆ₖ)) fun u => symDesc (𝐂ₖ ʻₖ R) fun v => u =ₖ v))

/- *33·28 `⊢ . DʻV = ᗡʻV̇ = CʻV = V` -/
def b33_28 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (QF.and
      (QF.and
        (symDesc (𝐃ₖ ʻₖ (𝐕̇ₖ : Sym V (.rel k l))) fun u => symDesc (ᗡₖ ʻₖ (𝐕̇ₖ : Sym V (.rel m k))) fun v => u =ₖ v)
        (symDesc (ᗡₖ ʻₖ (𝐕̇ₖ : Sym V (.rel m k))) fun u => symDesc (𝐂ₖ ʻₖ (𝐕̇ₖ : Sym V (.rel k k))) fun v => u =ₖ v))
      (symDesc (𝐂ₖ ʻₖ (𝐕̇ₖ : Sym V (.rel k k))) fun u => u =ₖ 𝐕ₖ))

/- *33·28 `⊢ . DʻV = ᗡʻV̇ = CʻV = V` -/
@[reducible] def b33_28_printed : String :=
  "⊢ . DʻV = ᗡʻV̇ = CʻV = V"

/- *33·29 `⊢ . DʻΛ = ᗡʻΛ = CʻΛ̇ = Λ` -/
def b33_29 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (QF.and
      (QF.and
        (symDesc (𝐃ₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun u => symDesc (ᗡₖ ʻₖ (Λ̇ₖ : Sym V (.rel m k))) fun v => u =ₖ v)
        (symDesc (ᗡₖ ʻₖ (Λ̇ₖ : Sym V (.rel m k))) fun u => symDesc (𝐂ₖ ʻₖ (Λ̇ₖ : Sym V (.rel k k))) fun v => u =ₖ v))
      (symDesc (𝐂ₖ ʻₖ (Λ̇ₖ : Sym V (.rel k k))) fun u => u =ₖ Λₖ))

/- *33·29 `⊢ . DʻΛ = ᗡʻΛ = CʻΛ̇ = Λ` -/
@[reducible] def b33_29_printed : String :=
  "⊢ . DʻΛ = ᗡʻΛ = CʻΛ̇ = Λ"

/- *33·3 `⊢ :. α ⊂ DʻR . ≡ : x ∈ α . ⊃_{x} . ∃!R⃖ʻx` -/
def b33_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k)),
    QThm S (iff (symDesc (𝐃ₖ ʻₖ R) fun u => α ⊂ₖ u)
      (symAll fun (x : Sym V k) => imp (x ∈ₖ α) (symDesc (R⃖ₖ ʻₖ x) fun u => ∃!ₖ u)))

/- *33·31 `⊢ :. β ⊂ ᗡʻR . ≡ : y ∈ β . ⊃_{y} . ∃!R⃗ʻy` -/
def b33_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (β : Sym V (.cls l)),
    QThm S (iff (symDesc (ᗡₖ ʻₖ R) fun u => β ⊂ₖ u)
      (symAll fun (y : Sym V l) => imp (y ∈ₖ β) (symDesc (R⃗ₖ ʻₖ y) fun u => ∃!ₖ u)))

/- *33·32 `⊢ : DʻR ∩ DʻS = Λ . ⊃ . R ∩̇ S = Λ` -/
def b33_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (𝐃ₖ ʻₖ T) fun v => u ∩ₖ v =ₖ Λₖ) (R ∩̇ₖ T =ₖ Λ̇ₖ))

/- *33·32 `⊢ : DʻR ∩ DʻS = Λ . ⊃ . R ∩̇ S = Λ` -/
@[reducible] def b33_32_printed : String :=
  "⊢ : DʻR ∩ DʻS = Λ . ⊃ . R ∩̇ S = Λ"

/- *33·32 `The converse of this proposition is not true` -/
def b33_32_converse : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (imp
      (symEx fun (a : Sym V l) => symEx fun (b : Sym V l) => a ≠ₖ b)
      (symEx fun (R : Sym V (.rel k l)) =>
        symEx fun (T : Sym V (.rel k l)) =>
          QF.neg
            (imp (R ∩̇ₖ T =ₖ Λ̇ₖ) (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (𝐃ₖ ʻₖ T) fun v => u ∩ₖ v =ₖ Λₖ))))

/- *33·33 `⊢ : ᗡʻR ∩ ᗡʻS = Λ . ⊃ . R ∩̇ S = Λ̇` -/
def b33_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ T) fun v => u ∩ₖ v =ₖ Λₖ) (R ∩̇ₖ T =ₖ Λ̇ₖ))

/- *33·34 `⊢ : CʻR ∩ CʻS = Λ . ⊃ . R ∩̇ S = Λ̇` -/
def b33_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)),
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun u => symDesc (𝐂ₖ ʻₖ T) fun v => u ∩ₖ v =ₖ Λₖ) (R ∩̇ₖ T =ₖ Λ̇ₖ))

/- *33·35 `⊢ :. DʻR ⊂ α . ≡ : xRy . ⊃_{x,y} . x ∈ α` -/
def b33_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k)),
    QThm S (iff (symDesc (𝐃ₖ ʻₖ R) fun u => u ⊂ₖ α)
      (symAll fun (x : Sym V k) => symAll fun (y : Sym V l) => imp (symHolds x R y) (x ∈ₖ α)))

/- *33·351 `⊢ :. ᗡʻR ⊂ α . ≡ : xRy . ⊃_{x,y} . y ∈ α` -/
def b33_351 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls l)),
    QThm S (iff (symDesc (ᗡₖ ʻₖ R) fun u => u ⊂ₖ α)
      (symAll fun (x : Sym V k) => symAll fun (y : Sym V l) => imp (symHolds x R y) (y ∈ₖ α)))

/- *33·352 `⊢ :. CʻR ⊂ α . ≡ : xRy . ⊃_{x,y} . x,y ∈ α` -/
def b33_352 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k)),
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun u => u ⊂ₖ α)
      (symAll fun (x : Sym V k) =>
        symAll fun (y : Sym V k) => imp (symHolds x R y) (QF.and (x ∈ₖ α) (y ∈ₖ α))))

/- *33·4 `⊢ . DʻR = x̂{∃!R⃖ʻx}` -/
def b33_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐃ₖ ʻₖ R) fun u => u =ₖ (fun (x : Sym V k) => symDesc (R⃖ₖ ʻₖ x) fun u => ∃!ₖ u))

/- *33·41 `⊢ . ᗡʻR = ŷ{∃!R⃗ʻy}` -/
def b33_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (ᗡₖ ʻₖ R) fun u => u =ₖ (fun (y : Sym V l) => symDesc (R⃗ₖ ʻₖ y) fun u => ∃!ₖ u))

/- *33·42 `⊢ . CʻR = x̂{∃!(R⃗ʻx ∪ R⃖ʻx)}` -/
def b33_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun u =>
      u =ₖ (fun (x : Sym V k) => symDesc (R⃗ₖ ʻₖ x) fun u => symDesc (R⃖ₖ ʻₖ x) fun v => ∃!ₖ (u ∪ₖ v)))

/- *33·43 `⊢ : E!Rʻy . ⊃ . y ∈ ᗡʻR . Rʻy ∈ DʻR` -/
def b33_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp (symE (R ʻₖ y))
      (QF.and (symDesc (ᗡₖ ʻₖ R) fun u => y ∈ₖ u)
        (symDesc (R ʻₖ y) fun u => symDesc (𝐃ₖ ʻₖ R) fun v => u ∈ₖ v)))

/- *33·431 `⊢ : (y) . E!Rʻy . ⊃ . (β) . β ⊂ ᗡʻR` -/
def b33_431 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (symAll fun (y : Sym V l) => symE (R ʻₖ y))
      (symAll fun (β : Sym V (.cls l)) => symDesc (ᗡₖ ʻₖ R) fun u => β ⊂ₖ u))

/- *33·432 `⊢ : (y) . E!Rʻy . ⊃ . ᗡʻR = V` -/
def b33_432 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (symAll fun (y : Sym V l) => symE (R ʻₖ y)) (symDesc (ᗡₖ ʻₖ R) fun u => u =ₖ 𝐕ₖ))

/- *33·44 `⊢ : E!R̆ʻx . ⊃ . x ∈ DʻR . R̆ʻx ∈ ᗡʻR` -/
def b33_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k),
    QThm S (imp (symE (R̆ₖ ʻₖ x))
      (QF.and (symDesc (𝐃ₖ ʻₖ R) fun u => x ∈ₖ u)
        (symDesc (R̆ₖ ʻₖ x) fun u => symDesc (ᗡₖ ʻₖ R) fun v => u ∈ₖ v)))

/- *33·45 `⊢ :. y ∈ ᗡʻR ∪ ᗡʻS . ⊃_{y} . Rʻy = Sʻy : ⊃ . R = S` -/
def b33_45 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (imp
      (symAll fun (y : Sym V l) =>
        imp
          (symDesc (ᗡₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ T) fun v => y ∈ₖ u ∪ₖ v)
          (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v))
      (R =ₖ T))

/- *33·46 `⊢ :. x ∈ DʻR ∪ DʻS . ⊃_{x} . R̆ʻx = S̆ʻx : ⊃ . R = S` -/
def b33_46 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (imp
      (symAll fun (x : Sym V k) =>
        imp
          (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (𝐃ₖ ʻₖ T) fun v => x ∈ₖ u ∪ₖ v)
          (symDesc (R̆ₖ ʻₖ x) fun u => symDesc (T̆ₖ ʻₖ x) fun v => u =ₖ v))
      (R =ₖ T))

/- *33·47 `⊢ :. y ∈ ᗡʻR ∪ ᗡʻS . ⊃_{y} . R⃗ʻy = S⃗ʻy : ⊃ . R = S` -/
def b33_47 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (imp
      (symAll fun (y : Sym V l) =>
        imp
          (symDesc (ᗡₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ T) fun v => y ∈ₖ u ∪ₖ v)
          (symDesc (R⃗ₖ ʻₖ y) fun u => symDesc (T⃗ₖ ʻₖ y) fun v => u =ₖ v))
      (R =ₖ T))

/- *33·48 `⊢ :. x ∈ DʻR ∪ DʻS . ⊃_{x} . R⃖ʻx = S⃖ʻx : ⊃ . R = S` -/
def b33_48 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (imp
      (symAll fun (x : Sym V k) =>
        imp
          (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (𝐃ₖ ʻₖ T) fun v => x ∈ₖ u ∪ₖ v)
          (symDesc (R⃖ₖ ʻₖ x) fun u => symDesc (T⃖ₖ ʻₖ x) fun v => u =ₖ v))
      (R =ₖ T))

/- *33·5 `⊢ . C = F⃗` -/
def b33_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((𝐂ₖ : Sym V (.rel (.cls k) (.rel k k))) =ₖ 𝐅ₖ⃗ₖ)

/- *33·51 `⊢ : x ∈ CʻR . ≡ . xFR` -/
def b33_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k),
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun u => x ∈ₖ u) (symHolds x 𝐅ₖ R))

/- *33·6 `⊢ : R ∈ D⃖ʻα . ≡ . α = DʻR` -/
def b33_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (iff
      (symDesc ((𝐃ₖ⃖ₖ : Sym V (.rel (.cls (.rel k l)) (.cls k))) ʻₖ α) fun u => R ∈ₖ u)
      (symDesc (𝐃ₖ ʻₖ R) fun u => α =ₖ u))

/- *33·61 `⊢ : R ∈ ᗡ⃖ʻα . ≡ . ᗡʻR` -/
def b33_61 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S (iff
      (symDesc ((ᗡₖ⃖ₖ : Sym V (.rel (.cls (.rel k l)) (.cls l))) ʻₖ α) fun u => R ∈ₖ u)
      (symDesc (ᗡₖ ʻₖ R) fun u => α =ₖ u))

/- *33·61 `⊢ : R ∈ ᗡ⃖ʻα . ≡ . ᗡʻR` -/
@[reducible] def b33_61_printed : String :=
  "⊢ : R ∈ ᗡ⃖ʻα . ≡ . ᗡʻR"

/- *33·62 `⊢ : R ∈ C⃖ʻα . ≡ . CʻR` -/
def b33_62 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)),
    QThm S (iff
      (symDesc ((𝐂ₖ⃖ₖ : Sym V (.rel (.cls (.rel k k)) (.cls k))) ʻₖ α) fun u => R ∈ₖ u)
      (symDesc (𝐂ₖ ʻₖ R) fun u => α =ₖ u))

/- *33·62 `⊢ : R ∈ C⃖ʻα . ≡ . CʻR` -/
@[reducible] def b33_62_printed : String :=
  "⊢ : R ∈ C⃖ʻα . ≡ . CʻR"

/- *34·01 `R | S = x̂ẑ{(∃ y) . xRy . ySz} Df` -/
@[reducible] def b34_01 (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) : Sym V (.rel k m) :=
  fun x z => symEx fun y => QF.and (symHolds x R y) (symHolds y T z)

/- *34·02 `R² = R | R Df` -/
@[reducible] def b34_02 (R : Sym V (.rel k k)) : Sym V (.rel k k) :=
  R ❘ₖ R

/- *34·03 `R³ = R² | R Df` -/
@[reducible] def b34_03 (R : Sym V (.rel k k)) : Sym V (.rel k k) :=
  b34_02 R ❘ₖ R

/- *34·1 `⊢ : x(R | S)z . ≡ . (∃ y) . xRy . ySz` -/
def b34_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (x : Sym V k) (z : Sym V m),
    QThm S (iff (symHolds x (R ❘ₖ T) z)
      (symEx fun (y : Sym V l) => QF.and (symHolds x R y) (symHolds y T z)))

/- *34·11 `⊢ : x(R | S)z . ≡ . ∃!(R⃖ʻx ∩ S⃗ʻz)` -/
def b34_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (x : Sym V k) (z : Sym V m),
    QThm S (iff (symHolds x (R ❘ₖ T) z)
      (symDesc (R⃖ₖ ʻₖ x) fun u => symDesc (T⃗ₖ ʻₖ z) fun v => ∃!ₖ (u ∩ₖ v)))

/- *34·12 `⊢ . R | S = x̂ẑ{∃!(R⃖ʻx ∩ S⃗ʻx)}` -/
def b34_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)),
    QThm S (R ❘ₖ T =ₖ (fun (x : Sym V k) => fun (z : Sym V m) => symDesc (R⃖ₖ ʻₖ x) fun u => symDesc (T⃗ₖ ʻₖ z) fun v => ∃!ₖ (u ∩ₖ v)))

/- *34·12 `⊢ . R | S = x̂ẑ{∃!(R⃖ʻx ∩ S⃗ʻx)}` -/
def b34_12_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)),
    QThm S (R ❘ₖ T =ₖ (fun (x : Sym V k) => fun (z : Sym V k) => symDesc (R⃖ₖ ʻₖ x) fun u => symDesc (T⃗ₖ ʻₖ x) fun v => ∃!ₖ (u ∩ₖ v)))

/- *34·2 `⊢ . Cnvʻ(R | S) = S̆ | R̆` -/
def b34_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (R ❘ₖ T)) fun u => u =ₖ T̆ₖ ❘ₖ R̆ₖ)

/- *34·202 `⊢ . R | S = (CnvʻR̆) | S` -/
def b34_202 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ R̆ₖ) fun u => R ❘ₖ T =ₖ u ❘ₖ T)

/- *34·203 `⊢ . R | S = R | (CnvʻS̆)` -/
def b34_203 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ T̆ₖ) fun u => R ❘ₖ T =ₖ R ❘ₖ u)

/- *34·21 `⊢ . (P | Q) | R = P | (Q | R)` -/
def b34_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (R : Sym V (.rel m n)),
    QThm S ((P ❘ₖ Q) ❘ₖ R =ₖ P ❘ₖ (Q ❘ₖ R))

/- *34·22 `P | Q | R = (P | Q) | R Df` -/
@[reducible] def b34_22 (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (R : Sym V (.rel m n)) : Sym V (.rel k n) :=
  (P ❘ₖ Q) ❘ₖ R

/- *34·23 `⊢ . P | (Q ∩̇ R) ⪽ (P | Q) ∩̇ (P | R)` -/
def b34_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (R : Sym V (.rel l m)),
    QThm S (P ❘ₖ (Q ∩̇ₖ R) ⪽ₖ P ❘ₖ Q ∩̇ₖ P ❘ₖ R)

/- *34·23 `The converse of the above is not true` -/
def b34_23_converse : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (imp
      (symEx fun (a : Sym V l) => symEx fun (b : Sym V l) => a ≠ₖ b)
      (symEx fun (P : Sym V (.rel k l)) =>
        symEx fun (Q : Sym V (.rel l m)) =>
          symEx fun (R : Sym V (.rel l m)) => QF.neg (P ❘ₖ Q ∩̇ₖ P ❘ₖ R ⪽ₖ P ❘ₖ (Q ∩̇ₖ R))))

/- *34·24 `⊢ . (P ∩̇ Q) | R ⪽ (P | R) ∩̇ (Q | R)` -/
def b34_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)) (R : Sym V (.rel l m)),
    QThm S ((P ∩̇ₖ Q) ❘ₖ R ⪽ₖ P ❘ₖ R ∩̇ₖ Q ❘ₖ R)

/- *34·25 `⊢ . P | (Q ⊍ R) = (P | Q) ⊍ (P | R)` -/
def b34_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (R : Sym V (.rel l m)),
    QThm S (P ❘ₖ (Q ⊍ₖ R) =ₖ P ❘ₖ Q ⊍ₖ P ❘ₖ R)

/- *34·26 `⊢ . (P ⊍ Q) | R = (P | R) ⊍ (Q | R)` -/
def b34_26 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)) (R : Sym V (.rel l m)),
    QThm S ((P ⊍ₖ Q) ❘ₖ R =ₖ P ❘ₖ R ⊍ₖ Q ❘ₖ R)

/- *34·26 `The commutative law, in particular, does not hold in general` -/
def b34_26_comm : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (imp
      (symEx fun (a : Sym V k) => symEx fun (b : Sym V k) => a ≠ₖ b)
      (symEx fun (P : Sym V (.rel k k)) =>
        symEx fun (Q : Sym V (.rel k k)) => QF.neg (P ❘ₖ Q =ₖ Q ❘ₖ P)))

/- *34·27 `⊢ : R = R' . ⊃ . R | P = R' | P` -/
def b34_27 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (R' : Sym V (.rel k l)) (P : Sym V (.rel l m)),
    QThm S (imp (R =ₖ R') (R ❘ₖ P =ₖ R' ❘ₖ P))

/- *34·28 `⊢ : R = R' . ⊃ . P | R = P | R'` -/
def b34_28 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel l m)) (R' : Sym V (.rel l m)) (P : Sym V (.rel k l)),
    QThm S (imp (R =ₖ R') (P ❘ₖ R =ₖ P ❘ₖ R'))

/- *34·29 `⊢ : R = R' . ⊃ . P | R | Q = P | R' | Q` -/
def b34_29 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel l m)) (R' : Sym V (.rel l m)) (P : Sym V (.rel k l))
    (Q : Sym V (.rel m n)),
    QThm S (imp (R =ₖ R') (P ❘ₖ R ❘ₖ Q =ₖ P ❘ₖ R' ❘ₖ Q))

/- *34·3 `⊢ : ∃̇!(P | Q) . ≡ . ∃!(ᗡʻP ∩ DʻQ)` -/
def b34_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)),
    QThm S (iff (∃̇!ₖ (P ❘ₖ Q)) (symDesc (ᗡₖ ʻₖ P) fun u => symDesc (𝐃ₖ ʻₖ Q) fun v => ∃!ₖ (u ∩ₖ v)))

/- *34·301 `⊢ : ᗡʻP ∩ DʻQ = Λ . ≡ . P | Q = Λ` -/
def b34_301 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {Q : Sym V (.rel l m)} (hQ : QThm S (symGiven Q)),
    QThm S (iff (symDesc (ᗡₖ ʻₖ P) fun u => symDesc (𝐃ₖ ʻₖ Q) fun v => u ∩ₖ v =ₖ Λₖ) (P ❘ₖ Q =ₖ Λ̇ₖ))

/- *34·301 `⊢ : ᗡʻP ∩ DʻQ = Λ . ≡ . P | Q = Λ` -/
@[reducible] def b34_301_printed : String :=
  "⊢ : ᗡʻP ∩ DʻQ = Λ . ≡ . P | Q = Λ"

/- *34·302 `⊢ : CʻP ∩ CʻQ = Λ . ⊃ . P | Q = Λ̇ . Q | P = Λ̇` -/
def b34_302 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel k k)),
    QThm S (imp
      (symDesc (𝐂ₖ ʻₖ P) fun u => symDesc (𝐂ₖ ʻₖ Q) fun v => u ∩ₖ v =ₖ Λₖ)
      (QF.and (P ❘ₖ Q =ₖ Λ̇ₖ) (Q ❘ₖ P =ₖ Λ̇ₖ)))

/- *34·31 `⊢ : ∃̇!(P | Q) . ⊃ . ∃̇!P . ∃̇!Q` -/
def b34_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)),
    QThm S (imp (∃̇!ₖ (P ❘ₖ Q)) (QF.and (∃̇!ₖ P) (∃̇!ₖ Q)))

/- *34·32 `⊢ :. P = Λ . ∨ . Q = Λ̇ : ⊃ . P | Q = Λ` -/
def b34_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)),
    QThm S (imp (QF.or (P =ₖ Λ̇ₖ) (Q =ₖ Λ̇ₖ)) (P ❘ₖ Q =ₖ Λ̇ₖ))

/- *34·32 `⊢ :. P = Λ . ∨ . Q = Λ̇ : ⊃ . P | Q = Λ` -/
@[reducible] def b34_32_printed : String :=
  "⊢ :. P = Λ . ∨ . Q = Λ̇ : ⊃ . P | Q = Λ"

/- *34·33 `⊢ : x ∈ DʻR . ≡ . x(R | R̆)x` -/
def b34_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k),
    QThm S (iff (symDesc (𝐃ₖ ʻₖ R) fun u => x ∈ₖ u) (symHolds x (R ❘ₖ R̆ₖ) x))

/- *34·34 `⊢ : R ⪽ P . S ⪽ Q . ⊃ . R | S ⪽ P Q` -/
def b34_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (P : Sym V (.rel k l))
    (Q : Sym V (.rel l m)),
    QThm S (imp (QF.and (R ⪽ₖ P) (T ⪽ₖ Q)) (R ❘ₖ T ⪽ₖ P ❘ₖ Q))

/- *34·34 `⊢ : R ⪽ P . S ⪽ Q . ⊃ . R | S ⪽ P Q` -/
@[reducible] def b34_34_printed : String :=
  "⊢ : R ⪽ P . S ⪽ Q . ⊃ . R | S ⪽ P Q"

/- *34·35 `⊢ : ∃̇! R . ᗡʻR ⊂ DʻP . ⊃ . ∃̇! R | P` -/
def b34_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel l m)),
    QThm S (imp
      (QF.and (∃̇!ₖ R) (symDesc (ᗡₖ ʻₖ R) fun u => symDesc (𝐃ₖ ʻₖ P) fun v => u ⊂ₖ v))
      (∃̇!ₖ (R ❘ₖ P)))

/- *34·351 `⊢ : ∃̇! R . DʻR ⊂ ᗡʻP . ⊃ . ∃̇! P | R` -/
def b34_351 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel l m)) (P : Sym V (.rel k l)),
    QThm S (imp
      (QF.and (∃̇!ₖ R) (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ P) fun v => u ⊂ₖ v))
      (∃̇!ₖ (P ❘ₖ R)))

/- *34·36 `⊢ . Dʻ(P | Q) ⊂ DʻP . ᗡʻ(P | Q) ⊂ ᗡʻQ` -/
def b34_36 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {Q : Sym V (.rel l m)} (hQ : QThm S (symGiven Q)),
    QThm S (QF.and
      (symDesc (𝐃ₖ ʻₖ (P ❘ₖ Q)) fun u => symDesc (𝐃ₖ ʻₖ P) fun v => u ⊂ₖ v)
      (symDesc (ᗡₖ ʻₖ (P ❘ₖ Q)) fun u => symDesc (ᗡₖ ʻₖ Q) fun v => u ⊂ₖ v))

/- *34·361 `⊢ : ∃̇! R . DʻR ⊂ ᗡʻP . ᗡʻR ⊂ DʻQ . ⊃ . ∃̇! P | R | Q` -/
def b34_361 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel l m)) (P : Sym V (.rel k l)) (Q : Sym V (.rel m n)),
    QThm S (imp
      (QF.and
        (QF.and (∃̇!ₖ R) (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ P) fun v => u ⊂ₖ v))
        (symDesc (ᗡₖ ʻₖ R) fun u => symDesc (𝐃ₖ ʻₖ Q) fun v => u ⊂ₖ v))
      (∃̇!ₖ (P ❘ₖ R ❘ₖ Q)))

/- *34·37 `⊢ . Cʻ(P | Q) ⊂ DʻP ∪ ᗡʻQ` -/
def b34_37 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {Q : Sym V (.rel l k)} (hQ : QThm S (symGiven Q)),
    QThm S (symDesc (𝐂ₖ ʻₖ (P ❘ₖ Q)) fun a =>
      symDesc (𝐃ₖ ʻₖ P) fun u => symDesc (ᗡₖ ʻₖ Q) fun v => a ⊂ₖ u ∪ₖ v)

/- *34·38 `⊢ . Cʻ(P | Q) ⊂ CʻP ∪ CʻQ` -/
def b34_38 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P))
    {Q : Sym V (.rel k k)} (hQ : QThm S (symGiven Q)),
    QThm S (symDesc (𝐂ₖ ʻₖ (P ❘ₖ Q)) fun a =>
      symDesc (𝐂ₖ ʻₖ P) fun u => symDesc (𝐂ₖ ʻₖ Q) fun v => a ⊂ₖ u ∪ₖ v)

/- *34·4 `⊢ : b = Pʻc . c = Qʻz . ⊃ . b = (P | Q)ʻz` -/
def b34_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (z : Sym V m) (b : Sym V k)
    (c : Sym V l),
    QThm S (imp
      (QF.and (symDesc (P ʻₖ c) fun u => b =ₖ u) (symDesc (Q ʻₖ z) fun u => c =ₖ u))
      (symDesc ((P ❘ₖ Q) ʻₖ z) fun u => b =ₖ u))

/- *34·41 `⊢ : E!PʻQʻz . ⊃ . PʻQʻz = (P | Q)ʻz` -/
def b34_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (z : Sym V m),
    QThm S (imp (symE (symFnVia P (fun t => t) (Q ʻₖ z)))
      (symDesc (symFnVia P (fun t => t) (Q ʻₖ z)) fun u => symDesc ((P ❘ₖ Q) ʻₖ z) fun v => u =ₖ v))

/- *34·41 `The above proposition is no longer true if we change the hypothesis into E!(P | Q)ʻz` -/
def b34_41_changed : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (imp
      (symEx fun (a : Sym V l) => symEx fun (b : Sym V l) => a ≠ₖ b)
      (symEx fun (P : Sym V (.rel k l)) =>
        symEx fun (Q : Sym V (.rel l m)) =>
          symEx fun (z : Sym V m) =>
            QF.neg
              (imp (symE ((P ❘ₖ Q) ʻₖ z))
                (symDesc (symFnVia P (fun t => t) (Q ʻₖ z)) fun u =>
                  symDesc ((P ❘ₖ Q) ʻₖ z) fun v => u =ₖ v))))

/- *34·41 `(P | Q)ʻz may exist when PʻQʻz does not` -/
def b34_41_may : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (imp
      (symEx fun (a : Sym V l) => symEx fun (b : Sym V l) => a ≠ₖ b)
      (symEx fun (P : Sym V (.rel k l)) =>
        symEx fun (Q : Sym V (.rel l m)) =>
          symEx fun (z : Sym V m) =>
            QF.and (symE ((P ❘ₖ Q) ʻₖ z)) (QF.neg (symE (symFnVia P (fun t => t) (Q ʻₖ z))))))

/- *34·41 `we do not have b = (P | Q)ʻz . ⊃ . (∃ c) . b = Pʻc . c = Qʻz` -/
def b34_41_fails : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (imp
      (symEx fun (a : Sym V l) => symEx fun (b : Sym V l) => a ≠ₖ b)
      (symEx fun (P : Sym V (.rel k l)) =>
        symEx fun (Q : Sym V (.rel l m)) =>
          symEx fun (b : Sym V k) =>
            symEx fun (z : Sym V m) =>
              QF.neg
                (imp (symDesc ((P ❘ₖ Q) ʻₖ z) fun u => b =ₖ u)
                  (symEx fun (c : Sym V l) =>
                    QF.and (symDesc (P ʻₖ c) fun u => b =ₖ u) (symDesc (Q ʻₖ z) fun u => c =ₖ u)))))

/- *34·41 `b = (P | Q)ʻz . ⊃ . (∃ c) . b = Pʻc . c = Qʻz (P, Q one-many)` -/
def b34_41_one_many : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (z : Sym V m)
    (b : Sym V k),
    QThm S (imp (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (imp (symDesc ((P ❘ₖ Q) ʻₖ z) fun u => b =ₖ u)
        (symEx fun (c : Sym V l) =>
          QF.and (symDesc (P ʻₖ c) fun u => b =ₖ u) (symDesc (Q ʻₖ z) fun u => c =ₖ u))))

/- *34·42 `⊢ : (z) . Rʻz = PʻQʻz . ⊃ . R = P | Q` -/
def b34_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k m)) (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)),
    QThm S (imp
      (symAll fun (z : Sym V m) =>
        symDesc (R ʻₖ z) fun u => symDesc (symFnVia P (fun t => t) (Q ʻₖ z)) fun v => u =ₖ v)
      (R =ₖ P ❘ₖ Q))

/- *34·5 `⊢ : xR²y . ≡ . (∃ z) . xRz . zRy` -/
def b34_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) (y : Sym V k),
    QThm S (iff (symHolds x (R ❘ₖ R) y)
      (symEx fun (z : Sym V k) => QF.and (symHolds x R z) (symHolds z R y)))

/- *34·51 `⊢ : xR³y . ≡ . (∃ z,w) . xRz . zRw . wRy` -/
def b34_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) (y : Sym V k),
    QThm S (iff (symHolds x (R ❘ₖ R ❘ₖ R) y)
      (symEx fun (z : Sym V k) =>
        symEx fun (w : Sym V k) => QF.and (QF.and (symHolds x R z) (symHolds z R w)) (symHolds w R y)))

/- *34·52 `⊢ . R³ = R | R²` -/
def b34_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (R ❘ₖ R ❘ₖ R =ₖ R ❘ₖ (R ❘ₖ R))

/- *34·53 `⊢ : ∃̇!R² . ≡ . ∃!DʻR ∩ ᗡʻR` -/
def b34_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (iff (∃̇!ₖ (R ❘ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ R) fun v => ∃!ₖ (u ∩ₖ v)))

/- *34·531 `⊢ : DʻR ∩ ᗡʻR = Λ . ≡ . R² = Λ̇` -/
def b34_531 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (iff (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (ᗡₖ ʻₖ R) fun v => u ∩ₖ v =ₖ Λₖ) (R ❘ₖ R =ₖ Λ̇ₖ))

/- *34·54 `⊢ : xRx . ⊃ . xR²x` -/
def b34_54 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k),
    QThm S (imp (symHolds x R x) (symHolds x (R ❘ₖ R) x))

/- *34·55 `⊢ :. R² ⪽ S . ≡ : xRy . yRz . ⊃_{x,y,z} . xSz` -/
def b34_55 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)),
    QThm S (iff (R ❘ₖ R ⪽ₖ T)
      (symAll fun (x : Sym V k) =>
        symAll fun (y : Sym V k) =>
          symAll fun (z : Sym V k) => imp (QF.and (symHolds x R y) (symHolds y R z)) (symHolds x T z)))

/- *34·56 `⊢ . DʻR² ⊂ DʻR . ᗡʻR² ⊂ ᗡʻR . CʻR² ⊂ CʻR` -/
def b34_56 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (QF.and
      (QF.and
        (symDesc (𝐃ₖ ʻₖ (R ❘ₖ R)) fun u => symDesc (𝐃ₖ ʻₖ R) fun v => u ⊂ₖ v)
        (symDesc (ᗡₖ ʻₖ (R ❘ₖ R)) fun u => symDesc (ᗡₖ ʻₖ R) fun v => u ⊂ₖ v))
      (symDesc (𝐂ₖ ʻₖ (R ❘ₖ R)) fun u => symDesc (𝐂ₖ ʻₖ R) fun v => u ⊂ₖ v))

/- *34·6 `⊢ . (R ∩̇ S)² ⪽ R² ∩̇ S²` -/
def b34_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)),
    QThm S ((R ∩̇ₖ T) ❘ₖ (R ∩̇ₖ T) ⪽ₖ R ❘ₖ R ∩̇ₖ T ❘ₖ T)

/- *34·62 `⊢ . (R ⊍ S)² = R² ⊍ R | S ⊍ S | R ⊍ S²` -/
def b34_62 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)),
    QThm S ((R ⊍ₖ T) ❘ₖ (R ⊍ₖ T) =ₖ R ❘ₖ R ⊍ₖ R ❘ₖ T ⊍ₖ T ❘ₖ R ⊍ₖ T ❘ₖ T)

/- *34·63 `⊢ . Cnvʻ(R²) = (CnvʻR)²` -/
def b34_63 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (R ❘ₖ R)) fun a =>
      symDesc (𝐂𝐧𝐯ₖ ʻₖ R) fun u => symDesc (𝐂𝐧𝐯ₖ ʻₖ R) fun v => a =ₖ u ❘ₖ v)

/- *34·7 `⊢ . Cnv(S | S̆) = S | S̆` -/
def b34_7 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (T : Sym V (.rel k l)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (T ❘ₖ T̆ₖ)) fun u => u =ₖ T ❘ₖ T̆ₖ)

/- *34·7 `⊢ . Cnv(S | S̆) = S | S̆` -/
@[reducible] def b34_7_printed : String :=
  "⊢ . Cnv(S | S̆) = S | S̆"

/- *34·7 `S | S̆ is always a symmetrical relation` -/
def b34_7_symm : Prop :=
  ∀ (S : Sys V) [Reducibility S] (T : Sym V (.rel k l)),
    QThm S (T ❘ₖ T̆ₖ =ₖ symConv (T ❘ₖ T̆ₖ))

/- *34·701 `⊢ . Cnv(S̆ | S) = S̆ | S` -/
def b34_701 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (T : Sym V (.rel k l)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (T̆ₖ ❘ₖ T)) fun u => u =ₖ T̆ₖ ❘ₖ T)

/- *34·701 `⊢ . Cnv(S̆ | S) = S̆ | S` -/
@[reducible] def b34_701_printed : String :=
  "⊢ . Cnv(S̆ | S) = S̆ | S"

/- *34·702 `⊢ . Cʻ(S | S̆) = DʻS` -/
def b34_702 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (symDesc (𝐂ₖ ʻₖ (T ❘ₖ T̆ₖ)) fun u => symDesc (𝐃ₖ ʻₖ T) fun v => u =ₖ v)

/- *34·703 `⊢ . Cʻ(S̆ | S) = ᗡʻS` -/
def b34_703 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (symDesc (𝐂ₖ ʻₖ (T̆ₖ ❘ₖ T)) fun u => symDesc (ᗡₖ ʻₖ T) fun v => u =ₖ v)

/- *34·73 `⊢ : CʻP ∩ CʻQ = Λ . ⊃ . (P ⊍ Q)² = P² ⊍ Q²` -/
def b34_73 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel k k)),
    QThm S (imp
      (symDesc (𝐂ₖ ʻₖ P) fun u => symDesc (𝐂ₖ ʻₖ Q) fun v => u ∩ₖ v =ₖ Λₖ)
      ((P ⊍ₖ Q) ❘ₖ (P ⊍ₖ Q) =ₖ P ❘ₖ P ⊍ₖ Q ❘ₖ Q))

/- *34·8 `⊢ : R = R̆ . R² ⪽ R . ⊃ . R = R² = R | R̆` -/
def b34_8 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (imp (QF.and (R =ₖ R̆ₖ) (R ❘ₖ R ⪽ₖ R)) (QF.and (R =ₖ R ❘ₖ R) (R ❘ₖ R =ₖ R ❘ₖ R̆ₖ)))

/- *34·81 `⊢ : R = R̆ . R² ⪽ R . ≡ . R = R̆ . R² = R` -/
def b34_81 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (iff (QF.and (R =ₖ R̆ₖ) (R ❘ₖ R ⪽ₖ R)) (QF.and (R =ₖ R̆ₖ) (R ❘ₖ R =ₖ R)))

/- *34·82 `⊢ :. R = R̆ . R² ⪽ R . ⊃ : x ∈ DʻR . ≡ . xRx` -/
def b34_82 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k),
    QThm S (imp (QF.and (R =ₖ R̆ₖ) (R ❘ₖ R ⪽ₖ R))
      (iff (symDesc (𝐃ₖ ʻₖ R) fun u => x ∈ₖ u) (symHolds x R x)))

/- *34·83 `⊢ : R = R̆ . R² ⪽ R . xRy . ⊃ . R⃖ʻx = R⃖ʻy` -/
def b34_83 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) (y : Sym V k),
    QThm S (imp
      (QF.and (QF.and (R =ₖ R̆ₖ) (R ❘ₖ R ⪽ₖ R)) (symHolds x R y))
      (symDesc (R⃖ₖ ʻₖ x) fun u => symDesc (R⃖ₖ ʻₖ y) fun v => u =ₖ v))

/- *34·84 `⊢ : R = R̆ . R² ⪽ R . y ∈ DʻR . R⃖ʻx = R⃖ʻy . ⊃ . xRy` -/
def b34_84 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) (y : Sym V k),
    QThm S (imp
      (QF.and
        (QF.and (QF.and (R =ₖ R̆ₖ) (R ❘ₖ R ⪽ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun u => y ∈ₖ u))
        (symDesc (R⃖ₖ ʻₖ x) fun u => symDesc (R⃖ₖ ʻₖ y) fun v => u =ₖ v))
      (symHolds x R y))

/- *34·841 `⊢ : R = R̆ . R² ⪽ R . x ∈ DʻR . R⃖ʻx = R⃖ʻy . ⊃ . xRy` -/
def b34_841 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) (y : Sym V k),
    QThm S (imp
      (QF.and
        (QF.and (QF.and (R =ₖ R̆ₖ) (R ❘ₖ R ⪽ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun u => x ∈ₖ u))
        (symDesc (R⃖ₖ ʻₖ x) fun u => symDesc (R⃖ₖ ʻₖ y) fun v => u =ₖ v))
      (symHolds x R y))

/- *34·85 `⊢ :. R = R̆ . R² ⪽ R . ⊃ : xRy . ≡ . x ∈ DʻR . R⃖ʻx = R⃖ʻy` -/
def b34_85 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) (y : Sym V k),
    QThm S (imp (QF.and (R =ₖ R̆ₖ) (R ❘ₖ R ⪽ₖ R))
      (iff (symHolds x R y)
        (QF.and (symDesc (𝐃ₖ ʻₖ R) fun u => x ∈ₖ u)
          (symDesc (R⃖ₖ ʻₖ x) fun u => symDesc (R⃖ₖ ʻₖ y) fun v => u =ₖ v))))

/- *35·01 `α ↿ R = x̂ŷ(x ∈ α . xRy) Df` -/
@[reducible] def b35_01 (α : Sym V (.cls k)) (R : Sym V (.rel k l)) : Sym V (.rel k l) :=
  fun x y => QF.and (x ∈ₖ α) (symHolds x R y)

/- *35·02 `R ↾ β = x̂ŷ(xRy . y ∈ β) Df` -/
@[reducible] def b35_02 (R : Sym V (.rel k l)) (β : Sym V (.cls l)) : Sym V (.rel k l) :=
  fun x y => QF.and (symHolds x R y) (y ∈ₖ β)

/- *35·03 `α ↿ R ↾ β = x̂ŷ(x ∈ α . xRy . y ∈ β) Df` -/
@[reducible] def b35_03 (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (β : Sym V (.cls l)) : Sym V (.rel k l) :=
  fun x y => QF.and (QF.and (x ∈ₖ α) (symHolds x R y)) (y ∈ₖ β)

/- *35·04 `α ↑ β = x̂ŷ(x ∈ α . y ∈ β) Df` -/
@[reducible] def b35_04 (α : Sym V (.cls k)) (β : Sym V (.cls l)) : Sym V (.rel k l) :=
  fun x y => QF.and (x ∈ₖ α) (y ∈ₖ β)

/- *35·04 `if R, S ∈ λ, we shall have DʻR = DʻS . ⊃ . R = S` -/
def b35_04_unique : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (R : Sym V (.rel k l))
    (T : Sym V (.rel k l)),
    QThm S (imp
      (QF.and
        (symAll fun (P : Sym V (.rel k l)) =>
          symAll fun (Q : Sym V (.rel k l)) =>
            imp (QF.and (P ∈ₖ lam) (Q ∈ₖ lam))
              (imp (symDesc (𝐃ₖ ʻₖ P) fun u => symDesc (𝐃ₖ ʻₖ Q) fun v => u =ₖ v) (P =ₖ Q)))
        (QF.and (R ∈ₖ lam) (T ∈ₖ lam)))
      (imp (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (𝐃ₖ ʻₖ T) fun v => u =ₖ v) (R =ₖ T)))

/- *35·04 `DʻR = (D ↾ λ)ʻR and DʻS = (D ↾ λ)ʻS` -/
def b35_04_values : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (R : Sym V (.rel k l))
    (T : Sym V (.rel k l)),
    QThm S (imp (QF.and (R ∈ₖ lam) (T ∈ₖ lam))
      (QF.and
        (symDesc (𝐃ₖ ʻₖ R) fun u => symDesc (((𝐃ₖ : Sym V (.rel (.cls k) (.rel k l))) ↾ₖ lam) ʻₖ R) fun v => u =ₖ v)
        (symDesc (𝐃ₖ ʻₖ T) fun u =>
          symDesc (((𝐃ₖ : Sym V (.rel (.cls k) (.rel k l))) ↾ₖ lam) ʻₖ T) fun v => u =ₖ v)))

/- *35·04 `the converse domain of D ↾ λ is λ` -/
def b35_04_cdom : Prop :=
  ∀ (S : Sys V) [Reducibility S] {lam : Sym V (.cls (.rel k l))} (hlam : QThm S (symGiven lam)),
    QThm S (symDesc (ᗡₖ ʻₖ ((𝐃ₖ : Sym V (.rel (.cls k) (.rel k l))) ↾ₖ lam)) fun u => u =ₖ lam)

/- *35·04 `the domain of D ↾ λ is the class of domains of members of λ` -/
def b35_04_dom : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (symDesc (𝐃ₖ ʻₖ ((𝐃ₖ : Sym V (.rel (.cls k) (.rel k l))) ↾ₖ lam)) fun u =>
      u =ₖ (fun (α : Sym V (.cls k)) => symEx fun (R : Sym V (.rel k l)) => QF.and (R ∈ₖ lam) (symDesc (𝐃ₖ ʻₖ R) fun v => α =ₖ v)))

/- *35·04 `D ↾ λ will give a one-one correlation of these relations with their domains` -/
def b35_04_one : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp
      (symAll fun (P : Sym V (.rel k l)) =>
        symAll fun (Q : Sym V (.rel k l)) =>
          imp (QF.and (P ∈ₖ lam) (Q ∈ₖ lam))
            (imp (symDesc (𝐃ₖ ʻₖ P) fun u => symDesc (𝐃ₖ ʻₖ Q) fun v => u =ₖ v) (P =ₖ Q)))
      ((𝐃ₖ : Sym V (.rel (.cls k) (.rel k l))) ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))

/- *35·05 `Rʻx ↑ β = (Rʻx) ↑ β Df` -/
@[reducible] def b35_05 (R : Sym V (.rel (.cls k) m)) (x : Sym V m) (β : Sym V (.cls l)) (f : Sym V (.rel k l) → QF V) : QF V :=
  symDesc (R ʻₖ x) fun α => f (α ⇡ₖ β)

/- *35·1 `⊢ : x(α ↿ R)y . ≡ . x ∈ α . xRy` -/
def b35_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (x : Sym V k) (y : Sym V l),
    QThm S (iff (symHolds x (α ↿ₖ R) y) (QF.and (x ∈ₖ α) (symHolds x R y)))

/- *35·101 `⊢ : x(R ↾ β)y . ≡ . xRy . y ∈ β` -/
def b35_101 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (x : Sym V k) (y : Sym V l),
    QThm S (iff (symHolds x (R ↾ₖ β) y) (QF.and (symHolds x R y) (y ∈ₖ β)))

/- *35·102 `⊢ : x(α ↿ R ↾ β)y . ≡ . x ∈ α . xRy . y ∈ β` -/
def b35_102 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l))
    (x : Sym V k) (y : Sym V l),
    QThm S (iff (symHolds x (symLimBoth α R β) y) (QF.and (QF.and (x ∈ₖ α) (symHolds x R y)) (y ∈ₖ β)))

/- *35·103 `⊢ : x(α ↑ β)y . ≡ . x ∈ α . y ∈ β` -/
def b35_103 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) (x : Sym V k) (y : Sym V l),
    QThm S (iff (symHolds x (α ⇡ₖ β) y) (QF.and (x ∈ₖ α) (y ∈ₖ β)))

/- *35·11 `⊢ . α ↿ R ↾ β = (α ↿ R) ∩̇ (R ↾ β)` -/
def b35_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (symLimBoth α R β =ₖ α ↿ₖ R ∩̇ₖ R ↾ₖ β)

/- *35·12 `⊢ . (α ↿ R) ∩̇ (S ↾ β) = α ↿ (R ∩̇ S) ↾ β` -/
def b35_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (α : Sym V (.cls k))
    (β : Sym V (.cls l)),
    QThm S (α ↿ₖ R ∩̇ₖ T ↾ₖ β =ₖ symLimBoth α (R ∩̇ₖ T) β)

/- *35·13 `⊢ . (α ↿ R) ∩̇ (β ↿ S) = (α ∩ β) ↿ (R ∩̇ S)` -/
def b35_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (α : Sym V (.cls k))
    (β : Sym V (.cls k)),
    QThm S (α ↿ₖ R ∩̇ₖ β ↿ₖ T =ₖ (α ∩ₖ β) ↿ₖ (R ∩̇ₖ T))

/- *35·14 `⊢ . (R ↾ α) ∩̇ (S ↾ β) = (R ∩̇ S) ↾ (α ∩ β)` -/
def b35_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (α : Sym V (.cls l))
    (β : Sym V (.cls l)),
    QThm S (R ↾ₖ α ∩̇ₖ T ↾ₖ β =ₖ (R ∩̇ₖ T) ↾ₖ (α ∩ₖ β))

/- *35·15 `⊢ . (α ↿ R ↾ β) ∩̇ (α' ↿ S ↾ β') = (α ∩ α') ↿ (R ∩̇ S) ↾ (β ∩ β')` -/
def b35_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (α : Sym V (.cls k))
    (β : Sym V (.cls l)) (α' : Sym V (.cls k)) (β' : Sym V (.cls l)),
    QThm S (symLimBoth α R β ∩̇ₖ symLimBoth α' T β' =ₖ symLimBoth (α ∩ₖ α') (R ∩̇ₖ T) (β ∩ₖ β'))

/- *35·16 `⊢ . (α ↿ R) ∩̇ S = α ↿ (R ∩̇ S) = R ∩̇ α ↿ S` -/
def b35_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (QF.and (α ↿ₖ R ∩̇ₖ T =ₖ α ↿ₖ (R ∩̇ₖ T)) (α ↿ₖ (R ∩̇ₖ T) =ₖ R ∩̇ₖ α ↿ₖ T))

/- *35·17 `⊢ . (R ↾ β) ∩̇ S = (R ∩̇ S) ↾ β = R ∩̇ S ↾ β` -/
def b35_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (QF.and (R ↾ₖ β ∩̇ₖ T =ₖ (R ∩̇ₖ T) ↾ₖ β) ((R ∩̇ₖ T) ↾ₖ β =ₖ R ∩̇ₖ T ↾ₖ β))

/- *35·18 `⊢ . (α ↿ R ↾ β) ∩̇ S = α ↿ (R ∩̇ S) ↾ β = R ∩̇ α ↿ S ↾ β` -/
def b35_18 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (α : Sym V (.cls k))
    (β : Sym V (.cls l)),
    QThm S (QF.and (symLimBoth α R β ∩̇ₖ T =ₖ symLimBoth α (R ∩̇ₖ T) β)
      (symLimBoth α (R ∩̇ₖ T) β =ₖ R ∩̇ₖ symLimBoth α T β))

/- *35·21 `⊢ . α ↿ R ↾ β = (α ↿ R) ↾ β = α ↿ (R ↾ β)` -/
def b35_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (QF.and (symLimBoth α R β =ₖ (α ↿ₖ R) ↾ₖ β) ((α ↿ₖ R) ↾ₖ β =ₖ α ↿ₖ (R ↾ₖ β)))

/- *35·22 `⊢ . (α ↿ R) | S = α ↿ (R | S)` -/
def b35_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (α : Sym V (.cls k)),
    QThm S ((α ↿ₖ R) ❘ₖ T =ₖ α ↿ₖ (R ❘ₖ T))

/- *35·23 `⊢ . S | (R ↾ β) = (S | R) ↾ β` -/
def b35_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (T : Sym V (.rel k l)) (R : Sym V (.rel l m)) (β : Sym V (.cls m)),
    QThm S (T ❘ₖ (R ↾ₖ β) =ₖ (T ❘ₖ R) ↾ₖ β)

/- *35·24 `α ↿ R | S = (α ↿ R) | S Df` -/
@[reducible] def b35_24 (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) : Sym V (.rel k m) :=
  (α ↿ₖ R) ❘ₖ T

/- *35·25 `S | R ↾ β = (S | R) ↾ β Df` -/
@[reducible] def b35_25 (T : Sym V (.rel k l)) (R : Sym V (.rel l m)) (β : Sym V (.cls m)) : Sym V (.rel k m) :=
  (T ❘ₖ R) ↾ₖ β

/- *35·26 `⊢.(α↿R)|(S↾β)=α↿(R|S)↾β={α↿(R|S)}↾β=α↿{(R|S)↾β}={(α↿R)|S)}↾β=α↿{R|(S↾β)}=(α↿R|S)↾β=α↿(R|S↾β)` -/
def b35_26 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (α : Sym V (.cls k))
    (β : Sym V (.cls m)),
    QThm S (QF.and
      (QF.and
        (QF.and
          (QF.and
            (QF.and
              (QF.and ((α ↿ₖ R) ❘ₖ (T ↾ₖ β) =ₖ symLimBoth α (R ❘ₖ T) β)
                (symLimBoth α (R ❘ₖ T) β =ₖ (α ↿ₖ (R ❘ₖ T)) ↾ₖ β))
              ((α ↿ₖ (R ❘ₖ T)) ↾ₖ β =ₖ α ↿ₖ ((R ❘ₖ T) ↾ₖ β)))
            (α ↿ₖ ((R ❘ₖ T) ↾ₖ β) =ₖ ((α ↿ₖ R) ❘ₖ T) ↾ₖ β))
          (((α ↿ₖ R) ❘ₖ T) ↾ₖ β =ₖ α ↿ₖ (R ❘ₖ (T ↾ₖ β))))
        (α ↿ₖ (R ❘ₖ (T ↾ₖ β)) =ₖ (b35_24 α R T) ↾ₖ β))
      ((b35_24 α R T) ↾ₖ β =ₖ α ↿ₖ (b35_25 R T β)))

/- *35·26 `⊢.(α↿R)|(S↾β)=α↿(R|S)↾β={α↿(R|S)}↾β=α↿{(R|S)↾β}={(α↿R)|S)}↾β=α↿{R|(S↾β)}=(α↿R|S)↾β=α↿(R|S↾β)` -/
@[reducible] def b35_26_printed : String :=
  "⊢.(α↿R)|(S↾β)=α↿(R|S)↾β={α↿(R|S)}↾β=α↿{(R|S)↾β}={(α↿R)|S)}↾β=α↿{R|(S↾β)}=(α↿R|S)↾β=α↿(R|S↾β)"

/- *35·27 `α ↿ R | S ↾ β = (α ↿ R | S) ↾ β Df` -/
@[reducible] def b35_27 (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (β : Sym V (.cls m)) : Sym V (.rel k m) :=
  (b35_24 α R T) ↾ₖ β

/- *35·31 `⊢ . (R ↾ α) ↾ β = R ↾ (α ∩ β)` -/
def b35_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S ((R ↾ₖ α) ↾ₖ β =ₖ R ↾ₖ (α ∩ₖ β))

/- *35·32 `⊢ . α ↿ (β ↿ R) = (α ∩ β) ↿ R` -/
def b35_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (α ↿ₖ (β ↿ₖ R) =ₖ (α ∩ₖ β) ↿ₖ R)

/- *35·33 `⊢ . (α ↿ R ↾ β) ↾ γ = {α ↿ R ↾ (β ∩ γ)}` -/
def b35_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l))
    (γ : Sym V (.cls l)),
    QThm S ((symLimBoth α R β) ↾ₖ γ =ₖ symLimBoth α R (β ∩ₖ γ))

/- *35·34 `⊢ . α ↿ (β ↿ R ↾ γ) = {(α ∩ β) ↿ R ↾ γ}` -/
def b35_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls k))
    (γ : Sym V (.cls l)),
    QThm S (α ↿ₖ (symLimBoth β R γ) =ₖ symLimBoth (α ∩ₖ β) R γ)

/- *35·35 `⊢ . α ↿ R = (α ∩ DʻR) ↿ R` -/
def b35_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k)),
    QThm S (symDesc (𝐃ₖ ʻₖ R) fun u => α ↿ₖ R =ₖ (α ∩ₖ u) ↿ₖ R)

/- *35·351 `⊢ . R ↾ β = R ↾ (β ∩ ᗡʻR)` -/
def b35_351 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (β : Sym V (.cls l)),
    QThm S (symDesc (ᗡₖ ʻₖ R) fun u => R ↾ₖ β =ₖ R ↾ₖ (β ∩ₖ u))

/- *35·352 `⊢ . α ↿ R ↾ β = (α ∩ DʻR) ↿ R ↾ (β ∩ ᗡʻR)` -/
def b35_352 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k))
    (β : Sym V (.cls l)),
    QThm S (symDesc (𝐃ₖ ʻₖ R) fun u =>
      symDesc (ᗡₖ ʻₖ R) fun v => symLimBoth α R β =ₖ symLimBoth (α ∩ₖ u) R (β ∩ₖ v))

/- *35·354 `⊢ . (R ↾ α) | S = R | α ↿ S` -/
def b35_354 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (α : Sym V (.cls l)),
    QThm S ((R ↾ₖ α) ❘ₖ T =ₖ R ❘ₖ (α ↿ₖ T))

/- *35·41 `⊢ . (α ∪ α') ↿ R = α ↿ R ⊍ α' ↿ R` -/
def b35_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (α' : Sym V (.cls k)),
    QThm S ((α ∪ₖ α') ↿ₖ R =ₖ α ↿ₖ R ⊍ₖ α' ↿ₖ R)

/- *35·412 `⊢ . R ↾ (β ∪ β') = R ↾ β ⊍ R ↾ β'` -/
def b35_412 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (β' : Sym V (.cls l)),
    QThm S (R ↾ₖ (β ∪ₖ β') =ₖ R ↾ₖ β ⊍ₖ R ↾ₖ β')

/- *35·413 `⊢ . (α ∪ α') ↿ R ↾ (β ∪ β') = (α ↿ R ↾ β) ⊍ (α ↿ R ↾ β') ⊍ (α' ↿ R ↾ β) ⊍ (α' ↿ R ↾ β')` -/
def b35_413 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l))
    (α' : Sym V (.cls k)) (β' : Sym V (.cls l)),
    QThm S (symLimBoth (α ∪ₖ α') R (β ∪ₖ β') =ₖ symLimBoth α R β ⊍ₖ symLimBoth α R β' ⊍ₖ symLimBoth α' R β ⊍ₖ symLimBoth α' R β')

/- *35·42 `⊢ . α ↿ (R ⊍ S) = (α ↿ R) ⊍ (α ↿ S)` -/
def b35_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (α ↿ₖ (R ⊍ₖ T) =ₖ α ↿ₖ R ⊍ₖ α ↿ₖ T)

/- *35·421 `⊢ . (R ⊍ S) ↾ β = (R ↾ β) ⊍ (S ↾ β)` -/
def b35_421 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S ((R ⊍ₖ T) ↾ₖ β =ₖ R ↾ₖ β ⊍ₖ T ↾ₖ β)

/- *35·422 `⊢ . α ↿ (R ⊍ S) ↾ β = (α ↿ R ↾ β) ⊍ (α ↿ S ↾ β)` -/
def b35_422 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (α : Sym V (.cls k))
    (β : Sym V (.cls l)),
    QThm S (symLimBoth α (R ⊍ₖ T) β =ₖ symLimBoth α R β ⊍ₖ symLimBoth α T β)

/- *35·43 `⊢ : α ⊂ β . ⊃ . α ↿ R ⪽ β ↿ R` -/
def b35_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (α ⊂ₖ β) (α ↿ₖ R ⪽ₖ β ↿ₖ R))

/- *35·431 `⊢ : β ⊂ γ . ⊃ . R ↾ β ⪽ R ↾ γ` -/
def b35_431 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (γ : Sym V (.cls l)),
    QThm S (imp (β ⊂ₖ γ) (R ↾ₖ β ⪽ₖ R ↾ₖ γ))

/- *35·432 `⊢ : α ⊂ γ . β ⊂ δ . ⊃ . α ↿ R ↾ β ⪽ γ ↿ R ↾ δ` -/
def b35_432 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l))
    (γ : Sym V (.cls k)) (δ : Sym V (.cls l)),
    QThm S (imp (QF.and (α ⊂ₖ γ) (β ⊂ₖ δ)) (symLimBoth α R β ⪽ₖ symLimBoth γ R δ))

/- *35·44 `⊢ . α ↿ R ⪽ R` -/
def b35_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (α ↿ₖ R ⪽ₖ R)

/- *35·441 `⊢ . R ↾ β ⪽ R` -/
def b35_441 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (R ↾ₖ β ⪽ₖ R)

/- *35·442 `⊢ . α ↿ R ↾ β ⪽ R` -/
def b35_442 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (symLimBoth α R β ⪽ₖ R)

/- *35·451 `⊢ : DʻR ⊂ α . ⊃ . α ↿ R = R` -/
def b35_451 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun u => u ⊂ₖ α) (α ↿ₖ R =ₖ R))

/- *35·452 `⊢ : ᗡʻR ⊂ β . ⊃ . R ↾ β = R` -/
def b35_452 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun u => u ⊂ₖ β) (R ↾ₖ β =ₖ R))

/- *35·453 `⊢ : DʻR ⊂ α . ⊃ . α ↿ R ↾ β = R ↾ β` -/
def b35_453 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun u => u ⊂ₖ α) (symLimBoth α R β =ₖ R ↾ₖ β))

/- *35·454 `⊢ : ᗡʻR ⊂ β . ⊃ . α ↿ R ↾ β = α ↿ R` -/
def b35_454 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun u => u ⊂ₖ β) (symLimBoth α R β =ₖ α ↿ₖ R))

/- *35·46 `⊢ : R ⪽ S . ⊃ . α ↿ R ⪽ α ↿ S` -/
def b35_46 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (R ⪽ₖ T) (α ↿ₖ R ⪽ₖ α ↿ₖ T))

/- *35·461 `⊢ : R ⪽ S . ⊃ . R ↾ β ⪽ S ↾ β` -/
def b35_461 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (imp (R ⪽ₖ T) (R ↾ₖ β ⪽ₖ T ↾ₖ β))

/- *35·462 `⊢ : R ⪽ S . ⊃ . α ↿ R ↾ β ⪽ α ↿ S ↾ β` -/
def b35_462 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (α : Sym V (.cls k))
    (β : Sym V (.cls l)),
    QThm S (imp (R ⪽ₖ T) (symLimBoth α R β ⪽ₖ symLimBoth α T β))

/- *35·471 `⊢ : ᗡʻP ∩ α = Λ . ⊃ . P | (α ↿ R) = Λ̇` -/
def b35_471 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel m k)) (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun u => u ∩ₖ α =ₖ Λₖ) (P ❘ₖ (α ↿ₖ R) =ₖ Λ̇ₖ))

/- *35·472 `⊢ : DʻP ∩ α = Λ . ⊃ . (R ↾ α) | P = Λ̇` -/
def b35_472 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel l m)) (α : Sym V (.cls l)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ P) fun u => u ∩ₖ α =ₖ Λₖ) ((R ↾ₖ α) ❘ₖ P =ₖ Λ̇ₖ))

/- *35·473 `⊢ : ᗡʻP ∩ α = Λ . ⊃ . P | (α ↿ R ↾ β) = Λ̇` -/
def b35_473 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel m k)) (R : Sym V (.rel k l)) (α : Sym V (.cls k))
    (β : Sym V (.cls l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun u => u ∩ₖ α =ₖ Λₖ) (P ❘ₖ symLimBoth α R β =ₖ Λ̇ₖ))

/- *35·474 `⊢ : DʻP ∩ β = Λ . ⊃ . (α ↿ R ↾ β) | P = Λ̇` -/
def b35_474 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l))
    (P : Sym V (.rel l m)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ P) fun u => u ∩ₖ β =ₖ Λₖ) (symLimBoth α R β ❘ₖ P =ₖ Λ̇ₖ))

/- *35·48 `⊢ : ᗡʻP ⊂ α . ⊃ . P | (α ↿ R) = P | R` -/
def b35_48 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel m k)) (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun u => u ⊂ₖ α) (P ❘ₖ (α ↿ₖ R) =ₖ P ❘ₖ R))

/- *35·481 `⊢ : DʻR ⊂ β . ⊃ . (P ↾ β) | R = P | R` -/
def b35_481 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (R : Sym V (.rel l m)) (β : Sym V (.cls l)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun u => u ⊂ₖ β) ((P ↾ₖ β) ❘ₖ R =ₖ P ❘ₖ R))

/- *35·51 `⊢ . Cnvʻ(α ↿ R) = R̆ ↾ α` -/
def b35_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (α ↿ₖ R)) fun u => u =ₖ R̆ₖ ↾ₖ α)

/- *35·52 `⊢ . Cnvʻ(R ↾ β) = β ↿ R̆` -/
def b35_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (R ↾ₖ β)) fun u => u =ₖ β ↿ₖ R̆ₖ)

/- *35·53 `⊢ . Cnvʻ(α ↿ R ↾ β) = β ↿ R̆ ↾ α` -/
def b35_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (symLimBoth α R β)) fun u => u =ₖ symLimBoth β R̆ₖ α)

/- *35·61 `⊢ . Dʻ(α ↿ R) = α ∩ DʻR` -/
def b35_61 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k)),
    QThm S (symDesc (𝐃ₖ ʻₖ (α ↿ₖ R)) fun u => symDesc (𝐃ₖ ʻₖ R) fun v => u =ₖ α ∩ₖ v)

/- *35·62 `⊢ : α ⊂ DʻR . ⊃ . Dʻ(α ↿ R) = α` -/
def b35_62 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun u => α ⊂ₖ u) (symDesc (𝐃ₖ ʻₖ (α ↿ₖ R)) fun u => u =ₖ α))

/- *35·63 `⊢ : DʻR ⊂ α . ≡ . α ↿ R = R` -/
def b35_63 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (iff (symDesc (𝐃ₖ ʻₖ R) fun u => u ⊂ₖ α) (α ↿ₖ R =ₖ R))

/- *35·64 `⊢ . ᗡʻ(R ↾ β) = β ∩ ᗡʻR` -/
def b35_64 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (β : Sym V (.cls l)),
    QThm S (symDesc (ᗡₖ ʻₖ (R ↾ₖ β)) fun u => symDesc (ᗡₖ ʻₖ R) fun v => u =ₖ β ∩ₖ v)

/- *35·641 `⊢ : α ∩ DʻR = Λ . ⊃ . α ↿ R = Λ̇` -/
def b35_641 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun u => α ∩ₖ u =ₖ Λₖ) (α ↿ₖ R =ₖ Λ̇ₖ))

/- *35·642 `⊢ : α ∩ ᗡʻR = Λ . ⊃ . R ↾ α = Λ̇` -/
def b35_642 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun u => α ∩ₖ u =ₖ Λₖ) (R ↾ₖ α =ₖ Λ̇ₖ))

/- *35·643 `⊢ : α ∩ DʻR = Λ . ⊃ . α ↿ (R ⊍ S) = α ↿ S` -/
def b35_643 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun u => α ∩ₖ u =ₖ Λₖ) (α ↿ₖ (R ⊍ₖ T) =ₖ α ↿ₖ T))

/- *35·644 `⊢ : α ∩ ᗡʻR = Λ . ⊃ . (R ⊍ S) ↾ α = S ↾ α` -/
def b35_644 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun u => α ∩ₖ u =ₖ Λₖ) ((R ⊍ₖ T) ↾ₖ α =ₖ T ↾ₖ α))

/- *35·65 `⊢ : β ⊂ ᗡʻR . ⊃ . ᗡʻ(R ↾ β) = β` -/
def b35_65 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun u => β ⊂ₖ u) (symDesc (ᗡₖ ʻₖ (R ↾ₖ β)) fun u => u =ₖ β))

/- *35·66 `⊢ : ᗡʻR ⊂ β . ≡ . R ↾ β = R` -/
def b35_66 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (iff (symDesc (ᗡₖ ʻₖ R) fun u => u ⊂ₖ β) (R ↾ₖ β =ₖ R))

/- *35·671 `⊢ . Dʻ(R | S) = Dʻ(R ↾ DʻS)` -/
def b35_671 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {T : Sym V (.rel l m)} (hT : QThm S (symGiven T)),
    QThm S (symDesc (𝐃ₖ ʻₖ (R ❘ₖ T)) fun u =>
      symDesc (symFnVia 𝐃ₖ (fun δ => R ↾ₖ δ) (𝐃ₖ ʻₖ T)) fun v => u =ₖ v)

/- *35·672 `⊢ . ᗡʻ(R | S) = ᗡʻ(ᗡʻR ↿ S)` -/
def b35_672 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (T : Sym V (.rel l m)),
    QThm S (symDesc (ᗡₖ ʻₖ (R ❘ₖ T)) fun u =>
      symDesc (symFnVia ᗡₖ (fun δ => δ ↿ₖ T) (ᗡₖ ʻₖ R)) fun v => u =ₖ v)

/- *35·68 `⊢ : α ∩ β = Λ . ⊃ . (α ↿ R ↾ β)² = Λ̇` -/
def b35_68 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (α ∩ₖ β =ₖ Λₖ) ((symLimBoth α R β) ❘ₖ (symLimBoth α R β) =ₖ Λ̇ₖ))

/- *35·7 `⊢ : φ{(R ↾ β)ʻy} . ≡ . y ∈ β . φ(Rʻy)` -/
def b35_7 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (y : Sym V l)
    (φ : Sym V k → QF V),
    QThm S (iff (symDesc ((R ↾ₖ β) ʻₖ y) φ) (QF.and (y ∈ₖ β) (symDesc (R ʻₖ y) φ)))

/- *35·71 `⊢ :. y ∈ β . ⊃_{y} . Rʻy = Sʻy : ⊃ . R ↾ β = S ↾ β` -/
def b35_71 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (imp
      (symAll fun (y : Sym V l) => imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v))
      (R ↾ₖ β =ₖ T ↾ₖ β))

/- *35·75 `⊢ . Λ ↿ R = R ↾ Λ = Λ ↿ R ↾ β = α ↿ R ↾ Λ = Λ̇` -/
def b35_75 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (QF.and
      (QF.and (QF.and (Λₖ ↿ₖ R =ₖ R ↾ₖ Λₖ) (R ↾ₖ Λₖ =ₖ symLimBoth Λₖ R β)) (symLimBoth Λₖ R β =ₖ symLimBoth α R Λₖ))
      (symLimBoth α R Λₖ =ₖ Λ̇ₖ))

/- *35·76 `⊢ . V ↿ R = R ↾ V = V ↿ R ↾ V = R` -/
def b35_76 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (QF.and
      (QF.and (𝐕ₖ ↿ₖ R =ₖ R ↾ₖ 𝐕ₖ) (R ↾ₖ 𝐕ₖ =ₖ symLimBoth 𝐕ₖ R 𝐕ₖ))
      (symLimBoth 𝐕ₖ R 𝐕ₖ =ₖ R))

/- *35·81 `⊢ : x(α ↿ V̇)y . ≡ . x ∈ α` -/
def b35_81 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (iff (symHolds x (α ↿ₖ 𝐕̇ₖ) y) (x ∈ₖ α))

/- *35·812 `⊢ : x(V̇ ↾ β)y . ≡ . y ∈ β` -/
def b35_812 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls l)) {x : Sym V k} (hx : QThm S (symGiven x))
    (y : Sym V l),
    QThm S (iff (symHolds x (𝐕̇ₖ ↾ₖ β) y) (y ∈ₖ β))

/- *35·82 `⊢ . α ↑ β = α ↿ V̇ ↾ β` -/
def b35_82 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (α ⇡ₖ β =ₖ symLimBoth α 𝐕̇ₖ β)

/- *35·822 `⊢ . α ↿ R ↾ β = R ∩̇ (α ↑ β)` -/
def b35_822 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (symLimBoth α R β =ₖ R ∩̇ₖ (α ⇡ₖ β))

/- *35·83 `⊢ : DʻR ⊂ α . ᗡʻR ⊂ β . ≡ . R ⪽ α ↑ β` -/
def b35_83 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k))
    (β : Sym V (.cls l)),
    QThm S (iff
      (QF.and (symDesc (𝐃ₖ ʻₖ R) fun u => u ⊂ₖ α) (symDesc (ᗡₖ ʻₖ R) fun u => u ⊂ₖ β))
      (R ⪽ₖ α ⇡ₖ β))

/- *35·831 `⊢ . -̇(α ↑ β) = (-α ↑ β) ⊍ (α ↑ -β) ⊍ (-α ↑ -β)` -/
def b35_831 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (∸ₖ(α ⇡ₖ β) =ₖ (−ₖα ⇡ₖ β) ⊍ₖ (α ⇡ₖ −ₖβ) ⊍ₖ (−ₖα ⇡ₖ −ₖβ))

/- *35·832 `-̇(α ↿ R ↾ β) = (-α ↑ β) ⊍ (α ↑ -β) ⊍ (-α ↑ -β) ⊍ -̇R` -/
def b35_832 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (∸ₖ(symLimBoth α R β) =ₖ (−ₖα ⇡ₖ β) ⊍ₖ (α ⇡ₖ −ₖβ) ⊍ₖ (−ₖα ⇡ₖ −ₖβ) ⊍ₖ ∸ₖR)

/- *35·832 `-̇(α ↿ R ↾ β) = (-α ↑ β) ⊍ (α ↑ -β) ⊍ (-α ↑ -β) ⊍ -̇R` -/
@[reducible] def b35_832_printed (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)) : QF V :=
  ∸ₖ(symLimBoth α R β) =ₖ (−ₖα ⇡ₖ β) ⊍ₖ (α ⇡ₖ −ₖβ) ⊍ₖ (−ₖα ⇡ₖ −ₖβ) ⊍ₖ ∸ₖR

/- *35·834 `⊢ . (α ↑ β) ∩̇ (γ ↑ δ) = (α ∩ γ) ↑ (β ∩ δ)` -/
def b35_834 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) (γ : Sym V (.cls k))
    (δ : Sym V (.cls l)),
    QThm S ((α ⇡ₖ β) ∩̇ₖ (γ ⇡ₖ δ) =ₖ (α ∩ₖ γ) ⇡ₖ (β ∩ₖ δ))

/- *35·84 `⊢ . Cnvʻ(α ↑ β) = β ↑ α` -/
def b35_84 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (α ⇡ₖ β)) fun u => u =ₖ β ⇡ₖ α)

/- *35·85 `⊢ : ∃!β . ⊃ . Dʻ(α ↑ β) = α` -/
def b35_85 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (β : Sym V (.cls l)),
    QThm S (imp (∃!ₖ β) (symDesc (𝐃ₖ ʻₖ (α ⇡ₖ β)) fun u => u =ₖ α))

/- *35·86 `⊢ : ∃!α . ⊃ . ᗡʻ(α ↑ β) = β` -/
def b35_86 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (imp (∃!ₖ α) (symDesc (ᗡₖ ʻₖ (α ⇡ₖ β)) fun u => u =ₖ β))

/- *35·86 `If either α or β is null, so is α ↑ β` -/
def b35_86_null : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (imp (QF.or (α =ₖ Λₖ) (β =ₖ Λₖ)) (α ⇡ₖ β =ₖ Λ̇ₖ))

/- *35·87 `⊢ : ∃̇!(α ↑ β) . ≡ . ∃!α . ∃!β` -/
def b35_87 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (iff (∃̇!ₖ (α ⇡ₖ β)) (QF.and (∃!ₖ α) (∃!ₖ β)))

/- *35·88 `⊢ :. α ↑ β = Λ̇ . ≡ : α = Λ . ∨ . β = Λ` -/
def b35_88 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (iff (α ⇡ₖ β =ₖ Λ̇ₖ) (QF.or (α =ₖ Λₖ) (β =ₖ Λₖ)))

/- *35·881 `⊢ : ᗡʻR ⊂ α . ⊃ . R | (α ↑ β) = DʻR ↑ β` -/
def b35_881 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel m k)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun u => u ⊂ₖ α) (symDesc (𝐃ₖ ʻₖ R) fun u => R ❘ₖ (α ⇡ₖ β) =ₖ u ⇡ₖ β))

/- *35·882 `⊢ : DʻR ⊂ β . ⊃ . (α ↑ β) | R = α ↑ ᗡʻR` -/
def b35_882 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel l m)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun u => u ⊂ₖ β) (symDesc (ᗡₖ ʻₖ R) fun u => (α ⇡ₖ β) ❘ₖ R =ₖ α ⇡ₖ u))

/- *35·89 `⊢ : ∃!β . ⊃ . (α ↑ β) | (β ↑ γ) = (α ↑ γ) : ∼∃!β . ⊃ . (α ↑ β) | (β ↑ γ) = Λ̇` -/
def b35_89 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) (γ : Sym V (.cls m)),
    QThm S (QF.and (imp (∃!ₖ β) ((α ⇡ₖ β) ❘ₖ (β ⇡ₖ γ) =ₖ α ⇡ₖ γ))
      (imp (QF.neg (∃!ₖ β)) ((α ⇡ₖ β) ❘ₖ (β ⇡ₖ γ) =ₖ Λ̇ₖ)))

/- *35·891 `⊢ :. ∃!β . ∨ . ∼∃!α : ⊃ . (α ↑ β) | (β ↑ α) = (α ↑ α)` -/
def b35_891 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (imp (QF.or (∃!ₖ β) (QF.neg (∃!ₖ α))) ((α ⇡ₖ β) ❘ₖ (β ⇡ₖ α) =ₖ α ⇡ₖ α))

/- *35·892 `⊢ : (α ↑ α)² = (α ↑ α)` -/
def b35_892 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S ((α ⇡ₖ α) ❘ₖ (α ⇡ₖ α) =ₖ α ⇡ₖ α)

/- *35·895 `⊢ : α ∩ β = Λ . ⊃ . (α ↑ β)² = Λ̇` -/
def b35_895 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (α ∩ₖ β =ₖ Λₖ) ((α ⇡ₖ β) ❘ₖ (α ⇡ₖ β) =ₖ Λ̇ₖ))

/- *35·9 `⊢ . Dʻ(α ↑ α) = ᗡʻ(α ↑ α) = Cʻ(α ↑ α) = α` -/
def b35_9 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (QF.and
      (QF.and
        (symDesc (𝐃ₖ ʻₖ (α ⇡ₖ α)) fun u => symDesc (ᗡₖ ʻₖ (α ⇡ₖ α)) fun v => u =ₖ v)
        (symDesc (ᗡₖ ʻₖ (α ⇡ₖ α)) fun u => symDesc (𝐂ₖ ʻₖ (α ⇡ₖ α)) fun v => u =ₖ v))
      (symDesc (𝐂ₖ ʻₖ (α ⇡ₖ α)) fun u => u =ₖ α))

/- *35·91 `⊢ : R ⪽ α ↑ α . ≡ . CʻR ⊂ α` -/
def b35_91 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k)),
    QThm S (iff (R ⪽ₖ α ⇡ₖ α) (symDesc (𝐂ₖ ʻₖ R) fun u => u ⊂ₖ α))

/- *35·92 `⊢ :. (∃ α) . P = α ↑ α . ⊃ : R ⪽ P . ≡ . CʻR ⊂ CʻP` -/
def b35_92 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (imp (symEx fun (α : Sym V (.cls k)) => P =ₖ α ⇡ₖ α)
      (iff (R ⪽ₖ P) (symDesc (𝐂ₖ ʻₖ R) fun u => symDesc (𝐂ₖ ʻₖ P) fun v => u ⊂ₖ v)))

/- *35·93 `⊢ : (R) . φ(DʻR) . ≡ . (α) . φα` -/
def b35_93 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {φ : Sym V (.cls k) → QF V} (hφ : Kind.Ext S (Arg.el (.cls k)) φ),
    QThm S (iff
      (symAll fun (R : Sym V (.rel k l)) => symDesc (𝐃ₖ ʻₖ R) φ)
      (symAll fun (α : Sym V (.cls k)) => φ α))

/- *35·931 `⊢ : (R) . φ(ᗡʻR) . ≡ . (α) . φα` -/
def b35_931 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {φ : Sym V (.cls k) → QF V} (hφ : Kind.Ext S (Arg.el (.cls k)) φ),
    QThm S (iff
      (symAll fun (R : Sym V (.rel l k)) => symDesc (ᗡₖ ʻₖ R) φ)
      (symAll fun (α : Sym V (.cls k)) => φ α))

/- *35·932 `⊢ : (R) . φ(CʻR) . ≡ . (α) . φα` -/
def b35_932 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {φ : Sym V (.cls k) → QF V} (hφ : Kind.Ext S (Arg.el (.cls k)) φ),
    QThm S (iff
      (symAll fun (R : Sym V (.rel k k)) => symDesc (𝐂ₖ ʻₖ R) φ)
      (symAll fun (α : Sym V (.cls k)) => φ α))

/- *35·94 `⊢ : (∃ R) . φ(DʻR) . ≡ . (∃ α) . φα` -/
def b35_94 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (φ : Sym V (.cls k) → QF V),
    QThm S (iff (symEx fun (R : Sym V (.rel k l)) => symDesc (𝐃ₖ ʻₖ R) φ)
      (symEx fun (α : Sym V (.cls k)) => φ α))

/- *35·941 `⊢ : (∃ R) . φ(ᗡʻR) . ≡ . (∃ α) . φα` -/
def b35_941 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (φ : Sym V (.cls k) → QF V),
    QThm S (iff (symEx fun (R : Sym V (.rel l k)) => symDesc (ᗡₖ ʻₖ R) φ)
      (symEx fun (α : Sym V (.cls k)) => φ α))

/- *35·942 `⊢ : (∃ R) . φ(CʻR) . ≡ . (∃ α) . φα` -/
def b35_942 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (φ : Sym V (.cls k) → QF V),
    QThm S (iff (symEx fun (R : Sym V (.rel k k)) => symDesc (𝐂ₖ ʻₖ R) φ)
      (symEx fun (α : Sym V (.cls k)) => φ α))

end PM

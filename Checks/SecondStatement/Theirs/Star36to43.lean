import PM.KindImages
import PM.KindReferents
/- ✱36 to ✱43: PM's propositions as another AI model put them in Lean, not of the maker of the one that wrote the library.
README.md in this folder says from what it worked, what of ours it saw, and what was changed in its text. The numbered propositions
are definitions of propositions here. Their proofs are not supplied. -/

namespace PM
open QF
open Arg (Sym)

variable {V : Ty → Type} {k l m n i j : Arg}

/- *36·01 `P ⥏ α = α ↿ P ↾ α Df` -/
@[reducible] def b36_01 (P : Sym V (.rel k k)) (α : Sym V (.cls k)) : Sym V (.rel k k) :=
  symLimBoth α P α

/- After *36·01 `P ⥏ ʻα and ⥏ αʻP will both mean P ⥏ α` -/
def b36_01_text : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S
      (QF.and
        (symDesc ((opLeft (k := .rel k k) (l := .cls k) (m := .rel k k) symLimFld P) ʻₖ α) fun δ₁ =>
          (symDesc ((symLimFldR α) ʻₖ P) fun δ₂ => (δ₁ =ₖ δ₂)))
        (symDesc ((symLimFldR α) ʻₖ P) fun δ₁ => (δ₁ =ₖ (P ⥏ₖ α))))

/- *36·11 `⊢ . P ⥏ α = α ↿ P ↾ α` -/
def b36_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)),
    QThm S ((P ⥏ₖ α) =ₖ (symLimBoth α P α))

/- *36·13 `⊢ : x (P ⥏ α) y . ≡ . x,y ∈ α . xPy` -/
def b36_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (P : Sym V (.rel k k)) (α : Sym V (.cls k)) (y : Sym V k),
    QThm S (iff (symHolds x (P ⥏ₖ α) y) (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (symHolds x P y)))

/- *36·2 `⊢ . P ⥏ α ∩̇ Q ⥏ β = (P ∩̇ Q) ⥏ (α ∩ β)` -/
def b36_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) (Q : Sym V (.rel k k)) (β : Sym V (.cls k)),
    QThm S (((P ⥏ₖ α) ∩̇ₖ (Q ⥏ₖ β)) =ₖ ((P ∩̇ₖ Q) ⥏ₖ (α ∩ₖ β)))

/- *36·201 `⊢ . P ⥏ α ∩̇ P ⥏ β = P ⥏ (α ∩ β)` -/
def b36_201 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (((P ⥏ₖ α) ∩̇ₖ (P ⥏ₖ β)) =ₖ (P ⥏ₖ (α ∩ₖ β)))

/- *36·202 `⊢ . P ⥏ α ∩̇ Q ⥏ α = (P ∩̇ Q) ⥏ α` -/
def b36_202 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) (Q : Sym V (.rel k k)),
    QThm S (((P ⥏ₖ α) ∩̇ₖ (Q ⥏ₖ α)) =ₖ ((P ∩̇ₖ Q) ⥏ₖ α))

/- *36·203 `⊢ . P ⥏ α ∩̇ Q = (P ∩̇ Q) ⥏ α` -/
def b36_203 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) (Q : Sym V (.rel k k)),
    QThm S (((P ⥏ₖ α) ∩̇ₖ Q) =ₖ ((P ∩̇ₖ Q) ⥏ₖ α))

/- *36·21 `⊢ . (P ⥏ α) ⥏ β = P ⥏ (α ∩ β)` -/
def b36_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (((P ⥏ₖ α) ⥏ₖ β) =ₖ (P ⥏ₖ (α ∩ₖ β)))

/- *36·22 `⊢ . (P ⥏ α) | (Q ⥏ α) ⥏ (P | Q) ⥏ α` -/
def b36_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) (Q : Sym V (.rel k k)),
    QThm S (((P ⥏ₖ α) ❘ₖ (Q ⥏ₖ α)) ⪽ₖ ((P ❘ₖ Q) ⥏ₖ α))

/- *36·23 `⊢ . (P ⊍ Q) ⥏ α = P ⥏ α ⊍ Q ⥏ α` -/
def b36_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel k k)) (α : Sym V (.cls k)),
    QThm S (((P ⊍ₖ Q) ⥏ₖ α) =ₖ ((P ⥏ₖ α) ⊍ₖ (Q ⥏ₖ α)))

/- *36·24 `⊢ : α ⊂ β . ⊃ . P ⥏ α ⥏ P ⥏ β` -/
def b36_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)) (P : Sym V (.rel k k)),
    QThm S (imp (α ⊂ₖ β) ((P ⥏ₖ α) ⪽ₖ (P ⥏ₖ β)))

/- *36·241 `⊢ : P ⥏ Q . ⊃ . P ⥏ α ⥏ Q ⥏ α` -/
def b36_241 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel k k)) (α : Sym V (.cls k)),
    QThm S (imp (P ⪽ₖ Q) ((P ⥏ₖ α) ⪽ₖ (Q ⥏ₖ α)))

/- *36·25 `⊢ : CʻP ⊂ α . ≡ . P ⥏ α = P` -/
def b36_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)),
    QThm S (iff (symDesc (𝐂ₖ ʻₖ P) fun δ₁ => (δ₁ ⊂ₖ α)) ((P ⥏ₖ α) =ₖ P))

/- *36·26 `⊢ : CʻP ∩ α = Λ . ⊃ . P | (Q ⥏ α) = Λ̇ . (Q ⥏ α) | P = Λ̇` -/
def b36_26 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) (Q : Sym V (.rel k k)),
    QThm S
      (imp
        (symDesc (𝐂ₖ ʻₖ P) fun δ₁ => ((δ₁ ∩ₖ α) =ₖ Λₖ))
        (QF.and ((P ❘ₖ (Q ⥏ₖ α)) =ₖ Λ̇ₖ) (((Q ⥏ₖ α) ❘ₖ P) =ₖ Λ̇ₖ)))

/- *36·27 `⊢ : P ⥏ Λ = Λ̇` -/
def b36_27 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)),
    QThm S ((P ⥏ₖ Λₖ) =ₖ Λ̇ₖ)

/- *36·28 `⊢ . P ⥏ V = P` -/
def b36_28 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)),
    QThm S ((P ⥏ₖ 𝐕ₖ) =ₖ P)

/- *36·29 `⊢ . P ⥏ α = P ∩̇ α ↑ α` -/
def b36_29 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)),
    QThm S ((P ⥏ₖ α) =ₖ (P ∩̇ₖ (α ⇡ₖ α)))

/- *36·3 `⊢ . P ⥏ α = P ⥏ (α ∩ CʻP)` -/
def b36_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) (α : Sym V (.cls k)),
    QThm S (symDesc (𝐂ₖ ʻₖ P) fun δ₁ => ((P ⥏ₖ α) =ₖ (P ⥏ₖ (α ∩ₖ δ₁))))

/- *36·31 `⊢ : α ∩ CʻP = Λ . ⊃ . P ⥏ a = Λ̇` -/
def b36_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (P : Sym V (.rel k k)),
    QThm S (imp (symDesc (𝐂ₖ ʻₖ P) fun δ₁ => ((α ∩ₖ δ₁) =ₖ Λₖ)) ((P ⥏ₖ α) =ₖ Λ̇ₖ))

/- *36·31 `⊢ : α ∩ CʻP = Λ . ⊃ . P ⥏ a = Λ̇` -/
def b36_31_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (P : Sym V (.rel k k)) (δ : Sym V (.cls k)),
    QThm S (imp (symDesc (𝐂ₖ ʻₖ P) fun δ₁ => ((α ∩ₖ δ₁) =ₖ Λₖ)) ((P ⥏ₖ δ) =ₖ Λ̇ₖ))

/- *36·32 `⊢ : α ∩ CʻP = β ∩ CʻP . ⊃ . P ⥏ α = P ⥏ β` -/
def b36_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (P : Sym V (.rel k k)) (β : Sym V (.cls k)),
    QThm S
      (imp
        (symDesc (𝐂ₖ ʻₖ P) fun δ₁ => (symDesc (𝐂ₖ ʻₖ P) fun δ₂ => ((α ∩ₖ δ₁) =ₖ (β ∩ₖ δ₂))))
        ((P ⥏ₖ α) =ₖ (P ⥏ₖ β)))

/- *36·33 `⊢ . P ⥏ CʻP = P` -/
def b36_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)),
    QThm S (symDesc (𝐂ₖ ʻₖ P) fun δ₁ => ((P ⥏ₖ δ₁) =ₖ P))

/- *36·34 `⊢ . CnvʻP ⥏ α = (P̆) ⥏ α` -/
def b36_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (P ⥏ₖ α)) fun δ₁ => (δ₁ =ₖ (P̆ₖ ⥏ₖ α)))

/- *36·35 `⊢ . (P ⥏ α)² ⥏ (P²) ⥏ α` -/
def b36_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)),
    QThm S (((P ⥏ₖ α) ❘ₖ (P ⥏ₖ α)) ⪽ₖ ((P ❘ₖ P) ⥏ₖ α))

/- *36·4 `⊢ :. α ∩ DʻR = Λ . ∨ . α ∩ ᗡʻR = Λ : ⊃ . (R ⊍ S) ⥏ α = S ⥏ α` -/
def b36_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k k)) (T : Sym V (.rel k k)),
    QThm S
      (imp
        (QF.or (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => ((α ∩ₖ δ₁) =ₖ Λₖ)) (symDesc (ᗡₖ ʻₖ R) fun δ₁ => ((α ∩ₖ δ₁) =ₖ Λₖ)))
        (((R ⊍ₖ T) ⥏ₖ α) =ₖ (T ⥏ₖ α)))

/- *37·01 `Rʻʻβ = x̂{(∃y) . y ∈ β . xRy} Df` -/
@[reducible] def b37_01 (R : Sym V (.rel k l)) (β : Sym V (.cls l)) : Sym V (.cls k) :=
  fun x => symEx fun (y : Sym V l) => QF.and (y ∈ₖ β) (symHolds x R y)

/- *37·02 `R_∈ = α̂β̂(α = Rʻʻβ) Df` -/
@[reducible] def b37_02 (R : Sym V (.rel k l)) : Sym V (.rel (.cls k) (.cls l)) :=
  fun α β => α =ₖ R ʻʻₖ β

/- *37·03 `R̆_∈ = CnvʻR_∈ Df` -/
@[reducible] def b37_03 (R : Sym V (.rel k l)) : Sym V (.rel (.cls l) (.cls k)) → QF V :=
  𝐂𝐧𝐯ₖ ʻₖ symEps R

/- After *37·03 `(R̆)_∈ and Cnvʻ(R_∈), which are not equal.` -/
def b37_03_text : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symEx fun (R : Sym V (.rel k l)) =>
      symDesc (𝐂𝐧𝐯ₖ ʻₖ symEps R) fun T => symEps R̆ₖ ≠ₖ T)

/- *37·04 `Rʻʻʻκ = R_∈ʻʻκ Df` -/
@[reducible] def b37_04 (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))) : Sym V (.cls (.cls k)) :=
  symEps R ʻʻₖ κ

/- *37·05 `E‼Rʻʻβ .=: y ∈ β . ⊃_{y} . E!Rʻy Df` -/
@[reducible] def b37_05 (R : Sym V (.rel k l)) (β : Sym V (.cls l)) : QF V :=
  symAll fun (y : Sym V l) => imp (y ∈ₖ β) (symE (R ʻₖ y))

/- After *37·05 `Dʻʻλ is the class of the domains of these relations.` -/
def b37_05_text1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S
      ((𝐃ₖ ʻʻₖ lam) =ₖ
         ((fun (α : Sym V (.cls k)) =>
            (symEx fun (R : Sym V (.rel k l)) => (QF.and (R ∈ₖ lam) (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => (α =ₖ δ₁))))) : Sym V (.cls (.cls k))))

/- After *37·05 `If y ∈ β, Rʻy exists and is a member of α, while conversely, if x ∈ α, R̆ʻx exists and is a member of β, then α = Rʻʻβ.` -/
def b37_05_text2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (R : Sym V (.rel l k))
    {α : Sym V (.cls l)} (hα : QThm S (symGiven α)),
    QThm S
      (imp
        (QF.and
          (symAll fun (y : Sym V k) =>
            (imp (y ∈ₖ β) (QF.and (symE (R ʻₖ y)) (symDesc (R ʻₖ y) fun δ₁ => (δ₁ ∈ₖ α)))))
          (symAll fun (x : Sym V l) =>
            (imp (x ∈ₖ α) (QF.and (symE (R̆ₖ ʻₖ x)) (symDesc (R̆ₖ ʻₖ x) fun δ₁ => (δ₁ ∈ₖ β))))))
        (α =ₖ (R ʻʻₖ β)))

-- For the prose on segments and limits on pp. 295 and 320.
@[reducible] def b37Series (R : Sym V (.rel k k)) : QF V :=
  QF.and (QF.and (symAll fun (x : Sym V k) => .neg (symHolds x R x)) (R ❘ₖ R ⪽ₖ R))
    (symAll fun (x : Sym V k) => symAll fun (y : Sym V k) =>
      imp (QF.and (QF.and (x ∈ₖ symFldCls R) (y ∈ₖ symFldCls R)) (x ≠ₖ y))
        (.or (symHolds x R y) (symHolds y R x)))

@[reducible] def b37Upper (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (x : Sym V k) : QF V :=
  QF.and (x ∈ₖ symFldCls R)
    (symAll fun (y : Sym V k) => imp (y ∈ₖ β) (.or (symHolds y R x) (y =ₖ x)))

@[reducible] def b37Sup (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (x : Sym V k) : QF V :=
  QF.and (b37Upper R β x)
    (symAll fun (u : Sym V k) => imp (b37Upper R β u) (.or (symHolds x R u) (x =ₖ u)))

/- After *37·05 `In any series, if β has either a limit or a maximum, say x, Rʻʻβ will be R⃗ʻx.` -/
def b37_05_text3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (x : Sym V k),
    QThm S (imp (QF.and (QF.and (b37Series R) (symDesc (𝐂ₖ ʻₖ R) fun δ => β ⊂ₖ δ)) (b37Sup R β x))
      (symDesc (R⃗ₖ ʻₖ x) fun δ => R ʻʻₖ β =ₖ δ))

/- After *37·33 `PʻʻQʻʻʻκ = (P | Q_∈)ʻʻκ` -/
def b37_33_text : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k (.cls l))) (Q : Sym V (.rel l m)) (κ : Sym V (.cls (.cls m))),
    QThm S ((P ʻʻₖ (Q ʻʻʻₖ κ)) =ₖ ((P ❘ₖ (symEps Q)) ʻʻₖ κ))

/- *37·1 `⊢ : x ∈ Rʻʻβ . ≡ . (∃y) . y ∈ β . xRy` -/
def b37_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (iff (x ∈ₖ (R ʻʻₖ β)) (symEx fun (y : Sym V l) => (QF.and (y ∈ₖ β) (symHolds x R y))))

/- *37·101 `⊢ : α R_∈ β . ≡ . α = Rʻʻβ` -/
def b37_101 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l))
    {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (iff (symHolds α (symEps R) β) (α =ₖ (R ʻʻₖ β)))

/- *37·102 `⊢ : α(R̆)_∈ β . ≡ . α = R̆ʻʻβ` -/
def b37_102 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel l k))
    {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (iff (symHolds α (symEps R̆ₖ) β) (α =ₖ (R̆ₖ ʻʻₖ β)))

/- *37·103 `⊢ : α ∈ Rʻʻʻκ . ≡ . (∃β) . β ∈ κ . α = Rʻʻβ . ≡ . α ∈ R_∈ʻʻκ` -/
def b37_103 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))),
    QThm S
      (QF.and
        (iff (α ∈ₖ (R ʻʻʻₖ κ)) (symEx fun (β : Sym V (.cls l)) => (QF.and (β ∈ₖ κ) (α =ₖ (R ʻʻₖ β)))))
        (iff (symEx fun (β : Sym V (.cls l)) => (QF.and (β ∈ₖ κ) (α =ₖ (R ʻʻₖ β)))) (α ∈ₖ ((symEps R) ʻʻₖ κ))))

/- *37·104 `⊢ :. E‼Rʻʻβ . ≡ : y ∈ β . ⊃_{y} . E!Rʻy` -/
def b37_104 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (iff (E‼ₖ R ʻʻ β) (symAll fun (y : Sym V l) => (imp (y ∈ₖ β) (symE (R ʻₖ y)))))

/- *37·105 `⊢ : x ∈ R̆ʻʻβ . ≡ . (∃y) . y ∈ β . yRx` -/
def b37_105 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (R : Sym V (.rel l k)) (β : Sym V (.cls l)),
    QThm S (iff (x ∈ₖ (R̆ₖ ʻʻₖ β)) (symEx fun (y : Sym V l) => (QF.and (y ∈ₖ β) (symHolds y R x))))

/- *37·106 `⊢ :. E!Rʻx . ⊃ : x ∈ R̆ʻʻβ . ≡ . Rʻx ∈ β` -/
def b37_106 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V l) (β : Sym V (.cls k)),
    QThm S (imp (symE (R ʻₖ x)) (iff (x ∈ₖ (R̆ₖ ʻʻₖ β)) (symDesc (R ʻₖ x) fun δ₁ => (δ₁ ∈ₖ β))))

/- *37·11 `⊢ . R_∈ʻβ = Rʻʻβ` -/
def b37_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (symDesc ((symEps R) ʻₖ β) fun δ₁ => (δ₁ =ₖ (R ʻʻₖ β)))

/- *37·111 `⊢ . E!R_∈ʻβ` -/
def b37_111 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (symE ((symEps R) ʻₖ β))

/- *37·12 `⊢ : (β) . Rʻʻβ = Qʻβ . ≡ . R_∈ = Q` -/
def b37_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel (.cls k) (.cls l))),
    QThm S (iff (symAll fun (β : Sym V (.cls l)) => (symDesc (Q ʻₖ β) fun δ₁ => ((R ʻʻₖ β) =ₖ δ₁))) ((symEps R) =ₖ Q))

/- *37·13 `⊢ : P = Q . ⊃ . Pʻʻβ = Qʻʻβ` -/
def b37_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (imp (P =ₖ Q) ((P ʻʻₖ β) =ₖ (Q ʻʻₖ β)))

/- *37·131 `⊢ : P = Q . ⊃ . P_∈ = Q_∈` -/
def b37_131 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)),
    QThm S (imp (P =ₖ Q) ((symEps P) =ₖ (symEps Q)))

/- *37·14 `⊢ : P = Q . ≡ . P_∈ = Q_∈` -/
def b37_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)),
    QThm S (iff (P =ₖ Q) ((symEps P) =ₖ (symEps Q)))

/- *37·15 `⊢ . Rʻʻα ⊂ DʻR` -/
def b37_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls l)),
    QThm S (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => ((R ʻʻₖ α) ⊂ₖ δ₁))

/- *37·16 `⊢ . R̆ʻʻα ⊂ ᗡʻR` -/
def b37_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k)),
    QThm S (symDesc (ᗡₖ ʻₖ R) fun δ₁ => ((R̆ₖ ʻʻₖ α) ⊂ₖ δ₁))

/- *37·17 `⊢ :. Rʻʻβ ⊂ α . ≡ : y ∈ β . xRy . ⊃_{x,y} . x ∈ α` -/
def b37_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (α : Sym V (.cls k)),
    QThm S
      (iff
        ((R ʻʻₖ β) ⊂ₖ α)
        (symAll fun (x : Sym V k) =>
          (symAll fun (y : Sym V l) => (imp (QF.and (y ∈ₖ β) (symHolds x R y)) (x ∈ₖ α)))))

/- *37·171 `⊢ :. R̆ʻʻα ⊂ β . ≡ : x ∈ α . xRy . ⊃_{x,y} . y ∈ β` -/
def b37_171 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S
      (iff
        ((R̆ₖ ʻʻₖ α) ⊂ₖ β)
        (symAll fun (x : Sym V k) =>
          (symAll fun (y : Sym V l) => (imp (QF.and (x ∈ₖ α) (symHolds x R y)) (y ∈ₖ β)))))

/- *37·18 `⊢ : y ∈ β . ⊃ . R⃗ʻy ⊂ Rʻʻβ` -/
def b37_18 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (y : Sym V k) (β : Sym V (.cls k)) (R : Sym V (.rel l k)),
    QThm S (imp (y ∈ₖ β) (symDesc (R⃗ₖ ʻₖ y) fun δ₁ => (δ₁ ⊂ₖ (R ʻʻₖ β))))

/- *37·181 `⊢ : x ∈ α . ⊃ . R⃖ʻx ⊂ R̆ʻʻα` -/
def b37_181 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)) (R : Sym V (.rel k l)),
    QThm S (imp (x ∈ₖ α) (symDesc (R⃖ₖ ʻₖ x) fun δ₁ => (δ₁ ⊂ₖ (R̆ₖ ʻʻₖ α))))

/- *37·2 `⊢ : α ⊂ β . ⊃ . Pʻʻα ⊂ Pʻʻβ` -/
def b37_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)) (P : Sym V (.rel l k)),
    QThm S (imp (α ⊂ₖ β) ((P ʻʻₖ α) ⊂ₖ (P ʻʻₖ β)))

/- *37·201 `⊢ : P ⪽ Q . ⊃ . Pʻʻα ⊂ Qʻʻα` -/
def b37_201 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S (imp (P ⪽ₖ Q) ((P ʻʻₖ α) ⊂ₖ (Q ʻʻₖ α)))

/- *37·202 `⊢ : a ⊂ β . P ⪽ Q . ⊃ . Pʻʻα ⊂ Qʻʻβ` -/
def b37_202 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)) (P : Sym V (.rel l k)) (Q : Sym V (.rel l k)),
    QThm S (imp (QF.and (α ⊂ₖ β) (P ⪽ₖ Q)) ((P ʻʻₖ α) ⊂ₖ (Q ʻʻₖ β)))

/- *37·202 `⊢ : a ⊂ β . P ⪽ Q . ⊃ . Pʻʻα ⊂ Qʻʻβ` -/
def b37_202_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (δ : Sym V (.cls k)) (β : Sym V (.cls k)) (P : Sym V (.rel l k))
    (Q : Sym V (.rel l k)) (α : Sym V (.cls k)),
    QThm S (imp (QF.and (δ ⊂ₖ β) (P ⪽ₖ Q)) ((P ʻʻₖ α) ⊂ₖ (Q ʻʻₖ β)))

/- *37·21 `⊢ . Pʻʻ(α ∩ β) ⊂ Pʻʻα ∩ Pʻʻβ` -/
def b37_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S ((P ʻʻₖ (α ∩ₖ β)) ⊂ₖ ((P ʻʻₖ α) ∩ₖ (P ʻʻₖ β)))

/- *37·211 `⊢ . (P ∩̇ Q)ʻʻα ⊂ Pʻʻα ∩ Qʻʻα` -/
def b37_211 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S (((P ∩̇ₖ Q) ʻʻₖ α) ⊂ₖ ((P ʻʻₖ α) ∩ₖ (Q ʻʻₖ α)))

/- *37·212 `⊢ . (P ∩̇ Q)ʻʻ(α ∩ β) ⊂ Pʻʻα ∩ Pʻʻβ ∩ Qʻʻα ∩ Qʻʻβ` -/
def b37_212 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S (((P ∩̇ₖ Q) ʻʻₖ (α ∩ₖ β)) ⊂ₖ ((((P ʻʻₖ α) ∩ₖ (P ʻʻₖ β)) ∩ₖ (Q ʻʻₖ α)) ∩ₖ (Q ʻʻₖ β)))

/- *37·22 `⊢ . Pʻʻ(α ∪ β) = Pʻʻα ∪ Pʻʻβ` -/
def b37_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S ((P ʻʻₖ (α ∪ₖ β)) =ₖ ((P ʻʻₖ α) ∪ₖ (P ʻʻₖ β)))

/- *37·221 `⊢ . (P ⊍ Q)ʻʻα = Pʻʻα ∪ Qʻʻα` -/
def b37_221 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S (((P ⊍ₖ Q) ʻʻₖ α) =ₖ ((P ʻʻₖ α) ∪ₖ (Q ʻʻₖ α)))

/- *37·222 `⊢ . (P ⊍ Q)ʻʻ(α ∪ β) = Pʻʻα ∪ Pʻʻβ ∪ Qʻʻα ∪ Qʻʻβ` -/
def b37_222 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S (((P ⊍ₖ Q) ʻʻₖ (α ∪ₖ β)) =ₖ ((((P ʻʻₖ α) ∪ₖ (P ʻʻₖ β)) ∪ₖ (Q ʻʻₖ α)) ∪ₖ (Q ʻʻₖ β)))

/- *37·23 `⊢ . DʻR_∈ = α̂{(∃β) . α = Rʻʻβ}` -/
def b37_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S
      (symDesc (𝐃ₖ ʻₖ (symEps R)) fun δ₁ =>
        (δ₁ =ₖ
           ((fun (α : Sym V (.cls k)) => (symEx fun (β : Sym V (.cls l)) => (α =ₖ (R ʻʻₖ β)))) : Sym V (.cls (.cls k)))))

/- *37·231 `⊢ . ᗡʻR_∈ = Cls` -/
def b37_231 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (symDesc (ᗡₖ ʻₖ (symEps R)) fun δ₁ => (δ₁ =ₖ 𝐂𝐥𝐬ₖ))

/- *37·24 `⊢ : α ∈ DʻR_∈ . ⊃ . α ⊂ DʻR` -/
def b37_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ (symEps R)) fun δ₁ => (α ∈ₖ δ₁)) (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => (α ⊂ₖ δ₁)))

/- *37·25 `⊢ . DʻR = RʻʻᗡʻR . ᗡʻR = R̆ʻʻDʻR` -/
def b37_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S
      (QF.and
        (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => (symDesc (ᗡₖ ʻₖ R) fun δ₂ => (δ₁ =ₖ (R ʻʻₖ δ₂))))
        (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (symDesc (𝐃ₖ ʻₖ R) fun δ₂ => (δ₁ =ₖ (R̆ₖ ʻʻₖ δ₂)))))

/- *37·26 `⊢ . Rʻʻβ = Rʻʻ(β ∩ ᗡʻR)` -/
def b37_26 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (β : Sym V (.cls l)),
    QThm S (symDesc (ᗡₖ ʻₖ R) fun δ₁ => ((R ʻʻₖ β) =ₖ (R ʻʻₖ (β ∩ₖ δ₁))))

/- *37·261 `⊢ . R̆ʻʻβ = R̆ʻʻ(β ∩ DʻR)` -/
def b37_261 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (β : Sym V (.cls k)),
    QThm S (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => ((R̆ₖ ʻʻₖ β) =ₖ (R̆ₖ ʻʻₖ (β ∩ₖ δ₁))))

/- *37·262 `⊢ : α ∩ ᗡʻR = β ∩ ᗡʻR . ⊃ . Rʻʻα = Rʻʻβ` -/
def b37_262 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel l k)) (β : Sym V (.cls k)),
    QThm S
      (imp
        (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (symDesc (ᗡₖ ʻₖ R) fun δ₂ => ((α ∩ₖ δ₁) =ₖ (β ∩ₖ δ₂))))
        ((R ʻʻₖ α) =ₖ (R ʻʻₖ β)))

/- *37·263 `⊢ : α ∩ DʻR = β ∩ DʻR . ⊃ . R̆ʻʻα = R̆ʻʻβ` -/
def b37_263 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (β : Sym V (.cls k)),
    QThm S
      (imp
        (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => (symDesc (𝐃ₖ ʻₖ R) fun δ₂ => ((α ∩ₖ δ₁) =ₖ (β ∩ₖ δ₂))))
        ((R̆ₖ ʻʻₖ α) =ₖ (R̆ₖ ʻʻₖ β)))

/- *37·264 `⊢ : ∃!α ∩ Rʻʻβ . ≡ . (∃x,y) . x ∈ α . y ∈ β . xRy . ≡ . ∃!β ∩ R̆ʻʻα` -/
def b37_264 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S
      (QF.and
        (iff
          (∃!ₖ (α ∩ₖ (R ʻʻₖ β)))
          (symEx fun (x : Sym V k) =>
            (symEx fun (y : Sym V l) => (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ β)) (symHolds x R y)))))
        (iff
          (symEx fun (x : Sym V k) =>
            (symEx fun (y : Sym V l) => (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ β)) (symHolds x R y))))
          (∃!ₖ (β ∩ₖ (R̆ₖ ʻʻₖ α)))))

/- *37·265 `⊢ . Rʻʻα = Rʻʻ(α ∩ CʻR) . R̆ʻʻα = R̆ʻʻ(α ∩ CʻR)` -/
def b37_265 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k)),
    QThm S
      (QF.and
        (symDesc (𝐂ₖ ʻₖ R) fun δ₁ => ((R ʻʻₖ α) =ₖ (R ʻʻₖ (α ∩ₖ δ₁))))
        (symDesc (𝐂ₖ ʻₖ R) fun δ₁ => ((R̆ₖ ʻʻₖ α) =ₖ (R̆ₖ ʻʻₖ (α ∩ₖ δ₁)))))

/- *37·27 `⊢ : ᗡʻR ⊂ β . ⊃ . DʻR = Rʻʻβ` -/
def b37_27 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (δ₁ ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => (δ₁ =ₖ (R ʻʻₖ β))))

/- *37·271 `⊢ : DʻR ⊂ α . ⊃ . ᗡʻR = R̆ʻʻα` -/
def b37_271 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => (δ₁ ⊂ₖ α)) (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (δ₁ =ₖ (R̆ₖ ʻʻₖ α))))

/- *37·28 `⊢ . RʻʻV = DʻR . R̆ʻʻV = ᗡʻR` -/
def b37_28 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (QF.and (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => ((R ʻʻₖ 𝐕ₖ) =ₖ δ₁)) (symDesc (ᗡₖ ʻₖ R) fun δ₁ => ((R̆ₖ ʻʻₖ 𝐕ₖ) =ₖ δ₁)))

/- *37·29 `⊢ . RʻʻΛ = Λ . R̆ʻΛ = Λ` -/
def b37_29 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (QF.and ((R ʻʻₖ Λₖ) =ₖ Λₖ) ((R̆ₖ ʻʻₖ Λₖ) =ₖ Λₖ))

/- *37·29 `⊢ . RʻʻΛ = Λ . R̆ʻΛ = Λ` -/
def b37_29_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) (.cls l))),
    QThm S (QF.and ((R ʻʻₖ Λₖ) =ₖ Λₖ) (symDesc (R̆ₖ ʻₖ Λₖ) fun δ₁ => (δ₁ =ₖ Λₖ)))

/- *37·3 `⊢ . {sgʻ(P | Q)}ʻz = PʻʻQ⃗ʻz` -/
def b37_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) {z : Sym V m} (hz : QThm S (symGiven z)),
    QThm S
      (symDesc (𝐬𝐠ₖ ʻₖ (P ❘ₖ Q)) fun δ₁ =>
        (symDesc (δ₁ ʻₖ z) fun δ₂ => (symDesc (Q⃗ₖ ʻₖ z) fun δ₃ => (δ₂ =ₖ (P ʻʻₖ δ₃)))))

/- *37·301 `⊢ . {gsʻ(P | Q)}ʻx = Q̆ʻʻP⃖ʻx` -/
def b37_301 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S
      (symDesc (𝐠𝐬ₖ ʻₖ (P ❘ₖ Q)) fun δ₁ =>
        (symDesc (δ₁ ʻₖ x) fun δ₂ => (symDesc (P⃖ₖ ʻₖ x) fun δ₃ => (δ₂ =ₖ (Q̆ₖ ʻʻₖ δ₃)))))

/- *37·302 `⊢ : R = P | Q . ⊃ . R⃗ʻz = PʻʻQ⃗ʻz . R⃖ʻx = Q̆ʻʻP⃖ʻx` -/
def b37_302 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k m)) (Q : Sym V (.rel m l))
    {z : Sym V l} (hz : QThm S (symGiven z)) {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S
      (imp
        (R =ₖ (P ❘ₖ Q))
        (QF.and
          (symDesc (R⃗ₖ ʻₖ z) fun δ₁ => (symDesc (Q⃗ₖ ʻₖ z) fun δ₂ => (δ₁ =ₖ (P ʻʻₖ δ₂))))
          (symDesc (R⃖ₖ ʻₖ x) fun δ₁ => (symDesc (P⃖ₖ ʻₖ x) fun δ₂ => (δ₁ =ₖ (Q̆ₖ ʻʻₖ δ₂))))))

/- *37·31 `⊢ . sgʻ(P | Q) = P_∈ | Q⃗` -/
def b37_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)),
    QThm S (symDesc (𝐬𝐠ₖ ʻₖ (P ❘ₖ Q)) fun δ₁ => (δ₁ =ₖ ((symEps P) ❘ₖ Q⃗ₖ)))

/- *37·311 `⊢ . gsʻ(P | Q) = (Q̆_∈ | P⃖` -/
def b37_311 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)),
    QThm S (symDesc (𝐠𝐬ₖ ʻₖ (P ❘ₖ Q)) fun δ₁ => (δ₁ =ₖ ((symEps Q̆ₖ) ❘ₖ P⃖ₖ)))

/- *37·311 `⊢ . gsʻ(P | Q) = (Q̆_∈ | P⃖` -/
def b37_311_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)),
    QThm S (symDesc (𝐠𝐬ₖ ʻₖ (P ❘ₖ Q)) fun δ₁ => (symDesc (𝐂𝐧𝐯ₖ ʻₖ (symEps Q)) fun δ₂ => (δ₁ =ₖ (δ₂ ❘ₖ P⃖ₖ))))

/- *37·32 `⊢ . Dʻ(P | Q) = PʻʻDʻQ . ᗡʻ(P | Q) = Q̆ʻʻᗡʻP` -/
def b37_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {Q : Sym V (.rel l m)} (hQ : QThm S (symGiven Q)),
    QThm S
      (QF.and
        (symDesc (𝐃ₖ ʻₖ (P ❘ₖ Q)) fun δ₁ => (symDesc (𝐃ₖ ʻₖ Q) fun δ₂ => (δ₁ =ₖ (P ʻʻₖ δ₂))))
        (symDesc (ᗡₖ ʻₖ (P ❘ₖ Q)) fun δ₁ => (symDesc (ᗡₖ ʻₖ P) fun δ₂ => (δ₁ =ₖ (Q̆ₖ ʻʻₖ δ₂)))))

/- *37·321 `⊢ : ᗡʻP ⊂ DʻQ . ⊃ . Dʻ(P | Q) = DʻP` -/
def b37_321 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)),
    QThm S
      (imp
        (symDesc (ᗡₖ ʻₖ P) fun δ₁ => (symDesc (𝐃ₖ ʻₖ Q) fun δ₂ => (δ₁ ⊂ₖ δ₂)))
        (symDesc (𝐃ₖ ʻₖ (P ❘ₖ Q)) fun δ₁ => (symDesc (𝐃ₖ ʻₖ P) fun δ₂ => (δ₁ =ₖ δ₂))))

/- *37·322 `⊢ : DʻQ ⊂ ᗡʻP . ⊃ . ᗡʻ(P | Q) = ᗡʻQ` -/
def b37_322 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (Q : Sym V (.rel k l)) (P : Sym V (.rel m k)),
    QThm S
      (imp
        (symDesc (𝐃ₖ ʻₖ Q) fun δ₁ => (symDesc (ᗡₖ ʻₖ P) fun δ₂ => (δ₁ ⊂ₖ δ₂)))
        (symDesc (ᗡₖ ʻₖ (P ❘ₖ Q)) fun δ₁ => (symDesc (ᗡₖ ʻₖ Q) fun δ₂ => (δ₁ =ₖ δ₂))))

/- *37·323 `⊢ : ᗡʻP = DʻQ . ⊃ . Dʻ(P | Q) = DʻP . ᗡʻ(P | Q) = ᗡʻQ` -/
def b37_323 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)),
    QThm S
      (imp
        (symDesc (ᗡₖ ʻₖ P) fun δ₁ => (symDesc (𝐃ₖ ʻₖ Q) fun δ₂ => (δ₁ =ₖ δ₂)))
        (QF.and
          (symDesc (𝐃ₖ ʻₖ (P ❘ₖ Q)) fun δ₁ => (symDesc (𝐃ₖ ʻₖ P) fun δ₂ => (δ₁ =ₖ δ₂)))
          (symDesc (ᗡₖ ʻₖ (P ❘ₖ Q)) fun δ₁ => (symDesc (ᗡₖ ʻₖ Q) fun δ₂ => (δ₁ =ₖ δ₂)))))

/- *37·33 `⊢ . (P | Q)ʻʻγ = PʻʻQʻʻγ` -/
def b37_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (γ : Sym V (.cls m)),
    QThm S (((P ❘ₖ Q) ʻʻₖ γ) =ₖ (P ʻʻₖ (Q ʻʻₖ γ)))

/- *37·34 `⊢ . (P | Q)_∈ = P_∈ | Q_∈` -/
def b37_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)),
    QThm S ((symEps (P ❘ₖ Q)) =ₖ ((symEps P) ❘ₖ (symEps Q)))

/- *37·341 `⊢ . {Cnvʻ(P | Q)}_∈ = (Q̆)_∈ | (P̆)_∈` -/
def b37_341 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (P ❘ₖ Q)) fun δ₁ => ((symEps δ₁) =ₖ ((symEps Q̆ₖ) ❘ₖ (symEps P̆ₖ))))

/- *37·35 `⊢ : (z) . Rʻz = PʻQʻz . ⊃ . (γ) . Rʻʻγ = PʻʻQʻʻγ` -/
def b37_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k m)) (Q : Sym V (.rel m l)),
    QThm S
      (imp
        (symAll fun (z : Sym V l) =>
          (symDesc (R ʻₖ z) fun δ₁ => (symDesc (symFnVia P (fun ζ => ζ) (Q ʻₖ z)) fun δ₂ => (δ₁ =ₖ δ₂))))
        (symAll fun (γ : Sym V (.cls l)) => ((R ʻʻₖ γ) =ₖ (P ʻʻₖ (Q ʻʻₖ γ)))))

/- *37·351 `⊢ : (α) . Rʻα = PʻQʻʻα . ⊃ . (κ) . Rʻʻκ = PʻʻQʻʻʻκ` -/
def b37_351 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k (.cls l))) (P : Sym V (.rel k (.cls m))) (Q : Sym V (.rel m l)),
    QThm S
      (imp
        (symAll fun (α : Sym V (.cls l)) =>
          (symDesc (R ʻₖ α) fun δ₁ => (symDesc (P ʻₖ (Q ʻʻₖ α)) fun δ₂ => (δ₁ =ₖ δ₂))))
        (symAll fun (κ : Sym V (.cls (.cls l))) => ((R ʻʻₖ κ) =ₖ (P ʻʻₖ (Q ʻʻʻₖ κ)))))

/- *37·352 `⊢ : (α) . Rʻʻα = PʻQʻʻα . ⊃ . (κ) . Rʻʻʻκ = PʻʻQʻʻʻκ` -/
def b37_352 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel (.cls k) (.cls m))) (Q : Sym V (.rel m l)),
    QThm S
      (imp
        (symAll fun (α : Sym V (.cls l)) => (symDesc (P ʻₖ (Q ʻʻₖ α)) fun δ₁ => ((R ʻʻₖ α) =ₖ δ₁)))
        (symAll fun (κ : Sym V (.cls (.cls l))) => ((R ʻʻʻₖ κ) =ₖ (P ʻʻₖ (Q ʻʻʻₖ κ)))))

/- *37·353 `⊢ : (z) . RʻSʻz = PʻQʻz . ⊃ . (γ) . RʻʻSʻʻγ = PʻʻQʻʻγ` -/
def b37_353 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (P : Sym V (.rel k n))
    (Q : Sym V (.rel n m)),
    QThm S
      (imp
        (symAll fun (z : Sym V m) =>
          (symDesc (symFnVia R (fun ζ => ζ) (T ʻₖ z)) fun δ₁ =>
            (symDesc (symFnVia P (fun ζ => ζ) (Q ʻₖ z)) fun δ₂ => (δ₁ =ₖ δ₂))))
        (symAll fun (γ : Sym V (.cls m)) => ((R ʻʻₖ (T ʻʻₖ γ)) =ₖ (P ʻʻₖ (Q ʻʻₖ γ)))))

/- *37·354 `⊢ . (α) . RʻSʻα = PʻQʻʻα . ⊃ . (κ) . RʻʻSʻʻκ = PʻʻQʻʻʻκ` -/
def b37_354 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l (.cls m))) (P : Sym V (.rel k (.cls n)))
    (Q : Sym V (.rel n m)),
    QThm S
      (imp
        (symAll fun (α : Sym V (.cls m)) =>
          (symDesc (symFnVia R (fun ζ => ζ) (T ʻₖ α)) fun δ₁ => (symDesc (P ʻₖ (Q ʻʻₖ α)) fun δ₂ => (δ₁ =ₖ δ₂))))
        (symAll fun (κ : Sym V (.cls (.cls m))) => ((R ʻʻₖ (T ʻʻₖ κ)) =ₖ (P ʻʻₖ (Q ʻʻʻₖ κ)))))

/- *37·355 `⊢ : (z) . RʻSʻz = PʻʻQʻz . ⊃ . (γ) . RʻʻSʻʻγ = PʻʻʻQʻʻγ` -/
def b37_355 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (T : Sym V (.rel l m)) (P : Sym V (.rel k n))
    (Q : Sym V (.rel (.cls n) m)),
    QThm S
      (imp
        (symAll fun (z : Sym V m) =>
          (symDesc (symFnVia R (fun ζ => ζ) (T ʻₖ z)) fun δ₁ => (symDesc (Q ʻₖ z) fun δ₂ => (δ₁ =ₖ (P ʻʻₖ δ₂)))))
        (symAll fun (γ : Sym V (.cls m)) => ((R ʻʻₖ (T ʻʻₖ γ)) =ₖ (P ʻʻʻₖ (Q ʻʻₖ γ)))))

/- *37·36 `⊢ . DʻR² = RʻʻDʻR . ᗡʻR² = R̆ʻʻᗡʻR` -/
def b37_36 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S
      (QF.and
        (symDesc (𝐃ₖ ʻₖ (R ❘ₖ R)) fun δ₁ => (symDesc (𝐃ₖ ʻₖ R) fun δ₂ => (δ₁ =ₖ (R ʻʻₖ δ₂))))
        (symDesc (ᗡₖ ʻₖ (R ❘ₖ R)) fun δ₁ => (symDesc (ᗡₖ ʻₖ R) fun δ₂ => (δ₁ =ₖ (R̆ₖ ʻʻₖ δ₂)))))

/- *37·37 `⊢ . (R²)_∈ = (R_∈)²` -/
def b37_37 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S ((symEps (R ❘ₖ R)) =ₖ ((symEps R) ❘ₖ (symEps R)))

/- *37·371 `R_∈² = (R_∈)² Df` -/
@[reducible] def b37_371 (R : Sym V (.rel k k)) : Sym V (.rel (.cls k) (.cls k)) :=
  symEps R ❘ₖ symEps R

/- *37·38 `⊢ . R⃗²ʻx = RʻʻR⃗ʻx` -/
def b37_38 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc ((R ❘ₖ R)⃗ₖ ʻₖ x) fun δ₁ => (symDesc (R⃗ₖ ʻₖ x) fun δ₂ => (δ₁ =ₖ (R ʻʻₖ δ₂))))

/- *37·39 `⊢ . R²ʻʻα = RʻʻRʻʻα` -/
def b37_39 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)),
    QThm S (((R ❘ₖ R) ʻʻₖ α) =ₖ (R ʻʻₖ (R ʻʻₖ α)))

/- *37·4 `⊢ . ᗡʻ(α ↿ R) = R̆ʻʻα` -/
def b37_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)),
    QThm S (symDesc (ᗡₖ ʻₖ (α ↿ₖ R)) fun δ₁ => (δ₁ =ₖ (R̆ₖ ʻʻₖ α)))

/- *37·401 `⊢ . Dʻ(R ↾ β) = Rʻʻβ` -/
def b37_401 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (symDesc (𝐃ₖ ʻₖ (R ↾ₖ β)) fun δ₁ => (δ₁ =ₖ (R ʻʻₖ β)))

/- *37·402 `⊢ . Dʻ(α ↿ R ↾ β) = α ∩ Rʻʻβ . ᗡʻ(α ↿ R ↾ β) = β ∩ R̆ʻʻα` -/
def b37_402 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S
      (QF.and
        (symDesc (𝐃ₖ ʻₖ (symLimBoth α R β)) fun δ₁ => (δ₁ =ₖ (α ∩ₖ (R ʻʻₖ β))))
        (symDesc (ᗡₖ ʻₖ (symLimBoth α R β)) fun δ₁ => (δ₁ =ₖ (β ∩ₖ (R̆ₖ ʻʻₖ α)))))

/- *37·41 `⊢ . Dʻ(R ⥏ α) = α ∩ Rʻʻα . ᗡʻ(R ⥏ α) = α ∩ R̆ʻʻα` -/
def b37_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)),
    QThm S
      (QF.and
        (symDesc (𝐃ₖ ʻₖ (R ⥏ₖ α)) fun δ₁ => (δ₁ =ₖ (α ∩ₖ (R ʻʻₖ α))))
        (symDesc (ᗡₖ ʻₖ (R ⥏ₖ α)) fun δ₁ => (δ₁ =ₖ (α ∩ₖ (R̆ₖ ʻʻₖ α)))))

/- *37·411 `⊢ . (α ↿ R)ʻʻβ = Dʻ(α ↿ R ↾ β) = α ∩ Rʻʻβ` -/
def b37_411 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S
      (QF.and
        (symDesc (𝐃ₖ ʻₖ (symLimBoth α R β)) fun δ₁ => (((α ↿ₖ R) ʻʻₖ β) =ₖ δ₁))
        (symDesc (𝐃ₖ ʻₖ (symLimBoth α R β)) fun δ₁ => (δ₁ =ₖ (α ∩ₖ (R ʻʻₖ β)))))

/- *37·412 `⊢ . (R ↾ α)ʻʻβ = Rʻʻ(α ∩ β)` -/
def b37_412 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S (((R ↾ₖ α) ʻʻₖ β) =ₖ (R ʻʻₖ (α ∩ₖ β)))

/- *37·413 `⊢ . (R ⥏ α)ʻʻβ = α ∩ Rʻʻ(α ∩ β)` -/
def b37_413 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (((R ⥏ₖ α) ʻʻₖ β) =ₖ (α ∩ₖ (R ʻʻₖ (α ∩ₖ β))))

/- *37·42 `⊢ : Rʻʻβ ⊂ α . ⊃ . (α ↿ R)ʻʻβ = Rʻʻβ` -/
def b37_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (α : Sym V (.cls k)),
    QThm S (imp ((R ʻʻₖ β) ⊂ₖ α) (((α ↿ₖ R) ʻʻₖ β) =ₖ (R ʻʻₖ β)))

/- *37·421 `⊢ : β ⊂ α . ⊃ . (R ↾ α)ʻʻβ = Rʻʻβ` -/
def b37_421 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (α : Sym V (.cls k)) (R : Sym V (.rel l k)),
    QThm S (imp (β ⊂ₖ α) (((R ↾ₖ α) ʻʻₖ β) =ₖ (R ʻʻₖ β)))

/- *37·43 `⊢ :. β ⊂ ᗡʻR . ⊃ : ∃!Rʻʻβ . ≡ . ∃!β` -/
def b37_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (R : Sym V (.rel l k)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (β ⊂ₖ δ₁)) (iff (∃!ₖ (R ʻʻₖ β)) (∃!ₖ β)))

/- *37·431 `⊢ :. α ⊂ DʻR . ⊃ : ∃!R̆ʻʻα . ≡ . ∃!α` -/
def b37_431 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => (α ⊂ₖ δ₁)) (iff (∃!ₖ (R̆ₖ ʻʻₖ α)) (∃!ₖ α)))

/- *37·44 `⊢ :. ᗡʻR = V . ⊃ : ∃!Rʻʻβ . ≡ . ∃!β` -/
def b37_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (δ₁ =ₖ 𝐕ₖ)) (iff (∃!ₖ (R ʻʻₖ β)) (∃!ₖ β)))

/- *37·441 `⊢ :. DʻR = V . ⊃ : ∃!R̆ʻʻα . ≡ . ∃!α` -/
def b37_441 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => (δ₁ =ₖ 𝐕ₖ)) (iff (∃!ₖ (R̆ₖ ʻʻₖ α)) (∃!ₖ α)))

/- *37·45 `⊢ :. (y) . E!Rʻy . ⊃ : ∃!Rʻʻβ . ≡ . ∃!β` -/
def b37_45 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (imp (symAll fun (y : Sym V l) => (symE (R ʻₖ y))) (iff (∃!ₖ (R ʻʻₖ β)) (∃!ₖ β)))

/- *37·451 `⊢ :. (x) . E!R̆ʻx . ⊃ : ∃!R̆ʻʻα . ≡ . ∃!α` -/
def b37_451 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (symAll fun (x : Sym V k) => (symE (R̆ₖ ʻₖ x))) (iff (∃!ₖ (R̆ₖ ʻʻₖ α)) (∃!ₖ α)))

/- *37·46 `⊢ : x ∈ Rʻʻα . ≡ . ∃!α ∩ R⃖ʻx` -/
def b37_46 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (R : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S (iff (x ∈ₖ (R ʻʻₖ α)) (symDesc (R⃖ₖ ʻₖ x) fun δ₁ => (∃!ₖ (α ∩ₖ δ₁))))

/- *37·461 `⊢ : x∼∈ Rʻʻα . ≡ . α ∩ R⃖ʻx = Λ . ≡ . R⃖ʻx ⊂ -α` -/
def b37_461 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (R : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S
      (QF.and
        (iff (x ∼∈ₖ (R ʻʻₖ α)) (symDesc (R⃖ₖ ʻₖ x) fun δ₁ => ((α ∩ₖ δ₁) =ₖ Λₖ)))
        (iff (symDesc (R⃖ₖ ʻₖ x) fun δ₁ => ((α ∩ₖ δ₁) =ₖ Λₖ)) (symDesc (R⃖ₖ ʻₖ x) fun δ₁ => (δ₁ ⊂ₖ (−ₖα)))))

/- *37·462 `⊢ : x∼∈ R̆ʻʻα . ≡ . α ∩ R⃗ʻx = Λ . ≡ . R⃗ʻx ⊂ -α` -/
def b37_462 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (R : Sym V (.rel l k)) (α : Sym V (.cls l)),
    QThm S
      (QF.and
        (iff (x ∼∈ₖ (R̆ₖ ʻʻₖ α)) (symDesc (R⃗ₖ ʻₖ x) fun δ₁ => ((α ∩ₖ δ₁) =ₖ Λₖ)))
        (iff (symDesc (R⃗ₖ ʻₖ x) fun δ₁ => ((α ∩ₖ δ₁) =ₖ Λₖ)) (symDesc (R⃗ₖ ʻₖ x) fun δ₁ => (δ₁ ⊂ₖ (−ₖα)))))

/- *37·47 `⊢ : ∃!α . ≡ . ∃!Rʻʻʻα . ≡ . ∃!R̆ʻʻʻα` -/
def b37_47 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (R : Sym V (.rel k k)),
    QThm S (QF.and (iff (∃!ₖ α) (∃!ₖ (R ʻʻʻₖ α))) (iff (∃!ₖ (R ʻʻʻₖ α)) (∃!ₖ (R̆ₖ ʻʻʻₖ α))))

/- *37·5 `⊢ : (β) . Pʻʻβ = Qʻβ . ⊃ . (κ) . Pʻʻʻκ = Qʻʻκ` -/
def b37_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel (.cls k) (.cls l))),
    QThm S
      (imp
        (symAll fun (β : Sym V (.cls l)) => (symDesc (Q ʻₖ β) fun δ₁ => ((P ʻʻₖ β) =ₖ δ₁)))
        (symAll fun (κ : Sym V (.cls (.cls l))) => ((P ʻʻʻₖ κ) =ₖ (Q ʻʻₖ κ))))

/- *37·501 `⊢ . β ∩ ᗡʻR ⊂ R̆ʻʻRʻʻβ` -/
def b37_501 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) {R : Sym V (.rel l k)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (ᗡₖ ʻₖ R) fun δ₁ => ((β ∩ₖ δ₁) ⊂ₖ (R̆ₖ ʻʻₖ (R ʻʻₖ β))))

/- *37·502 `⊢ . α ∩ DʻR ⊂ RʻʻR̆ʻʻα` -/
def b37_502 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => ((α ∩ₖ δ₁) ⊂ₖ (R ʻʻₖ (R̆ₖ ʻʻₖ α))))

/- *37·51 `⊢ : β ⊂ ᗡʻR . ≡ . β ⊂ R̆ʻʻRʻʻβ` -/
def b37_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) {R : Sym V (.rel l k)} (hR : QThm S (symGiven R)),
    QThm S (iff (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (β ⊂ₖ δ₁)) (β ⊂ₖ (R̆ₖ ʻʻₖ (R ʻʻₖ β))))

/- *37·52 `⊢ : α ⊂ DʻR . ≡ . α ⊂ RʻʻR̆ʻʻα` -/
def b37_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => (α ⊂ₖ δ₁)) (α ⊂ₖ (R ʻʻₖ (R̆ₖ ʻʻₖ α))))

/- *37·6 `⊢ : E‼Rʻʻβ . ⊃ . Rʻʻβ = x̂{(∃y) . y ∈ β . x = Rʻy}` -/
def b37_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S
      (imp
        (E‼ₖ R ʻʻ β)
        ((R ʻʻₖ β) =ₖ
           ((fun (x : Sym V k) =>
              (symEx fun (y : Sym V l) => (QF.and (y ∈ₖ β) (symDesc (R ʻₖ y) fun δ₁ => (x =ₖ δ₁))))) : Sym V (.cls k))))

/- *37·601 `⊢ : (x) . E!Rʻx . ⊃ . RʻʻV = x̂{(∃y) . x = Rʻy}` -/
def b37_601 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S
      (imp
        (symAll fun (x : Sym V l) => (symE (R ʻₖ x)))
        ((R ʻʻₖ 𝐕ₖ) =ₖ
           ((fun (x : Sym V k) => (symEx fun (y : Sym V l) => (symDesc (R ʻₖ y) fun δ₁ => (x =ₖ δ₁)))) : Sym V (.cls k))))

/- *37·61 `⊢ :: E‼Rʻʻβ . ⊃ :. Rʻʻβ ⊂ α . ≡ : y ∈ β . ⊃_{y} . Rʻy ∈ α` -/
def b37_61 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (α : Sym V (.cls k)),
    QThm S
      (imp
        (E‼ₖ R ʻʻ β)
        (iff
          ((R ʻʻₖ β) ⊂ₖ α)
          (symAll fun (y : Sym V l) => (imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun δ₁ => (δ₁ ∈ₖ α))))))

/- *37·62 `⊢ : E!Rʻy . y ∈ α . ⊃ . Rʻy ∈ Rʻʻα` -/
def b37_62 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (α : Sym V (.cls l)),
    QThm S (imp (QF.and (symE (R ʻₖ y)) (y ∈ₖ α)) (symDesc (R ʻₖ y) fun δ₁ => (δ₁ ∈ₖ (R ʻʻₖ α))))

/- *37·63 `⊢ :: E‼Rʻʻα . ⊃ :. x ∈ Rʻʻα . ⊃_{x} . ψ x : ≡ : y ∈ α . ⊃_{y} . ψ(Rʻy)` -/
def b37_63 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) {ψ : Sym V k → QF V}
    (hψ : Kind.Ext S (Arg.el k) ψ),
    QThm S
      (imp
        (E‼ₖ R ʻʻ α)
        (iff
          (symAll fun (x : Sym V k) => (imp (x ∈ₖ (R ʻʻₖ α)) (ψ x)))
          (symAll fun (y : Sym V l) => (imp (y ∈ₖ α) (symDesc (R ʻₖ y) fun δ₁ => (ψ δ₁))))))

/- *37·64 `⊢ :. E‼Rʻʻα . ⊃ : (∃y) . y ∈ α . ψ(Rʻy) . ≡ . (∃x) . x ∈ Rʻʻα . ψ x` -/
def b37_64 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (ψ : Sym V k → QF V),
    QThm S
      (imp
        (E‼ₖ R ʻʻ α)
        (iff
          (symEx fun (y : Sym V l) => (QF.and (y ∈ₖ α) (symDesc (R ʻₖ y) fun δ₁ => (ψ δ₁))))
          (symEx fun (x : Sym V k) => (QF.and (x ∈ₖ (R ʻʻₖ α)) (ψ x)))))

/- *37·65 `⊢ : E‼Rʻʻβ . α ⊂ Rʻʻβ . ⊃ . α = Rʻʻ(R̆ʻʻα ∩ β)` -/
def b37_65 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (imp (QF.and (E‼ₖ R ʻʻ β) (α ⊂ₖ (R ʻʻₖ β))) (α =ₖ (R ʻʻₖ ((R̆ₖ ʻʻₖ α) ∩ₖ β))))

/- *37·66 `⊢ :. E‼Rʻʻβ . ⊃ : α ⊂ Rʻʻβ . ≡ . (∃γ) . γ ⊂ β . α = Rʻʻγ` -/
def b37_66 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S
      (imp
        (E‼ₖ R ʻʻ β)
        (iff (α ⊂ₖ (R ʻʻₖ β)) (symEx fun (γ : Sym V (.cls l)) => (QF.and (γ ⊂ₖ β) (α =ₖ (R ʻʻₖ γ))))))

/- *37·67 `⊢ :. z ∈ γ . ⊃_{z} . E!RʻSʻz : ⊃ . RʻʻSʻʻγ = x̂{(∃z) . z ∈ γ . x = RʻSʻz}` -/
def b37_67 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (γ : Sym V (.cls k)) (R : Sym V (.rel l m)) (T : Sym V (.rel m k)),
    QThm S
      (imp
        (symAll fun (z : Sym V k) => (imp (z ∈ₖ γ) (symE (symFnVia R (fun ζ => ζ) (T ʻₖ z)))))
        ((R ʻʻₖ (T ʻʻₖ γ)) =ₖ
           ((fun (x : Sym V l) =>
              (symEx fun (z : Sym V k) =>
                (QF.and (z ∈ₖ γ) (symDesc (symFnVia R (fun ζ => ζ) (T ʻₖ z)) fun δ₁ => (x =ₖ δ₁))))) : Sym V (.cls l))))

/- *37·68 `⊢ :. z ∈ γ . ⊃_{z} . PʻQʻz = Rʻz : ⊃ . PʻʻQʻʻγ = Rʻʻγ` -/
def b37_68 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (γ : Sym V (.cls k)) (P : Sym V (.rel l m)) (Q : Sym V (.rel m k)) (R : Sym V (.rel l k)),
    QThm S
      (imp
        (symAll fun (z : Sym V k) =>
          (imp
            (z ∈ₖ γ)
            (symDesc (symFnVia P (fun ζ => ζ) (Q ʻₖ z)) fun δ₁ => (symDesc (R ʻₖ z) fun δ₂ => (δ₁ =ₖ δ₂)))))
        ((P ʻʻₖ (Q ʻʻₖ γ)) =ₖ (R ʻʻₖ γ)))

/- *37·69 `⊢ :. y ∈ β . ⊃_{y} . Rʻy = Sʻy : ⊃ . Rʻʻβ = Sʻʻβ` -/
def b37_69 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (R : Sym V (.rel l k)) (T : Sym V (.rel l k)),
    QThm S
      (imp
        (symAll fun (y : Sym V k) =>
          (imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun δ₁ => (symDesc (T ʻₖ y) fun δ₂ => (δ₁ =ₖ δ₂)))))
        ((R ʻʻₖ β) =ₖ (T ʻʻₖ β)))

/- After *37·69 `The hypothesis E‼R⃗ʻʻβ is always verified.` -/
def b37_69_text1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (E‼ₖ R⃗ₖ ʻʻ β)

/- After *37·69 `The hypothesis E‼R⃖ʻʻβ is always verified.` -/
def b37_69_text2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)),
    QThm S (E‼ₖ R⃖ₖ ʻʻ β)

/- *37·7 `⊢ . R⃗ʻʻβ = α̂{(∃y) . y ∈ β . α = R⃗ʻy}` -/
def b37_7 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S
      ((R⃗ₖ ʻʻₖ β) =ₖ
         ((fun (α : Sym V (.cls k)) =>
            (symEx fun (y : Sym V l) => (QF.and (y ∈ₖ β) (symDesc (R⃗ₖ ʻₖ y) fun δ₁ => (α =ₖ δ₁))))) : Sym V (.cls (.cls k))))

/- *37·701 `⊢ . R⃖ʻʻα = β̂{(∃x) . x ∈ α . β = R⃖ʻx}` -/
def b37_701 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S
      ((R⃖ₖ ʻʻₖ α) =ₖ
         ((fun (β : Sym V (.cls l)) =>
            (symEx fun (x : Sym V k) => (QF.and (x ∈ₖ α) (symDesc (R⃖ₖ ʻₖ x) fun δ₁ => (β =ₖ δ₁))))) : Sym V (.cls (.cls l))))

/- *37·702 `⊢ :. R⃗ʻʻβ ⊂ κ . ≡ : y ∈ β . ⊃_{y} . R⃗ʻy ∈ κ` -/
def b37_702 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (κ : Sym V (.cls (.cls k))),
    QThm S (iff ((R⃗ₖ ʻʻₖ β) ⊂ₖ κ) (symAll fun (y : Sym V l) => (imp (y ∈ₖ β) (symDesc (R⃗ₖ ʻₖ y) fun δ₁ => (δ₁ ∈ₖ κ)))))

/- *37·703 `⊢ :. R⃖ʻʻβ ⊂ κ . ≡ : x ∈ β . ⊃_{x} . R⃖ʻx ∈ κ` -/
def b37_703 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)) (κ : Sym V (.cls (.cls l))),
    QThm S (iff ((R⃖ₖ ʻʻₖ β) ⊂ₖ κ) (symAll fun (x : Sym V k) => (imp (x ∈ₖ β) (symDesc (R⃖ₖ ʻₖ x) fun δ₁ => (δ₁ ∈ₖ κ)))))

/- *37·704 `⊢ : y ∈ α . ⊃ . R⃗ʻy ∈ R⃗ʻʻα` -/
def b37_704 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (y : Sym V k) (α : Sym V (.cls k)) (R : Sym V (.rel l k)),
    QThm S (imp (y ∈ₖ α) (symDesc (R⃗ₖ ʻₖ y) fun δ₁ => (δ₁ ∈ₖ (R⃗ₖ ʻʻₖ α))))

/- *37·705 `⊢ : x ∈ α . ⊃ . R⃖ʻx ∈ R⃖ʻʻα` -/
def b37_705 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)) (R : Sym V (.rel k l)),
    QThm S (imp (x ∈ₖ α) (symDesc (R⃖ₖ ʻₖ x) fun δ₁ => (δ₁ ∈ₖ (R⃖ₖ ʻʻₖ α))))

/- *37·706 `⊢ :. α ∈ R⃗ʻʻβ . ⊃_{α} . ψα : ≡ : y ∈ β . ⊃_{y} . ψ(R⃗ʻy)` -/
def b37_706 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) {ψ : Sym V (.cls k) → QF V}
    (hψ : Kind.Ext S (Arg.el (.cls k)) ψ),
    QThm S
      (iff
        (symAll fun (α : Sym V (.cls k)) => (imp (α ∈ₖ (R⃗ₖ ʻʻₖ β)) (ψ α)))
        (symAll fun (y : Sym V l) => (imp (y ∈ₖ β) (symDesc (R⃗ₖ ʻₖ y) fun δ₁ => (ψ δ₁)))))

/- *37·707 `⊢ :. β ∈ R⃖ʻʻα . ⊃_{β} . ψβ : ≡ : x ∈ α . ⊃_{x} . ψ(R⃖ʻx)` -/
def b37_707 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) {ψ : Sym V (.cls l) → QF V}
    (hψ : Kind.Ext S (Arg.el (.cls l)) ψ),
    QThm S
      (iff
        (symAll fun (β : Sym V (.cls l)) => (imp (β ∈ₖ (R⃖ₖ ʻʻₖ α)) (ψ β)))
        (symAll fun (x : Sym V k) => (imp (x ∈ₖ α) (symDesc (R⃖ₖ ʻₖ x) fun δ₁ => (ψ δ₁)))))

/- *37·708 `⊢ :. (∃α) . α ∈ R⃗ʻʻβ . ψα . ≡ . (∃y) . y ∈ β . ψ(R⃗ʻy)` -/
def b37_708 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (ψ : Sym V (.cls k) → QF V),
    QThm S
      (iff
        (symEx fun (α : Sym V (.cls k)) => (QF.and (α ∈ₖ (R⃗ₖ ʻʻₖ β)) (ψ α)))
        (symEx fun (y : Sym V l) => (QF.and (y ∈ₖ β) (symDesc (R⃗ₖ ʻₖ y) fun δ₁ => (ψ δ₁)))))

/- *37·709 `⊢ :. (∃α) . α ∈ R⃖ʻʻβ . ψα . ≡ . (∃x) . x ∈ β . ψ(R⃖ʻx)` -/
def b37_709 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)) (ψ : Sym V (.cls l) → QF V),
    QThm S
      (iff
        (symEx fun (α : Sym V (.cls l)) => (QF.and (α ∈ₖ (R⃖ₖ ʻʻₖ β)) (ψ α)))
        (symEx fun (x : Sym V k) => (QF.and (x ∈ₖ β) (symDesc (R⃖ₖ ʻₖ x) fun δ₁ => (ψ δ₁)))))

/- *37·71 `⊢ : κ ⊂ R⃗ʻʻβ . ⊃ . κ = R⃗ʻʻ{(CnvʻR⃗)ʻʻκ ∩ β}` -/
def b37_71 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) (R : Sym V (.rel k l))
    (β : Sym V (.cls l)),
    QThm S (imp (κ ⊂ₖ (R⃗ₖ ʻʻₖ β)) (symDesc (𝐂𝐧𝐯ₖ ʻₖ R⃗ₖ) fun δ₁ => (κ =ₖ (R⃗ₖ ʻʻₖ ((δ₁ ʻʻₖ κ) ∩ₖ β)))))

/- *37·711 `⊢ : κ ⊂ R⃖ʻʻβ . ⊃ . κ = R⃖ʻʻ{(CnvʻR⃖)ʻʻκ ∩ β}` -/
def b37_711 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) (R : Sym V (.rel l k))
    (β : Sym V (.cls l)),
    QThm S (imp (κ ⊂ₖ (R⃖ₖ ʻʻₖ β)) (symDesc (𝐂𝐧𝐯ₖ ʻₖ R⃖ₖ) fun δ₁ => (κ =ₖ (R⃖ₖ ʻʻₖ ((δ₁ ʻʻₖ κ) ∩ₖ β)))))

/- *37·712 `⊢ : κ ⊂ R⃗ʻʻβ . ≡ . (∃γ) . γ ⊂ β . κ = R⃗ʻʻγ` -/
def b37_712 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) (R : Sym V (.rel k l))
    (β : Sym V (.cls l)),
    QThm S (iff (κ ⊂ₖ (R⃗ₖ ʻʻₖ β)) (symEx fun (γ : Sym V (.cls l)) => (QF.and (γ ⊂ₖ β) (κ =ₖ (R⃗ₖ ʻʻₖ γ)))))

/- *37·713 `⊢ : κ ⊂ R⃖ʻʻβ . ≡ . (∃γ) . γ ⊂ β . κ = R⃖ʻʻγ` -/
def b37_713 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) (R : Sym V (.rel l k))
    (β : Sym V (.cls l)),
    QThm S (iff (κ ⊂ₖ (R⃖ₖ ʻʻₖ β)) (symEx fun (γ : Sym V (.cls l)) => (QF.and (γ ⊂ₖ β) (κ =ₖ (R⃖ₖ ʻʻₖ γ)))))

/- *37·72 `⊢ : R = P | Q . ⊃ . R⃗ʻʻγ = PʻʻʻQ⃗ʻʻγ` -/
def b37_72 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k m)) (Q : Sym V (.rel m l)) (γ : Sym V (.cls l)),
    QThm S (imp (R =ₖ (P ❘ₖ Q)) ((R⃗ₖ ʻʻₖ γ) =ₖ (P ʻʻʻₖ (Q⃗ₖ ʻʻₖ γ))))

/- *37·721 `⊢ : R = P | Q . ⊃ . R⃖ʻʻγ = Q̆ʻʻʻP⃖ʻʻγ` -/
def b37_721 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k m)) (Q : Sym V (.rel m l))
    (γ : Sym V (.cls k)),
    QThm S (imp (R =ₖ (P ❘ₖ Q)) ((R⃖ₖ ʻʻₖ γ) =ₖ (Q̆ₖ ʻʻʻₖ (P⃖ₖ ʻʻₖ γ))))

/- *37·73 `⊢ : ∃!β . ≡ . ∃!R⃗ʻʻβ . ≡ . ∃!R⃖ʻʻβ` -/
def b37_73 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (R : Sym V (.rel k k)),
    QThm S (QF.and (iff (∃!ₖ β) (∃!ₖ (R⃗ₖ ʻʻₖ β))) (iff (∃!ₖ (R⃗ₖ ʻʻₖ β)) (∃!ₖ (R⃖ₖ ʻʻₖ β))))

/- *37·731 `⊢ : β = Λ . ≡ . R⃗ʻʻβ = Λ . ≡ . R⃖ʻʻβ = Λ` -/
def b37_731 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) (R : Sym V (.rel k k)),
    QThm S (QF.and (iff (β =ₖ Λₖ) ((R⃗ₖ ʻʻₖ β) =ₖ Λₖ)) (iff ((R⃗ₖ ʻʻₖ β) =ₖ Λₖ) ((R⃖ₖ ʻʻₖ β) =ₖ Λₖ)))

/- *37·74 `⊢ :. β ⊂ ᗡʻR . ≡ : α ∈ R⃗ʻʻβ . ⊃_{α} . ∃!α` -/
def b37_74 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) {R : Sym V (.rel l k)} (hR : QThm S (symGiven R)),
    QThm S
      (iff
        (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (β ⊂ₖ δ₁))
        (symAll fun (α : Sym V (.cls l)) => (imp (α ∈ₖ (R⃗ₖ ʻʻₖ β)) (∃!ₖ α))))

/- *37·75 `⊢ :. α ⊂ DʻR . ≡ : β ∈ R⃖ʻʻα . ⊃_{β} . ∃!β` -/
def b37_75 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S
      (iff
        (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => (α ⊂ₖ δ₁))
        (symAll fun (β : Sym V (.cls l)) => (imp (β ∈ₖ (R⃖ₖ ʻʻₖ α)) (∃!ₖ β))))

/- *37·76 `⊢ . R⃗ʻʻβ ⊂ Cls` -/
def b37_76 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S ((R⃗ₖ ʻʻₖ β) ⊂ₖ 𝐂𝐥𝐬ₖ)

/- *37·761 `⊢ . R⃖ʻʻα ⊂ Cls` -/
def b37_761 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S ((R⃖ₖ ʻʻₖ α) ⊂ₖ 𝐂𝐥𝐬ₖ)

/- *37·77 `⊢ : α ∈ R⃗ʻʻᗡʻR . ⊃_{α} . ∃!α` -/
def b37_77 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (symAll fun (α : Sym V (.cls k)) => (imp (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (α ∈ₖ (R⃗ₖ ʻʻₖ δ₁))) (∃!ₖ α)))

/- *37·771 `⊢ : β ∈ R⃖ʻʻDʻR . ⊃_{β} . ∃!β` -/
def b37_771 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (symAll fun (β : Sym V (.cls l)) => (imp (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => (β ∈ₖ (R⃖ₖ ʻʻₖ δ₁))) (∃!ₖ β)))

/- *37·772 `⊢ . Λ∼∈ R⃗ʻʻᗡʻR` -/
def b37_772 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (Λₖ ∼∈ₖ (R⃗ₖ ʻʻₖ δ₁)))

/- *37·773 `⊢ . Λ∼∈ R⃖ʻʻDʻR` -/
def b37_773 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => (Λₖ ∼∈ₖ (R⃖ₖ ʻʻₖ δ₁)))

/- *37·78 `⊢ . DʻR⃗ = R⃗ʻʻV` -/
def b37_78 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun δ₁ => (δ₁ =ₖ (R⃗ₖ ʻʻₖ 𝐕ₖ)))

/- *37·781 `⊢ . DʻR⃖ = R⃖ʻʻV` -/
def b37_781 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun δ₁ => (δ₁ =ₖ (R⃖ₖ ʻʻₖ 𝐕ₖ)))

/- *37·79 `⊢ . R⃗ʻʻV = α̂{∃y) . α = R⃗ʻy}` -/
def b37_79 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S
      ((R⃗ₖ ʻʻₖ 𝐕ₖ) =ₖ
         ((fun (α : Sym V (.cls k)) => (symEx fun (y : Sym V l) => (symDesc (R⃗ₖ ʻₖ y) fun δ₁ => (α =ₖ δ₁)))) : Sym V (.cls (.cls k))))

/- *37·791 `⊢ . R⃖ʻʻV = β̂{(∃x) . β = R⃖ʻx}` -/
def b37_791 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S
      ((R⃖ₖ ʻʻₖ 𝐕ₖ) =ₖ
         ((fun (β : Sym V (.cls l)) => (symEx fun (x : Sym V k) => (symDesc (R⃖ₖ ʻₖ x) fun δ₁ => (β =ₖ δ₁)))) : Sym V (.cls (.cls l))))

/- *37·8 `⊢ . (α ↑ β) | S = α ↑ S̆ʻʻβ` -/
def b37_8 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) (T : Sym V (.rel l m)),
    QThm S (((α ⇡ₖ β) ❘ₖ T) =ₖ (α ⇡ₖ (T̆ₖ ʻʻₖ β)))

/- *37·81 `⊢ . R | (α ↑ β) = (Rʻʻα) ↑ β` -/
def b37_81 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls m)),
    QThm S ((R ❘ₖ (α ⇡ₖ β)) =ₖ ((R ʻʻₖ α) ⇡ₖ β))

/- *37·82 `⊢ . R | (α ↑ β) | S = (Rʻʻα) ↑ (S̆ʻʻβ)` -/
def b37_82 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls m)) (T : Sym V (.rel m n)),
    QThm S (((R ❘ₖ (α ⇡ₖ β)) ❘ₖ T) =ₖ ((R ʻʻₖ α) ⇡ₖ (T̆ₖ ʻʻₖ β)))

/- *38·01 `x♀ = ûŷ(u = x♀ y) Df` -/
@[reducible] def b38_01 (op : Sym V k → Sym V l → Sym V m) (x : Sym V k) : Sym V (.rel m l) :=
  fun u y => u =ₖ op x y

/- *38·02 `♀ y = ûx̂(u = x♀ y) Df` -/
@[reducible] def b38_02 (op : Sym V k → Sym V l → Sym V m) (y : Sym V l) : Sym V (.rel m k) :=
  fun u x => u =ₖ op x y

/- *38·03 `α ♀_{,,}y = ♀ yʻʻα Df` -/
@[reducible] def b38_03 (op : Sym V k → Sym V l → Sym V m) (α : Sym V (.cls k)) (y : Sym V l) : Sym V (.cls m) :=
  opRight op y ʻʻₖ α

@[reducible] def b38InterL (α : Sym V (.cls k)) : Sym V (.rel (.cls k) (.cls k)) :=
  opLeft (k := .cls k) (l := .cls k) (m := .cls k) symInter α

@[reducible] def b38InterR (β : Sym V (.cls k)) : Sym V (.rel (.cls k) (.cls k)) :=
  opRight (k := .cls k) (l := .cls k) (m := .cls k) symInter β

@[reducible] def b38ProdImg (lam : Sym V (.cls (.rel k l))) (T : Sym V (.rel l m)) : Sym V (.cls (.rel k m)) :=
  symProdR (k := k) T ʻʻₖ lam

@[reducible] def b38Products (lam : Sym V (.cls (.rel k l))) : Sym V (.rel (.cls (.rel k m)) (.rel l m)) :=
  opLeft (k := .cls (.rel k l)) (l := .rel l m) (m := .cls (.rel k m)) b38ProdImg lam

@[reducible] def b38ProductsR (T : Sym V (.rel l m)) : Sym V (.rel (.cls (.rel k m)) (.cls (.rel k l))) :=
  opRight (k := .cls (.rel k l)) (l := .rel l m) (m := .cls (.rel k m)) b38ProdImg T

/- After *38·03 `⊢ . α ∩ β = α ∩ ʻβ = ∩ βʻα` -/
def b38_03_text1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)),
    QThm S
      (QF.and
        (symDesc ((b38InterL α) ʻₖ β) fun δ₁ => ((α ∩ₖ β) =ₖ δ₁))
        (symDesc ((b38InterL α) ʻₖ β) fun δ₁ => (symDesc ((b38InterR β) ʻₖ α) fun δ₂ => (δ₁ =ₖ δ₂))))

/- After *38·03 `α ∩ β = β ∩ α` -/
def b38_03_text2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S ((α ∩ₖ β) =ₖ (β ∩ₖ α))

/- After *38·03 `α ∩ = ∩ α` -/
def b38_03_text3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S ((b38InterL α) =ₖ (b38InterR α))

/- After *38·03 `R | ʻS = | SʻR = R | S` -/
def b38_03_text4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel l m)} (hT : QThm S (symGiven T)),
    QThm S
      (QF.and
        (symDesc ((symProdL (m := m) R) ʻₖ T) fun δ₁ =>
          (symDesc ((symProdR (k := k) T) ʻₖ R) fun δ₂ => (δ₁ =ₖ δ₂)))
        (symDesc ((symProdR (k := k) T) ʻₖ R) fun δ₁ => (δ₁ =ₖ (R ❘ₖ T))))

/- After *38·03 `| Sʻʻλ is the class of relations obtained by relatively multiplying members of λ by S.` -/
def b38_03_text5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (T : Sym V (.rel k l)) (lam : Sym V (.cls (.rel m k))),
    QThm S
      (((symProdR (k := m) T) ʻʻₖ lam) =ₖ
         ((fun (P : Sym V (.rel m l)) =>
            (symEx fun (R : Sym V (.rel m k)) => (QF.and (R ∈ₖ lam) (P =ₖ (R ❘ₖ T))))) : Sym V (.cls (.rel m l))))

/- After *38·03 `λ |_{,,}ʻS = |_{,,}Sʻλ = λ |_{,,}S` -/
def b38_03_text6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {lam : Sym V (.cls (.rel k l))} (hlam : QThm S (symGiven lam))
    {T : Sym V (.rel l m)} (hT : QThm S (symGiven T)),
    QThm S
      (QF.and
        (symDesc ((b38Products lam) ʻₖ T) fun δ₁ => (symDesc ((b38ProductsR T) ʻₖ lam) fun δ₂ => (δ₁ =ₖ δ₂)))
        (symDesc ((b38ProductsR T) ʻₖ lam) fun δ₁ => (δ₁ =ₖ (b38ProdImg lam T))))

/- After *38·03 `sʻλ |_{,,}ʻʻμ consists of all products R | S of a member of λ and a member of μ.` -/
def b38_03_text7 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (μ : Sym V (.cls (.rel l m))),
    QThm S
      ((sʻ((b38Products lam) ʻʻₖ μ)) =ₖ
         ((fun (P : Sym V (.rel k m)) =>
            (symEx fun (R : Sym V (.rel k l)) =>
              (symEx fun (T : Sym V (.rel l m)) => (QF.and (QF.and (R ∈ₖ lam) (T ∈ₖ μ)) (P =ₖ (R ❘ₖ T)))))) : Sym V (.cls (.rel k m))))

/- After *38·03 `We do not have R | = | R.` -/
def b38_03_text8 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (imp (symEx fun (x : Sym V k) => symEx fun (y : Sym V k) => x ≠ₖ y)
      (symEx fun (R : Sym V (.rel k k)) => symProdL (m := k) R ≠ₖ symProdR (k := k) R))

/- After *38·03 `α ♀_{,,} y is again a descriptive double function.` -/
def b38_03_text9 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (hop : Double S op),
    Double (k := .cls k) (l := l) (m := .cls m) S (opImg op)

/- *38·1 `⊢ : u(x♀)y . ≡ . u = x♀ y` -/
def b38_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (hop : Double S op) (u : Sym V m) (x : Sym V k)
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (iff (symHolds u (opLeft op x) y) (u =ₖ (op x y)))

/- *38·101 `⊢ : u(♀y)x . ≡ . u = x♀y` -/
def b38_101 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (hop : Double S op) (u : Sym V m) (y : Sym V l)
    {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (iff (symHolds u (opRight op y) x) (u =ₖ (op x y)))

/- *38·11 `⊢ . x♀ʻy = ♀yʻx = x♀y` -/
def b38_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (hop : Double S op)
    {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S
      (QF.and
        (symDesc ((opLeft op x) ʻₖ y) fun δ₁ => (symDesc ((opRight op y) ʻₖ x) fun δ₂ => (δ₁ =ₖ δ₂)))
        (symDesc ((opRight op y) ʻₖ x) fun δ₁ => (δ₁ =ₖ (op x y))))

/- *38·12 `⊢ . E!x♀ʻy . E!♀yʻx` -/
def b38_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (hop : Double S op)
    {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (QF.and (symE ((opLeft op x) ʻₖ y)) (symE ((opRight op y) ʻₖ x)))

/- *38·13 `⊢ : u ∈ x♀ʻʻα . ≡ . (∃y) . y ∈ α . u = x♀y` -/
def b38_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (hop : Double S op) (u : Sym V m) (x : Sym V k)
    (α : Sym V (.cls l)),
    QThm S (iff (u ∈ₖ ((opLeft op x) ʻʻₖ α)) (symEx fun (y : Sym V l) => (QF.and (y ∈ₖ α) (u =ₖ (op x y)))))

/- *38·131 `⊢ : u ∈ ♀yʻʻα . = . (∃x) . x ∈ α . u = x♀y` -/
def b38_131 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (hop : Double S op) (u : Sym V m) (y : Sym V l)
    (α : Sym V (.cls k)),
    QThm S (iff (u ∈ₖ ((opRight op y) ʻʻₖ α)) (symEx fun (x : Sym V k) => (QF.and (x ∈ₖ α) (u =ₖ (op x y)))))

/- *38·2 `⊢ . α♀_{,,}y = ♀yʻʻα` -/
def b38_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (op : Sym V k → Sym V l → Sym V m) (α : Sym V (.cls k)) (y : Sym V l),
    QThm S ((opImg op α y) =ₖ ((opRight op y) ʻʻₖ α))

/- *38·21 `⊢ . α♀_{,,}y = û{(∃x) . x ∈ α . u = x♀y}` -/
def b38_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (hop : Double S op) (α : Sym V (.cls k)) (y : Sym V l),
    QThm S
      ((opImg op α y) =ₖ
         ((fun (u : Sym V m) => (symEx fun (x : Sym V k) => (QF.and (x ∈ₖ α) (u =ₖ (op x y))))) : Sym V (.cls m)))

/- *38·22 `⊢ . α♀_{,,}ʻy = ♀_{,,}yʻα = α♀_{,,}y` -/
def b38_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (hop : Double S op)
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S
      (QF.and
        (symDesc ((opLeft (k := .cls k) (l := l) (m := .cls m) (opImg op) α) ʻₖ y) fun δ₁ =>
          (symDesc ((opRight (k := .cls k) (l := l) (m := .cls m) (opImg op) y) ʻₖ α) fun δ₂ => (δ₁ =ₖ δ₂)))
        (symDesc ((opRight (k := .cls k) (l := l) (m := .cls m) (opImg op) y) ʻₖ α) fun δ₁ =>
          (δ₁ =ₖ (opImg op α y))))

/- *38·23 `⊢ . E!α♀_{,,}ʻy . E!♀_{,,}yʻα` -/
def b38_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (hop : Double S op)
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S
      (QF.and
        (symE ((opLeft (k := .cls k) (l := l) (m := .cls m) (opImg op) α) ʻₖ y))
        (symE ((opRight (k := .cls k) (l := l) (m := .cls m) (opImg op) y) ʻₖ α)))

/- *38·24 `⊢ : ∃!α♀_{,,}y . ≡ . ∃!α` -/
def b38_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (hop : Double S op) (α : Sym V (.cls k)) (y : Sym V l),
    QThm S (iff (∃!ₖ (opImg op α y)) (∃!ₖ α))

/- *38·3 `⊢ . α♀_{,,}ʻʻβ = γ̂{(∃y) . y ∈ β . γ = α♀_{,,}γ} = γ̂{(∃y) . γ ∈ β . γ = ♀yʻʻα}` -/
def b38_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (hop : Double S op) (α : Sym V (.cls k))
    (β : Sym V (.cls l)),
    QThm S
      (QF.and
        (((opLeft (k := .cls k) (l := l) (m := .cls m) (opImg op) α) ʻʻₖ β) =ₖ
           ((fun (γ : Sym V (.cls m)) => (symEx fun (y : Sym V l) => (QF.and (y ∈ₖ β) (γ =ₖ (opImg op α y))))) : Sym V (.cls (.cls m))))
        (symEq (k := (.cls (.cls m))) ((fun (γ : Sym V (.cls m)) => (symEx fun (y : Sym V l) => (QF.and (y ∈ₖ β) (γ =ₖ (opImg op α y))))) : Sym V (.cls (.cls m)))
           ((fun (γ : Sym V (.cls m)) =>
              (symEx fun (y : Sym V l) => (QF.and (y ∈ₖ β) (γ =ₖ ((opRight op y) ʻʻₖ α))))) : Sym V (.cls (.cls m)))))

/- *38·3 `⊢ . α♀_{,,}ʻʻβ = γ̂{(∃y) . y ∈ β . γ = α♀_{,,}γ} = γ̂{(∃y) . γ ∈ β . γ = ♀yʻʻα}` -/
def b38_3_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] {op : Sym V k → Sym V (.cls l) → Sym V l} (hop : Double S op) (α : Sym V (.cls k))
    (β : Sym V (.cls (.cls l))),
    QThm S
      (QF.and
        (((opLeft (k := .cls k) (l := (.cls l)) (m := .cls l) (opImg op) α) ʻʻₖ β) =ₖ
           ((fun (γ : Sym V (.cls l)) =>
              (symEx fun (y : Sym V (.cls l)) => (QF.and (y ∈ₖ β) (γ =ₖ (opImg op α γ))))) : Sym V (.cls (.cls l))))
        (symEq (k := (.cls (.cls l))) ((fun (γ : Sym V (.cls l)) =>
            (symEx fun (y : Sym V (.cls l)) => (QF.and (y ∈ₖ β) (γ =ₖ (opImg op α γ))))) : Sym V (.cls (.cls l)))
           ((fun (γ : Sym V (.cls l)) =>
              (symEx fun (y : Sym V (.cls l)) => (QF.and (γ ∈ₖ β) (γ =ₖ ((opRight op y) ʻʻₖ α))))) : Sym V (.cls (.cls l)))))

/- *38·31 `⊢ . ♀_{,,}yʻʻκ = γ̂{(∃α) . α ∈ κ . γ = α♀_{,,}y} = γ̂{(∃α) . α ∈ κ . γ = ♀yʻʻα} = ♀yʻʻʻκ` -/
def b38_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (op : Sym V k → Sym V l → Sym V m) (y : Sym V l) (κ : Sym V (.cls (.cls k))),
    QThm S
      (QF.and
        (QF.and
          (((opRight (k := .cls k) (l := l) (m := .cls m) (opImg op) y) ʻʻₖ κ) =ₖ
             ((fun (γ : Sym V (.cls m)) =>
                (symEx fun (α : Sym V (.cls k)) => (QF.and (α ∈ₖ κ) (γ =ₖ (opImg op α y))))) : Sym V (.cls (.cls m))))
          (symEq (k := (.cls (.cls m))) ((fun (γ : Sym V (.cls m)) =>
              (symEx fun (α : Sym V (.cls k)) => (QF.and (α ∈ₖ κ) (γ =ₖ (opImg op α y))))) : Sym V (.cls (.cls m)))
             ((fun (γ : Sym V (.cls m)) =>
                (symEx fun (α : Sym V (.cls k)) => (QF.and (α ∈ₖ κ) (γ =ₖ ((opRight op y) ʻʻₖ α))))) : Sym V (.cls (.cls m)))))
        (symEq (k := (.cls (.cls m))) ((fun (γ : Sym V (.cls m)) =>
            (symEx fun (α : Sym V (.cls k)) => (QF.and (α ∈ₖ κ) (γ =ₖ ((opRight op y) ʻʻₖ α))))) : Sym V (.cls (.cls m)))
           ((opRight op y) ʻʻʻₖ κ)))

/- After *38·31 `If R gives rise to a descriptive function, R⃖ʻx will be the class of those arguments for which the value of the function is x.` -/
def b38_31_text1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S
      (imp
        (symAll fun (y : Sym V l) => (imp (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (y ∈ₖ δ₁)) (symE (R ʻₖ y))))
        (symDesc (R⃖ₖ ʻₖ x) fun δ₁ =>
          (δ₁ =ₖ ((fun (y : Sym V l) => (symDesc (R ʻₖ y) fun δ₁ => (x =ₖ δ₁))) : Sym V (.cls l)))))

/- After *38·31 `S one-one, β ⊂ ᗡʻS, α = Sʻʻβ . We shall have also β = S̆ʻʻα.` -/
def b38_31_text2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (T : Sym V (.rel k l)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β))
    (α : Sym V (.cls k)),
    QThm S
      (imp
        (QF.and (QF.and (T ∈ₖ (𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ T) fun δ₁ => (β ⊂ₖ δ₁))) (α =ₖ (T ʻʻₖ β)))
        (β =ₖ (T̆ₖ ʻʻₖ α)))

/- After *38·31 `If κ has only two members, α and β say, pʻκ = α ∩ β.` -/
def b38_31_text3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)),
    QThm S
      (imp
        (κ =ₖ ((fun (δ : Sym V (.cls k)) => (QF.or (δ =ₖ α) (δ =ₖ β))) : Sym V (.cls (.cls k))))
        ((pʻκ) =ₖ (α ∩ₖ β)))

/- After *38·31 `If κ has three members, α, β, γ, then pʻκ = α ∩ β ∩ γ.` -/
def b38_31_text4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) {γ : Sym V (.cls k)} (hγ : QThm S (symGiven γ)),
    QThm S
      (imp
        (κ =ₖ
           ((fun (δ : Sym V (.cls k)) => (QF.or (QF.or (δ =ₖ α) (δ =ₖ β)) (δ =ₖ γ))) : Sym V (.cls (.cls k))))
        ((pʻκ) =ₖ ((α ∩ₖ β) ∩ₖ γ)))

/- After *38·31 `p = β̂κ̂{β = x̂(α ∈ κ . ⊃_{α} . x ∈ α)} Df` -/
@[reducible] def b38_31_text5 : Sym V (.rel (.cls k) (.cls (.cls k))) :=
  fun β κ => β =ₖ (fun (x : Sym V k) => symAll fun (α : Sym V (.cls k)) => imp (α ∈ₖ κ) (x ∈ₖ α))

/- After *38·31 `⊢ : β p κ . ≡ . β = x̂(α ∈ κ . ⊃_{α} . x ∈ α)` -/
def b38_31_text6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)),
    QThm S
      (iff
        (symHolds β b38_31_text5 κ)
        (β =ₖ
           ((fun (x : Sym V k) => (symAll fun (α : Sym V (.cls k)) => (imp (α ∈ₖ κ) (x ∈ₖ α)))) : Sym V (.cls k))))

/- After *38·31 `⊢ . pʻκ = x̂(α ∈ κ . ⊃_{α} . x ∈ α)` -/
def b38_31_text7 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)),
    QThm S
      (symDesc (b38_31_text5 ʻₖ κ) fun δ₁ =>
        (δ₁ =ₖ
           ((fun (x : Sym V k) => (symAll fun (α : Sym V (.cls k)) => (imp (α ∈ₖ κ) (x ∈ₖ α)))) : Sym V (.cls k))))

/- After *38·31 `⊢ . E!pʻκ` -/
def b38_31_text8 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)),
    QThm S (symE (b38_31_text5 ʻₖ κ))

/- After *38·31 `R = ûx̂(u = Sʻx) Df` -/
@[reducible] def b38_31_text9 (T : Sym V (.rel k l)) : Sym V (.rel k l) :=
  fun u x => symDesc (T ʻₖ x) fun w => u =ₖ w

/- After *38·31 `The referent is unique when the relatum is given.` -/
def b38_31_text10 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S
      (imp
        (symE (R ʻₖ y))
        (symAll fun (x : Sym V k) =>
          (symAll fun (z : Sym V k) => (imp (QF.and (symHolds x R y) (symHolds z R y)) (x =ₖ z)))))

/- After *38·31 `The argument must belong to ᗡʻR in order that the function may have a value for that argument.` -/
def b38_31_text11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp (symE (R ʻₖ y)) (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (y ∈ₖ δ₁)))

/- After *38·31 `Cnv gives rise to a descriptive function.` -/
def b38_31_text12 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symAll fun (P : Sym V (.rel k l)) => (symE (𝐂𝐧𝐯ₖ ʻₖ P)))

/- After *38·31 `R⃗ and R⃖ give rise to descriptive functions.` -/
def b38_31_text13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (QF.and (symAll fun (y : Sym V l) => (symE (R⃗ₖ ʻₖ y))) (symAll fun (x : Sym V k) => (symE (R⃖ₖ ʻₖ x))))

/- After *38·31 `D and ᗡ give rise to descriptive functions.` -/
def b38_31_text14 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symAll fun (R : Sym V (.rel k l)) => (QF.and (symE (𝐃ₖ ʻₖ R)) (symE (ᗡₖ ʻₖ R))))

/- After *38·31 `C gives rise to a descriptive function.` -/
def b38_31_text15 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symAll fun (R : Sym V (.rel k k)) => (symE (𝐂ₖ ʻₖ R)))

/- After *38·31 `R_∈ gives rise to a descriptive function.` -/
def b38_31_text16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (symAll fun (β : Sym V (.cls l)) => (symE ((symEps R) ʻₖ β)))

/- After *38·31 `The domain of a relation which gives rise to a descriptive function consists of all possible values of the function.` -/
def b38_31_text17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S
      (imp
        (symAll fun (y : Sym V l) => (imp (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (y ∈ₖ δ₁)) (symE (R ʻₖ y))))
        (symDesc (𝐃ₖ ʻₖ R) fun δ₁ =>
          (δ₁ =ₖ
             ((fun (x : Sym V k) => (symEx fun (y : Sym V l) => (symDesc (R ʻₖ y) fun δ₁ => (x =ₖ δ₁)))) : Sym V (.cls k)))))

/- After *38·31 `The converse domain consists of all possible arguments to the function.` -/
def b38_31_text18 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S
      (imp
        (symAll fun (y : Sym V l) => (imp (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (y ∈ₖ δ₁)) (symE (R ʻₖ y))))
        (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (δ₁ =ₖ ((fun (y : Sym V l) => (symE (R ʻₖ y))) : Sym V (.cls l)))))

/- *40·01 `pʻκ = x̂ (α ∈ κ . ⊃_{α} . x ∈ α) Df` -/
@[reducible] def b40_01 (κ : Sym V (.cls (.cls k))) : Sym V (.cls k) :=
  fun x => symAll fun (α : Sym V (.cls k)) => imp (α ∈ₖ κ) (x ∈ₖ α)

/- *40·02 `sʻκ = x̂ {(∃α) . α ∈ κ . x ∈ α} Df` -/
@[reducible] def b40_02 (κ : Sym V (.cls (.cls k))) : Sym V (.cls k) :=
  fun x => symEx fun (α : Sym V (.cls k)) => QF.and (α ∈ₖ κ) (x ∈ₖ α)

@[reducible] def b40S : Sym V (.rel (.cls k) (.cls (.cls k))) :=
  fun α κ => α =ₖ sʻκ

/- After *40·61 `If β = Λ, pʻR⃗ʻʻβ = V and Rʻʻβ = Λ.` -/
def b40_61_text : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (R : Sym V (.rel l k)),
    QThm S (imp (β =ₖ Λₖ) (QF.and ((pʻ(R⃗ₖ ʻʻₖ β)) =ₖ 𝐕ₖ) ((R ʻʻₖ β) =ₖ Λₖ)))

/- *40·1 `⊢ :. x ∈ pʻκ . ≡ : α ∈ κ . ⊃_{α} . x ∈ α` -/
def b40_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (κ : Sym V (.cls (.cls k))),
    QThm S (iff (x ∈ₖ (pʻκ)) (symAll fun (α : Sym V (.cls k)) => (imp (α ∈ₖ κ) (x ∈ₖ α))))

/- *40·11 `⊢ : x ∈ sʻκ . ≡ . (∃α) . α ∈ κ . x ∈ α` -/
def b40_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (κ : Sym V (.cls (.cls k))),
    QThm S (iff (x ∈ₖ (sʻκ)) (symEx fun (α : Sym V (.cls k)) => (QF.and (α ∈ₖ κ) (x ∈ₖ α))))

/- *40·12 `⊢ : α ∈ κ . ⊃ . pʻκ ⊂ α` -/
def b40_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))),
    QThm S (imp (α ∈ₖ κ) ((pʻκ) ⊂ₖ α))

/- *40·13 `⊢ : α ∈ κ . ⊃ . α ⊂ sʻκ` -/
def b40_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))),
    QThm S (imp (α ∈ₖ κ) (α ⊂ₖ (sʻκ)))

/- *40·14 `⊢ : α ∈ κ . x ∈ pʻκ . ⊃ . x ∈ α` -/
def b40_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))) (x : Sym V k),
    QThm S (imp (QF.and (α ∈ₖ κ) (x ∈ₖ (pʻκ))) (x ∈ₖ α))

/- *40·141 `⊢ : α ∈ κ . x ∈ α . ⊃ . x ∈ sʻκ` -/
def b40_141 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))) (x : Sym V k),
    QThm S (imp (QF.and (α ∈ₖ κ) (x ∈ₖ α)) (x ∈ₖ (sʻκ)))

/- *40·15 `⊢ :. β ⊂ pʻκ . ≡ : γ ∈ κ . ⊃_{γ} . β ⊂ γ` -/
def b40_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))),
    QThm S (iff (β ⊂ₖ (pʻκ)) (symAll fun (γ : Sym V (.cls k)) => (imp (γ ∈ₖ κ) (β ⊂ₖ γ))))

/- *40·151 `⊢ :. sʻκ ⊂ β . ≡ : γ ∈ κ . ⊃_{γ} . γ ⊂ β` -/
def b40_151 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) (β : Sym V (.cls k)),
    QThm S (iff ((sʻκ) ⊂ₖ β) (symAll fun (γ : Sym V (.cls k)) => (imp (γ ∈ₖ κ) (γ ⊂ₖ β))))

/- *40·16 `⊢ : κ ⊂ λ . ⊃ . pʻλ ⊂ pʻκ` -/
def b40_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) (lam : Sym V (.cls (.cls k))),
    QThm S (imp (κ ⊂ₖ lam) ((pʻlam) ⊂ₖ (pʻκ)))

/- *40·161 `⊢ : κ ⊂ λ . ⊃ . sʻκ ⊂ sʻλ` -/
def b40_161 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) (lam : Sym V (.cls (.cls k))),
    QThm S (imp (κ ⊂ₖ lam) ((sʻκ) ⊂ₖ (sʻlam)))

/- *40·17 `⊢ . pʻκ ∪ pʻλ ⊂ pʻ(κ ∩ λ)` -/
def b40_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) (lam : Sym V (.cls (.cls k))),
    QThm S (((pʻκ) ∪ₖ (pʻlam)) ⊂ₖ (pʻ(κ ∩ₖ lam)))

/- *40·171 `⊢ . sʻκ ∪ sʻλ = sʻ(κ ∪ λ)` -/
def b40_171 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) (lam : Sym V (.cls (.cls k))),
    QThm S (((sʻκ) ∪ₖ (sʻlam)) =ₖ (sʻ(κ ∪ₖ lam)))

/- *40·18 `⊢ . pʻ(κ ∪ λ) = pʻκ ∩ pʻλ` -/
def b40_18 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) (lam : Sym V (.cls (.cls k))),
    QThm S ((pʻ(κ ∪ₖ lam)) =ₖ ((pʻκ) ∩ₖ (pʻlam)))

/- *40·181 `⊢ . sʻ(κ ∩ λ) ⊂ sʻκ ∩ sʻλ` -/
def b40_181 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) (lam : Sym V (.cls (.cls k))),
    QThm S ((sʻ(κ ∩ₖ lam)) ⊂ₖ ((sʻκ) ∩ₖ (sʻlam)))

/- *40·19 `⊢ :: x ∈ sʻκ . ≡ :. γ ∈ κ . ⊃_{γ} . γ ⊂ β : ⊃_{β} . x ∈ β` -/
def b40_19 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (κ : Sym V (.cls (.cls k))),
    QThm S
      (iff
        (x ∈ₖ (sʻκ))
        (symAll fun (β : Sym V (.cls k)) =>
          (imp (symAll fun (γ : Sym V (.cls k)) => (imp (γ ∈ₖ κ) (γ ⊂ₖ β))) (x ∈ₖ β))))

/- *40·2 `⊢ : κ = Λ . ⊃ . pʻκ = V` -/
def b40_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (imp (κ =ₖ Λₖ) ((pʻκ) =ₖ 𝐕ₖ))

/- *40·21 `⊢ : κ = Λ . ⊃ . sʻκ = Λ` -/
def b40_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (imp (κ =ₖ Λₖ) ((sʻκ) =ₖ Λₖ))

/- After *40·21 `⊢ : κ = Λ ∩ Cls . ⊃ . sʻκ = Λ ∩ V` -/
def b40_21_text : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (imp (κ =ₖ (Λₖ ∩ₖ 𝐂𝐥𝐬ₖ)) ((sʻκ) =ₖ (Λₖ ∩ₖ 𝐕ₖ)))

/- *40·22 `⊢ :: Λ ∈ κ . ⊃ . pʻκ = Λ` -/
def b40_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (imp (Λₖ ∈ₖ κ) ((pʻκ) =ₖ Λₖ))

/- *40·221 `⊢ : = V ∈ κ . ⊃ . sʻκ = V` -/
def b40_221 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (imp (𝐕ₖ ∈ₖ κ) ((sʻκ) =ₖ 𝐕ₖ))

/- After *40·221 `When κ = Λ, pʻκ = V and sʻκ = Λ.` -/
def b40_221_text1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (imp (κ =ₖ Λₖ) (QF.and ((pʻκ) =ₖ 𝐕ₖ) ((sʻκ) =ₖ Λₖ)))

/- After *40·221 `⊢ : ∃!κ . ≡ . pʻκ ⊂ sʻκ` -/
def b40_221_text2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (iff (∃!ₖ κ) ((pʻκ) ⊂ₖ (sʻκ)))

/- *40·23 `⊢ : ∃!κ . ⊃ . pʻκ ⊂ sʻκ` -/
def b40_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (imp (∃!ₖ κ) ((pʻκ) ⊂ₖ (sʻκ)))

/- After *40·23 `When κ = Λ, pʻκ = V and sʻκ = Λ.` -/
def b40_23_text1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (imp (κ =ₖ Λₖ) (QF.and ((pʻκ) =ₖ 𝐕ₖ) ((sʻκ) =ₖ Λₖ)))

/- After *40·23 `⊢ : ∃!κ . ≡ . pʻκ ⊂ sʻκ` -/
def b40_23_text2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (iff (∃!ₖ κ) ((pʻκ) ⊂ₖ (sʻκ)))

/- *40·24 `⊢ :. ∃!κ : γ ∈ κ . ⊃_{γ} . β ⊂ γ : ⊃ . β ⊂ ʻκ` -/
def b40_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) (β : Sym V (.cls k)),
    QThm S (imp (QF.and (∃!ₖ κ) (symAll fun (γ : Sym V (.cls k)) => (imp (γ ∈ₖ κ) (β ⊂ₖ γ)))) (β ⊂ₖ (sʻκ)))

/- *40·24 `⊢ :. ∃!κ : γ ∈ κ . ⊃_{γ} . β ⊂ γ : ⊃ . β ⊂ ʻκ` -/
def b40_24_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) (β : Sym V (.cls k))
    (U : Sym V (.rel (.cls k) (.cls (.cls k)))),
    QThm S
      (imp
        (QF.and (∃!ₖ κ) (symAll fun (γ : Sym V (.cls k)) => (imp (γ ∈ₖ κ) (β ⊂ₖ γ))))
        (symDesc (U ʻₖ κ) fun δ₁ => (β ⊂ₖ δ₁)))

/- *40·25 `⊢ : x ∈ sʻκ . ≡ . ∃!κ ∩ â(x ∈ α)` -/
def b40_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (κ : Sym V (.cls (.cls k))),
    QThm S (iff (x ∈ₖ (sʻκ)) (∃!ₖ (κ ∩ₖ ((fun (α : Sym V (.cls k)) => (x ∈ₖ α)) : Sym V (.cls (.cls k))))))

/- *40·25 `⊢ : x ∈ sʻκ . ≡ . ∃!κ ∩ â(x ∈ α)` -/
def b40_25_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (κ : Sym V (.cls (.cls k))) (α : Sym V (.cls k)),
    QThm S (iff (x ∈ₖ (sʻκ)) (∃!ₖ (κ ∩ₖ ((fun (a : Sym V (.cls k)) => (x ∈ₖ α)) : Sym V (.cls (.cls k))))))

/- *40·26 `⊢ : ∃!sʻκ . ≡ . (∃α) . α ∈ κ . ∃!α` -/
def b40_26 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (iff (∃!ₖ (sʻκ)) (symEx fun (α : Sym V (.cls k)) => (QF.and (α ∈ₖ κ) (∃!ₖ α))))

/- *40·27 `⊢ :. α ∩ sʻκ = Λ . ≡ : γ ∈ κ . ⊃_{γ} . α ∩ γ = Λ` -/
def b40_27 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))),
    QThm S (iff ((α ∩ₖ (sʻκ)) =ₖ Λₖ) (symAll fun (γ : Sym V (.cls k)) => (imp (γ ∈ₖ κ) ((α ∩ₖ γ) =ₖ Λₖ))))

/- *40·3 `⊢ . pʻRʻʻ(α ∪ β) = pʻRʻʻα ∩ pʻRʻʻβ` -/
def b40_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S ((pʻ(R ʻʻₖ (α ∪ₖ β))) =ₖ ((pʻ(R ʻʻₖ α)) ∩ₖ (pʻ(R ʻʻₖ β))))

/- *40·31 `⊢ . sʻRʻʻ(α ∪ β) = sʻRʻʻα ∪ sʻRʻʻβ` -/
def b40_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S ((sʻ(R ʻʻₖ (α ∪ₖ β))) =ₖ ((sʻ(R ʻʻₖ α)) ∪ₖ (sʻ(R ʻʻₖ β))))

/- *40·32 `⊢ . pʻRʻʻα ∪ pʻRʻʻβ ⊂ pʻRʻʻ(α ∩ β)` -/
def b40_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S (((pʻ(R ʻʻₖ α)) ∪ₖ (pʻ(R ʻʻₖ β))) ⊂ₖ (pʻ(R ʻʻₖ (α ∩ₖ β))))

/- *40·33 `⊢ . sʻRʻʻ(α ∩ β) ⊂ sʻRʻʻα ∩ sʻRʻʻβ` -/
def b40_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S ((sʻ(R ʻʻₖ (α ∩ₖ β))) ⊂ₖ ((sʻ(R ʻʻₖ α)) ∩ₖ (sʻ(R ʻʻₖ β))))

/- *40·35 `⊢ . pʻRʻʻʻκ = x̂{β ∈ κ . ⊃_{β} . x ∈ Rʻʻβ}` -/
def b40_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))),
    QThm S
      ((pʻ(R ʻʻʻₖ κ)) =ₖ
         ((fun (x : Sym V k) => (symAll fun (β : Sym V (.cls l)) => (imp (β ∈ₖ κ) (x ∈ₖ (R ʻʻₖ β))))) : Sym V (.cls k)))

/- *40·36 `⊢ . sʻRʻʻʻκ = x̂{(∃β) . β ∈ κ . x ∈ Rʻʻβ }` -/
def b40_36 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))),
    QThm S
      ((sʻ(R ʻʻʻₖ κ)) =ₖ
         ((fun (x : Sym V k) => (symEx fun (β : Sym V (.cls l)) => (QF.and (β ∈ₖ κ) (x ∈ₖ (R ʻʻₖ β))))) : Sym V (.cls k)))

/- *40·37 `⊢ . Rʻʻpʻκ ⊂ pʻRʻʻʻκ` -/
def b40_37 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))),
    QThm S ((R ʻʻₖ (pʻκ)) ⊂ₖ (pʻ(R ʻʻʻₖ κ)))

/- *40·38 `⊢ . Rʻʻsʻκ = sʻRʻʻʻκ` -/
def b40_38 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))),
    QThm S ((R ʻʻₖ (sʻκ)) =ₖ (sʻ(R ʻʻʻₖ κ)))

/- *40·4 `⊢ : E‼Rʻʻβ . ⊃ . sʻRʻʻβ = x̂{ (∃y) . y ∈ β . x ∈ Rʻy }` -/
def b40_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (β : Sym V (.cls l)),
    QThm S
      (imp
        (E‼ₖ R ʻʻ β)
        ((sʻ(R ʻʻₖ β)) =ₖ
           ((fun (x : Sym V k) =>
              (symEx fun (y : Sym V l) => (QF.and (y ∈ₖ β) (symDesc (R ʻₖ y) fun δ₁ => (x ∈ₖ δ₁))))) : Sym V (.cls k))))

/- *40·41 `⊢ : E‼Rʻʻβ . ⊃ . pʻRʻʻβ = x̂{ y ∈ β ⊃_{y} x ∈ Rʻy}` -/
def b40_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (β : Sym V (.cls l)),
    QThm S
      (imp
        (E‼ₖ R ʻʻ β)
        ((pʻ(R ʻʻₖ β)) =ₖ
           ((fun (x : Sym V k) =>
              (symAll fun (y : Sym V l) => (imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun δ₁ => (x ∈ₖ δ₁))))) : Sym V (.cls k))))

/- *40·42 `⊢ : (x) . Rʻx = Pʻx ∪ Qʻx ⊃ sʻRʻʻα = sʻ(Pʻʻα ∪ Qʻʻα) = sʻPʻʻα ∪ sʻQʻʻα` -/
def b40_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (P : Sym V (.rel (.cls k) l)) (Q : Sym V (.rel (.cls k) l))
    (α : Sym V (.cls l)),
    QThm S
      (imp
        (symAll fun (x : Sym V l) =>
          (symDesc (R ʻₖ x) fun δ₁ =>
            (symDesc (P ʻₖ x) fun δ₂ => (symDesc (Q ʻₖ x) fun δ₃ => (δ₁ =ₖ (δ₂ ∪ₖ δ₃))))))
        (QF.and
          ((sʻ(R ʻʻₖ α)) =ₖ (sʻ((P ʻʻₖ α) ∪ₖ (Q ʻʻₖ α))))
          ((sʻ((P ʻʻₖ α) ∪ₖ (Q ʻʻₖ α))) =ₖ ((sʻ(P ʻʻₖ α)) ∪ₖ (sʻ(Q ʻʻₖ α))))))

/- *40·43 `⊢ :: E‼Rʻʻβ ⊃ :. sʻRʻʻβ ⊂ α . ≡ : y ∈ β ⊃_{y} . Rʻy ⊂ α` -/
def b40_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (β : Sym V (.cls l)) (α : Sym V (.cls k)),
    QThm S
      (imp
        (E‼ₖ R ʻʻ β)
        (iff
          ((sʻ(R ʻʻₖ β)) ⊂ₖ α)
          (symAll fun (y : Sym V l) => (imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun δ₁ => (δ₁ ⊂ₖ α))))))

/- *40·44 `⊢ E‼Rʻʻβ ⊃ α ⊂ pʻRʻʻβ ≡ y ∈ β ⊃_{y} α ⊂ Rʻy` -/
def b40_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (β : Sym V (.cls l)) (α : Sym V (.cls k)),
    QThm S
      (imp
        (E‼ₖ R ʻʻ β)
        (iff
          (α ⊂ₖ (pʻ(R ʻʻₖ β)))
          (symAll fun (y : Sym V l) => (imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun δ₁ => (α ⊂ₖ δ₁))))))

/- *40·45 `⊢ :. y ∈ β ⊃_{y} Rʻy ⊂ Sʻy ⊃ sʻRʻʻβ ⊂ sʻSʻʻβ` -/
def b40_45 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (R : Sym V (.rel (.cls l) k)) (T : Sym V (.rel (.cls l) k)),
    QThm S
      (imp
        (symAll fun (y : Sym V k) =>
          (imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun δ₁ => (symDesc (T ʻₖ y) fun δ₂ => (δ₁ ⊂ₖ δ₂)))))
        ((sʻ(R ʻʻₖ β)) ⊂ₖ (sʻ(T ʻʻₖ β))))

/- *40·451 `⊢ :. y ∈ β ⊃_{y} Rʻy ⊂ Sʻy ⊃ pʻRʻʻβ ⊂ pʻSʻʻβ` -/
def b40_451 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (R : Sym V (.rel (.cls l) k)) (T : Sym V (.rel (.cls l) k)),
    QThm S
      (imp
        (symAll fun (y : Sym V k) =>
          (imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun δ₁ => (symDesc (T ʻₖ y) fun δ₂ => (δ₁ ⊂ₖ δ₂)))))
        ((pʻ(R ʻʻₖ β)) ⊂ₖ (pʻ(T ʻʻₖ β))))

/- *40·5 `⊢ . sʻR⃗ʻʻβ = Rʻʻβ` -/
def b40_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S ((sʻ(R⃗ₖ ʻʻₖ β)) =ₖ (R ʻʻₖ β))

/- *40·51 `⊢ . pʻR⃗ʻʻβ = x̂{y ∈ β . ⊃_{y} . x R y}` -/
def b40_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S
      ((pʻ(R⃗ₖ ʻʻₖ β)) =ₖ
         ((fun (x : Sym V k) => (symAll fun (y : Sym V l) => (imp (y ∈ₖ β) (symHolds x R y)))) : Sym V (.cls k)))

/- *40·52 `⊢ . sʻR⃖ʻʻβ = R̄ʻʻβ` -/
def b40_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)),
    QThm S ((sʻ(R⃖ₖ ʻʻₖ β)) =ₖ (R̆ₖ ʻʻₖ β))

/- *40·53 `⊢ . pʻR⃖ʻʻβ = ŷ{x ∈ β . ⊃_{x} . x R y}` -/
def b40_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)),
    QThm S
      ((pʻ(R⃖ₖ ʻʻₖ β)) =ₖ
         ((fun (y : Sym V l) => (symAll fun (x : Sym V k) => (imp (x ∈ₖ β) (symHolds x R y)))) : Sym V (.cls l)))

/- *40·54 `⊢ . pʻR⃗ʻʻβ = x̂(β ⊂ R⃖ʻx)` -/
def b40_54 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S ((pʻ(R⃗ₖ ʻʻₖ β)) =ₖ ((fun (x : Sym V k) => (symDesc (R⃖ₖ ʻₖ x) fun δ₁ => (β ⊂ₖ δ₁))) : Sym V (.cls k)))

/- *40·55 `⊢ . pʻR⃖ʻʻα = ŷ(α ⊂ R⃗ʻy)` -/
def b40_55 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S ((pʻ(R⃖ₖ ʻʻₖ α)) =ₖ ((fun (y : Sym V l) => (symDesc (R⃗ₖ ʻₖ y) fun δ₁ => (α ⊂ₖ δ₁))) : Sym V (.cls l)))

/- *40·56 `⊢ . sʻCʻʻλ = Fʻʻλ` -/
def b40_56 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k k))),
    QThm S ((sʻ(𝐂ₖ ʻʻₖ lam)) =ₖ (𝐅ₖ ʻʻₖ lam))

/- *40·57 `⊢ . sʻCʻʻλ = sʻ(Dʻʻλ ∪ ᗡʻʻλ) = sʻDʻʻλ ∪ sʻᗡʻʻλ` -/
def b40_57 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k k))),
    QThm S
      (QF.and
        ((sʻ(𝐂ₖ ʻʻₖ lam)) =ₖ (sʻ((𝐃ₖ ʻʻₖ lam) ∪ₖ (ᗡₖ ʻʻₖ lam))))
        ((sʻ((𝐃ₖ ʻʻₖ lam) ∪ₖ (ᗡₖ ʻʻₖ lam))) =ₖ ((sʻ(𝐃ₖ ʻʻₖ lam)) ∪ₖ (sʻ(ᗡₖ ʻʻₖ lam)))))

/- *40·6 `⊢ . pʻR⃗ʻʻΛ = V . pʻR⃖ʻʻΛ = V` -/
def b40_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (QF.and ((pʻ(R⃗ₖ ʻʻₖ Λₖ)) =ₖ 𝐕ₖ) ((pʻ(R⃖ₖ ʻʻₖ Λₖ)) =ₖ 𝐕ₖ))

/- *40·61 `⊢ : ∃!β . ⊃ . pʻR⃗ʻʻβ ⊂ Rʻʻβ . pʻR⃖ʻʻβ ⊂ R̄ʻʻβ` -/
def b40_61 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (R : Sym V (.rel k k)),
    QThm S (imp (∃!ₖ β) (QF.and ((pʻ(R⃗ₖ ʻʻₖ β)) ⊂ₖ (R ʻʻₖ β)) ((pʻ(R⃖ₖ ʻʻₖ β)) ⊂ₖ (R̆ₖ ʻʻₖ β))))

/- *40·62 `⊢ : ∃!β . ⊃ . pʻR⃗ʻʻβ ⊂ CʻR . pʻR⃖ʻʻβ ⊂ CʻR` -/
def b40_62 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S
      (imp
        (∃!ₖ β)
        (QF.and
          (symDesc (𝐂ₖ ʻₖ R) fun δ₁ => ((pʻ(R⃗ₖ ʻʻₖ β)) ⊂ₖ δ₁))
          (symDesc (𝐂ₖ ʻₖ R) fun δ₁ => ((pʻ(R⃖ₖ ʻʻₖ β)) ⊂ₖ δ₁))))

/- *40·63 `⊢ : ∃!β-ᗡʻR . ⊃ . pʻR⃗ʻʻβ = Λ` -/
def b40_63 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (R : Sym V (.rel l k)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun δ₁ => (∃!ₖ (β −ₖ δ₁))) ((pʻ(R⃗ₖ ʻʻₖ β)) =ₖ Λₖ))

/- *40·64 `⊢ : ∃!β-DʻR . ⊃ . pʻR⃖ʻʻβ = Λ` -/
def b40_64 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (R : Sym V (.rel k l)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun δ₁ => (∃!ₖ (β −ₖ δ₁))) ((pʻ(R⃖ₖ ʻʻₖ β)) =ₖ Λₖ))

/- *40·65 `⊢ : ∃!β-CʻR . ⊃ . pʻR⃗ʻʻβ = Λ . pʻR⃖ʻʻβ = Λ` -/
def b40_65 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (R : Sym V (.rel k k)),
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun δ₁ => (∃!ₖ (β −ₖ δ₁))) (QF.and ((pʻ(R⃗ₖ ʻʻₖ β)) =ₖ Λₖ) ((pʻ(R⃖ₖ ʻʻₖ β)) =ₖ Λₖ)))

/- *40·66 `⊢ α ⊂ pʻR⃗ʻʻβ . ≡ : x ∈ α . y ∈ β . ⊃_{x,y} . xRy` -/
def b40_66 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S
      (iff
        (α ⊂ₖ (pʻ(R⃗ₖ ʻʻₖ β)))
        (symAll fun (x : Sym V k) =>
          (symAll fun (y : Sym V l) => (imp (QF.and (x ∈ₖ α) (y ∈ₖ β)) (symHolds x R y)))))

/- *40·67 `⊢ β ⊂ pʻR⃖ʻʻα . ≡ : x ∈ α . y ∈ β . ⊃_{x,y} . xRy ≡ . α ⊂ pʻR⃗ʻʻβ` -/
def b40_67 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (R : Sym V (.rel l k)) (α : Sym V (.cls l)),
    QThm S
      (QF.and
        (iff
          (β ⊂ₖ (pʻ(R⃖ₖ ʻʻₖ α)))
          (symAll fun (x : Sym V l) =>
            (symAll fun (y : Sym V k) => (imp (QF.and (x ∈ₖ α) (y ∈ₖ β)) (symHolds x R y)))))
        (iff
          (symAll fun (x : Sym V l) =>
            (symAll fun (y : Sym V k) => (imp (QF.and (x ∈ₖ α) (y ∈ₖ β)) (symHolds x R y))))
          (α ⊂ₖ (pʻ(R⃗ₖ ʻʻₖ β)))))

/- *40·68 `⊢ . α ∩ pʻP⃖ʻʻα ⊂ P̆ʻʻpʻP⃖ʻʻα` -/
def b40_68 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (P : Sym V (.rel k k)),
    QThm S ((α ∩ₖ (pʻ(P⃖ₖ ʻʻₖ α))) ⊂ₖ (P̆ₖ ʻʻₖ (pʻ(P⃖ₖ ʻʻₖ α))))

/- *40·681 `⊢ . α ∩ pʻP⃗ʻʻα ⊂ PʻʻpʻP⃗ʻʻα` -/
def b40_681 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (P : Sym V (.rel k k)),
    QThm S ((α ∩ₖ (pʻ(P⃗ₖ ʻʻₖ α))) ⊂ₖ (P ʻʻₖ (pʻ(P⃗ₖ ʻʻₖ α))))

/- *40·682 `⊢ : ∃!α ∩ pʻ P⃖ ʻʻ β . ⊃ . β ⊂ Pʻʻ α` -/
def b40_682 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (P : Sym V (.rel l k)) (β : Sym V (.cls l)),
    QThm S (imp (∃!ₖ (α ∩ₖ (pʻ(P⃖ₖ ʻʻₖ β)))) (β ⊂ₖ (P ʻʻₖ α)))

/- *40·69 `⊢ : ∃!Cʻ P⃗ ∩ pʻ P⃗ ʻʻ α . ≡ . ∃̇!P . ∃!pʻ P⃗ ʻʻ α` -/
def b40_69 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)),
    QThm S (iff (symDesc (𝐂ₖ ʻₖ P) fun δ₁ => (∃!ₖ (δ₁ ∩ₖ (pʻ(P⃗ₖ ʻʻₖ α))))) (QF.and (∃̇!ₖ P) (∃!ₖ (pʻ(P⃗ₖ ʻʻₖ α)))))

/- After *40·51 `If β has a lower limit, it will be the upper limit or maximum of pʻR⃗ʻʻβ.` -/
def b40_51_text1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (x : Sym V k),
    QThm S (imp (QF.and (QF.and (b37Series R) (symDesc (𝐂ₖ ʻₖ R) fun δ => β ⊂ₖ δ))
      (QF.and (b37Sup R̆ₖ β x) (x ∼∈ₖ β))) (b37Sup R (pʻ(R⃗ₖ ʻʻₖ β)) x))

/- After *40·51 `If β has an upper limit, it will be the upper limit of Rʻʻβ.` -/
def b40_51_text2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (x : Sym V k),
    QThm S (imp (QF.and (QF.and (b37Series R) (symDesc (𝐂ₖ ʻₖ R) fun δ => β ⊂ₖ δ))
      (QF.and (b37Sup R β x) (x ∼∈ₖ β)))
      (QF.and (b37Sup R (R ʻʻₖ β) x) (x ∼∈ₖ R ʻʻₖ β)))

/- *40·69 `⊢ : ∃!Cʻ P⃗ ∩ pʻ P⃗ ʻʻ α . ≡ . ∃̇!P . ∃!pʻ P⃗ ʻʻ α` -/
def b40_69_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k (.cls k))) (α : Sym V (.cls (.cls k)))
    (h : Arg.cls k = k),
    QThm S (iff (symDesc (𝐂ₖ ʻₖ P⃗ₖ) fun δ =>
      ∃!ₖ ((cast (congrArg (fun t => Sym V (.cls t)) h) δ) ∩ₖ pʻ(P⃗ₖ ʻʻₖ α)))
      (QF.and (∃̇!ₖ P) (∃!ₖ pʻ(P⃗ₖ ʻʻₖ α))))

/- *40·7 `⊢ . sʻ α ♀_{,,} ʻʻ β = ẑ {(∃x, y) . x ∈ α . y ∈ β . z = x ♀ y}` -/
def b40_7 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {op : Sym V k → Sym V l → Sym V m} (hop : Double S op) (α : Sym V (.cls k))
    (β : Sym V (.cls l)),
    QThm S
      ((sʻ((opLeft (k := .cls k) (l := l) (m := .cls m) (opImg op) α) ʻʻₖ β)) =ₖ
         ((fun (z : Sym V m) =>
            (symEx fun (x : Sym V k) =>
              (symEx fun (y : Sym V l) => (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ β)) (z =ₖ (op x y)))))) : Sym V (.cls m)))

/- After *40·7 `sʻα |_{,,}ʻʻβ will be all relative products R | S obtained by choosing R in the class α and S in the class β.` -/
def b40_7_text : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.rel k l))) (β : Sym V (.cls (.rel l m))),
    QThm S
      ((sʻ((b38Products α) ʻʻₖ β)) =ₖ
         ((fun (P : Sym V (.rel k m)) =>
            (symEx fun (R : Sym V (.rel k l)) =>
              (symEx fun (T : Sym V (.rel l m)) => (QF.and (QF.and (R ∈ₖ α) (T ∈ₖ β)) (P =ₖ (R ❘ₖ T)))))) : Sym V (.cls (.rel k m))))

/- *40·71 `⊢ . sʻ♀_{,,}yʻʻκ = (sʻκ)♀_{,,}y = ♀ʻʻ sʻκ` -/
def b40_71 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (op : Sym V k → Sym V l → Sym V m) (y : Sym V l) (κ : Sym V (.cls (.cls k))),
    QThm S
      (QF.and
        ((sʻ((opRight (k := .cls k) (l := l) (m := .cls m) (opImg op) y) ʻʻₖ κ)) =ₖ (opImg op (sʻκ) y))
        ((opImg op (sʻκ) y) =ₖ ((opRight op y) ʻʻₖ (sʻκ))))

/- *40·71 `⊢ . sʻ♀_{,,}yʻʻκ = (sʻκ)♀_{,,}y = ♀ʻʻ sʻκ` -/
def b40_71_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (op : Sym V k → Sym V l → Sym V m) (y : Sym V l) (κ : Sym V (.cls (.cls k)))
    (U : Sym V (.rel m k)),
    QThm S
      (QF.and
        ((sʻ((opRight (k := .cls k) (l := l) (m := .cls m) (opImg op) y) ʻʻₖ κ)) =ₖ (opImg op (sʻκ) y))
        ((opImg op (sʻκ) y) =ₖ (U ʻʻₖ (sʻκ))))

/- *40·8 `⊢ :. α ϵ κ . ⊃_{α} . R̆ʻʻα ⊂ α : ⊃ . R̆ʻʻ sʻκ ⊂ sʻκ` -/
def b40_8 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) (R : Sym V (.rel k k)),
    QThm S (imp (symAll fun (α : Sym V (.cls k)) => (imp (α ∈ₖ κ) ((R̆ₖ ʻʻₖ α) ⊂ₖ α))) ((R̆ₖ ʻʻₖ (sʻκ)) ⊂ₖ (sʻκ)))

/- *40·81 `⊢ :. α ϵ κ . ⊃_{α} . R̆ʻʻ α ⊂ α : ⊃ R̆ʻʻ pʻ κ ⊂ pʻ κ` -/
def b40_81 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) (R : Sym V (.rel k k)),
    QThm S (imp (symAll fun (α : Sym V (.cls k)) => (imp (α ∈ₖ κ) ((R̆ₖ ʻʻₖ α) ⊂ₖ α))) ((R̆ₖ ʻʻₖ (pʻκ)) ⊂ₖ (pʻκ)))

/- *41·01 `ṗʻλ = x̂ŷ(R ∈ λ . ⊃_{R} . xRy) Df` -/
@[reducible] def b41_01 (lam : Sym V (.cls (.rel k l))) : Sym V (.rel k l) :=
  fun x y => symAll fun (R : Sym V (.rel k l)) => imp (R ∈ₖ lam) (symHolds x R y)

/- *41·02 `ṡʻλ = x̂ŷ{(∃R) . R ∈ λ . xRy} Df` -/
@[reducible] def b41_02 (lam : Sym V (.cls (.rel k l))) : Sym V (.rel k l) :=
  fun x y => symEx fun (R : Sym V (.rel k l)) => QF.and (R ∈ₖ lam) (symHolds x R y)

@[reducible] def b41P : Sym V (.rel (.rel k l) (.cls (.rel k l))) :=
  fun R lam => R =ₖ b41_01 lam

/- *41·1 `⊢ :. x(ṗʻλ)y . ≡ : R ∈ λ . ⊃_{R} . xRy` -/
def b41_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (lam : Sym V (.cls (.rel k l)))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (iff (symHolds x (b41_01 lam) y) (symAll fun (R : Sym V (.rel k l)) => (imp (R ∈ₖ lam) (symHolds x R y))))

/- *41·11 `⊢ : x(ṡʻλ)y . ≡ . (∃R) . R ∈ λ . xRy` -/
def b41_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (lam : Sym V (.cls (.rel k l))) (y : Sym V l),
    QThm S (iff (symHolds x (ṡʻlam) y) (symEx fun (R : Sym V (.rel k l)) => (QF.and (R ∈ₖ lam) (symHolds x R y))))

/- *41·12 `⊢ : R ∈ λ . ⊃ . ṗʻλ ⪽ R` -/
def b41_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (R ∈ₖ lam) ((b41_01 lam) ⪽ₖ R))

/- *41·13 `⊢ : R ∈ λ . ⊃ . R ⪽ ṡʻλ` -/
def b41_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (R ∈ₖ lam) (R ⪽ₖ (ṡʻlam)))

/- *41·14 `⊢ : R ∈ λ . x(ṗʻλ)y . ⊃ . xRy` -/
def b41_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel k l))) (x : Sym V k) (y : Sym V l),
    QThm S (imp (QF.and (R ∈ₖ lam) (symHolds x (b41_01 lam) y)) (symHolds x R y))

/- *41·141 `⊢ : R ∈ λ . xRy . ⊃ . x(ṡʻλ)y` -/
def b41_141 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel k l))) (x : Sym V k) (y : Sym V l),
    QThm S (imp (QF.and (R ∈ₖ lam) (symHolds x R y)) (symHolds x (ṡʻlam) y))

/- *41·15 `⊢ :. S ⪽ ṗʻλ . ≡ : R ∈ λ . ⊃_{R} . S ⪽ R` -/
def b41_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (T : Sym V (.rel k l)) (lam : Sym V (.cls (.rel k l))),
    QThm S (iff (T ⪽ₖ (b41_01 lam)) (symAll fun (R : Sym V (.rel k l)) => (imp (R ∈ₖ lam) (T ⪽ₖ R))))

/- *41·151 `⊢ :. ṡʻλ ⪽ S . ≡ : R ∈ λ . ⊃_{R} . R ⪽ S` -/
def b41_151 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (T : Sym V (.rel k l)),
    QThm S (iff ((ṡʻlam) ⪽ₖ T) (symAll fun (R : Sym V (.rel k l)) => (imp (R ∈ₖ lam) (R ⪽ₖ T))))

/- *41·16 `⊢ : λ ⊂ μ . ⊃ . ṗʻμ ⪽ ṗʻλ` -/
def b41_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (μ : Sym V (.cls (.rel k l))),
    QThm S (imp (lam ⊂ₖ μ) ((b41_01 μ) ⪽ₖ (b41_01 lam)))

/- *41·161 `⊢ : λ ⊂ μ . ⊃ . ṡʻλ ⪽ ṡʻμ` -/
def b41_161 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (μ : Sym V (.cls (.rel k l))),
    QThm S (imp (lam ⊂ₖ μ) ((ṡʻlam) ⪽ₖ (ṡʻμ)))

/- *41·17 `⊢ . ṗʻλ ⊍ ṗʻμ ⪽ ṗʻ(λ ∩ μ)` -/
def b41_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (μ : Sym V (.cls (.rel k l))),
    QThm S (((b41_01 lam) ⊍ₖ (b41_01 μ)) ⪽ₖ (b41_01 (lam ∩ₖ μ)))

/- *41·171 `⊢ . ṡʻλ ⊍ ṡʻμ = ṡʻ(λ ∪ μ)` -/
def b41_171 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (μ : Sym V (.cls (.rel k l))),
    QThm S (((ṡʻlam) ⊍ₖ (ṡʻμ)) =ₖ (ṡʻ(lam ∪ₖ μ)))

/- *41·18 `⊢ . ṗʻ(λ ∪ μ) = ṗʻλ ∩̇ ṗʻμ` -/
def b41_18 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (μ : Sym V (.cls (.rel k l))),
    QThm S ((b41_01 (lam ∪ₖ μ)) =ₖ ((b41_01 lam) ∩̇ₖ (b41_01 μ)))

/- *41·181 `⊢ . ṡʻ(λ ∩ μ) ⪽ ṡʻλ ∩̇ ṡʻμ` -/
def b41_181 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (μ : Sym V (.cls (.rel k l))),
    QThm S ((ṡʻ(lam ∩ₖ μ)) ⪽ₖ ((ṡʻlam) ∩̇ₖ (ṡʻμ)))

/- *41·19 `⊢ :: x(ṡʻλ)y . ≡ :. R ∈ λ . ⊃_{R} . R ⪽ S : ⊃_{S} . xSy` -/
def b41_19 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (lam : Sym V (.cls (.rel k l))) (y : Sym V l),
    QThm S
      (iff
        (symHolds x (ṡʻlam) y)
        (symAll fun (T : Sym V (.rel k l)) =>
          (imp (symAll fun (R : Sym V (.rel k l)) => (imp (R ∈ₖ lam) (R ⪽ₖ T))) (symHolds x T y))))

/- *41·2 `⊢ : λ = Λ . ⊃ . ṗʻλ = V̇` -/
def b41_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (lam =ₖ Λₖ) ((b41_01 lam) =ₖ 𝐕̇ₖ))

/- *41·21 `⊢ : λ = Λ . ⊃ . ṡʻλ = Λ̇` -/
def b41_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (lam =ₖ Λₖ) ((ṡʻlam) =ₖ Λ̇ₖ))

/- *41·22 `⊢ : Λ̇ ∈ λ . ⊃ . ṗʻλ = Λ̇` -/
def b41_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (Λ̇ₖ ∈ₖ lam) ((b41_01 lam) =ₖ Λ̇ₖ))

/- *41·221 `⊢ : V̇ ∈ λ . ⊃ . ṡʻλ = V̇` -/
def b41_221 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (𝐕̇ₖ ∈ₖ lam) ((ṡʻlam) =ₖ 𝐕̇ₖ))

/- *41·23 `⊢ : ∃!λ . ⊃ . ṗʻλ ⪽ ṡʻλ` -/
def b41_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (∃!ₖ lam) ((b41_01 lam) ⪽ₖ (ṡʻlam)))

/- *41·24 `⊢ :. ∃!λ : R ∈ λ . ⊃_{R} . S ⪽ R : ⊃ . S ⪽ ṡʻλ` -/
def b41_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (T : Sym V (.rel k l)),
    QThm S (imp (QF.and (∃!ₖ lam) (symAll fun (R : Sym V (.rel k l)) => (imp (R ∈ₖ lam) (T ⪽ₖ R)))) (T ⪽ₖ (ṡʻlam)))

/- *41·25 `⊢ : x(ṡʻλ)y . ≡ . ∃!λ ∩ R̂(xRy)` -/
def b41_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (lam : Sym V (.cls (.rel k l))) (y : Sym V l),
    QThm S
      (iff
        (symHolds x (ṡʻlam) y)
        (∃!ₖ (lam ∩ₖ ((fun (R : Sym V (.rel k l)) => (symHolds x R y)) : Sym V (.cls (.rel k l))))))

/- *41·26 `⊢ : ∃̇!ṡʻλ . ≡ . (∃R) . R ∈ λ . ∃̇!R` -/
def b41_26 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (iff (∃̇!ₖ (ṡʻlam)) (symEx fun (R : Sym V (.rel k l)) => (QF.and (R ∈ₖ lam) (∃̇!ₖ R))))

/- *41·27 `⊢ :. P ∩̇ ṡʻλ = Λ̇ . ≡ : R ∈ λ . ⊃_{R} . P ∩̇ R = Λ̇` -/
def b41_27 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (lam : Sym V (.cls (.rel k l))),
    QThm S (iff ((P ∩̇ₖ (ṡʻlam)) =ₖ Λ̇ₖ) (symAll fun (R : Sym V (.rel k l)) => (imp (R ∈ₖ lam) ((P ∩̇ₖ R) =ₖ Λ̇ₖ))))

/- *41·3 `⊢ . Cnvʻṗʻλ = ṗʻCnvʻʻλ` -/
def b41_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (b41_01 lam)) fun δ₁ => (δ₁ =ₖ (b41_01 (𝐂𝐧𝐯ₖ ʻʻₖ lam))))

/- *41·31 `⊢ . Cnvʻṡʻλ = ṡʻCnvʻʻλ` -/
def b41_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (ṡʻlam)) fun δ₁ => (δ₁ =ₖ (ṡʻ(𝐂𝐧𝐯ₖ ʻʻₖ lam))))

/- *41·32 `⊢ . Cnvʻʻṗʻʻκ = ṗʻʻCnvʻʻʻκ` -/
def b41_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls (.rel k l)))),
    QThm S ((𝐂𝐧𝐯ₖ ʻʻₖ (b41P ʻʻₖ κ)) =ₖ (b41P ʻʻₖ (𝐂𝐧𝐯ₖ ʻʻʻₖ κ)))

/- *41·33 `⊢ . Cnvʻʻṡʻʻκ = ṡʻʻCnvʻʻʻκ` -/
def b41_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls (.rel k l)))),
    QThm S ((𝐂𝐧𝐯ₖ ʻʻₖ (𝐬̇ₖ ʻʻₖ κ)) =ₖ (𝐬̇ₖ ʻʻₖ (𝐂𝐧𝐯ₖ ʻʻʻₖ κ)))

/- *41·34 `⊢ . ṡα ↿ ʻʻλ = α ↿ ṡʻλ` -/
def b41_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (lam : Sym V (.cls (.rel k l))),
    QThm S ((ṡʻ((symLimDomL (l := l) α) ʻʻₖ lam)) =ₖ (α ↿ₖ (ṡʻlam)))

/- *41·341 `⊢ . ṡʻ ↾ αʻʻλ = (ṡʻλ) ↾ α` -/
def b41_341 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (lam : Sym V (.cls (.rel l k))),
    QThm S ((ṡʻ((symLimCdomR (k := l) α) ʻʻₖ lam)) =ₖ ((ṡʻlam) ↾ₖ α))

/- *41·342 `⊢ . ṡʻ ⥏ αʻʻλ = (ṡʻλ) ⥏ α` -/
def b41_342 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (lam : Sym V (.cls (.rel k k))),
    QThm S ((ṡʻ((symLimFldR α) ʻʻₖ lam)) =ₖ ((ṡʻlam) ⥏ₖ α))

/- *41·35 `⊢ . ṡʻM ↾ ʻʻκ = M ↾ sʻκ` -/
def b41_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (M : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))),
    QThm S ((ṡʻ((symLimCdomL M) ʻʻₖ κ)) =ₖ (M ↾ₖ (sʻκ)))

/- *41·351 `⊢ . ṡʻ ↿ Mʻʻκ = (sʻκ) ↿ M` -/
def b41_351 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (M : Sym V (.rel k l)) (κ : Sym V (.cls (.cls k))),
    QThm S ((ṡʻ((symLimDomR M) ʻʻₖ κ)) =ₖ ((sʻκ) ↿ₖ M))

/- *41·4 `⊢ . Dʻṗʻλ ⊂ pʻDʻʻλ` -/
def b41_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (symDesc (𝐃ₖ ʻₖ (b41_01 lam)) fun δ₁ => (δ₁ ⊂ₖ (pʻ(𝐃ₖ ʻʻₖ lam))))

/- *41·41 `⊢ . ᗡʻṗʻλ ⊂ pʻᗡʻʻλ` -/
def b41_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (symDesc (ᗡₖ ʻₖ (b41_01 lam)) fun δ₁ => (δ₁ ⊂ₖ (pʻ(ᗡₖ ʻʻₖ lam))))

/- *41·42 `⊢ . Cʻṗʻλ ⊂ pʻCʻʻλ` -/
def b41_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k k))),
    QThm S (symDesc (𝐂ₖ ʻₖ (b41_01 lam)) fun δ₁ => (δ₁ ⊂ₖ (pʻ(𝐂ₖ ʻʻₖ lam))))

/- *41·43 `⊢ . Dʻṡʻλ = sʻDʻʻλ` -/
def b41_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (symDesc (𝐃ₖ ʻₖ (ṡʻlam)) fun δ₁ => (δ₁ =ₖ (sʻ(𝐃ₖ ʻʻₖ lam))))

/- *41·44 `⊢ . ᗡʻṡʻλ = sʻᗡʻʻλ` -/
def b41_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (symDesc (ᗡₖ ʻₖ (ṡʻlam)) fun δ₁ => (δ₁ =ₖ (sʻ(ᗡₖ ʻʻₖ lam))))

/- *41·45 `⊢ . Cʻṡʻλ = sʻCʻʻλ` -/
def b41_45 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k k))),
    QThm S (symDesc (𝐂ₖ ʻₖ (ṡʻlam)) fun δ₁ => (δ₁ =ₖ (sʻ(𝐂ₖ ʻʻₖ lam))))

/- *41·5 `⊢ . ṗʻλ | ṗʻμ ⪽ ṗʻ(sʻλ |_{,,}ʻʻμ)` -/
def b41_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (μ : Sym V (.cls (.rel l m))),
    QThm S (((b41_01 lam) ❘ₖ (b41_01 μ)) ⪽ₖ (b41_01 (sʻ((b38Products lam) ʻʻₖ μ))))

/- *41·51 `⊢ . ṡʻλ | ṡʻμ = ṡʻsʻλ |_{,,}ʻʻμ` -/
def b41_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (μ : Sym V (.cls (.rel l m))),
    QThm S (((ṡʻlam) ❘ₖ (ṡʻμ)) =ₖ (ṡʻ(sʻ((b38Products lam) ʻʻₖ μ))))

/- *41·52 `⊢ :. α ↿ ṡʻλ ⪽ Q . ≡ : P ∈ λ . ⊃_{P} . α ↿ P ⪽ Q` -/
def b41_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (lam : Sym V (.cls (.rel k l))) (Q : Sym V (.rel k l)),
    QThm S (iff ((α ↿ₖ (ṡʻlam)) ⪽ₖ Q) (symAll fun (P : Sym V (.rel k l)) => (imp (P ∈ₖ lam) ((α ↿ₖ P) ⪽ₖ Q))))

/- *41·6 `⊢ :. y ∈ β . ⊃_{y} . Pʻy = Qʻy ⊍ Rʻy : ⊃ . ṡʻPʻʻβ = ṡʻQʻʻβ ⊍ ṡʻRʻʻβ` -/
def b41_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) (P : Sym V (.rel (.rel l m) k)) (Q : Sym V (.rel (.rel l m) k))
    (R : Sym V (.rel (.rel l m) k)),
    QThm S
      (imp
        (symAll fun (y : Sym V k) =>
          (imp
            (y ∈ₖ β)
            (symDesc (P ʻₖ y) fun δ₁ =>
              (symDesc (Q ʻₖ y) fun δ₂ => (symDesc (R ʻₖ y) fun δ₃ => (δ₁ =ₖ (δ₂ ⊍ₖ δ₃)))))))
        ((ṡʻ(P ʻʻₖ β)) =ₖ ((ṡʻ(Q ʻʻₖ β)) ⊍ₖ (ṡʻ(R ʻʻₖ β)))))

/- *42·1 `⊢ . sʻsʻʻκ = sʻsʻκ` -/
def b42_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls (.cls k)))),
    QThm S ((sʻ(b40S ʻʻₖ κ)) =ₖ (sʻ(sʻκ)))

/- After *42·1 `sʻα = ξ ∪ η . sʻβ = ξ' ∪ η'` -/
def b42_1_text1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (κ : Sym V (.cls (.cls (.cls k))))
    (β : Sym V (.cls (.cls k))) (ξ : Sym V (.cls k)) (η : Sym V (.cls k)) (ξ' : Sym V (.cls k)) (η' : Sym V (.cls k)),
    QThm S
      (imp
        (QF.and
          (QF.and
            (QF.and
              (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
              (symAll fun (δ : Sym V (.cls (.cls k))) => (imp (δ ∈ₖ κ) (QF.or (δ =ₖ α) (δ =ₖ β)))))
            (QF.and
              (QF.and (ξ ∈ₖ α) (η ∈ₖ α))
              (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ α) (QF.or (δ =ₖ ξ) (δ =ₖ η))))))
          (QF.and
            (QF.and (ξ' ∈ₖ β) (η' ∈ₖ β))
            (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ β) (QF.or (δ =ₖ ξ') (δ =ₖ η'))))))
        (QF.and ((sʻα) =ₖ (ξ ∪ₖ η)) ((sʻβ) =ₖ (ξ' ∪ₖ η'))))

/- After *42·1 `sʻʻκ has two members, ξ ∪ η and ξ' ∪ η'.` -/
def b42_1_text2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (κ : Sym V (.cls (.cls (.cls k))))
    (β : Sym V (.cls (.cls k))) (ξ : Sym V (.cls k)) (η : Sym V (.cls k)) (ξ' : Sym V (.cls k)) (η' : Sym V (.cls k)),
    QThm S
      (imp
        (QF.and
          (QF.and
            (QF.and
              (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
              (symAll fun (δ : Sym V (.cls (.cls k))) => (imp (δ ∈ₖ κ) (QF.or (δ =ₖ α) (δ =ₖ β)))))
            (QF.and
              (QF.and (ξ ∈ₖ α) (η ∈ₖ α))
              (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ α) (QF.or (δ =ₖ ξ) (δ =ₖ η))))))
          (QF.and
            (QF.and (ξ' ∈ₖ β) (η' ∈ₖ β))
            (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ β) (QF.or (δ =ₖ ξ') (δ =ₖ η'))))))
        ((b40S ʻʻₖ κ) =ₖ
           ((fun (δ : Sym V (.cls k)) => (QF.or (δ =ₖ (ξ ∪ₖ η)) (δ =ₖ (ξ' ∪ₖ η')))) : Sym V (.cls (.cls k)))))

/- After *42·1 `sʻʻκ has two members, ξ ∪ η and ξ' ∪ η'.` -/
def b42_1_text2_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls k))) (ξ : Sym V (.cls k))
    (η : Sym V (.cls k)) (ξ' : Sym V (.cls k)) (η' : Sym V (.cls k)) (κ : Sym V (.cls (.cls (.cls k)))),
    QThm S
      (imp
        (QF.and
          (QF.and (QF.and (α ≠ₖ β) (ξ ≠ₖ η)) (ξ' ≠ₖ η'))
          (QF.and
            (QF.and
              (QF.and
                (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
                (symAll fun (δ : Sym V (.cls (.cls k))) => (imp (δ ∈ₖ κ) (QF.or (δ =ₖ α) (δ =ₖ β)))))
              (QF.and
                (QF.and (ξ ∈ₖ α) (η ∈ₖ α))
                (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ α) (QF.or (δ =ₖ ξ) (δ =ₖ η))))))
            (QF.and
              (QF.and (ξ' ∈ₖ β) (η' ∈ₖ β))
              (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ β) (QF.or (δ =ₖ ξ') (δ =ₖ η')))))))
        (QF.and
          ((b40S ʻʻₖ κ) =ₖ
             ((fun (δ : Sym V (.cls k)) => (QF.or (δ =ₖ (ξ ∪ₖ η)) (δ =ₖ (ξ' ∪ₖ η')))) : Sym V (.cls (.cls k))))
          ((ξ ∪ₖ η) ≠ₖ (ξ' ∪ₖ η'))))

/- After *42·1 `sʻsʻʻκ = (ξ ∪ η) ∪ (ξ' ∪ η')` -/
def b42_1_text3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (κ : Sym V (.cls (.cls (.cls k))))
    (β : Sym V (.cls (.cls k))) (ξ : Sym V (.cls k)) (η : Sym V (.cls k)) (ξ' : Sym V (.cls k)) (η' : Sym V (.cls k)),
    QThm S
      (imp
        (QF.and
          (QF.and
            (QF.and
              (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
              (symAll fun (δ : Sym V (.cls (.cls k))) => (imp (δ ∈ₖ κ) (QF.or (δ =ₖ α) (δ =ₖ β)))))
            (QF.and
              (QF.and (ξ ∈ₖ α) (η ∈ₖ α))
              (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ α) (QF.or (δ =ₖ ξ) (δ =ₖ η))))))
          (QF.and
            (QF.and (ξ' ∈ₖ β) (η' ∈ₖ β))
            (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ β) (QF.or (δ =ₖ ξ') (δ =ₖ η'))))))
        ((sʻ(b40S ʻʻₖ κ)) =ₖ ((ξ ∪ₖ η) ∪ₖ (ξ' ∪ₖ η'))))

/- After *42·1 `sʻκ has four members, namely ξ, η, ξ', η'.` -/
def b42_1_text4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (κ : Sym V (.cls (.cls (.cls k))))
    (β : Sym V (.cls (.cls k))) (ξ : Sym V (.cls k)) (η : Sym V (.cls k)) (ξ' : Sym V (.cls k)) (η' : Sym V (.cls k)),
    QThm S
      (imp
        (QF.and
          (QF.and
            (QF.and
              (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
              (symAll fun (δ : Sym V (.cls (.cls k))) => (imp (δ ∈ₖ κ) (QF.or (δ =ₖ α) (δ =ₖ β)))))
            (QF.and
              (QF.and (ξ ∈ₖ α) (η ∈ₖ α))
              (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ α) (QF.or (δ =ₖ ξ) (δ =ₖ η))))))
          (QF.and
            (QF.and (ξ' ∈ₖ β) (η' ∈ₖ β))
            (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ β) (QF.or (δ =ₖ ξ') (δ =ₖ η'))))))
        ((sʻκ) =ₖ
           ((fun (δ : Sym V (.cls k)) => (QF.or (QF.or (QF.or (δ =ₖ ξ) (δ =ₖ η)) (δ =ₖ ξ')) (δ =ₖ η'))) : Sym V (.cls (.cls k)))))

/- After *42·1 `sʻκ has four members, namely ξ, η, ξ', η'.` -/
def b42_1_text4_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls k))) (ξ : Sym V (.cls k))
    (η : Sym V (.cls k)) (ξ' : Sym V (.cls k)) (η' : Sym V (.cls k)) (κ : Sym V (.cls (.cls (.cls k)))),
    QThm S
      (imp
        (QF.and
          (QF.and (QF.and (α ≠ₖ β) (ξ ≠ₖ η)) (ξ' ≠ₖ η'))
          (QF.and
            (QF.and
              (QF.and
                (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
                (symAll fun (δ : Sym V (.cls (.cls k))) => (imp (δ ∈ₖ κ) (QF.or (δ =ₖ α) (δ =ₖ β)))))
              (QF.and
                (QF.and (ξ ∈ₖ α) (η ∈ₖ α))
                (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ α) (QF.or (δ =ₖ ξ) (δ =ₖ η))))))
            (QF.and
              (QF.and (ξ' ∈ₖ β) (η' ∈ₖ β))
              (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ β) (QF.or (δ =ₖ ξ') (δ =ₖ η')))))))
        (QF.and
          ((sʻκ) =ₖ
             ((fun (δ : Sym V (.cls k)) => (QF.or (QF.or (QF.or (δ =ₖ ξ) (δ =ₖ η)) (δ =ₖ ξ')) (δ =ₖ η'))) : Sym V (.cls (.cls k))))
          (QF.and
            (QF.and (QF.and (QF.and (QF.and (ξ ≠ₖ η) (ξ ≠ₖ ξ')) (ξ ≠ₖ η')) (η ≠ₖ ξ')) (η ≠ₖ η'))
            (ξ' ≠ₖ η'))))

/- After *42·1 `sʻsʻκ = ξ ∪ η ∪ ξ' ∪ η'` -/
def b42_1_text5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (κ : Sym V (.cls (.cls (.cls k))))
    (β : Sym V (.cls (.cls k))) (ξ : Sym V (.cls k)) (η : Sym V (.cls k)) (ξ' : Sym V (.cls k)) (η' : Sym V (.cls k)),
    QThm S
      (imp
        (QF.and
          (QF.and
            (QF.and
              (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
              (symAll fun (δ : Sym V (.cls (.cls k))) => (imp (δ ∈ₖ κ) (QF.or (δ =ₖ α) (δ =ₖ β)))))
            (QF.and
              (QF.and (ξ ∈ₖ α) (η ∈ₖ α))
              (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ α) (QF.or (δ =ₖ ξ) (δ =ₖ η))))))
          (QF.and
            (QF.and (ξ' ∈ₖ β) (η' ∈ₖ β))
            (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ β) (QF.or (δ =ₖ ξ') (δ =ₖ η'))))))
        ((sʻ(sʻκ)) =ₖ (((ξ ∪ₖ η) ∪ₖ ξ') ∪ₖ η')))

/- After *42·1 `(ξ ∪ η) ∪ (ξ' ∪ η') = ξ ∪ η ∪ ξ' ∪ η'` -/
def b42_1_text6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (ξ : Sym V (.cls k)) (η : Sym V (.cls k)) (ξ' : Sym V (.cls k))
    (η' : Sym V (.cls k)),
    QThm S (((ξ ∪ₖ η) ∪ₖ (ξ' ∪ₖ η')) =ₖ (((ξ ∪ₖ η) ∪ₖ ξ') ∪ₖ η'))

/- *42·11 `⊢ . pʻpʻʻκ = pʻsʻκ` -/
def b42_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls (.cls k)))),
    QThm S ((pʻ(b38_31_text5 ʻʻₖ κ)) =ₖ (pʻ(sʻκ)))

/- After *42·11 `pʻʻκ consists of the two classes ξ ∩ η and ξ' ∩ η'.` -/
def b42_11_text1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (κ : Sym V (.cls (.cls (.cls k))))
    (β : Sym V (.cls (.cls k))) (ξ : Sym V (.cls k)) (η : Sym V (.cls k)) (ξ' : Sym V (.cls k)) (η' : Sym V (.cls k)),
    QThm S
      (imp
        (QF.and
          (QF.and
            (QF.and
              (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
              (symAll fun (δ : Sym V (.cls (.cls k))) => (imp (δ ∈ₖ κ) (QF.or (δ =ₖ α) (δ =ₖ β)))))
            (QF.and
              (QF.and (ξ ∈ₖ α) (η ∈ₖ α))
              (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ α) (QF.or (δ =ₖ ξ) (δ =ₖ η))))))
          (QF.and
            (QF.and (ξ' ∈ₖ β) (η' ∈ₖ β))
            (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ β) (QF.or (δ =ₖ ξ') (δ =ₖ η'))))))
        ((b38_31_text5 ʻʻₖ κ) =ₖ
           ((fun (δ : Sym V (.cls k)) => (QF.or (δ =ₖ (ξ ∩ₖ η)) (δ =ₖ (ξ' ∩ₖ η')))) : Sym V (.cls (.cls k)))))

/- After *42·11 `pʻʻκ consists of the two classes ξ ∩ η and ξ' ∩ η'.` -/
def b42_11_text1_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls k)))
    (ξ : Sym V (.cls k)) (η : Sym V (.cls k)) (ξ' : Sym V (.cls k)) (η' : Sym V (.cls k)) (κ : Sym V (.cls (.cls (.cls k)))),
    QThm S
      (imp
        (QF.and
          (QF.and (QF.and (α ≠ₖ β) (ξ ≠ₖ η)) (ξ' ≠ₖ η'))
          (QF.and
            (QF.and
              (QF.and
                (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
                (symAll fun (δ : Sym V (.cls (.cls k))) => (imp (δ ∈ₖ κ) (QF.or (δ =ₖ α) (δ =ₖ β)))))
              (QF.and
                (QF.and (ξ ∈ₖ α) (η ∈ₖ α))
                (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ α) (QF.or (δ =ₖ ξ) (δ =ₖ η))))))
            (QF.and
              (QF.and (ξ' ∈ₖ β) (η' ∈ₖ β))
              (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ β) (QF.or (δ =ₖ ξ') (δ =ₖ η')))))))
        (QF.and
          ((b38_31_text5 ʻʻₖ κ) =ₖ
             ((fun (δ : Sym V (.cls k)) => (QF.or (δ =ₖ (ξ ∩ₖ η)) (δ =ₖ (ξ' ∩ₖ η')))) : Sym V (.cls (.cls k))))
          ((ξ ∩ₖ η) ≠ₖ (ξ' ∩ₖ η'))))

/- After *42·11 `pʻpʻʻκ = (ξ ∩ η) ∩ (ξ' ∩ η')` -/
def b42_11_text2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (κ : Sym V (.cls (.cls (.cls k))))
    (β : Sym V (.cls (.cls k))) (ξ : Sym V (.cls k)) (η : Sym V (.cls k)) (ξ' : Sym V (.cls k)) (η' : Sym V (.cls k)),
    QThm S
      (imp
        (QF.and
          (QF.and
            (QF.and
              (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
              (symAll fun (δ : Sym V (.cls (.cls k))) => (imp (δ ∈ₖ κ) (QF.or (δ =ₖ α) (δ =ₖ β)))))
            (QF.and
              (QF.and (ξ ∈ₖ α) (η ∈ₖ α))
              (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ α) (QF.or (δ =ₖ ξ) (δ =ₖ η))))))
          (QF.and
            (QF.and (ξ' ∈ₖ β) (η' ∈ₖ β))
            (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ β) (QF.or (δ =ₖ ξ') (δ =ₖ η'))))))
        ((pʻ(b38_31_text5 ʻʻₖ κ)) =ₖ ((ξ ∩ₖ η) ∩ₖ (ξ' ∩ₖ η'))))

/- After *42·11 `pʻsʻκ = ξ ∩ η ∩ ξ' ∩ η'` -/
def b42_11_text3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (κ : Sym V (.cls (.cls (.cls k))))
    (β : Sym V (.cls (.cls k))) (ξ : Sym V (.cls k)) (η : Sym V (.cls k)) (ξ' : Sym V (.cls k)) (η' : Sym V (.cls k)),
    QThm S
      (imp
        (QF.and
          (QF.and
            (QF.and
              (QF.and (α ∈ₖ κ) (β ∈ₖ κ))
              (symAll fun (δ : Sym V (.cls (.cls k))) => (imp (δ ∈ₖ κ) (QF.or (δ =ₖ α) (δ =ₖ β)))))
            (QF.and
              (QF.and (ξ ∈ₖ α) (η ∈ₖ α))
              (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ α) (QF.or (δ =ₖ ξ) (δ =ₖ η))))))
          (QF.and
            (QF.and (ξ' ∈ₖ β) (η' ∈ₖ β))
            (symAll fun (δ : Sym V (.cls k)) => (imp (δ ∈ₖ β) (QF.or (δ =ₖ ξ') (δ =ₖ η'))))))
        ((pʻ(sʻκ)) =ₖ (((ξ ∩ₖ η) ∩ₖ ξ') ∩ₖ η')))

/- After *42·11 `(ξ ∩ η) ∩ (ξ' ∩ η') = ξ ∩ η ∩ ξ' ∩ η'` -/
def b42_11_text4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (ξ : Sym V (.cls k)) (η : Sym V (.cls k)) (ξ' : Sym V (.cls k))
    (η' : Sym V (.cls k)),
    QThm S (((ξ ∩ₖ η) ∩ₖ (ξ' ∩ₖ η')) =ₖ (((ξ ∩ₖ η) ∩ₖ ξ') ∩ₖ η'))

/- After *42·11 `A descriptive function may be said to obey the associative law provided RʻRʻʻκ = Rʻsʻκ.` -/
@[reducible] def b42_11_text5 (R : Sym V (.rel k (.cls k))) (κ : Sym V (.cls (.cls k))) : QF V :=
  symDesc (R ʻₖ (R ʻʻₖ κ)) fun x => symDesc (R ʻₖ (sʻκ)) fun y => x =ₖ y

/- *42·12 `⊢ . ṡʻṡʻʻλ = ṡʻsʻλ` -/
def b42_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.cls (.rel k l)))),
    QThm S ((ṡʻ(𝐬̇ₖ ʻʻₖ lam)) =ₖ (ṡʻ(sʻlam)))

/- *42·13 `⊢ . ṗʻṗʻʻλ = ṗʻsʻλ` -/
def b42_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.cls (.rel k l)))),
    QThm S ((b41_01 (b41P ʻʻₖ lam)) =ₖ (b41_01 (sʻlam)))

/- *42·2 `⊢ . CʻṡʻCʻP = sʻCʻʻCʻP = FʻʻCʻP = F⃗²ʻP` -/
def b42_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel (.rel k k) (.rel k k))} (hP : QThm S (symGiven P)),
    QThm S
      (QF.and
        (QF.and
          (symDesc (symFnVia 𝐂ₖ (fun ζ => (ṡʻζ)) (𝐂ₖ ʻₖ P)) fun δ₁ =>
            (symDesc (𝐂ₖ ʻₖ P) fun δ₂ => (δ₁ =ₖ (sʻ(𝐂ₖ ʻʻₖ δ₂)))))
          (symDesc (𝐂ₖ ʻₖ P) fun δ₁ =>
            (symDesc (𝐂ₖ ʻₖ P) fun δ₂ => ((sʻ(𝐂ₖ ʻʻₖ δ₁)) =ₖ ((symFieldOf (k := k)) ʻʻₖ δ₂)))))
        (symDesc (𝐂ₖ ʻₖ P) fun δ₁ =>
          (symDesc (((symFieldOf (k := k)) ❘ₖ (symFieldOf (k := (.rel k k))))⃗ₖ ʻₖ P) fun δ₂ =>
            (((symFieldOf (k := k)) ʻʻₖ δ₁) =ₖ δ₂))))

/- *42·21 `⊢ . sʻCʻʻʻCʻʻCʻP = CʻʻsʻCʻʻCʻP = CʻʻCʻṡʻCʻP = CʻʻFʻʻCʻP = CʻʻF⃗²ʻP` -/
def b42_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S]
    {P : Sym V (.rel (.rel (.rel k k) (.rel k k)) (.rel (.rel k k) (.rel k k)))} (hP : QThm S (symGiven P)),
    QThm S
      (QF.and
        (QF.and
          (QF.and
            (symDesc (𝐂ₖ ʻₖ P) fun δ₁ =>
              (symDesc (𝐂ₖ ʻₖ P) fun δ₂ => ((sʻ(𝐂ₖ ʻʻʻₖ (𝐂ₖ ʻʻₖ δ₁))) =ₖ (𝐂ₖ ʻʻₖ (sʻ(𝐂ₖ ʻʻₖ δ₂))))))
            (symDesc (𝐂ₖ ʻₖ P) fun δ₁ =>
              (symDesc (symFnVia 𝐂ₖ (fun ζ => (ṡʻζ)) (𝐂ₖ ʻₖ P)) fun δ₂ =>
                ((𝐂ₖ ʻʻₖ (sʻ(𝐂ₖ ʻʻₖ δ₁))) =ₖ (𝐂ₖ ʻʻₖ δ₂)))))
          (symDesc (symFnVia 𝐂ₖ (fun ζ => (ṡʻζ)) (𝐂ₖ ʻₖ P)) fun δ₁ =>
            (symDesc (𝐂ₖ ʻₖ P) fun δ₂ => ((𝐂ₖ ʻʻₖ δ₁) =ₖ (𝐂ₖ ʻʻₖ ((symFieldOf (k := (.rel k k))) ʻʻₖ δ₂))))))
        (symDesc (𝐂ₖ ʻₖ P) fun δ₁ =>
          (symDesc
            (((symFieldOf (k := (.rel k k))) ❘ₖ (symFieldOf (k := (.rel (.rel k k) (.rel k k)))))⃗ₖ ʻₖ P) fun δ₂ =>
              ((𝐂ₖ ʻʻₖ ((symFieldOf (k := (.rel k k))) ʻʻₖ δ₁)) =ₖ (𝐂ₖ ʻʻₖ δ₂)))))

/- *42·22 `⊢ . sʻsʻCʻʻʻCʻʻCʻP = sʻCʻʻsʻCʻʻCʻP = sʻCʻʻCʻṡʻCʻP = CʻṡʻCʻṡʻCʻP = sʻCʻʻFʻʻCʻP = FʻʻFʻʻCʻP = FʻʻF⃗²ʻP = F⃗³ʻP` -/
def b42_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S]
    {P : Sym V (.rel (.rel (.rel k k) (.rel k k)) (.rel (.rel k k) (.rel k k)))} (hP : QThm S (symGiven P)),
    QThm S
      (QF.and
        (QF.and
          (QF.and
            (QF.and
              (QF.and
                (QF.and
                  (symDesc (𝐂ₖ ʻₖ P) fun δ₁ =>
                    (symDesc (𝐂ₖ ʻₖ P) fun δ₂ =>
                      ((sʻ(sʻ(𝐂ₖ ʻʻʻₖ (𝐂ₖ ʻʻₖ δ₁)))) =ₖ (sʻ(𝐂ₖ ʻʻₖ (sʻ(𝐂ₖ ʻʻₖ δ₂)))))))
                  (symDesc (𝐂ₖ ʻₖ P) fun δ₁ =>
                    (symDesc (symFnVia 𝐂ₖ (fun ζ => (ṡʻζ)) (𝐂ₖ ʻₖ P)) fun δ₂ =>
                      ((sʻ(𝐂ₖ ʻʻₖ (sʻ(𝐂ₖ ʻʻₖ δ₁)))) =ₖ (sʻ(𝐂ₖ ʻʻₖ δ₂))))))
                (symDesc (symFnVia 𝐂ₖ (fun ζ => (ṡʻζ)) (𝐂ₖ ʻₖ P)) fun δ₁ =>
                  (symDesc (symFnVia 𝐂ₖ (fun ζ => (ṡʻζ)) (symFnVia 𝐂ₖ (fun ζ => (ṡʻζ)) (𝐂ₖ ʻₖ P))) fun δ₂ =>
                    ((sʻ(𝐂ₖ ʻʻₖ δ₁)) =ₖ δ₂))))
              (symDesc (symFnVia 𝐂ₖ (fun ζ => (ṡʻζ)) (symFnVia 𝐂ₖ (fun ζ => (ṡʻζ)) (𝐂ₖ ʻₖ P))) fun δ₁ =>
                (symDesc (𝐂ₖ ʻₖ P) fun δ₂ => (δ₁ =ₖ (sʻ(𝐂ₖ ʻʻₖ ((symFieldOf (k := (.rel k k))) ʻʻₖ δ₂)))))))
            (symDesc (𝐂ₖ ʻₖ P) fun δ₁ =>
              (symDesc (𝐂ₖ ʻₖ P) fun δ₂ =>
                ((sʻ(𝐂ₖ ʻʻₖ ((symFieldOf (k := (.rel k k))) ʻʻₖ δ₁))) =ₖ
                   ((symFieldOf (k := k)) ʻʻₖ ((symFieldOf (k := (.rel k k))) ʻʻₖ δ₂))))))
          (symDesc (𝐂ₖ ʻₖ P) fun δ₁ =>
            (symDesc
              (((symFieldOf (k := (.rel k k))) ❘ₖ (symFieldOf (k := (.rel (.rel k k) (.rel k k)))))⃗ₖ ʻₖ P) fun δ₂ =>
                (((symFieldOf (k := k)) ʻʻₖ ((symFieldOf (k := (.rel k k))) ʻʻₖ δ₁)) =ₖ
                   ((symFieldOf (k := k)) ʻʻₖ δ₂)))))
        (symDesc
          (((symFieldOf (k := (.rel k k))) ❘ₖ (symFieldOf (k := (.rel (.rel k k) (.rel k k)))))⃗ₖ ʻₖ P) fun δ₁ =>
            (symDesc
              (((symFieldOf (k := k)) ❘ₖ ((symFieldOf (k := (.rel k k))) ❘ₖ (symFieldOf (k := (.rel (.rel k k) (.rel k k))))))⃗ₖ ʻₖ
                 P) fun δ₂ =>
                (((symFieldOf (k := k)) ʻʻₖ δ₁) =ₖ δ₂))))

/- *42·3 `⊢ . sʻsʻʻR⃗ʻʻα = sʻRʻʻα` -/
def b42_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)) (α : Sym V (.cls l)),
    QThm S ((sʻ(b40S ʻʻₖ (R⃗ₖ ʻʻₖ α))) =ₖ (sʻ(R ʻʻₖ α)))

/- *42·31 `⊢ . sʻsʻʻR⃖ʻʻα = sʻR̆ʻʻα` -/
def b42_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k (.cls l))) (α : Sym V (.cls k)),
    QThm S ((sʻ(b40S ʻʻₖ (R⃖ₖ ʻʻₖ α))) =ₖ (sʻ(R̆ₖ ʻʻₖ α)))

/- *43·01 `R ‖ S = (R |) | (| S) Df` -/
@[reducible] def b43_01 (R : Sym V (.rel k l)) (T : Sym V (.rel m n)) : Sym V (.rel (.rel k n) (.rel l m)) :=
  symProdL (m := n) R ❘ₖ symProdR (k := l) T

/- After *43·01 `R | ʻʻλ will be the class of relations R | P where P ∈ λ.` -/
def b43_01_text1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel l m))),
    QThm S
      (((symProdL (m := m) R) ʻʻₖ lam) =ₖ
         ((fun (Q : Sym V (.rel k m)) =>
            (symEx fun (P : Sym V (.rel l m)) => (QF.and (P ∈ₖ lam) (Q =ₖ (R ❘ₖ P))))) : Sym V (.cls (.rel k m))))

/- After *43·01 `| Rʻʻλ will be the class of relations P | R where P ∈ λ.` -/
def b43_01_text2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel m k))),
    QThm S
      (((symProdR (k := m) R) ʻʻₖ lam) =ₖ
         ((fun (Q : Sym V (.rel m l)) =>
            (symEx fun (P : Sym V (.rel m k)) => (QF.and (P ∈ₖ lam) (Q =ₖ (P ❘ₖ R))))) : Sym V (.cls (.rel m l))))

/- After *43·01 `(R ‖ S)ʻʻλ will be the class of relations R | P | S where P ∈ λ.` -/
def b43_01_text3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n)) (lam : Sym V (.cls (.rel l m))),
    QThm S
      (((R ‖ₖ T) ʻʻₖ lam) =ₖ
         ((fun (Q : Sym V (.rel k n)) =>
            (symEx fun (P : Sym V (.rel l m)) => (QF.and (P ∈ₖ lam) (Q =ₖ ((R ❘ₖ P) ❘ₖ T))))) : Sym V (.cls (.rel k n))))

/- *43·1 `⊢ : P(R |)Q . ≡ . P = R | Q` -/
def b43_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (R : Sym V (.rel k m))
    {Q : Sym V (.rel m l)} (hQ : QThm S (symGiven Q)),
    QThm S (iff (symHolds P (symProdL (m := l) R) Q) (P =ₖ (R ❘ₖ Q)))

/- *43·101 `⊢ : P(| R)Q . ≡ . P = Q | R` -/
def b43_101 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (R : Sym V (.rel m l))
    {Q : Sym V (.rel k m)} (hQ : QThm S (symGiven Q)),
    QThm S (iff (symHolds P (symProdR (k := k) R) Q) (P =ₖ (Q ❘ₖ R)))

/- *43·102 `⊢ : P(R ‖ S)Q . ≡ . P = R | Q | S` -/
def b43_102 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (R : Sym V (.rel k m)) (T : Sym V (.rel n l))
    {Q : Sym V (.rel m n)} (hQ : QThm S (symGiven Q)),
    QThm S (iff (symHolds P (R ‖ₖ T) Q) (P =ₖ ((R ❘ₖ Q) ❘ₖ T)))

/- *43·11 `⊢ . R | ʻQ = R | Q` -/
def b43_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {Q : Sym V (.rel l m)} (hQ : QThm S (symGiven Q)),
    QThm S (symDesc ((symProdL (m := m) R) ʻₖ Q) fun δ₁ => (δ₁ =ₖ (R ❘ₖ Q)))

/- *43·111 `⊢ . | RʻQ = Q | R` -/
def b43_111 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {Q : Sym V (.rel m k)} (hQ : QThm S (symGiven Q)),
    QThm S (symDesc ((symProdR (k := m) R) ʻₖ Q) fun δ₁ => (δ₁ =ₖ (Q ❘ₖ R)))

/- *43·112 `⊢ . (R ‖ S)ʻQ = R | Q | S` -/
def b43_112 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n))
    {Q : Sym V (.rel l m)} (hQ : QThm S (symGiven Q)),
    QThm S (symDesc ((R ‖ₖ T) ʻₖ Q) fun δ₁ => (δ₁ =ₖ ((R ❘ₖ Q) ❘ₖ T)))

/- *43·12 `⊢ . E!R | ʻQ` -/
def b43_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {Q : Sym V (.rel l m)} (hQ : QThm S (symGiven Q)),
    QThm S (symE ((symProdL (m := m) R) ʻₖ Q))

/- *43·121 `⊢ . E! | RʻQ` -/
def b43_121 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {Q : Sym V (.rel m k)} (hQ : QThm S (symGiven Q)),
    QThm S (symE ((symProdR (k := m) R) ʻₖ Q))

/- *43·122 `⊢ . E!(R ‖ S)ʻQ` -/
def b43_122 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n))
    {Q : Sym V (.rel l m)} (hQ : QThm S (symGiven Q)),
    QThm S (symE ((R ‖ₖ T) ʻₖ Q))

/- *43·2 `⊢ . (R |) | (S |) = (R | S) |` -/
def b43_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)),
    QThm S (((symProdL (m := n) R) ❘ₖ (symProdL (m := n) T)) =ₖ (symProdL (m := n) (R ❘ₖ T)))

/- *43·201 `⊢ . (| R) | (| S) = | (S | R)` -/
def b43_201 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m k)),
    QThm S (((symProdR (k := n) R) ❘ₖ (symProdR (k := n) T)) =ₖ (symProdR (k := n) (T ❘ₖ R)))

/- *43·202 `⊢ . (| R) | (S |) = (S |) | (| R) = S ‖ R` -/
def b43_202 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n)),
    QThm S
      (QF.and
        (((symProdR (k := m) R) ❘ₖ (symProdL (m := k) T)) =ₖ ((symProdL (m := l) T) ❘ₖ (symProdR (k := n) R)))
        (((symProdL (m := l) T) ❘ₖ (symProdR (k := n) R)) =ₖ (T ‖ₖ R)))

/- *43·21 `⊢ . (P | Q) | (R |) = (P | R) ‖ Q` -/
def b43_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel m n)) (R : Sym V (.rel l i)),
    QThm S (((P ‖ₖ Q) ❘ₖ (symProdL (m := m) R)) =ₖ ((P ❘ₖ R) ‖ₖ Q))

/- *43·21 `⊢ . (P | Q) | (R |) = (P | R) ‖ Q` -/
def b43_21_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l n)) (R : Sym V (.rel l m))
    (h : Arg.rel k n = Arg.rel (.rel k n) (.rel l l)),
    QThm S (((cast (congrArg (Sym V) h) (P ❘ₖ Q)) ❘ₖ symProdL (m := l) R) =ₖ ((P ❘ₖ R) ‖ₖ Q))

/- *43·211 `⊢ . (R |) | (P ‖ Q) = (R | P) ‖ Q` -/
def b43_211 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel l m)) (Q : Sym V (.rel n i)),
    QThm S (((symProdL (m := i) R) ❘ₖ (P ‖ₖ Q)) =ₖ ((R ❘ₖ P) ‖ₖ Q))

/- *43·212 `⊢ . (P ‖ Q) | (| R) = P ‖ (R | Q)` -/
def b43_212 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel m n)) (R : Sym V (.rel i m)),
    QThm S (((P ‖ₖ Q) ❘ₖ (symProdR (k := l) R)) =ₖ (P ‖ₖ (R ❘ₖ Q)))

/- *43·213 `⊢ . (| R) | (P ‖ Q) = P ‖ (Q | R)` -/
def b43_213 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel m n)) (Q : Sym V (.rel i k)),
    QThm S (((symProdR (k := m) R) ❘ₖ (P ‖ₖ Q)) =ₖ (P ‖ₖ (Q ❘ₖ R)))

/- *43·22 `⊢ . (P ‖ Q) | (R ‖ S) = (P | R) ‖ (S | Q)` -/
def b43_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel m n)) (R : Sym V (.rel l i))
    (T : Sym V (.rel j m)),
    QThm S (((P ‖ₖ Q) ❘ₖ (R ‖ₖ T)) =ₖ ((P ❘ₖ R) ‖ₖ (T ❘ₖ Q)))

/- *43·3 `⊢ . (P) . P ∈ ᗡʻR |` -/
def b43_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (symAll fun (P : Sym V (.rel l m)) => (symDesc (ᗡₖ ʻₖ (symProdL (m := m) R)) fun δ₁ => (P ∈ₖ δ₁)))

/- *43·301 `⊢ . (P) . P ∈ ᗡʻ | R` -/
def b43_301 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (symAll fun (P : Sym V (.rel m k)) => (symDesc (ᗡₖ ʻₖ (symProdR (k := m) R)) fun δ₁ => (P ∈ₖ δ₁)))

/- *43·302 `⊢ . (P) . P ∈ ᗡʻ(R ‖ S)` -/
def b43_302 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n)),
    QThm S (symAll fun (P : Sym V (.rel l m)) => (symDesc (ᗡₖ ʻₖ (R ‖ₖ T)) fun δ₁ => (P ∈ₖ δ₁)))

/- *43·31 `⊢ . P ↾ ᗡʻR | = P ↾ CʻR | = P` -/
def b43_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k (.rel l m))} (hP : QThm S (symGiven P)) (R : Sym V (.rel l l)),
    QThm S
      (QF.and
        (symDesc (ᗡₖ ʻₖ (symProdL (m := m) R)) fun δ₁ =>
          (symDesc (𝐂ₖ ʻₖ (symProdL (m := m) R)) fun δ₂ => ((P ↾ₖ δ₁) =ₖ (P ↾ₖ δ₂))))
        (symDesc (𝐂ₖ ʻₖ (symProdL (m := m) R)) fun δ₁ => ((P ↾ₖ δ₁) =ₖ P)))

/- *43·311 `⊢ . P ↾ ᗡʻ | R = P ↾ Cʻ | R = P` -/
def b43_311 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k (.rel l m))} (hP : QThm S (symGiven P)) (R : Sym V (.rel m m)),
    QThm S
      (QF.and
        (symDesc (ᗡₖ ʻₖ (symProdR (k := l) R)) fun δ₁ =>
          (symDesc (𝐂ₖ ʻₖ (symProdR (k := l) R)) fun δ₂ => ((P ↾ₖ δ₁) =ₖ (P ↾ₖ δ₂))))
        (symDesc (𝐂ₖ ʻₖ (symProdR (k := l) R)) fun δ₁ => ((P ↾ₖ δ₁) =ₖ P)))

/- *43·312 `⊢ . P ↾ ᗡʻ(R ‖ S) = P ↾ Cʻ(R ‖ S) = P` -/
def b43_312 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k (.rel l m))} (hP : QThm S (symGiven P)) (R : Sym V (.rel l l))
    (T : Sym V (.rel m m)),
    QThm S
      (QF.and
        (symDesc (ᗡₖ ʻₖ (R ‖ₖ T)) fun δ₁ => (symDesc (𝐂ₖ ʻₖ (R ‖ₖ T)) fun δ₂ => ((P ↾ₖ δ₁) =ₖ (P ↾ₖ δ₂))))
        (symDesc (𝐂ₖ ʻₖ (R ‖ₖ T)) fun δ₁ => ((P ↾ₖ δ₁) =ₖ P)))

/- *43·34 `⊢ . R | ʻR = | RʻR = R²` -/
def b43_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S
      (QF.and
        (symDesc ((symProdL (m := k) R) ʻₖ R) fun δ₁ =>
          (symDesc ((symProdR (k := k) R) ʻₖ R) fun δ₂ => (δ₁ =ₖ δ₂)))
        (symDesc ((symProdR (k := k) R) ʻₖ R) fun δ₁ => (δ₁ =ₖ (R ❘ₖ R))))

/- *43·4 `⊢ . RʻʻDʻP = DʻR | ʻP` -/
def b43_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {P : Sym V (.rel l m)} (hP : QThm S (symGiven P)),
    QThm S
      (symDesc (𝐃ₖ ʻₖ P) fun δ₁ =>
        (symDesc (symFnVia 𝐃ₖ (fun ζ => ζ) ((symProdL (m := m) R) ʻₖ P)) fun δ₂ => ((R ʻʻₖ δ₁) =ₖ δ₂)))

/- *43·401 `⊢ . R̆ʻʻᗡʻP = ᗡʻ | RʻP` -/
def b43_401 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {P : Sym V (.rel m k)} (hP : QThm S (symGiven P)),
    QThm S
      (symDesc (ᗡₖ ʻₖ P) fun δ₁ =>
        (symDesc (symFnVia ᗡₖ (fun ζ => ζ) ((symProdR (k := m) R) ʻₖ P)) fun δ₂ => ((R̆ₖ ʻʻₖ δ₁) =ₖ δ₂)))

/- *43·41 `⊢ . RʻʻʻDʻʻλ = DʻʻR | ʻʻλ` -/
def b43_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel l m))),
    QThm S ((R ʻʻʻₖ (𝐃ₖ ʻʻₖ lam)) =ₖ (𝐃ₖ ʻʻₖ ((symProdL (m := m) R) ʻʻₖ lam)))

/- *43·411 `⊢ . R̆ʻʻʻᗡʻʻλ = ᗡʻʻ | Rʻʻλ` -/
def b43_411 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel m k))),
    QThm S ((R̆ₖ ʻʻʻₖ (ᗡₖ ʻʻₖ lam)) =ₖ (ᗡₖ ʻʻₖ ((symProdR (k := m) R) ʻʻₖ lam)))

/- *43·42 `⊢ . ṡʻR | ʻʻλ = R | ṡʻλ` -/
def b43_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel l m))),
    QThm S ((ṡʻ((symProdL (m := m) R) ʻʻₖ lam)) =ₖ (R ❘ₖ (ṡʻlam)))

/- *43·421 `⊢ . ṡʻ | Rʻʻλ = (ṡʻλ) | R` -/
def b43_421 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel m k))),
    QThm S ((ṡʻ((symProdR (k := m) R) ʻʻₖ lam)) =ₖ ((ṡʻlam) ❘ₖ R))

/- *43·43 `⊢ . ṡʻ(R ‖ S)ʻʻλ = (R ‖ S)ʻṡʻλ` -/
def b43_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n)) (lam : Sym V (.cls (.rel l m))),
    QThm S (symDesc ((R ‖ₖ T) ʻₖ (ṡʻlam)) fun δ₁ => ((ṡʻ((R ‖ₖ T) ʻʻₖ lam)) =ₖ δ₁))

/- *43·48 `⊢ : DʻP ⊂ α . ⊃ . Q | ʻP = (Q ↾ α) | ʻP` -/
def b43_48 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (α : Sym V (.cls k)) (Q : Sym V (.rel m k)),
    QThm S
      (imp
        (symDesc (𝐃ₖ ʻₖ P) fun δ₁ => (δ₁ ⊂ₖ α))
        (symDesc ((symProdL (m := l) Q) ʻₖ P) fun δ₁ =>
          (symDesc ((symProdL (m := l) (Q ↾ₖ α)) ʻₖ P) fun δ₂ => (δ₁ =ₖ δ₂))))

/- *43·481 `⊢ : ᗡʻP ⊂ β . ⊃ . | RʻP = | (β ↿ R)ʻP` -/
def b43_481 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (β : Sym V (.cls l)) (R : Sym V (.rel l m)),
    QThm S
      (imp
        (symDesc (ᗡₖ ʻₖ P) fun δ₁ => (δ₁ ⊂ₖ β))
        (symDesc ((symProdR (k := k) R) ʻₖ P) fun δ₁ =>
          (symDesc ((symProdR (k := k) (β ↿ₖ R)) ʻₖ P) fun δ₂ => (δ₁ =ₖ δ₂))))

/- *43·49 `⊢ : sʻDʻʻλ ⊂ α . ⊃ . (Q |) ↾ λ = {(Q ↾ α) | } ↾ λ` -/
def b43_49 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (α : Sym V (.cls k)) (Q : Sym V (.rel m k)),
    QThm S (imp ((sʻ(𝐃ₖ ʻʻₖ lam)) ⊂ₖ α) (((symProdL (m := l) Q) ↾ₖ lam) =ₖ ((symProdL (m := l) (Q ↾ₖ α)) ↾ₖ lam)))

/- *43·491 `⊢ : sʻᗡʻʻλ ⊂ β . ⊃ . (| R) ↾ λ = { | (α ↿ R)} ↾ λ` -/
def b43_491 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (β : Sym V (.cls l)) (R : Sym V (.rel l m)),
    QThm S (imp ((sʻ(ᗡₖ ʻʻₖ lam)) ⊂ₖ β) (((symProdR (k := k) R) ↾ₖ lam) =ₖ ((symProdR (k := k) (β ↿ₖ R)) ↾ₖ lam)))

/- *43·491 `⊢ : sʻᗡʻʻλ ⊂ β . ⊃ . (| R) ↾ λ = { | (α ↿ R)} ↾ λ` -/
def b43_491_printed : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (β : Sym V (.cls l)) (R : Sym V (.rel l m))
    (α : Sym V (.cls l)),
    QThm S (imp ((sʻ(ᗡₖ ʻʻₖ lam)) ⊂ₖ β) (((symProdR (k := k) R) ↾ₖ lam) =ₖ ((symProdR (k := k) (α ↿ₖ R)) ↾ₖ lam)))

/- *43·5 `⊢ : DʻP ⊂ α . ᗡʻP ⊂ β . ⊃ . (Q ‖ R)ʻP = {(Q ↾ α) ‖ (β ↿ R)}ʻP` -/
def b43_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)) (Q : Sym V (.rel m k))
    (R : Sym V (.rel l n)),
    QThm S
      (imp
        (QF.and (symDesc (𝐃ₖ ʻₖ P) fun δ₁ => (δ₁ ⊂ₖ α)) (symDesc (ᗡₖ ʻₖ P) fun δ₁ => (δ₁ ⊂ₖ β)))
        (symDesc ((Q ‖ₖ R) ʻₖ P) fun δ₁ => (symDesc (((Q ↾ₖ α) ‖ₖ (β ↿ₖ R)) ʻₖ P) fun δ₂ => (δ₁ =ₖ δ₂))))

/- *43·51 `⊢ : sʻDʻʻλ ⊂ α . sʻᗡʻʻλ ⊂ β . ⊃ . (Q ‖ R) ↾ λ = {(Q ↾ α) ‖ (β ↿ R)} ↾ λ` -/
def b43_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) (α : Sym V (.cls k)) (β : Sym V (.cls l))
    (Q : Sym V (.rel m k)) (R : Sym V (.rel l n)),
    QThm S
      (imp
        (QF.and ((sʻ(𝐃ₖ ʻʻₖ lam)) ⊂ₖ α) ((sʻ(ᗡₖ ʻʻₖ lam)) ⊂ₖ β))
        (((Q ‖ₖ R) ↾ₖ lam) =ₖ (((Q ↾ₖ α) ‖ₖ (β ↿ₖ R)) ↾ₖ lam)))

end PM

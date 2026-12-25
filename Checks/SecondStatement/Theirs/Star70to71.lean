import PM.Star61
import PM.KindSides
/- ✱70 and ✱71: PM's propositions as another AI model put them in Lean, not of the maker of the one that wrote the library.
README.md in this folder says from what it worked, what of ours it saw, and what was changed in its text. The numbered propositions
are definitions of propositions here. Their proofs are not supplied. -/

namespace PM
open QF
open Arg (Sym)

variable {V : Ty → Type} {k l m : Arg}

/- *70·01  α → β = R̆(R⃗ʻʻᗡʻR ⊂ α . R⃖ʻʻDʻR ⊂ β)  Df -/
@[reducible] def b70Arrow (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))) :
    Sym V (.cls (.rel k l)) := fun R =>
  QF.and (symDesc (ᗡₖ ʻₖ R) fun δ => R⃗ₖ ʻʻₖ δ ⊂ₖ α)
    (symDesc (𝐃ₖ ʻₖ R) fun γ => R⃖ₖ ʻʻₖ γ ⊂ₖ β)

/- *70·1  `⊢ : R ∈ α → β . ≡ . R⃗ʻʻᗡʻR ⊂ α . R⃖ʻʻDʻR ⊂ β` -/
def b70_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls (.cls k)))
    (β : Sym V (.cls (.cls l))),
    QThm S (iff (R ∈ₖ b70Arrow α β)
      (QF.and (symDesc (ᗡₖ ʻₖ R) fun ρ => R⃗ₖ ʻʻₖ ρ ⊂ₖ α) (symDesc (𝐃ₖ ʻₖ R) fun ρ => R⃖ₖ ʻʻₖ ρ ⊂ₖ β)))

/- *70·11  `⊢ :. R ∈ α → β . ≡ : y ∈ ᗡʻR . ⊃_{y} . R⃗ʻy ∈ α : x ∈ DʻR . ⊃_{x} . R⃖ʻx ∈ β` -/
def b70_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))),
    QThm S (iff (R ∈ₖ b70Arrow α β)
      (QF.and (symAll fun (y : Sym V l) => imp (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ ρ) (symDesc (R⃗ₖ ʻₖ y) fun σ => σ ∈ₖ α))
        (symAll fun (x : Sym V k) => imp (symDesc (𝐃ₖ ʻₖ R) fun ρ => x ∈ₖ ρ)
          (symDesc (R⃖ₖ ʻₖ x) fun σ => σ ∈ₖ β))))

/- *70·12  `⊢ : R ∈ α → β . ≡ . R⃗ʻʻV ⊂ α ∪ ιʻΛ . R⃖ʻʻV ⊂ β ∪ ιʻΛ` -/
def b70_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))),
    QThm S (iff (R ∈ₖ b70Arrow α β)
      (QF.and (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ α ∪ₖ ν)
        (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ β ∪ₖ ν)))

/- *70·13  `⊢ :. R ∈ α → β . ≡ : (y) . R⃗ʻy ∈ α ∪ ιʻΛ : (x) . R⃖ʻx ∈ β ∪ ιʻΛ` -/
def b70_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))),
    QThm S (iff (R ∈ₖ b70Arrow α β)
      (QF.and
        (symAll fun (y : Sym V l) =>
          symDesc (R⃗ₖ ʻₖ y) fun σ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => σ ∈ₖ α ∪ₖ ν)
        (symAll fun (x : Sym V k) =>
          symDesc (R⃖ₖ ʻₖ x) fun σ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => σ ∈ₖ β ∪ₖ ν)))

/- *70·14  `⊢ :: R ∈ α → β . ≡ :. (y) : R⃗ʻy ∈ α . ∨ . R⃗ʻy = Λ :. (x) : R⃖ʻx ∈ β . ∨ . R⃖ʻx = Λ` -/
def b70_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))),
    QThm S (iff (R ∈ₖ b70Arrow α β)
      (QF.and (symAll fun (y : Sym V l) => .or (symDesc (R⃗ₖ ʻₖ y) fun σ => σ ∈ₖ α) (symDesc (R⃗ₖ ʻₖ y) fun σ => σ =ₖ Λₖ))
        (symAll fun (x : Sym V k) => .or (symDesc (R⃖ₖ ʻₖ x) fun σ => σ ∈ₖ β)
          (symDesc (R⃖ₖ ʻₖ x) fun σ => σ =ₖ Λₖ))))

/- *70·15  `⊢ :. R ∈ α → β . ≡ : ∃!R⃗ʻy . ⊃_{y} . R⃗ʻy ∈ α : ∃!R⃖ʻx . ⊃_{x} . R⃖ʻx ∈ β` -/
def b70_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))),
    QThm S (iff (R ∈ₖ b70Arrow α β)
      (QF.and (symAll fun (y : Sym V l) => imp (symDesc (R⃗ₖ ʻₖ y) fun σ => ∃!ₖ σ) (symDesc (R⃗ₖ ʻₖ y) fun σ => σ ∈ₖ α))
        (symAll fun (x : Sym V k) => imp (symDesc (R⃖ₖ ʻₖ x) fun σ => ∃!ₖ σ)
          (symDesc (R⃖ₖ ʻₖ x) fun σ => σ ∈ₖ β))))

/- *70·16  `⊢ : R ∈ α → β . ≡ . DʻR⃗ ⊂ α ∪ ιʻΛ . DʻR⃖ ⊂ β ∪ ιʻΛ` -/
def b70_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))),
    QThm S (iff (R ∈ₖ b70Arrow α β)
      (QF.and (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun κ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => κ ⊂ₖ α ∪ₖ ν)
        (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun κ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => κ ⊂ₖ β ∪ₖ ν)))

/- *70·17  `⊢ :: Λ ∈ α . ⊃ :. R ∈ α → β . ≡ : (y) . R⃗ʻy ∈ α : ∃!R⃖ʻx . ⊃_{x} . R⃖ʻx ∈ β` -/
def b70_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))),
    QThm S (imp (Λₖ ∈ₖ α)
      (iff (R ∈ₖ b70Arrow α β)
        (QF.and (symAll fun (y : Sym V l) => symDesc (R⃗ₖ ʻₖ y) fun σ => σ ∈ₖ α)
          (symAll fun (x : Sym V k) => imp (symDesc (R⃖ₖ ʻₖ x) fun σ => ∃!ₖ σ)
            (symDesc (R⃖ₖ ʻₖ x) fun σ => σ ∈ₖ β)))))

/- *70·171  `⊢ :: Λ ∈ β . ⊃ :. R ∈ α → β . ≡ : ∃!R⃗ʻy . ⊃_{y} . R⃗ʻy ∈ α : (x) . R⃖ʻx ∈ β` -/
def b70_171 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))),
    QThm S (imp (Λₖ ∈ₖ β)
      (iff (R ∈ₖ b70Arrow α β)
        (QF.and (symAll fun (y : Sym V l) => imp (symDesc (R⃗ₖ ʻₖ y) fun σ => ∃!ₖ σ) (symDesc (R⃗ₖ ʻₖ y) fun σ => σ ∈ₖ α))
          (symAll fun (x : Sym V k) => symDesc (R⃖ₖ ʻₖ x) fun σ => σ ∈ₖ β))))

/- *70·18  `⊢ :: Λ ∈ α . Λ ∈ β . ⊃ :. R ∈ α → β . ≡ : (y) . R⃗ʻy ∈ α : (x) . R⃖ʻx ∈ β` -/
def b70_18 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))),
    QThm S (imp (QF.and (Λₖ ∈ₖ α) (Λₖ ∈ₖ β))
      (iff (R ∈ₖ b70Arrow α β)
        (QF.and (symAll fun (y : Sym V l) => symDesc (R⃗ₖ ʻₖ y) fun σ => σ ∈ₖ α)
          (symAll fun (x : Sym V k) => symDesc (R⃖ₖ ʻₖ x) fun σ => σ ∈ₖ β))))

/- *70·2  `⊢ . α → β = (α ∪ ιʻΛ) → β = α → (β ∪ ιʻΛ) = (α ∪ ιʻΛ) → (β ∪ ιʻΛ)` -/
def b70_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))),
    QThm S (QF.and
      (QF.and (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ => b70Arrow α β =ₖ b70Arrow (α ∪ₖ μ) β)
        (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ =>
          symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => b70Arrow (α ∪ₖ μ) β =ₖ b70Arrow α (β ∪ₖ ν)))
      (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν =>
        symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ =>
          symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ζ => b70Arrow α (β ∪ₖ ν) =ₖ b70Arrow (α ∪ₖ μ) (β ∪ₖ ζ)))

/- *70·21  `⊢ . α → β = (α − ιʻΛ) → β = α → (β − ιʻΛ) = (α − ιʻΛ) → (β − ιʻΛ)` -/
def b70_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))),
    QThm S (QF.and
      (QF.and (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ => b70Arrow α β =ₖ b70Arrow (α −ₖ μ) β)
        (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ =>
          symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => b70Arrow (α −ₖ μ) β =ₖ b70Arrow α (β −ₖ ν)))
      (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν =>
        symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ =>
          symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ζ => b70Arrow α (β −ₖ ν) =ₖ b70Arrow (α −ₖ μ) (β −ₖ ζ)))

/- *70·22  `⊢ . β → α = Cnvʻʻ(α → β)` -/
def b70_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))),
    QThm S (b70Arrow β α =ₖ 𝐂𝐧𝐯ₖ ʻʻₖ (b70Arrow α β))

/- *70·3  `⊢ . α ⊂ γ . β ⊂ δ . ⊃ . α → β ⊂ γ → δ` -/
def b70_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l)))
    (γ : Sym V (.cls (.cls k))) (δ : Sym V (.cls (.cls l))),
    QThm S (imp (QF.and (α ⊂ₖ γ) (β ⊂ₖ δ)) (b70Arrow α β ⊂ₖ b70Arrow γ δ))

/- *70·31  `⊢ . (α → β) ∩ (γ → δ) = (α ∩ γ) → (β ∩ δ)` -/
def b70_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l)))
    (γ : Sym V (.cls (.cls k))) (δ : Sym V (.cls (.cls l))),
    QThm S (b70Arrow α β ∩ₖ b70Arrow γ δ =ₖ b70Arrow (α ∩ₖ γ) (β ∩ₖ δ))

/- *70·32  `⊢ . (α → β) ∪ (γ → δ) ⊂ (α ∪ γ) → (β ∪ δ)` -/
def b70_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l)))
    (γ : Sym V (.cls (.cls k))) (δ : Sym V (.cls (.cls l))),
    QThm S (b70Arrow α β ∪ₖ b70Arrow γ δ ⊂ₖ b70Arrow (α ∪ₖ γ) (β ∪ₖ δ))

/- *70·4  `⊢ . α → Cls = R̂(R⃗ʻʻᗡʻR ⊂ α)` -/
def b70_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))),
    QThm S (b70Arrow α (𝐂𝐥𝐬ₖ : Sym V (.cls (.cls l))) =ₖ fun R => symDesc (ᗡₖ ʻₖ R) fun ρ => R⃗ₖ ʻʻₖ ρ ⊂ₖ α)

/- *70·41  `⊢ . Cls → β = R̂(R⃖ʻʻDʻR ⊂ β)` -/
def b70_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls (.cls l))),
    QThm S (b70Arrow (𝐂𝐥𝐬ₖ : Sym V (.cls (.cls k))) β =ₖ fun R => symDesc (𝐃ₖ ʻₖ R) fun ρ => R⃖ₖ ʻʻₖ ρ ⊂ₖ β)

/- *70·42  `⊢ . α → β = (α → Cls) ∩ (Cls → β)` -/
def b70_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))),
    QThm S (b70Arrow α β =ₖ b70Arrow α 𝐂𝐥𝐬ₖ ∩ₖ b70Arrow 𝐂𝐥𝐬ₖ β)

/- *70·43  `⊢ :. R ∈ α → Cls . ≡ : y ∈ ᗡʻR . ⊃_{y} . R⃗ʻy ∈ α` -/
def b70_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))),
    QThm S (iff (R ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ)
      (symAll fun (y : Sym V l) => imp (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ ρ)
        (symDesc (R⃗ₖ ʻₖ y) fun σ => σ ∈ₖ α)))

/- *70·431  `⊢ :. R ∈ Cls → β . ≡ : x ∈ DʻR . ⊃_{x} . R⃖ʻx ∈ β` -/
def b70_431 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (β : Sym V (.cls (.cls l))),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β)
      (symAll fun (x : Sym V k) => imp (symDesc (𝐃ₖ ʻₖ R) fun ρ => x ∈ₖ ρ)
        (symDesc (R⃖ₖ ʻₖ x) fun σ => σ ∈ₖ β)))

/- *70·44  `⊢ : R ∈ α → Cls . ≡ . R⃗ʻʻV ⊂ α ∪ ιʻΛ` -/
def b70_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))),
    QThm S (iff (R ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ) (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ α ∪ₖ ν))

/- *70·441  `⊢ : R ∈ Cls → β . ≡ . R⃖ʻʻV ⊂ β ∪ ιʻΛ` -/
def b70_441 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (β : Sym V (.cls (.cls l))),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β) (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ β ∪ₖ ν))

/- *70·45  `⊢ : R ∈ α → Cls . ≡ . (y) . R⃗ʻy ∈ α ∪ ιʻΛ` -/
def b70_45 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))),
    QThm S (iff (R ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ)
      (symAll fun (y : Sym V l) =>
        symDesc (R⃗ₖ ʻₖ y) fun σ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => σ ∈ₖ α ∪ₖ ν))

/- *70·451  `⊢ : R ∈ Cls → β . ≡ . (x) . R⃖ʻx ∈ β ∪ ιʻΛ` -/
def b70_451 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (β : Sym V (.cls (.cls l))),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β)
      (symAll fun (x : Sym V k) =>
        symDesc (R⃖ₖ ʻₖ x) fun σ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => σ ∈ₖ β ∪ₖ ν))

/- *70·46  `⊢ :. R ∈ α → Cls . ≡ : (y) : R⃗ʻy ∈ α . ∨ . R⃗ʻy = Λ` -/
def b70_46 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))),
    QThm S (iff (R ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ)
      (symAll fun (y : Sym V l) => .or (symDesc (R⃗ₖ ʻₖ y) fun σ => σ ∈ₖ α)
        (symDesc (R⃗ₖ ʻₖ y) fun σ => σ =ₖ Λₖ)))

/- *70·461  `⊢ :. R ∈ Cls → β . ≡ : (x) : R⃖ʻx ∈ β . ∨ . R⃖ʻx = λ` -/
def b70_461 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (β : Sym V (.cls (.cls l))),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β)
      (symAll fun (x : Sym V k) => .or (symDesc (R⃖ₖ ʻₖ x) fun σ => σ ∈ₖ β)
        (symDesc (R⃖ₖ ʻₖ x) fun σ => σ =ₖ Λₖ)))

/- *70·47  `⊢ :. R ∈ α → Cls . ≡ : ∃!R⃗ʻy . ⊃_{y} . R⃗ʻy ∈ α` -/
def b70_47 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))),
    QThm S (iff (R ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ)
      (symAll fun (y : Sym V l) => imp (symDesc (R⃗ₖ ʻₖ y) fun σ => ∃!ₖ σ)
        (symDesc (R⃗ₖ ʻₖ y) fun σ => σ ∈ₖ α)))

/- *70·471  `⊢ :. R ∈ Cls → β . ≡ : ∃!R⃖ʻx . ⊃_{x} . R⃖ʻx ∈ β` -/
def b70_471 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (β : Sym V (.cls (.cls l))),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β)
      (symAll fun (x : Sym V k) => imp (symDesc (R⃖ₖ ʻₖ x) fun σ => ∃!ₖ σ)
        (symDesc (R⃖ₖ ʻₖ x) fun σ => σ ∈ₖ β)))

/- *70·48  `⊢ : R ∈ α → Cls . ≡ . DʻR⃗ ⊂ α ∪ ιʻΛ` -/
def b70_48 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (α : Sym V (.cls (.cls k))),
    QThm S (iff (R ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ)
      (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun κ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => κ ⊂ₖ α ∪ₖ ν))

/- *70·481  `⊢ : R ∈ Cls → β . ≡ . DʻR⃗ ⊂ β ∪ ιʻΛ` -/
def b70_481 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (β : Sym V (.cls (.cls l))),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β)
      (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun κ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => κ ⊂ₖ β ∪ₖ ν))

/- *70·5  `⊢ . Cls → α = Cnvʻʻ( → α Cls) . α → Cls = Cnvʻʻ(Cls → α)` -/
def b70_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))),
    QThm S (QF.and
      (b70Arrow (𝐂𝐥𝐬ₖ : Sym V (.cls (.cls l))) α =ₖ 𝐂𝐧𝐯ₖ ʻʻₖ (b70Arrow α 𝐂𝐥𝐬ₖ))
      (b70Arrow α (𝐂𝐥𝐬ₖ : Sym V (.cls (.cls l))) =ₖ 𝐂𝐧𝐯ₖ ʻʻₖ (b70Arrow 𝐂𝐥𝐬ₖ α)))

/- *70·51  `⊢ :. ξ,η ∈ α . ⊃_{ξ,η} . ξ ∩ η ∈ α ∪ ιʻΛ : ⊃ : R,S ∈ → α Cls . ⊃ . R ∩̇ S ∈ α → Cls` -/
def b70_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)) (α : Sym V (.cls (.cls k))),
    QThm S (imp
      (symAll fun (ξ : Sym V (.cls k)) => symAll fun (η : Sym V (.cls k)) => imp (QF.and (ξ ∈ₖ α) (η ∈ₖ α))
        (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => ξ ∩ₖ η ∈ₖ α ∪ₖ ν))
      (imp (QF.and (R ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ) (T ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ)) (R ∩̇ₖ T ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ)))

/- *70·52  `⊢ :. ξ,η ∈ β . ⊃_{ξ,η} . ξ ∩ η ∈ β ∪ ιʻΛ : ⊃ : R,S ∈ Cls → β . ⊃ . R ∩̇ S ∈ Cls → β` -/
def b70_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)) (β : Sym V (.cls (.cls l))),
    QThm S (imp
      (symAll fun (ξ : Sym V (.cls l)) => symAll fun (η : Sym V (.cls l)) => imp (QF.and (ξ ∈ₖ β) (η ∈ₖ β))
        (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => ξ ∩ₖ η ∈ₖ β ∪ₖ ν))
      (imp (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β) (T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β)) (R ∩̇ₖ T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β)))

/- *70·53  `⊢ :. ξ,η ∈ α . ⊃_{ξ,η} . ξ ∩ η ∈ α ∪ ιʻΛ : ξ,η ∈ β . ⊃_{ξ,η} . ξ ∩ η ∈ β ∪ ιʻΛ : ⊃ : R,S ∈ α → β . ⊃ . R ∩̇ S ∈ α → β` -/
def b70_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)) (α : Sym V (.cls (.cls k)))
    (β : Sym V (.cls (.cls l))),
    QThm S (imp
      (QF.and
        (symAll fun (ξ : Sym V (.cls k)) => symAll fun (η : Sym V (.cls k)) => imp (QF.and (ξ ∈ₖ α) (η ∈ₖ α))
          (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => ξ ∩ₖ η ∈ₖ α ∪ₖ ν))
        (symAll fun (ξ : Sym V (.cls l)) => symAll fun (η : Sym V (.cls l)) => imp (QF.and (ξ ∈ₖ β) (η ∈ₖ β))
          (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => ξ ∩ₖ η ∈ₖ β ∪ₖ ν)))
      (imp (QF.and (R ∈ₖ b70Arrow α β) (T ∈ₖ b70Arrow α β)) (R ∩̇ₖ T ∈ₖ b70Arrow α β)))

/- *70·54  `⊢ : ᗡʻR ∩ ᗡʻS = λ . R,S ∈ α → Cls . ⊃ . R ⊍ S ∈ α → Cls` -/
def b70_54 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)) (α : Sym V (.cls (.cls k))),
    QThm S (imp
      (QF.and (symDesc (ᗡₖ ʻₖ R) fun ρ => symDesc (ᗡₖ ʻₖ T) fun σ => ρ ∩ₖ σ =ₖ Λₖ)
        (QF.and (R ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ) (T ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ)))
      (R ⊍ₖ T ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ))

/- *70·55  `⊢ : DʻR ∩ DʻS = Λ . R,S ∈ Cls → β . ⊃ . R ⊍ S ∈ Cls → β` -/
def b70_55 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)) (β : Sym V (.cls (.cls l))),
    QThm S (imp
      (QF.and (symDesc (𝐃ₖ ʻₖ R) fun ρ => symDesc (𝐃ₖ ʻₖ T) fun σ => ρ ∩ₖ σ =ₖ Λₖ)
        (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β) (T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β)))
      (R ⊍ₖ T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β))

/- *70·56  `⊢ : DʻR ∩ DʻS = Λ . ᗡʻR ∩ ᗡʻS = Λ . R,S ∈ α → β . ⊃ . R ⊍ S ∈ α → β` -/
def b70_56 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)) (α : Sym V (.cls (.cls k)))
    (β : Sym V (.cls (.cls l))),
    QThm S (imp
      (QF.and
        (QF.and (symDesc (𝐃ₖ ʻₖ R) fun ρ => symDesc (𝐃ₖ ʻₖ T) fun σ => ρ ∩ₖ σ =ₖ Λₖ)
          (symDesc (ᗡₖ ʻₖ R) fun ρ => symDesc (ᗡₖ ʻₖ T) fun σ => ρ ∩ₖ σ =ₖ Λₖ))
        (QF.and (R ∈ₖ b70Arrow α β) (T ∈ₖ b70Arrow α β)))
      (R ⊍ₖ T ∈ₖ b70Arrow α β))

/- *70·57  `⊢ : CʻR ∩ CʻS = Λ . R,S ∈ α → β . ⊃ . R ⊍ S ∈ α → β` -/
def b70_57 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k k)) (α β : Sym V (.cls (.cls k))),
    QThm S (imp
      (QF.and (symDesc (𝐂ₖ ʻₖ R) fun ρ => symDesc (𝐂ₖ ʻₖ T) fun σ => ρ ∩ₖ σ =ₖ Λₖ)
        (QF.and (R ∈ₖ b70Arrow α β) (T ∈ₖ b70Arrow α β)))
      (R ⊍ₖ T ∈ₖ b70Arrow α β))

/- *70·6  `⊢ : S ∈ α → Cls . Rʻʻʻα ⊃ α ∪ ιʻΛ . ⊃ . R ❘ S ∈ α → Cls` -/
def b70_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k l))
    (α : Sym V (.cls (.cls k))),
    QThm S (imp
      (QF.and (T ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ) (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => R ʻʻʻₖ α ⊂ₖ α ∪ₖ ν))
      (R ❘ₖ T ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ))

/- *70·61  `⊢ : R ∈ Cls → β . S̆ʻʻʻβ ⊂ β ∪ ιʻΛ . ⊃ . R ❘ S ∈ Cls → β` -/
def b70_61 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l l))
    (β : Sym V (.cls (.cls l))),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β) (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => T̆ₖ ʻʻʻₖ β ⊂ₖ β ∪ₖ ν))
      (R ❘ₖ T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β))

/- *70·62  `⊢ : R ∈ α → Cls . ⊃ . R ↾ ∈ α → Cls` -/
def b70_62 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls (.cls k)))
    (γ : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ) (R ↾ₖ γ ∈ₖ b70Arrow α 𝐂𝐥𝐬ₖ))

/- *70·63  `⊢ : R ∈ Cls → β . ⊃ . δ ↿ R ∈ Cls → β` -/
def b70_63 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls (.cls l)))
    (δ : Sym V (.cls k)),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β) (δ ↿ₖ R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ β))

/- *71·01  `⊢ . 1 → Cls = R̆(R⃗ʻʻᗡʻR ⊂ 1)` -/
def b71_01 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (b70Arrow (𝟏ₖ : Sym V (.cls (.cls k))) (𝐂𝐥𝐬ₖ : Sym V (.cls (.cls l))) =ₖ
      fun R => symDesc (ᗡₖ ʻₖ R) fun ρ => R⃗ₖ ʻʻₖ ρ ⊂ₖ 𝟏ₖ)

/- *71·02  `⊢ . Cls → 1 = R̆(R⃖ʻʻDʻR ⊂ 1)` -/
def b71_02 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (b70Arrow (𝐂𝐥𝐬ₖ : Sym V (.cls (.cls k))) (𝟏ₖ : Sym V (.cls (.cls l))) =ₖ
      fun R => symDesc (𝐃ₖ ʻₖ R) fun ρ => R⃖ₖ ʻʻₖ ρ ⊂ₖ 𝟏ₖ)

/- *71·03  `⊢ . 1 → 1 = R̆(R⃗ʻʻᗡʻR ⊂ 1 . R⃖ʻʻDʻR ⊂ 1)` -/
def b71_03 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (b70Arrow (𝟏ₖ : Sym V (.cls (.cls k))) (𝟏ₖ : Sym V (.cls (.cls l))) =ₖ
      fun R => QF.and
        (symDesc (ᗡₖ ʻₖ R) fun ρ => R⃗ₖ ʻʻₖ ρ ⊂ₖ 𝟏ₖ)
        (symDesc (𝐃ₖ ʻₖ R) fun ρ => R⃖ₖ ʻʻₖ ρ ⊂ₖ 𝟏ₖ))

/- *71·04  `⊢ . 1 → 1 = (1 → Cls) ∩ (Cls → 1)` -/
def b71_04 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (b70Arrow (𝟏ₖ : Sym V (.cls (.cls k))) (𝟏ₖ : Sym V (.cls (.cls l))) =ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ ∩ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)

/- *71·1  `⊢ : R ∈ 1 → Cls . ≡ . R⃗ʻʻᗡʻR ⊂ 1` -/
def b71_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun ρ => R⃗ₖ ʻʻₖ ρ ⊂ₖ 𝟏ₖ))

/- *71·101  `⊢ : R ∈ Cls → 1 . ≡ . R⃖ʻʻDʻR ⊂ 1` -/
def b71_101 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun ρ => R⃖ₖ ʻʻₖ ρ ⊂ₖ 𝟏ₖ))

/- *71·102  `⊢ : R ∈ 1 → 1 . ≡ . R⃗ʻʻᗡʻR ⊂ 1 . R⃖ʻʻDʻR ⊂ 1` -/
def b71_102 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (QF.and (symDesc (ᗡₖ ʻₖ R) fun ρ => R⃗ₖ ʻʻₖ ρ ⊂ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun ρ => R⃖ₖ ʻʻₖ ρ ⊂ₖ 𝟏ₖ)))

/- *71·103  `⊢ : R ∈ 1 → 1 . ≡ . R ∈ 1 → Cls . R ∈ Cls → 1` -/
def b71_103 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)))

/- *71·11  `⊢ : R ∈ 1 → Cls . ≡ . R⃗ʻʻV ⊂ 1 ∪ ιʻΛ` -/
def b71_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ 𝟏ₖ ∪ₖ ν))

/- *71·111  `⊢ : R ∈ Cls → 1 . ≡ . R⃖ʻʻV ⊂ 1 ∪ ιʻΛ` -/
def b71_111 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ 𝟏ₖ ∪ₖ ν))

/- *71·112  `⊢ : R ∈ 1 → 1 . ≡ . R⃗ʻʻV ⊂ 1 ∪ ιʻΛ . R⃖ʻʻV ⊂ 1 ∪ ιʻΛ` -/
def b71_112 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (QF.and (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ 𝟏ₖ ∪ₖ ν)
        (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ 𝟏ₖ ∪ₖ ν)))

/- *71·12  `⊢ : R ∈ 1 → Cls . ≡ . (y) . R⃗ʻy ∈ 1 ∪ ιʻΛ` -/
def b71_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (symAll fun (y : Sym V l) =>
        symDesc (R⃗ₖ ʻₖ y) fun σ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => σ ∈ₖ 𝟏ₖ ∪ₖ ν))

/- *71·121  `⊢ : R ∈ Cls → 1 . ≡ . (x) . R⃖ʻx ∈ 1 ∪ ιʻΛ` -/
def b71_121 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (symAll fun (x : Sym V k) =>
        symDesc (R⃖ₖ ʻₖ x) fun σ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => σ ∈ₖ 𝟏ₖ ∪ₖ ν))

/- *71·122  `⊢ :. R ∈ 1 → 1 . ≡ : (y) . R⃗ʻy ∈ 1 ∪ ιʻΛ : (x) . R⃖ʻx ∈ 1 ∪ ιʻΛ` -/
def b71_122 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (QF.and
        (symAll fun (y : Sym V l) =>
          symDesc (R⃗ₖ ʻₖ y) fun σ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => σ ∈ₖ 𝟏ₖ ∪ₖ ν)
        (symAll fun (x : Sym V k) =>
          symDesc (R⃖ₖ ʻₖ x) fun σ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => σ ∈ₖ 𝟏ₖ ∪ₖ ν)))

/- *71·13  `⊢ :. R ∈ 1 → Cls . ≡ : (y) : R⃗ʻy ∈ 1 . ∨ . R⃗ʻy = Λ` -/
def b71_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (symAll fun (y : Sym V l) => .or (symDesc (R⃗ₖ ʻₖ y) fun σ => σ ∈ₖ 𝟏ₖ)
        (symDesc (R⃗ₖ ʻₖ y) fun σ => σ =ₖ Λₖ)))

/- *71·131  `⊢ :. R ∈ Cls → 1 . ≡ : (x) : R⃖ʻx ∈ 1 . ∨ . R⃖ʻx = Λ` -/
def b71_131 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (symAll fun (x : Sym V k) => .or (symDesc (R⃖ₖ ʻₖ x) fun σ => σ ∈ₖ 𝟏ₖ)
        (symDesc (R⃖ₖ ʻₖ x) fun σ => σ =ₖ Λₖ)))

/- *71·132  `⊢ :: R ∈ 1 → 1 . ≡ :. (y) : R⃗ʻy ∈ 1 . ∨ . R⃗ʻy = Λ :. (x) : R⃖ʻx ∈ 1 . ∨ . R⃖ʻx = Λ` -/
def b71_132 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (QF.and (symAll fun (y : Sym V l) => .or (symDesc (R⃗ₖ ʻₖ y) fun σ => σ ∈ₖ 𝟏ₖ) (symDesc (R⃗ₖ ʻₖ y) fun σ => σ =ₖ Λₖ))
        (symAll fun (x : Sym V k) => .or (symDesc (R⃖ₖ ʻₖ x) fun σ => σ ∈ₖ 𝟏ₖ)
          (symDesc (R⃖ₖ ʻₖ x) fun σ => σ =ₖ Λₖ))))

/- *71·14  `⊢ :. R ∈ 1 → Cls . ≡ : ∃!R⃗ʻy . ⊃_{y} . R⃗ʻy ∈ 1` -/
def b71_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (symAll fun (y : Sym V l) => imp (symDesc (R⃗ₖ ʻₖ y) fun σ => ∃!ₖ σ)
        (symDesc (R⃗ₖ ʻₖ y) fun σ => σ ∈ₖ 𝟏ₖ)))

/- *71·141  `⊢ :. R ∈ Cls → 1 . ≡ : ∃!R⃖ʻx . ⊃_{x} . R⃖ʻx ∈ 1` -/
def b71_141 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (symAll fun (x : Sym V k) => imp (symDesc (R⃖ₖ ʻₖ x) fun σ => ∃!ₖ σ)
        (symDesc (R⃖ₖ ʻₖ x) fun σ => σ ∈ₖ 𝟏ₖ)))

/- *71·142  `⊢ :. R ∈ 1 → 1 . ≡ : ∃!R⃗ʻy . ⊃_{y} . R⃗ʻy ∈ 1 : ∃!R⃖ʻx . ⊃_{x} . R⃖ʻx ∈ 1` -/
def b71_142 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (QF.and (symAll fun (y : Sym V l) => imp (symDesc (R⃗ₖ ʻₖ y) fun σ => ∃!ₖ σ) (symDesc (R⃗ₖ ʻₖ y) fun σ => σ ∈ₖ 𝟏ₖ))
        (symAll fun (x : Sym V k) => imp (symDesc (R⃖ₖ ʻₖ x) fun σ => ∃!ₖ σ)
          (symDesc (R⃖ₖ ʻₖ x) fun σ => σ ∈ₖ 𝟏ₖ))))

/- *71·15  `⊢ : R ∈ 1 → Cls . ≡ . DʻR⃗ ⊂ 1 ∪ ιʻΛ` -/
def b71_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun κ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => κ ⊂ₖ 𝟏ₖ ∪ₖ ν))

/- *71·151  `⊢ : R ∈ Cls → 1 . ≡ . DʻR⃖ ⊂ 1 ∪ ιʻΛ` -/
def b71_151 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun κ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => κ ⊂ₖ 𝟏ₖ ∪ₖ ν))

/- *71·152  `⊢ : R ∈ 1 → 1 . ≡ . DʻR⃗ ⊂ 1 ∪ ιʻΛ . DʻR⃖ ⊂ 1 ∪ ιʻΛ` -/
def b71_152 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (QF.and (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun κ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun ν => κ ⊂ₖ 𝟏ₖ ∪ₖ ν)
        (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun κ => symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls l))) fun ν => κ ⊂ₖ 𝟏ₖ ∪ₖ ν)))

/- *71·16  `⊢ : R ∈ 1 → Cls . ≡ . E‼RʻʻᗡʻR` -/
def b71_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun ρ => E‼ₖ R ʻʻ ρ))

/- *71·161  `⊢ : R ∈ Cls → 1 . ≡ . E‼R̆ʻʻDʻR` -/
def b71_161 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun σ => E‼ₖ R̆ₖ ʻʻ σ))

/- *71·162  `⊢ : R ∈ 1 → 1 . ≡ . E‼RʻʻᗡʻR . E‼R̆ʻʻDʻR` -/
def b71_162 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (QF.and (symDesc (ᗡₖ ʻₖ R) fun ρ => E‼ₖ R ʻʻ ρ) (symDesc (𝐃ₖ ʻₖ R) fun σ => E‼ₖ R̆ₖ ʻʻ σ)))

/- *71·163  `⊢ :. R ∈ 1 → Cls . ≡ : y ∈ ᗡʻR . ≡_{y} . E!Rʻy` -/
def b71_163 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (symAll fun (y : Sym V l) => iff (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ ρ) (symE (R ʻₖ y))))

/- *71·164  `⊢ :. R ∈ Cls → 1 . ≡ : x ∈ DʻR . ≡_{x} . E!R̆ʻx` -/
def b71_164 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (symAll fun (x : Sym V k) => iff (symDesc (𝐃ₖ ʻₖ R) fun ρ => x ∈ₖ ρ) (symE (R̆ₖ ʻₖ x))))

/- *71·165  `⊢ :. R ∈ 1 → 1 . ≡ : y ∈ ᗡʻR . ≡_{y} . E!Rʻy : x ∈ DʻR . ≡_{x} . E!R̆ʻx` -/
def b71_165 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (QF.and (symAll fun (y : Sym V l) => iff (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ ρ) (symE (R ʻₖ y)))
        (symAll fun (x : Sym V k) => iff (symDesc (𝐃ₖ ʻₖ R) fun ρ => x ∈ₖ ρ) (symE (R̆ₖ ʻₖ x)))))

/- *71·166  `⊢ : (y) . E!Rʻy . ⊃ . R ∈ 1 → Cls` -/
def b71_166 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (symAll fun (y : Sym V l) => symE (R ʻₖ y)) (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ))

/- *71·167  `⊢ : (x) . E!R̆ʻx . ⊃ . R ∈ Cls → 1` -/
def b71_167 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (symAll fun (x : Sym V k) => symE (R̆ₖ ʻₖ x)) (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ))

/- *71·168  `⊢ :. (y) . E!Rʻy : (x) . E!R̆ʻx : ⊃ . R ∈ 1 → 1` -/
def b71_168 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp
      (QF.and (symAll fun (y : Sym V l) => symE (R ʻₖ y)) (symAll fun (x : Sym V k) => symE (R̆ₖ ʻₖ x)))
      (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ))

/- *71·17  `⊢ :. R ∈ 1 → Cls . ≡ : xRz . yRz . ⊃_{x,y,z} . x = y` -/
def b71_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (symAll fun (x : Sym V k) =>
        symAll fun (y : Sym V k) =>
          symAll fun (z : Sym V l) => imp (QF.and (symHolds x R z) (symHolds y R z)) (x =ₖ y)))

/- *71·171  `⊢ :. R ∈ Cls → 1 . ≡ : xRy . xRz . ⊃_{x,y,z} . y = z` -/
def b71_171 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (symAll fun (x : Sym V k) =>
        symAll fun (y : Sym V l) =>
          symAll fun (z : Sym V l) => imp (QF.and (symHolds x R y) (symHolds x R z)) (y =ₖ z)))

/- *71·172  `⊢ :. R ∈ 1 → 1 . ≡ : xRz . yRz . ⊃_{x,y,z} . x = y : xRy . xRz . ⊃_{x,y,z} . y = z` -/
def b71_172 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (QF.and
        (symAll fun (x : Sym V k) =>
          symAll fun (y : Sym V k) => symAll fun (z : Sym V l) => imp (QF.and (symHolds x R z) (symHolds y R z)) (x =ₖ y))
        (symAll fun (x : Sym V k) =>
          symAll fun (y : Sym V l) =>
            symAll fun (z : Sym V l) => imp (QF.and (symHolds x R y) (symHolds x R z)) (y =ₖ z))))

/- *71·18  `⊢ :. R ∈ 1 → Cls . ≡ : ∃!R⃖ʻx ∩ R⃖ʻy . ⊃_{x,y} . x = y` -/
def b71_18 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (symAll fun (x : Sym V k) =>
        symAll fun (y : Sym V k) =>
          imp (symDesc (R⃖ₖ ʻₖ x) fun α => symDesc (R⃖ₖ ʻₖ y) fun β => ∃!ₖ (α ∩ₖ β)) (x =ₖ y)))

/- *71·181  `⊢ :. R ∈ Cls → 1 . ≡ : ∃!R⃗ʻy ∩ R⃗ʻz . ⊃_{y,z} . y = z` -/
def b71_181 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (symAll fun (y : Sym V l) =>
        symAll fun (z : Sym V l) =>
          imp (symDesc (R⃗ₖ ʻₖ y) fun α => symDesc (R⃗ₖ ʻₖ z) fun β => ∃!ₖ (α ∩ₖ β)) (y =ₖ z)))

/- *71·182  `⊢ :: R ∈ 1 → 1 . ≡ :. ∃!R⃖ʻx ∩ R⃖ʻy . ∨ . ∃!R⃗ʻx ∩ R⃗ʻy : ⊃_{x,y} . x = y` -/
def b71_182 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (symAll fun (x : Sym V k) =>
        symAll fun (y : Sym V k) =>
          imp (.or
            (symDesc (R⃖ₖ ʻₖ x) fun α => symDesc (R⃖ₖ ʻₖ y) fun β => ∃!ₖ (α ∩ₖ β))
            (symDesc (R⃗ₖ ʻₖ x) fun α => symDesc (R⃗ₖ ʻₖ y) fun β => ∃!ₖ (α ∩ₖ β))) (x =ₖ y)))

/- *71·19  `⊢ : R ∈ 1 → Cls . ≡ . R ❘ R̆ = I ↾ DʻR` -/
def b71_19 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => R ❘ₖ R̆ₖ =ₖ 𝐈ₖ ↾ₖ α))

/- *71·191  `⊢ : R ∈ Cls → 1 . ≡ . R̆ ❘ R = I ↾ ᗡʻR` -/
def b71_191 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => R̆ₖ ❘ₖ R =ₖ 𝐈ₖ ↾ₖ β))

/- *71·192  `⊢ : R ∈ 1 → 1 . ≡ . R ❘ R̆ = I ↾ DʻR . R̆ ❘ R = I ↾ ᗡʻR` -/
def b71_192 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => R ❘ₖ R̆ₖ =ₖ 𝐈ₖ ↾ₖ α)
        (symDesc (ᗡₖ ʻₖ R) fun β => R̆ₖ ❘ₖ R =ₖ 𝐈ₖ ↾ₖ β)))

/- *71·2  `⊢ . Cls → 1 = Cnvʻʻ(1 → Cls) . 1 → Cls = Cnvʻʻ(Cls → 1) . 1 → 1 = Cnvʻʻ(1 → 1)` -/
def b71_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (QF.and
      (QF.and
        (b70Arrow (𝐂𝐥𝐬ₖ : Sym V (.cls (.cls l))) (𝟏ₖ : Sym V (.cls (.cls k))) =ₖ 𝐂𝐧𝐯ₖ ʻʻₖ (b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ))
        (b70Arrow (𝟏ₖ : Sym V (.cls (.cls k))) (𝐂𝐥𝐬ₖ : Sym V (.cls (.cls l))) =ₖ 𝐂𝐧𝐯ₖ ʻʻₖ (b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)))
      (b70Arrow (𝟏ₖ : Sym V (.cls (.cls l))) (𝟏ₖ : Sym V (.cls (.cls k))) =ₖ 𝐂𝐧𝐯ₖ ʻʻₖ (b70Arrow 𝟏ₖ 𝟏ₖ)))

/- *71·21  `⊢ : R ∈ 1 → Cls . ≡ . R̆ ∈ Cls → 1` -/
def b71_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (R̆ₖ ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ))

/- *71·211  `⊢ : R ∈ Cls → 1 . ≡ . R̆ ∈ 1 → Cls` -/
def b71_211 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (R̆ₖ ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ))

/- *71·212  `⊢ : R ∈ 1 → 1 . ≡ . R̆ ∈ 1 → 1` -/
def b71_212 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (R̆ₖ ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ))

/- *71·22  `⊢ : R ∈ 1 → Cls . S ⪽ R . ⊃ . S ∈ 1 → Cls` -/
def b71_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {T : Sym V (.rel k l)}
    (hT : QThm S (symGiven T)),
    QThm S (imp (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R)) (T ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ))

/- *71·221  `⊢ : R ∈ Cls → 1 . S ⪽ R . ⊃ . S ∈ Cls → 1` -/
def b71_221 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {T : Sym V (.rel k l)}
    (hT : QThm S (symGiven T)),
    QThm S (imp (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (T ⪽ₖ R)) (T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ))

/- *71·222  `⊢ : R ∈ 1 → 1 . S ⪽ R . ⊃ . S ∈ 1 → 1` -/
def b71_222 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {T : Sym V (.rel k l)}
    (hT : QThm S (symGiven T)),
    QThm S (imp (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (T ⪽ₖ R)) (T ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ))

/- *71·223  `⊢ : R ∈ 1 → Cls . ⊃ . RlʻR ⊂ 1 → Cls` -/
def b71_223 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐑𝐥ₖ ʻₖ R) fun κ => κ ⊂ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ))

/- *71·224  `⊢ : R ∈ Cls → 1 . ⊃ . RlʻR ⊂ Cls → 1` -/
def b71_224 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (symDesc (𝐑𝐥ₖ ʻₖ R) fun κ => κ ⊂ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ))

/- *71·225  `⊢ : R ∈ 1 → 1 . ⊃ . RlʻR ⊂ 1 → 1` -/
def b71_225 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (symDesc (𝐑𝐥ₖ ʻₖ R) fun κ => κ ⊂ₖ b70Arrow 𝟏ₖ 𝟏ₖ))

/- *71·23  `⊢ : R ∈ 1 → Cls . ⊃ . R ∩̇ S ∈ 1 → Cls` -/
def b71_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (R ∩̇ₖ T ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ))

/- *71·231  `⊢ : R ∈ Cls → 1 . ⊃ . R ∩̇ S ∈ Cls → 1` -/
def b71_231 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (R ∩̇ₖ T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ))

/- *71·232  `⊢ : R ∈ 1 → 1 . ⊃ . R ∩̇ S ∈ 1 → 1` -/
def b71_232 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (R ∩̇ₖ T ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ))

/- *71·233  `⊢ : R,S ∈ 1 → Cls . ⊃ . R ∩̇ S̆ ∈ 1 → 1` -/
def b71_233 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)),
    QThm S (imp (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)) (R ∩̇ₖ T̆ₖ ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ))

/- *71·234  `⊢ : R,S ∈ Cls → 1 . ⊃ . R ∩̇ S̆ ∈ 1 → 1` -/
def b71_234 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)),
    QThm S (imp (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)) (R ∩̇ₖ T̆ₖ ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ))

/- *71·235  `⊢ : R ∈ 1 → Cls . S ∈ Cls → 1 . ⊃ . R ∩̇ S ∈ 1 → 1` -/
def b71_235 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)),
    QThm S (imp (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)) (R ∩̇ₖ T ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ))

/- *71·24  `⊢ : R,S ∈ 1 → Cls . ᗡʻR ∩ ᗡʻS = Λ . ⊃ . R ⊍ S ∈ 1 → Cls` -/
def b71_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ))
        (symDesc (ᗡₖ ʻₖ R) fun ρ => symDesc (ᗡₖ ʻₖ T) fun σ => ρ ∩ₖ σ =ₖ Λₖ))
      (R ⊍ₖ T ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ))

/- *71·241  `⊢ : R,S ∈ Cls → 1 . DʻR ∩ DʻS = Λ . ⊃ . R ⊍ S ∈ Cls → 1` -/
def b71_241 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ))
        (symDesc (𝐃ₖ ʻₖ R) fun ρ => symDesc (𝐃ₖ ʻₖ T) fun σ => ρ ∩ₖ σ =ₖ Λₖ))
      (R ⊍ₖ T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ))

/- *71·242  `⊢ : R,S ∈ 1 → 1 . DʻR ∩ DʻS = Λ . ᗡʻR ∩ ᗡʻS = Λ . ⊃ . R ⊍ S ∈ 1 → 1` -/
def b71_242 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)),
    QThm S (imp
      (QF.and
        (QF.and (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (T ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ))
          (symDesc (𝐃ₖ ʻₖ R) fun ρ => symDesc (𝐃ₖ ʻₖ T) fun σ => ρ ∩ₖ σ =ₖ Λₖ))
        (symDesc (ᗡₖ ʻₖ R) fun ρ => symDesc (ᗡₖ ʻₖ T) fun σ => ρ ∩ₖ σ =ₖ Λₖ))
      (R ⊍ₖ T ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ))

/- *71·243  `⊢ : R,S ∈ 1 → 1 . CʻR ∩ CʻS = Λ . ⊃ . R ⊍ S ∈ 1 → 1` -/
def b71_243 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k k)),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (T ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ))
        (symDesc (𝐂ₖ ʻₖ R) fun ρ => symDesc (𝐂ₖ ʻₖ T) fun σ => ρ ∩ₖ σ =ₖ Λₖ))
      (R ⊍ₖ T ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ))

/- *71·244  `⊢ : R,S ∈ 1 → Cls . R ↾ ᗡʻS ⪽ S . ⊃ . R ⊍ S ∈ 1 → Cls` -/
def b71_244 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)) (symDesc (ᗡₖ ʻₖ T) fun σ => R ↾ₖ σ ⪽ₖ T))
      (R ⊍ₖ T ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ))

/- *71·245  `⊢ : R,S ∈ Cls → 1 . (DʻS) ↿ R ⪽ S . ⊃ . R ⊍ S ∈ Cls → 1` -/
def b71_245 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)) (symDesc (𝐃ₖ ʻₖ T) fun ρ => ρ ↿ₖ R ⪽ₖ T))
      (R ⊍ₖ T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ))

/- *71·25  `⊢ : R,S ∈ 1 → Cls . ⊃ . R ❘ S ∈ 1 → Cls` -/
def b71_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)),
    QThm S (imp (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)) (R ❘ₖ T ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ))

/- *71·251  `⊢ : R,S ∈ Cls → 1 . ⊃ . R ❘ S ∈ Cls → 1` -/
def b71_251 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)),
    QThm S (imp (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)) (R ❘ₖ T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ))

/- *71·252  `⊢ : R,S ∈ 1 → 1 . ⊃ . R ❘ S ∈ 1 → 1` -/
def b71_252 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)),
    QThm S (imp (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (T ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)) (R ❘ₖ T ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ))

/- *71·26  `⊢ : R ∈ 1 → Cls . ⊃ . R ↾ γ ∈ 1 → Cls` -/
def b71_26 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (γ : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (R ↾ₖ γ ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ))

/- *71·261  `⊢ : R ∈ Cls → 1 . ⊃ . β ↿ R ∈ Cls → 1` -/
def b71_261 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (β ↿ₖ R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ))

/- *71·27  `⊢ : R ∈ 1 → Cls . ⊃ . β ↿ R ∈ 1 → Cls` -/
def b71_27 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (β ↿ₖ R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ))

/- *71·271  `⊢ : R ∈ Cls → 1 . ⊃ . R ↾ γ ∈ Cls → 1` -/
def b71_271 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (γ : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (R ↾ₖ γ ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ))

/- *71·28  `⊢ : R ∈ 1 → Cls . ⊃ . β ↿ R ↾ γ ∈ 1 → Cls` -/
def b71_28 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)) (γ : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symLimBoth β R γ ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ))

/- *71·281  `⊢ : R ∈ Cls → 1 . ⊃ . β ↿ R ↾ γ ∈ Cls → 1` -/
def b71_281 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)) (γ : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (symLimBoth β R γ ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ))

/- *71·29  `⊢ : R ∈ 1 → 1 . ⊃ . β ↿ R,R ↾ γ,β ↿ R ↾ γ ∈ 1 → 1` -/
def b71_29 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)) (γ : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (QF.and
        (QF.and (β ↿ₖ R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (R ↾ₖ γ ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ))
        (symLimBoth β R γ ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)))

/- *71·31  `⊢ : R ∈ 1 → Cls . y ∈ ᗡʻR . ⊃ . (Rʻy)Ry` -/
def b71_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ ρ))
      (symDesc (R ʻₖ y) fun x => symHolds x R y))

/- *71·311  `⊢ : R ∈ Cls → 1 . x ∈ DʻR . ⊃ . xR(R̆ʻx)` -/
def b71_311 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun ρ => x ∈ₖ ρ))
      (symDesc (R̆ₖ ʻₖ x) fun y => symHolds x R y))

/- *71·312  `⊢ : R ∈ 1 → 1 . x ∈ DʻR . y ∈ ᗡʻR . ⊃ . xR(R̆ʻx) . (Rʻy)Ry` -/
def b71_312 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun ρ => x ∈ₖ ρ)) (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ ρ))
      (QF.and (symDesc (R̆ₖ ʻₖ x) fun v => symHolds x R v) (symDesc (R ʻₖ y) fun u => symHolds u R y)))

/- *71·32  `⊢ :: R ∈ 1 → Cls . y ∈ ᗡʻR . ⊃ :. ψ(Rʻy) . ≡ : (∃x) . xRy . ψx : ≡ : xRy . ⊃_{x} . ψx` -/
def b71_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) {ψ : Sym V k → QF V}
    (hψ : Kind.Ext S (Arg.el k) ψ),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ ρ))
      (QF.and (iff (symDesc (R ʻₖ y) ψ) (symEx fun (x : Sym V k) => QF.and (symHolds x R y) (ψ x)))
        (iff (symEx fun (x : Sym V k) => QF.and (symHolds x R y) (ψ x))
          (symAll fun (x : Sym V k) => imp (symHolds x R y) (ψ x)))))

/- *71·321  `⊢ :: R ∈ Cls → 1 . x ∈ DʻR . ⊃ :. ψ(R̆ʻx) . ≡ : (∃y) . xRy . ψy : ≡ : xRy . ⊃_{y} . ψy` -/
def b71_321 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) {ψ : Sym V l → QF V}
    (hψ : Kind.Ext S (Arg.el l) ψ),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun ρ => x ∈ₖ ρ))
      (QF.and (iff (symDesc (R̆ₖ ʻₖ x) ψ) (symEx fun (y : Sym V l) => QF.and (symHolds x R y) (ψ y)))
        (iff (symEx fun (y : Sym V l) => QF.and (symHolds x R y) (ψ y))
          (symAll fun (y : Sym V l) => imp (symHolds x R y) (ψ y)))))

/- *71·33  `⊢ :: R ∈ 1 → Cls . ⊃ :. ψ(Rʻy) : ≡ : (∃x) . xRy . ψx : ≡ : y ∈ ᗡʻR : xRy . ⊃_{x} . ψx` -/
def b71_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) {ψ : Sym V k → QF V}
    (hψ : Kind.Ext S (Arg.el k) ψ),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (QF.and (iff (symDesc (R ʻₖ y) ψ) (symEx fun (x : Sym V k) => QF.and (symHolds x R y) (ψ x)))
        (iff (symEx fun (x : Sym V k) => QF.and (symHolds x R y) (ψ x))
          (QF.and (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ ρ)
            (symAll fun (x : Sym V k) => imp (symHolds x R y) (ψ x))))))

/- *71·331  `⊢ :: R ∈ Cls → 1 . ⊃ :. ψ(R̆ʻx) . ≡ : (∃y) . xRy . ψy : ≡ : x ∈ DʻR : xRy . ⊃_{y} . ψy` -/
def b71_331 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) {ψ : Sym V l → QF V}
    (hψ : Kind.Ext S (Arg.el l) ψ),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (QF.and (iff (symDesc (R̆ₖ ʻₖ x) ψ) (symEx fun (y : Sym V l) => QF.and (symHolds x R y) (ψ y)))
        (iff (symEx fun (y : Sym V l) => QF.and (symHolds x R y) (ψ y))
          (QF.and (symDesc (𝐃ₖ ʻₖ R) fun ρ => x ∈ₖ ρ)
            (symAll fun (y : Sym V l) => imp (symHolds x R y) (ψ y))))))

/- *71·332  `⊢ :. R ∈ 1 → Cls . ⊃ : Rʻy ∈ α . ≡ . ∃!R⃗ʻy ∩ α . ≡ . y ∈ ᗡʻR . R⃗ʻy ⊂ α` -/
def b71_332 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (α : Sym V (.cls k)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (QF.and (iff (symDesc (R ʻₖ y) fun w => w ∈ₖ α) (symDesc (R⃗ₖ ʻₖ y) fun σ => ∃!ₖ (σ ∩ₖ α)))
        (iff (symDesc (R⃗ₖ ʻₖ y) fun σ => ∃!ₖ (σ ∩ₖ α))
          (QF.and (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ ρ) (symDesc (R⃗ₖ ʻₖ y) fun σ => σ ⊂ₖ α)))))

/- *71·333  `⊢ :. R ∈ Cls → 1 . ⊃ : R̆ʻx ∈ α . ≡ . ∃!R⃖ʻx ∩ α . ≡ . x ∈ DʻR . R⃖ʻx ⊂ α` -/
def b71_333 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (α : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (QF.and (iff (symDesc (R̆ₖ ʻₖ x) fun w => w ∈ₖ α) (symDesc (R⃖ₖ ʻₖ x) fun σ => ∃!ₖ (σ ∩ₖ α)))
        (iff (symDesc (R⃖ₖ ʻₖ x) fun σ => ∃!ₖ (σ ∩ₖ α))
          (QF.and (symDesc (𝐃ₖ ʻₖ R) fun ρ => x ∈ₖ ρ) (symDesc (R⃖ₖ ʻₖ x) fun σ => σ ⊂ₖ α)))))

/- *71·34  `⊢ : R ∈ 1 → Cls . R = S . y ∈ ᗡʻR . ⊃ . Rʻy = Sʻy` -/
def b71_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (R =ₖ T)) (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ ρ))
      (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v))

/- *71·341  `⊢ : R ∈ Cls → 1 . R = S . x ∈ DʻR . ⊃ . R̆ʻx = S̆ʻx` -/
def b71_341 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R T : Sym V (.rel k l)) (x : Sym V k),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (R =ₖ T)) (symDesc (𝐃ₖ ʻₖ R) fun ρ => x ∈ₖ ρ))
      (symDesc (R̆ₖ ʻₖ x) fun u => symDesc (T̆ₖ ʻₖ x) fun v => u =ₖ v))

/- *71·35  `⊢ :: R ∈ 1 → Cls . ⊃ :. y ∈ ᗡʻR ∪ ᗡʻS . ⊃_{y} . Rʻy = Sʻy : ≡ . R = S` -/
def b71_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {T : Sym V (.rel k l)}
    (hT : QThm S (symGiven T)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (iff (symAll fun (y : Sym V l) => imp
        (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ T) fun β => y ∈ₖ α ∪ₖ β)
        (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v)) (R =ₖ T)))

/- *71·351  `⊢ :: R ∈ Cls → 1 . ⊃ :. x ∈ DʻR ∪ DʻS . ⊃_{x} . R̆ʻx = S̆ʻx : ≡ . R = S` -/
def b71_351 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {T : Sym V (.rel k l)}
    (hT : QThm S (symGiven T)),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (iff (symAll fun (x : Sym V k) => imp
        (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ T) fun β => x ∈ₖ α ∪ₖ β)
        (symDesc (R̆ₖ ʻₖ x) fun u => symDesc (T̆ₖ ʻₖ x) fun v => u =ₖ v)) (R =ₖ T)))

/- *71·352  `⊢ :: R ∈ 1 → 1 . ⊃ :. y ∈ ᗡʻR ∪ ᗡʻS . ⊃_{y} . Rʻy = Sʻy : ≡ : R = S : ≡ : x ∈ DʻR ∪ DʻS . ⊃_{x} . R̆ʻx = S̆ʻx` -/
def b71_352 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {T : Sym V (.rel k l)}
    (hT : QThm S (symGiven T)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (QF.and
        (iff (symAll fun (y : Sym V l) => imp
          (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ T) fun β => y ∈ₖ α ∪ₖ β)
          (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v)) (R =ₖ T))
        (iff (R =ₖ T)
          (symAll fun (x : Sym V k) => imp
            (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ T) fun β => x ∈ₖ α ∪ₖ β)
            (symDesc (R̆ₖ ʻₖ x) fun u => symDesc (T̆ₖ ʻₖ x) fun v => u =ₖ v)))))

/- *71·36  `⊢ :. R ∈ 1 → Cls . ⊃ : x = Rʻy . ≡ . xRy` -/
def b71_36 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (iff (symDesc (R ʻₖ y) fun w => x =ₖ w) (symHolds x R y)))

/- *71·361  `⊢ :. R ∈ Cls → 1 . ⊃ : y = R̆ʻx . ≡ . xRy` -/
def b71_361 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (iff (symDesc (R̆ₖ ʻₖ x) fun w => y =ₖ w) (symHolds x R y)))

/- *71·362  `⊢ :. R ∈ 1 → 1 . ⊃ : x = Rʻy . ≡ . xRy . ≡ . y = R̆ʻx` -/
def b71_362 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (QF.and (iff (symDesc (R ʻₖ y) fun w => x =ₖ w) (symHolds x R y))
        (iff (symHolds x R y) (symDesc (R̆ₖ ʻₖ x) fun w => y =ₖ w))))

/- *71·37  `⊢ :. R ∈ 1 → Cls . ⊃ : y ∈ R̆ʻʻα . ≡ . Rʻy ∈ α` -/
def b71_37 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (α : Sym V (.cls k)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (iff (y ∈ₖ R̆ₖ ʻʻₖ α) (symDesc (R ʻₖ y) fun w => w ∈ₖ α)))

/- *71·371  `⊢ :. R ∈ Cls → 1 . ⊃ : x ∈ Rʻʻα . ≡ . R̆ʻx ∈ α` -/
def b71_371 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (α : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (iff (x ∈ₖ R ʻʻₖ α) (symDesc (R̆ₖ ʻₖ x) fun w => w ∈ₖ α)))

/- *71·38  `⊢ : R ∈ 1 → Cls . ⊃ . R̆ʻʻ(α − β) = R̆ʻʻα − R̆ʻʻβ` -/
def b71_38 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α β : Sym V (.cls k)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (R̆ₖ ʻʻₖ (α −ₖ β) =ₖ (R̆ₖ ʻʻₖ α) −ₖ (R̆ₖ ʻʻₖ β)))

/- *71·381  `⊢ : R ∈ Cls → 1 . ⊃ . Rʻʻ(α − β) = Rʻʻα − Rʻʻβ` -/
def b71_381 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α β : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (R ʻʻₖ (α −ₖ β) =ₖ (R ʻʻₖ α) −ₖ (R ʻʻₖ β)))

/- *71·4  `⊢ : R ∈ 1 → Cls . ⊃ . Rʻʻβ = x̂{(∃y) . y ∈ β . x = Rʻy}` -/
def b71_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (imp
      (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (R ʻʻₖ β =ₖ fun x => symEx fun (y : Sym V l) => QF.and (y ∈ₖ β) (symDesc (R ʻₖ y) fun w => x =ₖ w)))

/- *71·401  `⊢ : R ∈ Cls → 1 . ⊃ . R̆ʻʻβ = ŷ{(∃x) . x ∈ β . y = R̆ʻx}` -/
def b71_401 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)),
    QThm S (imp
      (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (R̆ₖ ʻʻₖ β =ₖ fun y => symEx fun (x : Sym V k) => QF.and (x ∈ₖ β) (symDesc (R̆ₖ ʻₖ x) fun w => y =ₖ w)))

/- *71·41  `⊢ : R ∈ 1 → Cls . ⊃ . DʻR = x̂{(∃y) . x = Rʻy}` -/
def b71_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (symDesc (𝐃ₖ ʻₖ R) fun ρ => ρ =ₖ fun x => symEx fun (y : Sym V l) => symDesc (R ʻₖ y) fun w => x =ₖ w))

/- *71·411  `⊢ : R ∈ Cls → 1 . ⊃ . ᗡʻR = ŷ{(∃x) . y = R̆ʻx}` -/
def b71_411 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (symDesc (ᗡₖ ʻₖ R) fun ρ => ρ =ₖ fun y => symEx fun (x : Sym V k) => symDesc (R̆ₖ ʻₖ x) fun w => y =ₖ w))

/- *71·42  `⊢ :: R ∈ 1 → Cls . β ⊂ ᗡʻR . ⊃ :. Rʻʻβ ⊂ α . ≡ : y ∈ β . ⊃_{y} . Rʻy ∈ α` -/
def b71_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun ρ => β ⊂ₖ ρ))
      (iff (R ʻʻₖ β ⊂ₖ α) (symAll fun (y : Sym V l) => imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun w => w ∈ₖ α))))

/- *71·421  `⊢ :: R ∈ Cls → 1 . α ⊂ DʻR . ⊃ :. R̆ʻʻα ⊂ β . ≡ : x ∈ α . ⊃_{x} . R̆ʻx ∈ β` -/
def b71_421 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun ρ => α ⊂ₖ ρ))
      (iff (R̆ₖ ʻʻₖ α ⊂ₖ β) (symAll fun (x : Sym V k) => imp (x ∈ₖ α) (symDesc (R̆ₖ ʻₖ x) fun w => w ∈ₖ β))))

/- *71·43  `⊢ : R ∈ 1 → Cls . y ∈ α ∩ ᗡʻR . ⊃ . Rʻy ∈ Rʻʻα` -/
def b71_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (α : Sym V (.cls l)),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ α ∩ₖ ρ))
      (symDesc (R ʻₖ y) fun w => w ∈ₖ R ʻʻₖ α))

/- *71·431  `⊢ : R ∈ Cls → 1 . x ∈ α ∩ DʻR . ⊃ . R̆ʻx ∈ R̆ʻʻα` -/
def b71_431 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (α : Sym V (.cls k)),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun ρ => x ∈ₖ α ∩ₖ ρ))
      (symDesc (R̆ₖ ʻₖ x) fun w => w ∈ₖ R̆ₖ ʻʻₖ α))

/- *71·44  `⊢ :: R ∈ 1 → Cls . α ⊂ ᗡʻR . ⊃ :. x ∈ Rʻʻα . ⊃_{x} . ψx : ≡ : y ∈ α . ⊃_{y} . ψ(Rʻy)` -/
def b71_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) {ψ : Sym V k → QF V}
    (hψ : Kind.Ext S (Arg.el k) ψ),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun ρ => α ⊂ₖ ρ))
      (iff (symAll fun (x : Sym V k) => imp (x ∈ₖ R ʻʻₖ α) (ψ x))
        (symAll fun (y : Sym V l) => imp (y ∈ₖ α) (symDesc (R ʻₖ y) ψ))))

/- *71·441  `⊢ :: R ∈ Cls → 1 . α ⊂ DʻR . ⊃ :. y ∈ R̆ʻʻα . ⊃_{y} . ψy : ≡ : x ∈ α . ⊃_{x} . ψ(R̆ʻx)` -/
def b71_441 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) {ψ : Sym V l → QF V}
    (hψ : Kind.Ext S (Arg.el l) ψ),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun ρ => α ⊂ₖ ρ))
      (iff (symAll fun (y : Sym V l) => imp (y ∈ₖ R̆ₖ ʻʻₖ α) (ψ y))
        (symAll fun (x : Sym V k) => imp (x ∈ₖ α) (symDesc (R̆ₖ ʻₖ x) ψ))))

/- *71·45  `⊢ :. R ∈ 1 → Cls . ⊃ : (∃x) . x ∈ Rʻʻα . ψx . ≡ . (∃y) . y ∈ α . ψ(Rʻy)` -/
def b71_45 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (ψ : Sym V k → QF V),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (iff (symEx fun (x : Sym V k) => QF.and (x ∈ₖ R ʻʻₖ α) (ψ x))
        (symEx fun (y : Sym V l) => QF.and (y ∈ₖ α) (symDesc (R ʻₖ y) ψ))))

/- *71·451  `⊢ :. R ∈ Cls → 1 . ⊃ : (∃y) . y ∈ R̆ʻʻα . ψy . ≡ . (∃x) . x ∈ α . ψ(R̆ʻx)` -/
def b71_451 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (ψ : Sym V l → QF V),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (iff (symEx fun (y : Sym V l) => QF.and (y ∈ₖ R̆ₖ ʻʻₖ α) (ψ y))
        (symEx fun (x : Sym V k) => QF.and (x ∈ₖ α) (symDesc (R̆ₖ ʻₖ x) ψ))))

/- *71·46  `⊢ : R ∈ 1 → Cls . α ⊂ Rʻʻβ . ⊃ . α = Rʻʻ(R̆ʻʻα ∩ β)` -/
def b71_46 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)}
    (hα : QThm S (symGiven α)) (β : Sym V (.cls l)),
    QThm S (imp (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (α ⊂ₖ R ʻʻₖ β)) (α =ₖ R ʻʻₖ (R̆ₖ ʻʻₖ α ∩ₖ β)))

/- *71·461  `⊢ : R ∈ Cls → 1 . β ⊂ R̆ʻʻα . ⊃ . β = R̆ʻʻ(Rʻʻβ ∩ α)` -/
def b71_461 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) {β : Sym V (.cls l)}
    (hβ : QThm S (symGiven β)),
    QThm S (imp (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (β ⊂ₖ R̆ₖ ʻʻₖ α)) (β =ₖ R̆ₖ ʻʻₖ (R ʻʻₖ β ∩ₖ α)))

/- *71·47  `⊢ :. R ∈ 1 → Cls . ⊃ : α ⊂ Rʻʻβ . ≡ . (∃γ) . γ ⊂ β . α = Rʻʻγ` -/
def b71_47 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)}
    (hα : QThm S (symGiven α)) (β : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (iff (α ⊂ₖ R ʻʻₖ β) (symEx fun (γ : Sym V (.cls l)) => QF.and (γ ⊂ₖ β) (α =ₖ R ʻʻₖ γ))))

/- *71·471  `⊢ :. R ∈ Cls → 1 . ⊃ : β ⊂ R̆ʻʻα . ≡ . (∃γ) . γ ⊂ α . β = R̆ʻʻγ` -/
def b71_471 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) {β : Sym V (.cls l)}
    (hβ : QThm S (symGiven β)),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (iff (β ⊂ₖ R̆ₖ ʻʻₖ α) (symEx fun (γ : Sym V (.cls k)) => QF.and (γ ⊂ₖ α) (β =ₖ R̆ₖ ʻʻₖ γ))))

/- *71·48  `⊢ : R ∈ 1 → Cls . ⊃ . DʻR_∈ = ClʻDʻR` -/
def b71_48 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (symDesc (𝐃ₖ ʻₖ (symEps R)) fun κ => symDesc (symFnVia 𝐂𝐥ₖ (fun ρ => ρ) (𝐃ₖ ʻₖ R)) fun μ => κ =ₖ μ))

/- *71·481  `⊢ : R ∈ Cls → 1 . ⊃ . Dʻ(R̆)_∈ = ClʻᗡʻR` -/
def b71_481 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (symDesc (𝐃ₖ ʻₖ (symEps R̆ₖ)) fun κ => symDesc (symFnVia 𝐂𝐥ₖ (fun ρ => ρ) (ᗡₖ ʻₖ R)) fun μ => κ =ₖ μ))

/- *71·49  `⊢ : R ∈ 1 → Cls . α ⊂ ᗡʻR . ⊃ . RʻʻʻClʻα = ClʻRʻʻα . RʻʻʻCl exʻα = Cl exʻRʻʻα` -/
def b71_49 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls l)}
    (hα : QThm S (symGiven α)),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun ρ => α ⊂ₖ ρ))
      (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥ₖ ʻₖ (R ʻʻₖ α)) fun μ => R ʻʻʻₖ κ =ₖ μ)
        (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ (R ʻʻₖ α)) fun μ => R ʻʻʻₖ κ =ₖ μ)))

/- *71·491  `⊢ : R ∈ Cls → 1 . α ⊂ DʻR . ⊃ . R̆ʻʻʻClʻα = ClʻR̆ʻʻα . R̆ʻʻʻCl exʻα = Cl exʻR̆ʻʻα` -/
def b71_491 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)}
    (hα : QThm S (symGiven α)),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun ρ => α ⊂ₖ ρ))
      (QF.and (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥ₖ ʻₖ (R̆ₖ ʻʻₖ α)) fun μ => R̆ₖ ʻʻʻₖ κ =ₖ μ)
        (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ (R̆ₖ ʻʻₖ α)) fun μ => R̆ₖ ʻʻʻₖ κ =ₖ μ)))

/- *71·5  `⊢ :. R ∈ 1 → Cls . ⊃ : xRy . ≡ . x = ῐʻR⃗ʻy` -/
def b71_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (iff (symHolds x R y) (symDesc (symFnVia ιₖ̆ₖ (fun σ => σ) (R⃗ₖ ʻₖ y)) fun w => x =ₖ w)))

/- *71·501  `⊢ :. R ∈ Cls → 1 . ⊃ : xRy . ≡ . y = ῐʻR⃖ʻx` -/
def b71_501 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (iff (symHolds x R y) (symDesc (symFnVia ιₖ̆ₖ (fun σ => σ) (R⃖ₖ ʻₖ x)) fun w => y =ₖ w)))

/- *71·51  `⊢ : R ∈ 1 → Cls . y ∈ ᗡʻR . ⊃ . Rʻy = ῐʻR⃗ʻy` -/
def b71_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ ρ))
      (symDesc (R ʻₖ y) fun u => symDesc (symFnVia ιₖ̆ₖ (fun σ => σ) (R⃗ₖ ʻₖ y)) fun v => u =ₖ v))

/- *71·511  `⊢ : R ∈ Cls → 1 . x ∈ DʻR . ⊃ . R̆ʻx = ῐʻR⃖ʻx` -/
def b71_511 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun ρ => x ∈ₖ ρ))
      (symDesc (R̆ₖ ʻₖ x) fun u => symDesc (symFnVia ιₖ̆ₖ (fun σ => σ) (R⃖ₖ ʻₖ x)) fun v => u =ₖ v))

/- *71·52  `⊢ : R ∈ 1 → Cls . ⊃ . Rʻʻα = ῐʻʻR⃗ʻʻα` -/
def b71_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (R ʻʻₖ α =ₖ ιₖ̆ₖ ʻʻₖ (R⃗ₖ ʻʻₖ α)))

/- *71·521  `⊢ : R ∈ Cls → 1 . ⊃ . R̆ʻʻα = ῐʻʻR⃖ʻʻα` -/
def b71_521 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (R̆ₖ ʻʻₖ α =ₖ ιₖ̆ₖ ʻʻₖ (R⃖ₖ ʻʻₖ α)))

/- *71·53  `⊢ : R ∈ 1 → Cls . R̆ʻx = R̆ʻy . ⊃ . x = y` -/
def b71_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x y : Sym V k),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symDesc (R̆ₖ ʻₖ x) fun u => symDesc (R̆ₖ ʻₖ y) fun v => u =ₖ v))
      (x =ₖ y))

/- *71·531  `⊢ : R ∈ Cls → 1 . Rʻy = Rʻz . ⊃ . y = z` -/
def b71_531 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y z : Sym V l),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ) (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v))
      (y =ₖ z))

/- *71·532  `⊢ :. R ∈ 1 → 1 . ⊃ : Rʻy = Rʻz . ⊃ . y = z : R̆ʻx = R̆ʻy . ⊃ . x = y` -/
def b71_532 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x y z : Sym V k),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
      (QF.and (imp (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z))
        (imp (symDesc (R̆ₖ ʻₖ x) fun u => symDesc (R̆ₖ ʻₖ y) fun v => u =ₖ v) (x =ₖ y))))

/- *71·54  `⊢ :: R ∈ 1 → Cls . ⊃ :. R ∈ 1 → 1 . ≡ : Rʻy = Rʻz . ⊃_{y,z} . y = z` -/
def b71_54 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (iff (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
        (symAll fun (y : Sym V l) =>
          symAll fun (z : Sym V l) =>
            imp (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z))))

/- *71·55  `⊢ :: R ∈ 1 → Cls . ⊃ :. R ↾ β ∈ 1 → 1 . ≡ : y,z ∈ β . Rʻy = Rʻz . ⊃_{y,z} . y = z` -/
def b71_55 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (iff (R ↾ₖ β ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ)
        (symAll fun (y : Sym V l) =>
          symAll fun (z : Sym V l) =>
            imp (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β))
              (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v)) (y =ₖ z))))

/- *71·56  `⊢ :. R ∈ 1 → 1 . y ∈ ᗡʻR . ⊃ : Rʻy = Rʻz . ≡ . y = z` -/
def b71_56 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y z : Sym V l),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ ρ))
      (iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z)))

/- *71·561  `⊢ :. R ∈ 1 → 1 . x ∈ DʻR . ⊃ : R̆ʻx = R̆ʻy . ≡ . x = y` -/
def b71_561 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x y : Sym V k),
    QThm S (imp
      (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun ρ => x ∈ₖ ρ))
      (iff (symDesc (R̆ₖ ʻₖ x) fun u => symDesc (R̆ₖ ʻₖ y) fun v => u =ₖ v) (x =ₖ y)))

/- *71·57  `⊢ :. Rʻy = Rʻz . ≡_{y,z} . y = z : ≡ : R ∈ 1 → 1 : (y) . E!Rʻy` -/
def b71_57 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff
      (symAll fun (y : Sym V l) =>
        symAll fun (z : Sym V l) => iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z))
      (QF.and (R ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (symAll fun (y : Sym V l) => symE (R ʻₖ y))))

/- *71·571  `⊢ :. y ∈ β . ⊃_{y} . E!Rʻy : ≡ . R ↾ β ∈ 1 → Cls . β ⊂ ᗡʻR` -/
def b71_571 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (β : Sym V (.cls l)),
    QThm S (iff
      (symAll fun (y : Sym V l) => imp (y ∈ₖ β) (symE (R ʻₖ y)))
      (QF.and (R ↾ₖ β ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun ρ => β ⊂ₖ ρ)))

/- *71·572  `⊢ :. y ∈ β ∩ ᗡʻR . ⊃_{y} . E!Rʻy : ≡ . R ↾ β ∈ 1 → Cls` -/
def b71_572 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (iff
      (symAll fun (y : Sym V l) => imp (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ β ∩ₖ ρ) (symE (R ʻₖ y)))
      (R ↾ₖ β ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ))

/- *71·58  `⊢ :: y,z ∈ β . ⊃_{y,z} : Rʻy = Rʻz . ≡ . y = z :. ⊃ . R ↾ β ∈ 1 → 1 . β ⊂ ᗡʻR` -/
def b71_58 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (β : Sym V (.cls l)),
    QThm S (imp
      (symAll fun (y : Sym V l) => symAll fun (z : Sym V l) => imp (QF.and (y ∈ₖ β) (z ∈ₖ β))
        (iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z)))
      (QF.and (R ↾ₖ β ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun ρ => β ⊂ₖ ρ)))

/- *71·59  `⊢ :: y,z ∈ β . ⊃_{y,z} : Rʻy = Rʻz . ≡ . y = z :. ≡ . R ↾ β ∈ 1 → 1 . β ⊂ ᗡʻR` -/
def b71_59 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (β : Sym V (.cls l)),
    QThm S (iff
      (symAll fun (y : Sym V l) => symAll fun (z : Sym V l) => imp (QF.and (y ∈ₖ β) (z ∈ₖ β))
        (iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z)))
      (QF.and (R ↾ₖ β ∈ₖ b70Arrow 𝟏ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun ρ => β ⊂ₖ ρ)))

/- *71·6  `⊢ : R ∈ 1 → Cls . ⊃ . R = ṡʻP̂{(∃y) . y ∈ ᗡʻR . P = (Rʻy) ↓ y}` -/
def b71_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp
      (R ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (R =ₖ ṡʻ(fun (P : Sym V (.rel k l)) => symEx fun (y : Sym V l) => QF.and (symDesc (ᗡₖ ʻₖ R) fun ρ => y ∈ₖ ρ)
        (symCoupleOf (symFnVia ιₖ (fun u => u) (R ʻₖ y)) (ιₖ ʻₖ y) fun Q => P =ₖ Q))))

/- *71·61  `⊢ : T ∈ 1 → Cls . ⊃ . QʻʻʻT⃗ʻʻ(ᗡʻT ∩ α) = Q⃗ʻʻTʻʻα` -/
def b71_61 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (Q : Sym V (.rel k l)) (T : Sym V (.rel l m)) (α : Sym V (.cls m)),
    QThm S (imp (T ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (symDesc (ᗡₖ ʻₖ T) fun ρ => Q ʻʻʻₖ (T⃗ₖ ʻʻₖ (ρ ∩ₖ α)) =ₖ Q⃗ₖ ʻʻₖ (T ʻʻₖ α)))

/- *71·611  `⊢ : T ∈ Cls → 1 . ⊃ . QʻʻʻT⃖ʻʻ(DʻT ∩ α) = Q⃗ʻʻT̆ʻʻα` -/
def b71_611 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (Q : Sym V (.rel k l)) (T : Sym V (.rel m l))
    (α : Sym V (.cls m)),
    QThm S (imp (T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (symDesc (𝐃ₖ ʻₖ T) fun ρ => Q ʻʻʻₖ (T⃖ₖ ʻʻₖ (ρ ∩ₖ α)) =ₖ Q⃗ₖ ʻʻₖ (T̆ₖ ʻʻₖ α)))

/- *71·612  `⊢ : T ∈ 1 → Cls . ⊃ . Q̆ʻʻʻT⃗ʻʻ(ᗡʻT ∩ α) = Q⃖ʻʻTʻʻα` -/
def b71_612 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (Q : Sym V (.rel l k)) (T : Sym V (.rel l m))
    (α : Sym V (.cls m)),
    QThm S (imp (T ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (symDesc (ᗡₖ ʻₖ T) fun ρ => Q̆ₖ ʻʻʻₖ (T⃗ₖ ʻʻₖ (ρ ∩ₖ α)) =ₖ Q⃖ₖ ʻʻₖ (T ʻʻₖ α)))

/- *71·613  `⊢ : T ∈ Cls → 1 . ⊃ . Q̆ʻʻʻT⃖ʻʻ(DʻT ∩ α) = Q⃖ʻʻT̆ʻʻα` -/
def b71_613 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (Q : Sym V (.rel l k)) (T : Sym V (.rel m l))
    (α : Sym V (.cls m)),
    QThm S (imp (T ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (symDesc (𝐃ₖ ʻₖ T) fun ρ => Q̆ₖ ʻʻʻₖ (T⃖ₖ ʻʻₖ (ρ ∩ₖ α)) =ₖ Q⃖ₖ ʻʻₖ (T̆ₖ ʻʻₖ α)))

/- *71·7  `⊢ :. Q ∈ 1 → Cls . ⊃ : xP ❘ Qz . ≡ . xP(Qʻz)` -/
def b71_7 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (x : Sym V k)
    (z : Sym V m),
    QThm S (imp (Q ∈ₖ b70Arrow 𝟏ₖ 𝐂𝐥𝐬ₖ)
      (iff (symHolds x (P ❘ₖ Q) z) (symDesc (Q ʻₖ z) fun y => symHolds x P y)))

/- *71·701  `⊢ :. Q ∈ Cls → 1 . ⊃ : xQ ❘ Pz . ≡ . (Q̆ʻx)Pz` -/
def b71_701 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (Q : Sym V (.rel k l)) (P : Sym V (.rel l m)) (x : Sym V k)
    (z : Sym V m),
    QThm S (imp (Q ∈ₖ b70Arrow 𝐂𝐥𝐬ₖ 𝟏ₖ)
      (iff (symHolds x (Q ❘ₖ P) z) (symDesc (Q̆ₖ ʻₖ x) fun y => symHolds y P z)))

end PM

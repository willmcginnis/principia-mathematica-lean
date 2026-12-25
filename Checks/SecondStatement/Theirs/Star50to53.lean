import PM.KindUnits
/- ✱50 to ✱53: PM's propositions as another AI model put them in Lean, not of the maker of the one that wrote the library.
README.md in this folder says from what it worked, what of ours it saw, and what was changed in its text. The numbered propositions
are definitions of propositions here. Their proofs are not supplied. -/

/- Independent statements from PM, vol. I (1910), pp. 345–375. See 50b.txt for readings. -/
namespace PM
open QF
open Arg (Sym)

variable {V : Ty → Type} {k l m : Arg}

/- ## ✱50 -/

/- ✱50·01 `I = x̂ŷ(x = y) Df` -/
@[reducible] def bId : Sym V (.rel k k) := fun x y => x =ₖ y

/- ✱50·02 `J = ∸I Df` -/
@[reducible] def bDiv : Sym V (.rel k k) := ∸ₖbId

/- ✱50·1 `⊢ : x I y . ≡ . x = y` -/
def b50_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (y : Sym V k),
    QThm S (iff (symHolds x bId y) (x =ₖ y))

/- ✱50·11 `⊢ : x J y . ≡ . x ≠ y` -/
def b50_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)),
    QThm S (iff (symHolds x bDiv y) (x ≠ₖ y))

/- ✱50·12 `⊢ . J = x̂ŷ(x ≠ y)` -/
def b50_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((bDiv (k := k)) =ₖ fun x y => x ≠ₖ y)

/- ✱50·13 `⊢ . ∃̇!I` -/
def b50_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : V k.ty),
    QThm S (∃̇!ₖ (bId (k := k)))

/- ✱50·14 `⊢ . Iʻy = y` -/
def b50_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {y : Sym V k} (hy : QThm S (symGiven y)),
    QThm S (symDesc (bId ʻₖ y) fun x => x =ₖ y)

/- ✱50·15 `⊢ . (y) . ∃!Iʻy` -/
def b50_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symAll fun (y : Sym V k) => symE (bId ʻₖ y))

/- ✱50·16 `⊢ . Iʻʻα = α` -/
def b50_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (bId ʻʻₖ α =ₖ α)

/- ✱50·17 `⊢ :. x ∈ α . ⊃_{x} . Rʻx = x : ⊃ . Rʻʻα = α` -/
def b50_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (imp (symAll fun x => imp (x ∈ₖ α) (symDesc (R ʻₖ x) fun y => y =ₖ x)) (R ʻʻₖ α =ₖ α))

/- ✱50·2 `⊢ . I = Ĭ` -/
def b50_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((bId (k := k)) =ₖ bId̆ₖ)

/- ✱50·21 `⊢ . J = J̆` -/
def b50_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((bDiv (k := k)) =ₖ bDiv̆ₖ)

/- ✱50·22 `⊢ : R ⪽ I . ≡ . R̆ ⪽ I` -/
def b50_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (iff (R ⪽ₖ bId) (R̆ₖ ⪽ₖ bId))

/- ✱50·23 `⊢ : R ⪽ J . ≡ . R̆ ⪽ J` -/
def b50_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (iff (R ⪽ₖ bDiv) (R̆ₖ ⪽ₖ bDiv))

/- ✱50·24 `⊢ : R ⪽ J . ≡ . (x)∼(x R x)` -/
def b50_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (iff (R ⪽ₖ bDiv) (symAll fun x => .neg (symHolds x R x)))

/- ✱50·3 `⊢ . (x) . x I x` -/
def b50_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symAll fun (x : Sym V k) => symHolds x bId x)

/- ✱50·31 `⊢ . DʻI = V . ᗡʻI = V` -/
def b50_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (QF.and (symDesc (𝐃ₖ ʻₖ (bId (k := k))) fun γ => γ =ₖ 𝐕ₖ)
      (symDesc (ᗡₖ ʻₖ (bId (k := k))) fun γ => γ =ₖ 𝐕ₖ))

/- ✱50·32 `⊢ . CʻI = V` -/
def b50_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (𝐂ₖ ʻₖ (bId (k := k))) fun γ => γ =ₖ 𝐕ₖ)

/- ✱50·33 `⊢ : ∃̇!J . ⊃ . DʻJ = V . ᗡʻJ = V . CʻJ = V` -/
def b50_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (imp (∃̇!ₖ (bDiv (k := k)))
      (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ (bDiv (k := k))) fun γ => γ =ₖ 𝐕ₖ)
        (symDesc (ᗡₖ ʻₖ (bDiv (k := k))) fun γ => γ =ₖ 𝐕ₖ))
        (symDesc (𝐂ₖ ʻₖ (bDiv (k := k))) fun γ => γ =ₖ 𝐕ₖ)))

/- ✱50·34 `⊢ . ∃̇!J ⥏ Cls` -/
def b50_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : V k.ty),
    QThm S (∃̇!ₖ (bDiv (k := .cls k) ⥏ₖ 𝐂𝐥𝐬ₖ))

/- ✱50·35 `⊢ . ∃̇!J ⥏ Rel` -/
def b50_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : V k.ty) (y : V l.ty),
    QThm S (∃̇!ₖ (bDiv (k := .rel k l) ⥏ₖ 𝐑𝐞𝐥ₖ))

/- ✱50·4 `⊢ . R | I = I | R = R` -/
def b50_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (QF.and (R ❘ₖ bId =ₖ bId ❘ₖ R) (bId ❘ₖ R =ₖ R))

/- ✱50·41 `⊢ : R | P̆ ⪽ J . ≡ . R̆ | P ⪽ J . ≡ . R ∩̇ P = Λ̇` -/
def b50_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k l)),
    QThm S (QF.and (iff (R ❘ₖ P̆ₖ ⪽ₖ bDiv) (R̆ₖ ❘ₖ P ⪽ₖ bDiv))
      (iff (R̆ₖ ❘ₖ P ⪽ₖ bDiv) (R ∩̇ₖ P =ₖ Λ̇ₖ)))

/- ✱50·42 `⊢ . I² = I` -/
def b50_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((bId (k := k)) ❘ₖ bId =ₖ bId)

/- ✱50·43 `⊢ : R² ⪽ J . ≡ . R ∩̇ )R̆ = Λ̇` -/
def b50_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (iff (R ❘ₖ R ⪽ₖ bDiv) (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ))

/- ✱50·44 `⊢ : ∃̇!(R ∩̇ I) . ⊃ . ∃̇!(R² ∩̇ I)` -/
def b50_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (imp (∃̇!ₖ (R ∩̇ₖ bId)) (∃̇!ₖ ((R ❘ₖ R) ∩̇ₖ bId)))

/- ✱50·45 `⊢ : R² ⪽ J . ⊃ . R ⪽ J` -/
def b50_45 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (imp (R ❘ₖ R ⪽ₖ bDiv) (R ⪽ₖ bDiv))

/- ✱50·46 `⊢ : R ∩̇ R̆ = Λ̇ . ⊃ . R ⪽ J` -/
def b50_46 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (imp (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ) (R ⪽ₖ bDiv))

/- ✱50·47 `⊢ :. R² ⪽ R . ⊃ : R ⪽ J . ≡ . R² ⪽ J . ≡ . R ∩̇ R̆ = Λ̇` -/
def b50_47 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (imp (R ❘ₖ R ⪽ₖ R)
      (QF.and (iff (R ⪽ₖ bDiv) (R ❘ₖ R ⪽ₖ bDiv)) (iff (R ❘ₖ R ⪽ₖ bDiv) (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ))))

/- ✱50·5 `⊢ . α ↿ I = I ↾ α = α ↿ I ↾ α` -/
def b50_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (QF.and (α ↿ₖ bId =ₖ bId ↾ₖ α) (bId ↾ₖ α =ₖ symLimBoth α bId α))

/- ✱50·51 `⊢ . Cnvʻ(α ↿ I) = α ↿ I` -/
def b50_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (α ↿ₖ bId)) fun P => P =ₖ α ↿ₖ bId)

/- ✱50·52 `⊢ . Dʻ(α ↿ I) = ᗡʻ(α ↿ I) = Cʻ(α ↿ I) = α` -/
def b50_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ (α ↿ₖ bId)) fun γ => symDesc (ᗡₖ ʻₖ (α ↿ₖ bId)) fun δ => γ =ₖ δ)
      (symDesc (ᗡₖ ʻₖ (α ↿ₖ bId)) fun γ => symDesc (𝐂ₖ ʻₖ (α ↿ₖ bId)) fun δ => γ =ₖ δ))
      (symDesc (𝐂ₖ ʻₖ (α ↿ₖ bId)) fun γ => γ =ₖ α))

/- ✱50·53 `⊢ . α ↿ I ↾ β = (α ∩ β) ↿ I = I ↾ (α ∩ β)` -/
def b50_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (QF.and (symLimBoth α bId β =ₖ (α ∩ₖ β) ↿ₖ bId) ((α ∩ₖ β) ↿ₖ bId =ₖ bId ↾ₖ (α ∩ₖ β)))

/- ✱50·54 `⊢ . (α ↿ I)² = α ↿ I` -/
def b50_54 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S ((α ↿ₖ bId) ❘ₖ (α ↿ₖ bId) =ₖ α ↿ₖ bId)

/- ✱50·55 `⊢ : α ∩ β = Λ . ≡ . α ↑ β ⪽ J` -/
def b50_55 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (iff (α ∩ₖ β =ₖ Λₖ) (α ⇡ₖ β ⪽ₖ bDiv))

/- ✱50·56 `⊢ : ∃!(α ∩ β) . ≡ . ∃̇!{(α ↑ β) ∩̇ I}` -/
def b50_56 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (iff (∃!ₖ (α ∩ₖ β)) (∃̇!ₖ ((α ⇡ₖ β) ∩̇ₖ bId)))

/- ✱50·57 `⊢ . I ∩̇ α ↿ R = I ∩̇ R ↾ α = I ∩̇ α ↿ R ↾ α` -/
def b50_57 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k k)),
    QThm S (QF.and (bId ∩̇ₖ (α ↿ₖ R) =ₖ bId ∩̇ₖ (R ↾ₖ α))
      (bId ∩̇ₖ (R ↾ₖ α) =ₖ bId ∩̇ₖ symLimBoth α R α))

/- ✱50·58 `⊢ : α ↿ R ⪽ J . ≡ . R ↾ α ⪽ J . ≡ . α ↿ R ↾ α ⪽ J` -/
def b50_58 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k k)),
    QThm S (QF.and (iff (α ↿ₖ R ⪽ₖ bDiv) (R ↾ₖ α ⪽ₖ bDiv))
      (iff (R ↾ₖ α ⪽ₖ bDiv) (symLimBoth α R α ⪽ₖ bDiv)))

/- ✱50·59 `⊢ . (I ↾ α)ʻʻβ = α ∩ β` -/
def b50_59 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S ((bId ↾ₖ α) ʻʻₖ β =ₖ α ∩ₖ β)

/- ✱50·6 `⊢ . R | (I ↾ α) = R ↾ α` -/
def b50_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S (R ❘ₖ (bId ↾ₖ α) =ₖ R ↾ₖ α)

/- ✱50·61 `⊢ . I ↾ α | R = α ↿ R` -/
def b50_61 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S ((bId ↾ₖ α) ❘ₖ R =ₖ α ↿ₖ R)

/- ✱50·62 `⊢ : ᗡʻR ⊂ α . ⊃ . R | (I ↾ α) = R` -/
def b50_62 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun γ => γ ⊂ₖ α) (R ❘ₖ (bId ↾ₖ α) =ₖ R))

/- ✱50·63 `⊢ : DʻR ⊂ α . ⊃ . I ↾ α | R = R` -/
def b50_63 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun γ => γ ⊂ₖ α) ((bId ↾ₖ α) ❘ₖ R =ₖ R))

/- ✱50·64 `⊢ . R | (I ↾ ᗡʻR) = R | (I ↾ CʻR) = R` -/
def b50_64 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (𝐂ₖ ʻₖ R) fun δ => R ❘ₖ (bId ↾ₖ γ) =ₖ R ❘ₖ (bId ↾ₖ δ))
      (symDesc (𝐂ₖ ʻₖ R) fun γ => R ❘ₖ (bId ↾ₖ γ) =ₖ R))

/- ✱50·65 `⊢ . I ↾ (DʻR) | R = I ↾ (CʻR) | R = R` -/
def b50_65 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐂ₖ ʻₖ R) fun δ => (bId ↾ₖ γ) ❘ₖ R =ₖ (bId ↾ₖ δ) ❘ₖ R)
      (symDesc (𝐂ₖ ʻₖ R) fun γ => (bId ↾ₖ γ) ❘ₖ R =ₖ R))

/- ✱50·7 `⊢ : ᗡʻR ⊂ α . ⊃ . R | ʻI ↾ α = R` -/
def b50_7 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun γ => γ ⊂ₖ α)
      (symDesc (symProdL R ʻₖ (bId ↾ₖ α)) fun P => P =ₖ R))

/- ✱50·71 `⊢ : DʻR ⊂ α . ⊃ . | RʻI ↾ α = R` -/
def b50_71 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun γ => γ ⊂ₖ α)
      (symDesc (symProdR R ʻₖ (bId ↾ₖ α)) fun P => P =ₖ R))

/- ✱50·72 `⊢ . R ‖ ʻ(I ↾ CʻR) = | Rʻ(I ↾ CʻR) = R` -/
def b50_72 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)),
    QThm S (QF.and (symDesc (symFnVia (symProdL (m := k) R) (fun γ => bId ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun P =>
      symDesc (symFnVia (symProdR (k := k) R) (fun γ => bId ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun Q => P =ₖ Q)
      (symDesc (symFnVia (symProdR (k := k) R) (fun γ => bId ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun P => P =ₖ R))

/- ✱50·73 `⊢ . R ‖ ʻI = | RʻI = R` -/
def b50_73 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (QF.and (symDesc (symProdL (m := l) R ʻₖ bId) fun P =>
      symDesc (symProdR (k := k) R ʻₖ bId) fun Q => P =ₖ Q)
      (symDesc (symProdR (k := k) R ʻₖ bId) fun P => P =ₖ R))

/- ✱50·74 `⊢ . R ‖ I = R |` -/
def b50_74 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (R ‖ₖ (bId (k := m)) =ₖ symProdL R)

/- ✱50·75 `⊢ . I ‖ R = | R` -/
def b50_75 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S ((bId (k := m)) ‖ₖ R =ₖ symProdR R)

/- ✱50·76 `⊢ : P | = R | . ≡ . P = R` -/
def b50_76 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (z : V m.ty),
    QThm S (iff (symProdL (m := m) P =ₖ symProdL R) (P =ₖ R))

/- ✱50·761 `⊢ : | P = | R . ≡ . P = R` -/
def b50_761 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (z : V m.ty),
    QThm S (iff (symProdR (k := m) P =ₖ symProdR R) (P =ₖ R))

/- ## ✱51 -/

/- ✱51·01 `ι = I⃗ Df` -/
@[reducible] def bIota : Sym V (.rel (.cls k) k) := symReferents bId

/- ✱51·1 `⊢ : α ι x . ≡ . α = ŷ(y = x)` -/
def b51_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (iff (symHolds α bIota x) (α =ₖ fun y => y =ₖ x))

/- ✱51·11 `⊢ . ιʻx = ŷ(y = x)` -/
def b51_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (bIota ʻₖ x) fun σ => σ =ₖ fun y => y =ₖ x)

/- ✱51·12 `⊢ . _E!ιʻx` -/
def b51_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symE (bIota ʻₖ x))

/- ✱51·13 `⊢ : α = ιʻx . ≡ . α = ŷ(y = x)` -/
def b51_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (iff (symDesc (bIota ʻₖ x) fun σ => α =ₖ σ) (α =ₖ fun y => y =ₖ x))

/- ✱51·131 `⊢ : α ι x . ≡ . α = ιʻx` -/
def b51_131 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k),
    QThm S (iff (symHolds α bIota x) (symDesc (bIota ʻₖ x) fun σ => α =ₖ σ))

/- ✱51·14 `⊢ :. α = ιʻx . ≡ : y ∈ α . ≡_{y} . y = x` -/
def b51_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (iff (symDesc (bIota ʻₖ x) fun σ => α =ₖ σ) (symAll fun y => iff (y ∈ₖ α) (y =ₖ x)))

/- ✱51·141 `⊢ :. α = ιʻx . ≡ : ∃!α : y ∈ α . ⊃_{y} . y = x : ≡ : x ∈ α : y ∈ α . ⊃_{y} . y = x` -/
def b51_141 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k),
    QThm S (QF.and (iff (symDesc (bIota ʻₖ x) fun σ => α =ₖ σ)
      (QF.and (∃!ₖ α) (symAll fun y => imp (y ∈ₖ α) (y =ₖ x))))
      (iff (QF.and (∃!ₖ α) (symAll fun y => imp (y ∈ₖ α) (y =ₖ x)))
        (QF.and (x ∈ₖ α) (symAll fun y => imp (y ∈ₖ α) (y =ₖ x)))))

/- ✱51·15 `⊢ : y ∈ ιʻx . ≡ . y = x` -/
def b51_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (y : Sym V k) (x : Sym V k),
    QThm S (iff (symDesc (bIota ʻₖ x) fun σ => y ∈ₖ σ) (y =ₖ x))

/- ✱51·16 `⊢ . x ∈ ιʻx` -/
def b51_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (bIota ʻₖ x) fun σ => x ∈ₖ σ)

/- ✱51.161 `⊢ . ∃!ιʻx` -/
def b51_161 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (bIota ʻₖ x) fun σ => ∃!ₖ σ)

/- ✱51·17 `⊢ . ᗡʻι = V` -/
def b51_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (ᗡₖ ʻₖ (bIota (k := k))) fun γ => γ =ₖ 𝐕ₖ)

/- ✱51·2 `⊢ : x ∈ α . ≡ . ιʻx ⊃ α` -/
def b51_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)),
    QThm S (iff (x ∈ₖ α) (symDesc (bIota ʻₖ x) fun σ => σ ⊂ₖ α))

/- ✱51·21 `⊢ . x∼∈ α-ιʻx` -/
def b51_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)),
    QThm S (symDesc (bIota ʻₖ x) fun σ => x ∼∈ₖ α −ₖ σ)

/- ✱51·211 `⊢ : x∼∈ α . ≡ . ιʻx ∩ α = Λ` -/
def b51_211 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)),
    QThm S (iff (x ∼∈ₖ α) (symDesc (bIota ʻₖ x) fun σ => σ ∩ₖ α =ₖ Λₖ))

/- ✱51·22 `⊢ : α ∩ ιʻx = Λ . α ∪ ιʻx = β . ≡ . x ∈ β . α = β-ιʻx` -/
def b51_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (x : Sym V k)
    (β : Sym V (.cls k)),
    QThm S (iff (QF.and (symDesc (bIota ʻₖ x) fun σ => α ∩ₖ σ =ₖ Λₖ) (symDesc (bIota ʻₖ x) fun σ => α ∪ₖ σ =ₖ β))
      (QF.and (x ∈ₖ β) (symDesc (bIota ʻₖ x) fun σ => α =ₖ β −ₖ σ)))

/- ✱51·221 `⊢ : x ∈ α . ≡ . (α-ιʻx) ∪ ιʻx = α` -/
def b51_221 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)),
    QThm S (iff (x ∈ₖ α)
      (symDesc (bIota ʻₖ x) fun σ => symDesc (bIota ʻₖ x) fun τ => (α −ₖ σ) ∪ₖ τ =ₖ α))

/- ✱51·222 `⊢ : x∼∈ α . ≡ . α-ιʻx = α` -/
def b51_222 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (iff (x ∼∈ₖ α) (symDesc (bIota ʻₖ x) fun σ => α −ₖ σ =ₖ α))

/- ✱51·23 `⊢ : ιʻx = ιʻy . ≡ . y ∈ ιʻx . ≡ . x ∈ ιʻy . ≡ . x = y` -/
def b51_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (y : Sym V k),
    QThm S (QF.and (QF.and (iff (symDesc (bIota ʻₖ x) fun σ => symDesc (bIota ʻₖ y) fun τ => σ =ₖ τ)
      (symDesc (bIota ʻₖ x) fun σ => y ∈ₖ σ))
      (iff (symDesc (bIota ʻₖ x) fun σ => y ∈ₖ σ) (symDesc (bIota ʻₖ y) fun σ => x ∈ₖ σ)))
      (iff (symDesc (bIota ʻₖ y) fun σ => x ∈ₖ σ) (x =ₖ y)))

/- ✱51·231 `⊢ : ιʻx ∩ ιʻy = Λ . ≡ . x ≠ y` -/
def b51_231 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)),
    QThm S (iff (symDesc (bIota ʻₖ x) fun σ => symDesc (bIota ʻₖ y) fun τ => σ ∩ₖ τ =ₖ Λₖ) (x ≠ₖ y))

/- ✱51·232 `⊢ :. z ∈ (ιʻx ∪ ιʻy) . ≡ : z = x . ∨ . z = y` -/
def b51_232 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (z : Sym V k) {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)),
    QThm S (iff (symDesc (bIota ʻₖ x) fun σ => symDesc (bIota ʻₖ y) fun τ => z ∈ₖ σ ∪ₖ τ)
      (.or (z =ₖ x) (z =ₖ y)))

/- ✱51·233 `⊢ :: α = ιʻx ∪ ιʻy . ⊃ :. (z) :. z ∈ α . ≡ : z = x . ∨ . z = y` -/
def b51_233 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) (y : Sym V k),
    QThm S (imp (symDesc (bIota ʻₖ x) fun σ => symDesc (bIota ʻₖ y) fun τ => α =ₖ σ ∪ₖ τ)
      (symAll fun z => iff (z ∈ₖ α) (.or (z =ₖ x) (z =ₖ y))))

/- ✱51·234 `⊢ :: α = ιʻx ∪ ιʻy . ⊃ :. z ∈ α . ⊃_{z} . φz : ≡ . φx . φy` -/
def b51_234 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) (y : Sym V k) (φ : Sym V k → QF V)
    (hφ : Kind.Ext S (Arg.el k) φ),
    QThm S (imp (symDesc (bIota ʻₖ x) fun σ => symDesc (bIota ʻₖ y) fun τ => α =ₖ σ ∪ₖ τ)
      (iff (symAll fun z => imp (z ∈ₖ α) (φ z)) (QF.and (φ x) (φ y))))

/- ✱51·235 `⊢ :: α = ιʻx ∪ ιʻy . ⊃ :. (∃z) . z ∈ α . φz . ≡ : φx . ∨ . φy` -/
def b51_235 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) (y : Sym V k) (φ : Sym V k → QF V)
    (hφ : Kind.Ext S (Arg.el k) φ),
    QThm S (imp (symDesc (bIota ʻₖ x) fun σ => symDesc (bIota ʻₖ y) fun τ => α =ₖ σ ∪ₖ τ)
      (iff (symEx fun z => QF.and (z ∈ₖ α) (φ z)) (.or (φ x) (φ y))))

/- ✱51·236 `⊢ :. z ∈ ιʻx ∪ β . ≡ : z = x . ∨ . z ∈ β` -/
def b51_236 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (z : Sym V k) {x : Sym V k} (hx : QThm S (symGiven x))
    (β : Sym V (.cls k)),
    QThm S (iff (symDesc (bIota ʻₖ x) fun σ => z ∈ₖ σ ∪ₖ β) (.or (z =ₖ x) (z ∈ₖ β)))

/- ✱51·237 `⊢ :: α = ιʻx ∪ β . ⊃ :. (z) :. z ∈ α . ≡ : z = x . ∨ . z ∈ β` -/
def b51_237 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) (β : Sym V (.cls k)),
    QThm S (imp (symDesc (bIota ʻₖ x) fun σ => α =ₖ σ ∪ₖ β)
      (symAll fun z => iff (z ∈ₖ α) (.or (z =ₖ x) (z ∈ₖ β))))

/- ✱51·238 `⊢ :: α = ιʻx ∪ β . ⊃ :. z ∈ α . ⊃_{z} . φz : ≡ : φx : z ∈ β . ⊃_{z} . φz` -/
def b51_238 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) (β : Sym V (.cls k))
    (φ : Sym V k → QF V) (hφ : Kind.Ext S (Arg.el k) φ),
    QThm S (imp (symDesc (bIota ʻₖ x) fun σ => α =ₖ σ ∪ₖ β)
      (iff (symAll fun z => imp (z ∈ₖ α) (φ z)) (QF.and (φ x) (symAll fun z => imp (z ∈ₖ β) (φ z)))))

/- ✱51·239 `⊢ :: α = ιʻx ∪ β . ⊃ :. (∃z) . z ∈ α . φz . ≡ : φx . ∨ . (∃z) . z ∈ β . φz` -/
def b51_239 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) (β : Sym V (.cls k))
    (φ : Sym V k → QF V) (hφ : Kind.Ext S (Arg.el k) φ),
    QThm S (imp (symDesc (bIota ʻₖ x) fun σ => α =ₖ σ ∪ₖ β)
      (iff (symEx fun z => QF.and (z ∈ₖ α) (φ z)) (.or (φ x) (symEx fun z => QF.and (z ∈ₖ β) (φ z)))))

/- ✱51·24 `⊢ :. ιʻy ⊂ ιʻx ∪ β . ≡ : y = x . ∨ . y ∈ β` -/
def b51_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (y : Sym V k) {x : Sym V k} (hx : QThm S (symGiven x))
    (β : Sym V (.cls k)),
    QThm S (iff (symDesc (bIota ʻₖ y) fun σ => symDesc (bIota ʻₖ x) fun τ => σ ⊂ₖ τ ∪ₖ β)
      (.or (y =ₖ x) (y ∈ₖ β)))

/- ✱51·25 `⊢ : α ⊃ ιʻx ∪ β . x∼∈ α . ⊃ . α ⊂ β` -/
def b51_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) (β : Sym V (.cls k)),
    QThm S (imp (QF.and (symDesc (bIota ʻₖ x) fun σ => α ⊂ₖ σ ∪ₖ β) (x ∼∈ₖ α)) (α ⊂ₖ β))

/- ✱51·3 `⊢ : y ∈ α . y ≠ x . ≡ . y ∈ α-ιʻx` -/
def b51_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (y : Sym V k) (α : Sym V (.cls k))
    {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (iff (QF.and (y ∈ₖ α) (y ≠ₖ x)) (symDesc (bIota ʻₖ x) fun σ => y ∈ₖ α −ₖ σ))

/- ✱51·31 `⊢ : ∃!α ∩ ιʻx . ≡ . ιʻx ⊂ α . ≡ . α ∩ ιʻx = ιʻx . ≡ . x ∈ α` -/
def b51_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k),
    QThm S (QF.and (QF.and (iff (symDesc (bIota ʻₖ x) fun σ => ∃!ₖ (α ∩ₖ σ)) (symDesc (bIota ʻₖ x) fun σ => σ ⊂ₖ α))
      (iff (symDesc (bIota ʻₖ x) fun σ => σ ⊂ₖ α)
        (symDesc (bIota ʻₖ x) fun σ => symDesc (bIota ʻₖ x) fun τ => α ∩ₖ σ =ₖ τ)))
      (iff (symDesc (bIota ʻₖ x) fun σ => symDesc (bIota ʻₖ x) fun τ => α ∩ₖ σ =ₖ τ) (x ∈ₖ α)))

/- ✱51·34 `⊢ : x ∈ α . ≡ . -α ⊂ -ιʻx` -/
def b51_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)),
    QThm S (iff (x ∈ₖ α) (symDesc (bIota ʻₖ x) fun σ => −ₖα ⊂ₖ −ₖσ))

/- ✱51·35 `⊢ : x∼∈ α . ≡ . ιʻx ⊂ -α` -/
def b51_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)),
    QThm S (iff (x ∼∈ₖ α) (symDesc (bIota ʻₖ x) fun σ => σ ⊂ₖ −ₖα))

/- ✱51·36 `⊢ : x∼∈ α . ≡ . α ⊂ -ιʻx` -/
def b51_36 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)),
    QThm S (iff (x ∼∈ₖ α) (symDesc (bIota ʻₖ x) fun σ => α ⊂ₖ −ₖσ))

/- ✱51·37 `⊢ . α = x̂(ιʻx ⊂ α)` -/
def b51_37 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (α =ₖ fun x => symDesc (bIota ʻₖ x) fun σ => σ ⊂ₖ α)

/- ✱51·4 `⊢ : ∃!α . α ⊂ ιʻx . ≡ . α = ιʻx` -/
def b51_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k),
    QThm S (iff (QF.and (∃!ₖ α) (symDesc (bIota ʻₖ x) fun σ => α ⊂ₖ σ))
      (symDesc (bIota ʻₖ x) fun σ => α =ₖ σ))

/- ✱51·401 `⊢ :. α ⊂ ιʻx . ≡ : α = Λ . ∨ . α = ιʻx` -/
def b51_401 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (iff (symDesc (bIota ʻₖ x) fun σ => α ⊂ₖ σ)
      (.or (α =ₖ Λₖ) (symDesc (bIota ʻₖ x) fun σ => α =ₖ σ)))

/- ✱51·41 `⊢ : ιʻx ∪ ιʻy = ιʻx ∪ ιʻz . ≡ . y = z` -/
def b51_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (y : Sym V k) (z : Sym V k),
    QThm S (iff (symDesc (bIota ʻₖ x) fun σ =>
      symDesc (bIota ʻₖ y) fun τ => symDesc (bIota ʻₖ x) fun ρ => symDesc (bIota ʻₖ z) fun υ => σ ∪ₖ τ =ₖ ρ ∪ₖ υ)
      (y =ₖ z))

/- ✱51·42 `⊢ :. ιʻx ∪ ιʻy = ιʻz ∪ ιʻw . ⊃ : x = z . y = w . ∨ . x = w . y = z` -/
def b51_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (y : Sym V k) (z : Sym V k) (w : Sym V k),
    QThm S (imp (symDesc (bIota ʻₖ x) fun σ =>
      symDesc (bIota ʻₖ y) fun τ => symDesc (bIota ʻₖ z) fun ρ => symDesc (bIota ʻₖ w) fun υ => σ ∪ₖ τ =ₖ ρ ∪ₖ υ)
      (.or (QF.and (x =ₖ z) (y =ₖ w)) (QF.and (x =ₖ w) (y =ₖ z))))

/- ✱51·421 `⊢ :. x = z . y = w . ∨ . x = w . y = z : ⊃ . ιʻx ∪ ιʻy = ιʻz ∪ ιʻw` -/
def b51_421 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (y : Sym V k) (z : Sym V k) (w : Sym V k),
    QThm S (imp (.or (QF.and (x =ₖ z) (y =ₖ w)) (QF.and (x =ₖ w) (y =ₖ z)))
      (symDesc (bIota ʻₖ x) fun σ =>
        symDesc (bIota ʻₖ y) fun τ =>
          symDesc (bIota ʻₖ z) fun ρ => symDesc (bIota ʻₖ w) fun υ => σ ∪ₖ τ =ₖ ρ ∪ₖ υ))

/- ✱51·43 `⊢ :. ιʻx ∪ ιʻy = ιʻz ∪ ιʻw . ≡ : x = z . y = w . ∨ . x = w . y = z` -/
def b51_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (y : Sym V k) (z : Sym V k) (w : Sym V k),
    QThm S (iff (symDesc (bIota ʻₖ x) fun σ =>
      symDesc (bIota ʻₖ y) fun τ => symDesc (bIota ʻₖ z) fun ρ => symDesc (bIota ʻₖ w) fun υ => σ ∪ₖ τ =ₖ ρ ∪ₖ υ)
      (.or (QF.and (x =ₖ z) (y =ₖ w)) (QF.and (x =ₖ w) (y =ₖ z))))

/- ✱51·51 `⊢ : α = ιʻx . ≡ . x = ῐʻα . ≡ . x ῐ α` -/
def b51_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k),
    QThm S (QF.and (iff (symDesc (bIota ʻₖ x) fun σ => α =ₖ σ) (symDesc (bIotăₖ ʻₖ α) fun y => x =ₖ y))
      (iff (symDesc (bIotăₖ ʻₖ α) fun y => x =ₖ y) (symHolds x (bIotăₖ) α)))

/- ✱51·511 `⊢ . ῐʻιʻx = x` -/
def b51_511 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (symFnVia (bIotăₖ) (fun σ => σ) (bIota ʻₖ x)) fun y => y =ₖ x)

/- ✱51·52 `⊢ : E!ῐʻα . ≡ . α = ιʻῐʻα` -/
def b51_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (symE (bIotăₖ ʻₖ α))
      (symDesc (symFnVia bIota (fun x => x) (bIotăₖ ʻₖ α)) fun σ => α =ₖ σ))

/- ✱51·53 `⊢ : E!ῐʻα . ≡ . ῐʻα ∈ α` -/
def b51_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (symE (bIotăₖ ʻₖ α)) (symDesc (bIotăₖ ʻₖ α) fun x => x ∈ₖ α))

/- ✱51·54 `⊢ : E!ῐʻα . ≡ . (∃x) . α = ιʻx` -/
def b51_54 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (symE (bIotăₖ ʻₖ α)) (symEx fun x => symDesc (bIota ʻₖ x) fun σ => α =ₖ σ))

/- ✱51·55 `⊢ : E!ῐʻα . ≡ . E!(℩x)(x ∈ α)` -/
def b51_55 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (symE (bIotăₖ ʻₖ α)) (symE (fun x => x ∈ₖ α)))

/- ✱51·56 `⊢ : b = ῐʻŷ(φy) . ≡ . ŷ(φy) = ιʻb . ≡ . b = (℩x)(φx)` -/
def b51_56 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (b : Sym V k) (φ : Sym V k → QF V),
    QThm S (QF.and (iff (symDesc (bIotăₖ ʻₖ (φ : Sym V (.cls k))) fun x => b =ₖ x)
      (symDesc (bIota ʻₖ b) fun σ => (φ : Sym V (.cls k)) =ₖ σ))
      (iff (symDesc (bIota ʻₖ b) fun σ => (φ : Sym V (.cls k)) =ₖ σ) (symDesc φ fun x => b =ₖ x)))

/- ✱51·57 `⊢ : E!ῐʻŷ(φy) . ≡ . ῐʻŷ(φy) = (℩x)(φx) . ≡ . E!(℩x)(φx)` -/
def b51_57 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (φ : Sym V k → QF V),
    QThm S (QF.and (iff (symE (bIotăₖ ʻₖ (φ : Sym V (.cls k))))
      (symDesc (bIotăₖ ʻₖ (φ : Sym V (.cls k))) fun x => symDesc φ fun y => x =ₖ y))
      (iff (symDesc (bIotăₖ ʻₖ (φ : Sym V (.cls k))) fun x => symDesc φ fun y => x =ₖ y) (symE φ)))

/- ✱51·58 `⊢ : E!ῐʻα . ≡ . ῐʻα = (℩x)(x ∈ α)` -/
def b51_58 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (symE (bIotăₖ ʻₖ α))
      (symDesc (bIotăₖ ʻₖ α) fun x => symDesc (fun x => x ∈ₖ α) fun y => x =ₖ y))

/- ✱51·59 `⊢ : ψ{ῐʻẑ(φz)} . ≡ . ψ(℩x)(φx)` -/
def b51_59 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (φ : Sym V k → QF V) (ψ : Sym V k → QF V),
    QThm S (iff (symDesc (bIotăₖ ʻₖ (φ : Sym V (.cls k))) ψ) (symDesc φ ψ))

/- ## ✱52 -/

/- ✱52·01 `α̂{(∃x) . α = ιʻx} Df` -/
@[reducible] def bOne : Sym V (.cls (.cls k)) :=
  fun α => symEx fun x => symDesc (bIota ʻₖ x) fun σ => α =ₖ σ

/- ✱52·1 `⊢ : α ∈ 1 . ≡ . (∃x) . α = ιʻx` -/
def b52_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (α ∈ₖ bOne) (symEx fun x => symDesc (bIota ʻₖ x) fun σ => α =ₖ σ))

/- ✱52·11 `⊢ :. α ∈ 1 . ≡ : (∃x) : y ∈ α . ≡_{y} . y = x` -/
def b52_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (α ∈ₖ bOne) (symEx fun x => symAll fun y => iff (y ∈ₖ α) (y =ₖ x)))

/- ✱52·12 `⊢ : ẑ(φz) ∈ 1 . ≡ . E!(℩x)(φx)` -/
def b52_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (φ : Sym V k → QF V),
    QThm S (iff ((φ : Sym V (.cls k)) ∈ₖ bOne) (symE φ))

/- ✱52·13 `⊢ . 1 = Dʻι` -/
def b52_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (𝐃ₖ ʻₖ (bIota (k := k))) fun κ => bOne =ₖ κ)

/- ✱52·14 `⊢ . 1 = ιʻʻV` -/
def b52_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((bOne (k := k)) =ₖ bIota ʻʻₖ 𝐕ₖ)

/- ✱52·15 `⊢ : α ∈ 1 . ≡ . E!ῐʻα` -/
def b52_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (α ∈ₖ bOne) (symE (bIotăₖ ʻₖ α)))

/- ✱52·16 `⊢ :. α ∈ 1 . ≡ : ∃!α : x,y ∈ α . ⊃_{x,y} . x = y` -/
def b52_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (α ∈ₖ bOne)
      (QF.and (∃!ₖ α) (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x =ₖ y))))

/- ✱52·17 `⊢ : α ∈ 1 . ≡ . ῐʻα = (℩x)(x ∈ α)` -/
def b52_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (α ∈ₖ bOne) (symDesc (bIotăₖ ʻₖ α) fun x => symDesc (fun x => x ∈ₖ α) fun y => x =ₖ y))

/- ✱52·171 `⊢ : α ∈ 1 . ≡ . E!(℩x)(x ∈ α)` -/
def b52_171 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (α ∈ₖ bOne) (symE (fun x => x ∈ₖ α)))

/- ✱52·172 `⊢ : α ∈ 1 . ≡ . ιʻῐʻα = α` -/
def b52_172 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (α ∈ₖ bOne) (symDesc (symFnVia bIota (fun x => x) (bIotăₖ ʻₖ α)) fun σ => σ =ₖ α))

/- ✱52·173 `⊢ : α ∈ 1 . ≡ . ῐʻα ∈ α` -/
def b52_173 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (α ∈ₖ bOne) (symDesc (bIotăₖ ʻₖ α) fun x => x ∈ₖ α))

/- ✱52·18 `⊢ :. α ∈ 1 . ≡ : (∃x) : x ∈ α : y ∈ α . ⊃_{y} . y = x` -/
def b52_18 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (α ∈ₖ bOne) (symEx fun x => QF.and (x ∈ₖ α) (symAll fun y => imp (y ∈ₖ α) (y =ₖ x))))

/- ✱52·181 `⊢ :. α∼∈ 1 . ≡ : x ∈ α . ⊃_{x} . (∃y)y ∈ α . y ≠ x` -/
def b52_181 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (α ∼∈ₖ bOne) (symAll fun x => imp (x ∈ₖ α) (symEx fun y => QF.and (y ∈ₖ α) (y ≠ₖ x))))

/- ✱52·2 `⊢ . 1 ⊂ Cls` -/
def b52_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((bOne (k := k)) ⊂ₖ 𝐂𝐥𝐬ₖ)

/- ✱52·21 `⊢ . Λ∼∈ 1` -/
def b52_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (Λₖ ∼∈ₖ (bOne (k := k)))

/- ✱52·22 `⊢ . ιʻx ∈ 1` -/
def b52_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (bIota ʻₖ x) fun σ => σ ∈ₖ bOne)

/- ✱52·23 `⊢ . ∃!1 . ∃!-1` -/
def b52_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : V k.ty),
    QThm S (QF.and (∃!ₖ (bOne (k := k))) (∃!ₖ (−ₖ(bOne (k := k)))))

/- ✱52·24 `⊢ . 1 ≠ Λ ∩ Cls . 1 ≠ Λ ∩ Cls` -/
def b52_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : V k.ty),
    QThm S (QF.and ((bOne (k := k)) ≠ₖ Λₖ ∩ₖ 𝐂𝐥𝐬ₖ) ((bOne (k := k)) ≠ₖ 𝐕ₖ ∩ₖ 𝐂𝐥𝐬ₖ))

/- ✱52·3 `⊢ . ιʻʻα ⊃ 1` -/
def b52_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (bIota ʻʻₖ α ⊂ₖ bOne)

/- ✱52·31 `⊢ : κ ⊃ 1 . ≡ . (∃α) . κ = ιʻʻα` -/
def b52_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)),
    QThm S (iff (κ ⊂ₖ bOne) (symEx fun α => κ =ₖ bIota ʻʻₖ α))

/- ✱52·4 `⊢ :. α ∈ 1 ∪ ιʻΛ . ≡ : x,y ∈ α . ⊃_{x,y} . x = y` -/
def b52_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (iff (symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => α ∈ₖ bOne ∪ₖ σ)
      (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x =ₖ y)))

/- ✱52·41 `⊢ : ∃!α . α∼∈ 1 . ≡ . (∃x,y) . x,y ∈ α . x ≠ y` -/
def b52_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (QF.and (∃!ₖ α) (α ∼∈ₖ bOne))
      (symEx fun x => symEx fun y => QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y)))

/- ✱52·42 `⊢ :. α ∈ 1 . ⊃ : ∃!α ∩ β . ≡ . α ∩ β ∈ 1` -/
def b52_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (α ∈ₖ bOne) (iff (∃!ₖ (α ∩ₖ β)) (α ∩ₖ β ∈ₖ bOne)))

/- ✱52·43 `⊢ : α ∈ 1 . ∃!α ∩ β . ≡ . α ∈ 1 . α ∩ β ∈ 1` -/
def b52_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (iff (QF.and (α ∈ₖ bOne) (∃!ₖ (α ∩ₖ β))) (QF.and (α ∈ₖ bOne) (α ∩ₖ β ∈ₖ bOne)))

/- ✱52·44 `⊢ :. α ∈ 1 . ⊃ : ∃!α ∩ β . ≡ . α ⊂ β . ≡ . α ∩ β = α` -/
def b52_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (α ∈ₖ bOne) (QF.and (iff (∃!ₖ (α ∩ₖ β)) (α ⊂ₖ β)) (iff (α ⊂ₖ β) (α ∩ₖ β =ₖ α))))

/- ✱52·45 `⊢ :: α,β ∈ 1 . ⊃ :. α ⊂ β ∪ γ . ≡ : α = β . ∨ . α ⊂ γ` -/
def b52_45 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)) (γ : Sym V (.cls k)),
    QThm S (imp (QF.and (α ∈ₖ bOne) (β ∈ₖ bOne)) (iff (α ⊂ₖ β ∪ₖ γ) (.or (α =ₖ β) (α ⊂ₖ γ))))

/- 52·46 `⊢ :. α,β ∈ 1 . ⊃ : α ⊂ β . ≡ . α = β . ≡ . ∃!(α ∩ β)` -/
def b52_46 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (QF.and (α ∈ₖ bOne) (β ∈ₖ bOne))
      (QF.and (iff (α ⊂ₖ β) (α =ₖ β)) (iff (α =ₖ β) (∃!ₖ (α ∩ₖ β)))))

/- ✱52·6 `⊢ :. α ∈ 1 . ⊃ : x ∈ α . ≡ . ιʻx = α . ≡ . x = ῐʻα` -/
def b52_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k),
    QThm S (imp (α ∈ₖ bOne)
      (QF.and (iff (x ∈ₖ α) (symDesc (bIota ʻₖ x) fun σ => σ =ₖ α))
        (iff (symDesc (bIota ʻₖ x) fun σ => σ =ₖ α) (symDesc (bIotăₖ ʻₖ α) fun y => x =ₖ y))))

/- ✱52·601 `⊢ :: α ∈ 1 . ⊃ :. φ(ῐʻα) . ≡ : x ∈ α . ⊃_{x} . φx : ≡ : (∃x) . x ∈ α . φx` -/
def b52_601 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (φ : Sym V k → QF V)
    (hφ : Kind.Ext S (Arg.el k) φ),
    QThm S (imp (α ∈ₖ bOne)
      (QF.and (iff (symDesc (bIotăₖ ʻₖ α) φ) (symAll fun x => imp (x ∈ₖ α) (φ x)))
        (iff (symAll fun x => imp (x ∈ₖ α) (φ x)) (symEx fun x => QF.and (x ∈ₖ α) (φ x)))))

/- ✱52·602 `⊢ :. ẑ(φz) ∈ 1 . ⊃ : ψ(℩x)(φx) . ≡ . φx ⊃_{x} ψx . ≡ . (∃x) . φx . ψx` -/
def b52_602 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (φ : Sym V k → QF V) (ψ : Sym V k → QF V)
    (hψ : Kind.Ext S (Arg.el k) ψ),
    QThm S (imp ((φ : Sym V (.cls k)) ∈ₖ bOne)
      (QF.and (iff (symDesc φ ψ) (symAll fun x => imp (φ x) (ψ x)))
        (iff (symAll fun x => imp (φ x) (ψ x)) (symEx fun x => QF.and (φ x) (ψ x)))))

/- ✱52·61 `⊢ :. α ∈ 1 . ⊃ : ῐʻα ∈ β . ≡ . α ⊂ β . ≡ . ∃!(α ∩ β)` -/
def b52_61 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (α ∈ₖ bOne)
      (QF.and (iff (symDesc (bIotăₖ ʻₖ α) fun x => x ∈ₖ β) (α ⊂ₖ β)) (iff (α ⊂ₖ β) (∃!ₖ (α ∩ₖ β)))))

/- ✱52·62 `⊢ :. α,β ∈ 1 . ⊃ : α = β . ≡ . ῐʻα = ῐʻβ` -/
def b52_62 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (QF.and (α ∈ₖ bOne) (β ∈ₖ bOne))
      (iff (α =ₖ β) (symDesc (bIotăₖ ʻₖ α) fun x => symDesc (bIotăₖ ʻₖ β) fun y => x =ₖ y)))

/- ✱52·63 `⊢ : α,β ∈ 1 . α ≠ β . ⊃ . α ∩ β = Λ` -/
def b52_63 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (QF.and (QF.and (α ∈ₖ bOne) (β ∈ₖ bOne)) (α ≠ₖ β)) (α ∩ₖ β =ₖ Λₖ))

/- ✱52·64 `⊢ : α ∈ 1 . ⊃ . α ∩ β ∈ 1 ∪ ιʻΛ` -/
def b52_64 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (α ∈ₖ bOne) (symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => α ∩ₖ β ∈ₖ bOne ∪ₖ σ))

/- ✱52·7 `⊢ :. β-α ∈ 1 . α ⊂ ξ . ξ ⊂ β . ⊃ : ξ = α . ∨ . ξ = β` -/
def b52_7 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {ξ : Sym V (.cls k)} (hξ : QThm S (symGiven ξ)),
    QThm S (imp (QF.and (QF.and (β −ₖ α ∈ₖ bOne) (α ⊂ₖ ξ)) (ξ ⊂ₖ β)) (.or (ξ =ₖ α) (ξ =ₖ β)))

/- ## ✱53 -/

/- ✱53·01 `⊢ . pʻιʻα = α` -/
def b53_01 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bIota ʻₖ α) fun σ => pʻσ =ₖ α)

/- ✱53·02 `⊢ . sʻιʻα = α` -/
def b53_02 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bIota ʻₖ α) fun σ => sʻσ =ₖ α)

/- ✱53·03 `⊢ . ṗʻιʻR = R` -/
def b53_03 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (bIota ʻₖ R) fun σ => ṗʻσ =ₖ R)

/- ✱53·04 `⊢ . ṡʻιʻR = R ιʻ` -/
def b53_04 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (bIota ʻₖ R) fun σ => ṡʻσ =ₖ R)

/- ✱53·1 `⊢ . pʻ(ιʻα ∪ ιʻβ) = α ∩ β` -/
def b53_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)),
    QThm S (symDesc (bIota ʻₖ α) fun σ => symDesc (bIota ʻₖ β) fun τ => pʻ(σ ∪ₖ τ) =ₖ α ∩ₖ β)

/- ✱53·11 `⊢ . sʻ(ιʻα ∪ ιʻβ) = α ∪ β` -/
def b53_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)),
    QThm S (symDesc (bIota ʻₖ α) fun σ => symDesc (bIota ʻₖ β) fun τ => sʻ(σ ∪ₖ τ) =ₖ α ∪ₖ β)

/- ✱53·12 `⊢ . ṗʻ(ιʻR ∪ ιʻS) = R ∩̇ S` -/
def b53_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (symDesc (bIota ʻₖ R) fun σ => symDesc (bIota ʻₖ T) fun τ => ṗʻ(σ ∪ₖ τ) =ₖ R ∩̇ₖ T)

/- ✱53·13 `⊢ . ṡʻ(ιʻR ∪ ιʻS) = R ⊍ S` -/
def b53_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (symDesc (bIota ʻₖ R) fun σ => symDesc (bIota ʻₖ T) fun τ => ṡʻ(σ ∪ₖ τ) =ₖ R ⊍ₖ T)

/- ✱53·14 `⊢ . pʻ(κ ∪ ιʻα) = pʻκ ∩ α` -/
def b53_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k)))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bIota ʻₖ α) fun σ => pʻ(κ ∪ₖ σ) =ₖ pʻκ ∩ₖ α)

/- ✱53·15 `⊢ . sʻ(κ ∪ ιʻα) = sʻκ ∪ α` -/
def b53_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k)))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bIota ʻₖ α) fun σ => sʻ(κ ∪ₖ σ) =ₖ sʻκ ∪ₖ α)

/- ✱53·16 `⊢ . ṗʻ(λ ∪ ιʻR) = ṗʻλ \dot{cap} R` -/
def b53_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l)))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (bIota ʻₖ R) fun σ => ṗʻ(lam ∪ₖ σ) =ₖ ṗʻlam ∩̇ₖ R)

/- ✱53·17 `⊢ . ṡʻ(λ ∪ ιʻR) = ṡʻλ ⊍ R` -/
def b53_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l)))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (bIota ʻₖ R) fun σ => ṡʻ(lam ∪ₖ σ) =ₖ ṡʻlam ⊍ₖ R)

/- ✱53·18 `⊢ . sʻ(α-ιʻΛ) = sʻα` -/
def b53_18 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls (.cls k))),
    QThm S (symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => sʻ(α −ₖ σ) =ₖ sʻα)

/- ✱53·181 `⊢ . ṡʻ(λ-ιʻΛ̇) = ṡʻλ` -/
def b53_181 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (symDesc (bIota ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun σ => ṡʻ(lam −ₖ σ) =ₖ ṡʻlam)

/- ✱53·2 `⊢ : κ ∈ 1 . ⊃ . ῐʻκ = pʻκ = sʻκ` -/
def b53_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (imp (κ ∈ₖ bOne) (QF.and (symDesc (bIotăₖ ʻₖ κ) fun α => α =ₖ pʻκ) (pʻκ =ₖ sʻκ)))

/- ✱53·21 `⊢ : λ ∈ 1 . ⊃ . ῐʻλ = ṗʻλ = ṡʻλ` -/
def b53_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (lam ∈ₖ bOne) (QF.and (symDesc (bIotăₖ ʻₖ lam) fun R => R =ₖ ṗʻlam) (ṗʻlam =ₖ ṡʻlam)))

/- ✱53·22 `⊢ . sʻιʻʻα = α` -/
def b53_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (sʻ(bIota ʻʻₖ α) =ₖ α)

/- ✱53·221 `⊢ . ιʻʻ(ιʻx ∪ ιʻy) = ιʻιʻx ∪ ιʻιʻy` -/
def b53_221 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)),
    QThm S (symDesc (bIota ʻₖ x) fun σ =>
      symDesc (bIota ʻₖ y) fun τ =>
        symDesc (symFnVia bIota (fun u => u) (bIota ʻₖ x)) fun ρ =>
          symDesc (symFnVia bIota (fun u => u) (bIota ʻₖ y)) fun υ => bIota ʻʻₖ (σ ∪ₖ τ) =ₖ ρ ∪ₖ υ)

/- ✱53·222 `⊢ : κ = ιʻʻα . ⊃ . α = ῐʻʻκ` -/
def b53_222 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k)))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (imp (κ =ₖ bIota ʻʻₖ α) (α =ₖ bIotăₖ ʻʻₖ κ))

/- ✱53·23 `⊢ : κ ⊂ 1 . ⊃ . sʻκ = ῐʻʻκ` -/
def b53_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (imp (κ ⊂ₖ bOne) (sʻκ =ₖ bIotăₖ ʻʻₖ κ))

/- ✱53·231 `⊢ :. x ∈ α . ⊃_{x} . x = y : ≡ : α = Λ . ∨ . α = ιʻy` -/
def b53_231 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (y : Sym V k),
    QThm S (iff (symAll fun x => imp (x ∈ₖ α) (x =ₖ y))
      (.or (α =ₖ Λₖ) (symDesc (bIota ʻₖ y) fun σ => α =ₖ σ)))

/- ✱53·24 `⊢ :. sʻκ = Λ . ≡ : κ = Λ ∩ Cls . ∨ . κ = ιʻΛ` -/
def b53_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)),
    QThm S (iff (sʻκ =ₖ Λₖ)
      (.or (κ =ₖ Λₖ ∩ₖ 𝐂𝐥𝐬ₖ) (symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => κ =ₖ σ)))

/- ✱53·25 `⊢ :. sʻκ ∩ sʻλ = Λ . ⊂ : κ ∩ λ = Λ ∩ Cls . ∨ . κ ∩ λ = ιʻΛ` -/
def b53_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) (lam : Sym V (.cls (.cls k))),
    QThm S (imp (sʻκ ∩ₖ sʻlam =ₖ Λₖ)
      (.or (κ ∩ₖ lam =ₖ Λₖ ∩ₖ 𝐂𝐥𝐬ₖ) (symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => κ ∩ₖ lam =ₖ σ)))

/- ✱53·3 `⊢ : E!Rʻx . ≡ . R⃗ʻx ∈ 1` -/
def b53_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V l),
    QThm S (iff (symE (R ʻₖ x)) (symDesc (R⃗ₖ ʻₖ x) fun α => α ∈ₖ bOne))

/- ✱53·301 `⊢ . Rʻʻιʻx = R⃗ʻx` -/
def b53_301 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {x : Sym V l} (hx : QThm S (symGiven x)),
    QThm S (symDesc (bIota ʻₖ x) fun σ => symDesc (R⃗ₖ ʻₖ x) fun α => R ʻʻₖ σ =ₖ α)

/- ✱53·302 `⊢ . Rʻʻ(ιʻx ∪ ιʻy) = R⃗ʻx ∪ R⃗ʻy` -/
def b53_302 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {x : Sym V l} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (symDesc (bIota ʻₖ x) fun σ =>
      symDesc (bIota ʻₖ y) fun τ =>
        symDesc (R⃗ₖ ʻₖ x) fun ρ => symDesc (R⃗ₖ ʻₖ y) fun υ => R ʻʻₖ (σ ∪ₖ τ) =ₖ ρ ∪ₖ υ)

/- ✱53·31 `⊢ : E!Rʻx . ⊃ . Rʻʻιʻx = ιʻRʻx = R⃗ʻx` -/
def b53_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V l),
    QThm S (imp (symE (R ʻₖ x))
      (QF.and (symDesc (bIota ʻₖ x) fun σ => symDesc (symFnVia bIota (fun u => u) (R ʻₖ x)) fun α => R ʻʻₖ σ =ₖ α)
        (symDesc (symFnVia bIota (fun u => u) (R ʻₖ x)) fun α => symDesc (R⃗ₖ ʻₖ x) fun β => α =ₖ β)))

/- ✱53·32 `⊢ : E!Rʻx . E!Rʻy . ⊃ . Rʻʻ(ιʻx ∪ ιʻy) = ιʻRʻx ∪ ιʻRʻy` -/
def b53_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V l) (y : Sym V l),
    QThm S (imp (QF.and (symE (R ʻₖ x)) (symE (R ʻₖ y)))
      (symDesc (bIota ʻₖ x) fun σ =>
        symDesc (bIota ʻₖ y) fun τ =>
          symDesc (symFnVia bIota (fun u => u) (R ʻₖ x)) fun ρ =>
            symDesc (symFnVia bIota (fun u => u) (R ʻₖ y)) fun υ => R ʻʻₖ (σ ∪ₖ τ) =ₖ ρ ∪ₖ υ))

/- ✱53·33 `⊢ . sʻʻιʻκ = ιʻsʻκ` -/
def b53_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)),
    QThm S (symDesc (bIota ʻₖ κ) fun σ => symDesc (bIota ʻₖ (sʻκ)) fun τ => 𝐬ₖ ʻʻₖ σ =ₖ τ)

/- ✱53·34 `⊢ . sʻʻ(ιʻκ ∪ ιʻλ) = ιʻsʻκ ∪ ιʻsʻλ` -/
def b53_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)),
    QThm S (symDesc (bIota ʻₖ κ) fun σ =>
      symDesc (bIota ʻₖ lam) fun τ =>
        symDesc (bIota ʻₖ (sʻκ)) fun ρ => symDesc (bIota ʻₖ (sʻlam)) fun υ => 𝐬ₖ ʻʻₖ (σ ∪ₖ τ) =ₖ ρ ∪ₖ υ)

/- ✱53·35 `⊢ . sʻsʻʻ(ιʻκ ∪ ιʻλ) = sʻκ ∪ sʻλ = sʻ(κ ∪ λ)` -/
def b53_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)),
    QThm S (QF.and (symDesc (bIota ʻₖ κ) fun σ =>
      symDesc (bIota ʻₖ lam) fun τ => sʻ(𝐬ₖ ʻʻₖ (σ ∪ₖ τ)) =ₖ sʻκ ∪ₖ sʻlam)
      (sʻκ ∪ₖ sʻlam =ₖ sʻ(κ ∪ₖ lam)))

/- ✱53·4 `⊢ : x = Rʻy . ≡ . R⃗ʻy ∈ 1 . x ∈ R⃗ʻy . ≡ . ιʻx = R⃗ʻy . ≡ . x = ῐʻR⃗ʻy` -/
def b53_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (QF.and (QF.and (iff (symDesc (R ʻₖ y) fun z => x =ₖ z)
      (QF.and (symDesc (R⃗ₖ ʻₖ y) fun α => α ∈ₖ bOne) (symDesc (R⃗ₖ ʻₖ y) fun α => x ∈ₖ α)))
      (iff (QF.and (symDesc (R⃗ₖ ʻₖ y) fun α => α ∈ₖ bOne) (symDesc (R⃗ₖ ʻₖ y) fun α => x ∈ₖ α))
        (symDesc (bIota ʻₖ x) fun α => symDesc (R⃗ₖ ʻₖ y) fun β => α =ₖ β)))
      (iff (symDesc (bIota ʻₖ x) fun α => symDesc (R⃗ₖ ʻₖ y) fun β => α =ₖ β)
        (symDesc (symFnVia (bIotăₖ) (fun α => α) (R⃗ₖ ʻₖ y)) fun z => x =ₖ z)))

/- ✱53·5 `⊢ : ∃!α . ≡ . α ∈ Cls-ιʻΛ` -/
def b53_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (∃!ₖ α) (symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => α ∈ₖ 𝐂𝐥𝐬ₖ −ₖ σ))

/- ✱53·51 `⊢ : ∃̇!R . ≡ . R ∈ Rel-ιʻΛ̇` -/
def b53_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (∃̇!ₖ R) (symDesc (bIota ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun σ => R ∈ₖ 𝐑𝐞𝐥ₖ −ₖ σ))

/- ✱53·52 `⊢ : α ∈ κ . ∃!α . ≡ . α ∈ κ-ιʻΛ` -/
def b53_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))),
    QThm S (iff (QF.and (α ∈ₖ κ) (∃!ₖ α))
      (symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => α ∈ₖ κ −ₖ σ))

/- ✱53·53 `⊢ : R ∈ λ . ∃̇!R . ≡ . R ∈ λ-ιʻΛ̇` -/
def b53_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel k l))),
    QThm S (iff (QF.and (R ∈ₖ lam) (∃̇!ₖ R))
      (symDesc (bIota ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun σ => R ∈ₖ lam −ₖ σ))

/- ✱53·6 `⊢ : R = Λ̇ . ∃!α . ⊃ . R⃗ʻʻα = ιʻΛ . R⃗ʻʻα = ιʻΛ` -/
def b53_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)),
    QThm S (imp (QF.and (R =ₖ Λ̇ₖ) (∃!ₖ α))
      (QF.and (symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => R⃗ₖ ʻʻₖ α =ₖ σ)
        (symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => R⃖ₖ ʻʻₖ α =ₖ σ)))

/- ✱53·601 `⊢ : ∃!α . α ∩ ᗡʻR = Λ . ⊃ . R⃗ʻʻα = ιʻΛ` -/
def b53_601 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls l)) (R : Sym V (.rel k l)),
    QThm S (imp (QF.and (∃!ₖ α) (symDesc (ᗡₖ ʻₖ R) fun δ => α ∩ₖ δ =ₖ Λₖ))
      (symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => R⃗ₖ ʻʻₖ α =ₖ σ))

/- ✱53·602 `⊢ : ∃!α . α ∩ DʻR = Λ . ⊃ . R⃖ʻʻα = ιʻΛ` -/
def b53_602 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)),
    QThm S (imp (QF.and (∃!ₖ α) (symDesc (𝐃ₖ ʻₖ R) fun δ => α ∩ₖ δ =ₖ Λₖ))
      (symDesc (bIota ʻₖ (Λₖ : Sym V (.cls l))) fun σ => R⃖ₖ ʻʻₖ α =ₖ σ))

/- ✱53·603 `⊢ : ∃!-ᗡʻR . ⊃ . R⃗ʻʻ(-ᗡʻR) = ιʻΛ` -/
def b53_603 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun δ => ∃!ₖ (−ₖδ))
      (symDesc (ᗡₖ ʻₖ R) fun δ => symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => R⃗ₖ ʻʻₖ (−ₖδ) =ₖ σ))

/- ✱53·604 `⊢ : ∃!-DʻR . ⊃ . R⃖ʻʻ(-DʻR) = ιʻΛ` -/
def b53_604 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun δ => ∃!ₖ (−ₖδ))
      (symDesc (𝐃ₖ ʻₖ R) fun δ => symDesc (bIota ʻₖ (Λₖ : Sym V (.cls l))) fun σ => R⃖ₖ ʻʻₖ (−ₖδ) =ₖ σ))

/- ✱53·61 `⊢ : ᗡʻR ⊂ α . ᗡʻR ≠ α . ⊃ . R⃗ʻʻα = R⃗ʻʻᗡʻR ∪ ιʻΛ` -/
def b53_61 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls l)} (hα : QThm S (symGiven α)),
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ R) fun δ => δ ⊂ₖ α) (symDesc (ᗡₖ ʻₖ R) fun δ => δ ≠ₖ α))
      (symDesc (ᗡₖ ʻₖ R) fun δ =>
        symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => R⃗ₖ ʻʻₖ α =ₖ R⃗ₖ ʻʻₖ δ ∪ₖ σ))

/- ✱53·611 `⊢ : DʻR ⊂ α . DʻR ≠ α . ⊃ . R⃖ʻʻα = R⃖ʻʻDʻR ∪ ιʻΛ` -/
def b53_611 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun δ => δ ⊂ₖ α) (symDesc (𝐃ₖ ʻₖ R) fun δ => δ ≠ₖ α))
      (symDesc (𝐃ₖ ʻₖ R) fun δ =>
        symDesc (bIota ʻₖ (Λₖ : Sym V (.cls l))) fun σ => R⃖ₖ ʻʻₖ α =ₖ R⃖ₖ ʻʻₖ δ ∪ₖ σ))

/- ✱53·612 `⊢ : ᗡʻR ≠ V . ⊃ . R⃗ʻʻV = R⃗ʻʻᗡʻR ∪ ιʻΛ` -/
def b53_612 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun δ => δ ≠ₖ 𝐕ₖ)
      (symDesc (ᗡₖ ʻₖ R) fun δ =>
        symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => R⃗ₖ ʻʻₖ 𝐕ₖ =ₖ R⃗ₖ ʻʻₖ δ ∪ₖ σ))

/- ✱53·613 `⊢ : DʻR ≠ V . ⊃ . R⃖ʻʻV = R⃖ʻʻᗡʻR ∪ ιʻΛ` -/
def b53_613 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun δ => δ ≠ₖ 𝐕ₖ)
      (symDesc (𝐃ₖ ʻₖ R) fun δ =>
        symDesc (bIota ʻₖ (Λₖ : Sym V (.cls l))) fun σ => R⃖ₖ ʻʻₖ 𝐕ₖ =ₖ R⃖ₖ ʻʻₖ δ ∪ₖ σ))

/- ✱53·614 `⊢ . R⃗ʻʻᗡʻR = R⃗ʻʻV-ιʻΛ` -/
def b53_614 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (ᗡₖ ʻₖ R) fun δ =>
      symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => R⃗ₖ ʻʻₖ δ =ₖ (R⃗ₖ ʻʻₖ 𝐕ₖ) −ₖ σ)

/- ✱53·615 `⊢ . R⃖ʻʻDʻR = R⃖ʻʻV-ιʻΛ` -/
def b53_615 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (symDesc (𝐃ₖ ʻₖ R) fun δ =>
      symDesc (bIota ʻₖ (Λₖ : Sym V (.cls l))) fun σ => R⃖ₖ ʻʻₖ δ =ₖ (R⃖ₖ ʻʻₖ 𝐕ₖ) −ₖ σ)

/- ✱53·62 `⊢ : R⃗ʻʻᗡʻR ⊂ γ . ≡ . R⃗ʻʻV ⊂ γ ∪ ιʻΛ` -/
def b53_62 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (γ : Sym V (.cls (.cls k))),
    QThm S (iff (symDesc (ᗡₖ ʻₖ R) fun δ => R⃗ₖ ʻʻₖ δ ⊂ₖ γ)
      (symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ γ ∪ₖ σ))

/- ✱53·621 `⊢ : R⃖ʻʻDʻR ⊂ γ . ≡ . R⃖ʻʻV ⊂ γ ∪ ιʻΛ` -/
def b53_621 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (γ : Sym V (.cls (.cls l))),
    QThm S (iff (symDesc (𝐃ₖ ʻₖ R) fun δ => R⃖ₖ ʻʻₖ δ ⊂ₖ γ)
      (symDesc (bIota ʻₖ (Λₖ : Sym V (.cls l))) fun σ => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ γ ∪ₖ σ))

/- ✱53·63 `⊢ : ᗡʻR ≠ V . ⊃ . DʻR⃗ = R⃗ʻʻᗡʻR ∪ ιʻΛ` -/
def b53_63 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun δ => δ ≠ₖ 𝐕ₖ)
      (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun κ =>
        symDesc (ᗡₖ ʻₖ R) fun δ =>
          symDesc (bIota ʻₖ (Λₖ : Sym V (.cls k))) fun σ => κ =ₖ R⃗ₖ ʻʻₖ δ ∪ₖ σ))

/- ✱53·631 `⊢ : DʻR ≠ V . ⊃ . DʻR⃖ = R⃖ʻʻDʻR ∪ ιʻΛ` -/
def b53_631 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun δ => δ ≠ₖ 𝐕ₖ)
      (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun κ =>
        symDesc (𝐃ₖ ʻₖ R) fun δ =>
          symDesc (bIota ʻₖ (Λₖ : Sym V (.cls l))) fun σ => κ =ₖ R⃖ₖ ʻʻₖ δ ∪ₖ σ))

/- ✱53·64 `⊢ : ᗡʻR = V . ⊃ . DʻR⃗ = R⃗ʻʻᗡʻR` -/
def b53_64 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun δ => δ =ₖ 𝐕ₖ)
      (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun κ => symDesc (ᗡₖ ʻₖ R) fun δ => κ =ₖ R⃗ₖ ʻʻₖ δ))

/- ✱53·641 `⊢ : DʻR = V . ⊃ . DʻR⃖ = R⃖ʻʻDʻR` -/
def b53_641 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun δ => δ =ₖ 𝐕ₖ)
      (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun κ => symDesc (𝐃ₖ ʻₖ R) fun δ => κ =ₖ R⃖ₖ ʻʻₖ δ))

end PM

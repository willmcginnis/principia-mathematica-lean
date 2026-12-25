import PM.KindReferents
/- ✱60 to ✱62: PM's propositions as another AI model put them in Lean, not of the maker of the one that wrote the library.
README.md in this folder says from what it worked, what of ours it saw, and what was changed in its text. The numbered propositions
are definitions of propositions here. Their proofs are not supplied. -/

/- Independent statements for the 1910 text, vol. I, pp. 407–418. See 12.txt for readings. -/
namespace PM
open QF
open Arg (Sym)

variable {V : Ty → Type} {k l m n a b c d : Arg}

/- ## ✱60 -/

/- ✱60·01 `Cl = κ̂α̂{κ = β̂(β ⊂ α)}  Df` -/
@[reducible] def bCl : Sym V (.rel (.cls (.cls k)) (.cls k)) :=
  fun κ α => symEq κ (fun β => β ⊂ₖ α)

/- ✱60·02 `Cl ex = κ̂α̂{κ = β̂(β ⊂ α . ∃!β)}  Df` -/
@[reducible] def bClEx : Sym V (.rel (.cls (.cls k)) (.cls k)) :=
  fun κ α => symEq κ (fun β => QF.and (β ⊂ₖ α) (∃!ₖ β))

/- ✱60·03 `Cls² = ClʻCls  Df` -/
@[reducible] def bClsSq : Sym V (.cls (.cls (.cls k))) → QF V :=
  bCl ʻₖ 𝐂𝐥𝐬ₖ

/- ✱60·04 `Cls³ = ClʻCls²  Df` -/
@[reducible] def bClsCube : Sym V (.cls (.cls (.cls (.cls k)))) → QF V :=
  symFnVia bCl (fun X => X) bClsSq

/- ✱60·1 `⊢ : κ Cl α . ≡ . κ = β̂(β ⊂ α)` -/
def b60_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (iff (symHolds κ bCl α) (κ =ₖ fun β => β ⊂ₖ α))

/- ✱60·11 `⊢ : κ Cl ex α . ≡ . κ = β̂(β ⊂ α . ∃!β)` -/
def b60_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (iff (symHolds κ bClEx α) (κ =ₖ fun β => QF.and (β ⊂ₖ α) (∃!ₖ β)))

/- ✱60·12 `⊢ . Clʻα = β̂(β ⊂ α)` -/
def b60_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bCl ʻₖ α) fun κ => κ =ₖ fun β => β ⊂ₖ α)

/- ✱60·13 `⊢ . Cl exʻα = β̂(β ⊂ α . ∃!β)` -/
def b60_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bClEx ʻₖ α) fun κ => κ =ₖ fun β => QF.and (β ⊂ₖ α) (∃!ₖ β))

/- ✱60·14 `⊢ . ∃!Clʻα` -/
def b60_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symE (bCl ʻₖ α))

/- ✱60·15 `⊢ . ∃!Cl exʻα` -/
def b60_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symE (bClEx ʻₖ α))

/- ✱60·2 `⊢ : β ∈ Clʻα . ≡ . β ⊂ α` -/
def b60_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α β : Sym V (.cls k)} (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β)),
    QThm S (iff (symDesc (bCl ʻₖ α) fun κ => β ∈ₖ κ) (β ⊂ₖ α))

/- ✱60·21 `⊢ : β ∈ Cl exʻα . ≡ . β ⊂ α . ∃!β` -/
def b60_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α β : Sym V (.cls k)),
    QThm S (iff (symDesc (bClEx ʻₖ α) fun κ => β ∈ₖ κ) (QF.and (β ⊂ₖ α) (∃!ₖ β)))

/- ✱60·22 `⊢ : β ∈ Cl exʻα . ≡ . β ∈ Clʻα . ∃!β` -/
def b60_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α β : Sym V (.cls k)),
    QThm S (iff (symDesc (bClEx ʻₖ α) fun κ => β ∈ₖ κ)
      (QF.and (symDesc (bCl ʻₖ α) fun κ => β ∈ₖ κ) (∃!ₖ β)))

/- ✱60·23 `⊢ : β ∈ Cl exʻα . ≡ . β ∈ Clʻα − ιʻΛ` -/
def b60_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α β : Sym V (.cls k)),
    QThm S (iff (symDesc (bClEx ʻₖ α) fun κ => β ∈ₖ κ)
      (symDesc (bCl ʻₖ α) fun κ => symDesc (ιₖ ʻₖ Λₖ) fun μ => β ∈ₖ κ −ₖ μ))

/- ✱60·24 `⊢ . Cl exʻα = Clʻα − ιʻΛ` -/
def b60_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bClEx ʻₖ α) fun κ => symDesc (bCl ʻₖ α) fun μ =>
      symDesc (ιₖ ʻₖ Λₖ) fun ν => κ =ₖ μ −ₖ ν)

/- ✱60·3 `⊢ . Λ ∈ Clʻα` -/
def b60_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bCl ʻₖ α) fun κ => Λₖ ∈ₖ κ)

/- ✱60·31 `⊢ . ∃!Clʻα` -/
def b60_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bCl ʻₖ α) fun κ => ∃!ₖ κ)

/- ✱60·32 `⊢ . ClʻΛ = ιʻΛ` -/
def b60_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (bCl ʻₖ (Λₖ : Sym V (.cls k))) fun κ => symDesc (ιₖ ʻₖ Λₖ) fun μ => κ =ₖ μ)

/- ✱60·321 `⊢ : α = Λ . ≡ . Clʻα = ιʻα` -/
def b60_321 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (α =ₖ Λₖ) (symDesc (bCl ʻₖ α) fun κ => symDesc (ιₖ ʻₖ α) fun μ => κ =ₖ μ))

/- ✱60·33 `⊢ . Cl exʻΛ = Λ ∩ Cls` -/
def b60_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (bClEx ʻₖ (Λₖ : Sym V (.cls k))) fun κ => κ =ₖ Λₖ ∩ₖ 𝐂𝐥𝐬ₖ)

/- ✱60·34 `⊢ . α ∈ Clʻα` -/
def b60_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bCl ʻₖ α) fun κ => α ∈ₖ κ)

/- ✱60·35 `⊢ : ∃!α . ⊃ . α ∈ Cl exʻα` -/
def b60_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (imp (∃!ₖ α) (symDesc (bClEx ʻₖ α) fun κ => α ∈ₖ κ))

/- ✱60·36 `⊢ : ∃!α . ⊃ . ∃!Cl exʻα` -/
def b60_36 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (imp (∃!ₖ α) (symDesc (bClEx ʻₖ α) fun κ => ∃!ₖ κ))

/- ✱60·361 `⊢ : ∃!α . ≡ . ∃!Cl exʻα` -/
def b60_361 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (∃!ₖ α) (symDesc (bClEx ʻₖ α) fun κ => ∃!ₖ κ))

/- ✱60·362 `⊢ . Clʻιʻx = ιʻΛ ∪ ιʻιʻx` -/
def b60_362 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (symFnVia bCl (fun α => α) (ιₖ ʻₖ x)) fun κ =>
      symDesc (ιₖ ʻₖ Λₖ) fun μ => symDesc (symFnVia ιₖ (fun α => α) (ιₖ ʻₖ x)) fun ν =>
      κ =ₖ μ ∪ₖ ν)

/- ✱60·37 `⊢ . Cl exʻιʻx = ιʻιʻx` -/
def b60_37 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (symFnVia bClEx (fun α => α) (ιₖ ʻₖ x)) fun κ =>
      symDesc (symFnVia ιₖ (fun α => α) (ιₖ ʻₖ x)) fun μ => κ =ₖ μ)

/- ✱60·371 `⊢ : α ∈ 1 . ⊃ . Clʻα ⊂ 0 ∪ 1` -/
def b60_371 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (imp (α ∈ₖ 𝟏ₖ) (symDesc (bCl ʻₖ α) fun κ => symDesc 𝟎ₖ fun μ => κ ⊂ₖ μ ∪ₖ 𝟏ₖ))

/- ✱60·38 `⊢ : α ∈ 1 . ⊃ . Clʻα ⊂ 0 ∪ 1` -/
def b60_38 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (α ∈ₖ 𝟏ₖ) (symDesc (bClEx ʻₖ α) fun κ => symDesc (ιₖ ʻₖ α) fun μ => κ =ₖ μ))

/- ✱60·39 `⊢ . Clʻ(ιʻx ∪ ιʻy) = ιʻΛ ∪ ιʻιʻx ∪ ιʻιʻy ∪ ιʻ(ιʻx ∪ ιʻy)` -/
def b60_39 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)),
    QThm S (symDesc (symFnUnion bCl x y) fun κ => symDesc (ιₖ ʻₖ Λₖ) fun μ =>
      symDesc (symFnVia ιₖ (fun α => α) (ιₖ ʻₖ x)) fun ν =>
      symDesc (symFnVia ιₖ (fun α => α) (ιₖ ʻₖ y)) fun ξ =>
      symDesc (symFnUnion ιₖ x y) fun π => κ =ₖ μ ∪ₖ ν ∪ₖ ξ ∪ₖ π)

/- ✱60·391 `⊢ : α ∈ 2 . ⊃ . Clʻα ⊂ 0 ∪ 1 ∪ 2` -/
def b60_391 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (imp (α ∈ₖ 𝟐ₖ) (symDesc (bCl ʻₖ α) fun κ => symDesc 𝟎ₖ fun μ => κ ⊂ₖ μ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ))

/- ✱60·4 `⊢ : β ∈ Clʻα . γ ⊂ β . ⊃ . γ ∈ Clʻα` -/
def b60_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α β : Sym V (.cls k)) {γ : Sym V (.cls k)} (hγ : QThm S (symGiven γ)),
    QThm S (imp (QF.and (symDesc (bCl ʻₖ α) fun κ => β ∈ₖ κ) (γ ⊂ₖ β))
      (symDesc (bCl ʻₖ α) fun κ => γ ∈ₖ κ))

/- ✱60·41 `⊢ : β ∈ Clʻα . ⊃ . β ∩ γ ∈ Clʻα` -/
def b60_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α β γ : Sym V (.cls k)),
    QThm S (imp (symDesc (bCl ʻₖ α) fun κ => β ∈ₖ κ)
      (symDesc (bCl ʻₖ α) fun κ => β ∩ₖ γ ∈ₖ κ))

/- ✱60·42 `⊢ : β ∈ Clʻα . γ ⊂ β . ∃!γ . ⊃ . γ ∈ Cl exʻα` -/
def b60_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α β γ : Sym V (.cls k)),
    QThm S (imp (QF.and (QF.and (symDesc (bCl ʻₖ α) fun κ => β ∈ₖ κ) (γ ⊂ₖ β)) (∃!ₖ γ))
      (symDesc (bClEx ʻₖ α) fun κ => γ ∈ₖ κ))

/- ✱60·43 `⊢ : β, γ ∈ Clʻα . ≡ . β ∪ γ ∈ Clʻα` -/
def b60_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S]
    (α : Sym V (.cls k)) {β γ : Sym V (.cls k)} (hβ : QThm S (symGiven β)) (hγ : QThm S (symGiven γ)),
    QThm S (iff (QF.and (symDesc (bCl ʻₖ α) fun κ => β ∈ₖ κ) (symDesc (bCl ʻₖ α) fun κ => γ ∈ₖ κ))
      (symDesc (bCl ʻₖ α) fun κ => β ∪ₖ γ ∈ₖ κ))

/- ✱60·44 `⊢ : β ∈ Clʻα . γ ∈ Cl exʻα . ⊃ . β ∪ γ ∈ Cl exʻα` -/
def b60_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α β γ : Sym V (.cls k)),
    QThm S (imp (QF.and (symDesc (bCl ʻₖ α) fun κ => β ∈ₖ κ) (symDesc (bClEx ʻₖ α) fun κ => γ ∈ₖ κ))
      (symDesc (bClEx ʻₖ α) fun κ => β ∪ₖ γ ∈ₖ κ))

/- ✱60·45 `⊢ : ρ ∈ Clʻ(α ∪ β) . ≡ . (∃γ, δ) . γ ∈ Clʻα . δ ∈ Clʻβ . ρ = γ ∪ δ` -/
def b60_45 : Prop :=
  ∀ (S : Sys V) [Reducibility S]
    (ρ : Sym V (.cls k)) {α β : Sym V (.cls k)} (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β)),
    QThm S (iff (symDesc (bCl ʻₖ (α ∪ₖ β)) fun κ => ρ ∈ₖ κ)
      (symEx fun γ => symEx fun δ =>
        QF.and (QF.and (symDesc (bCl ʻₖ α) fun κ => γ ∈ₖ κ) (symDesc (bCl ʻₖ β) fun κ => δ ∈ₖ κ))
          (ρ =ₖ γ ∪ₖ δ)))

/- ✱60·5 `⊢ . sʻClʻα = α` -/
def b60_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bCl ʻₖ α) fun κ => sʻκ =ₖ α)

/- ✱60·501 `⊢ . sʻCl exʻα = α` -/
def b60_501 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bClEx ʻₖ α) fun κ => sʻκ =ₖ α)

/- ✱60·51 `⊢ . pʻClʻα = Λ` -/
def b60_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bCl ʻₖ α) fun κ => pʻκ =ₖ Λₖ)

/- ✱60·52 `⊢ : sʻκ ⊂ β . ≡ . κ ⊂ Clʻβ` -/
def b60_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)),
    QThm S (iff (sʻκ ⊂ₖ β) (symDesc (bCl ʻₖ β) fun μ => κ ⊂ₖ μ))

/- ✱60·53 `⊢ : β ⊂ pʻκ . ≡ . β ∈ pʻClʻʻκ` -/
def b60_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) (κ : Sym V (.cls (.cls k))),
    QThm S (iff (β ⊂ₖ pʻκ) (β ∈ₖ pʻ(bCl ʻʻₖ κ)))

/- ✱60·54 `⊢ . Clʻpʻκ = pʻClʻʻκ` -/
def b60_54 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (symDesc (bCl ʻₖ pʻκ) fun μ => μ =ₖ pʻ(bCl ʻʻₖ κ))

/- ✱60·55 `⊢ : Clʻα = Clʻβ . ≡ . α = β` -/
def b60_55 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α β : Sym V (.cls k)),
    QThm S (iff (symDesc (bCl ʻₖ α) fun κ => symDesc (bCl ʻₖ β) fun μ => κ =ₖ μ) (α =ₖ β))

/- ✱60·56 `⊢ : Cl exʻα = Cl exʻβ . ≡ . α = β` -/
def b60_56 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α β : Sym V (.cls k)),
    QThm S (iff (symDesc (bClEx ʻₖ α) fun κ => symDesc (bClEx ʻₖ β) fun μ => κ =ₖ μ) (α =ₖ β))

/- ✱60·57 `⊢ . κ ⊂ Clʻsʻκ` -/
def b60_57 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (symDesc (bCl ʻₖ sʻκ) fun μ => κ ⊂ₖ μ)

/- ✱60·6 `⊢ : x ∈ α . ⊃ . ιʻx ∈ Cl exʻα` -/
def b60_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)),
    QThm S (imp (x ∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β =>
      symDesc (bClEx ʻₖ α) fun κ => β ∈ₖ κ))

/- ✱60·61 `⊢ . ιʻʻα ⊂ Cl exʻα` -/
def b60_61 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bClEx ʻₖ α) fun κ => ιₖ ʻʻₖ α ⊂ₖ κ)

/- ✱60·62 `⊢ : x, y ∈ α . ⊃ . ιʻx ∪ ιʻy ∈ Cl exʻα` -/
def b60_62 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x y : Sym V k) (α : Sym V (.cls k)),
    QThm S (imp (QF.and (x ∈ₖ α) (y ∈ₖ α)) (symDesc (ιₖ ʻₖ x) fun β =>
      symDesc (ιₖ ʻₖ y) fun γ => symDesc (bClEx ʻₖ α) fun κ => β ∪ₖ γ ∈ₖ κ))

/- ✱60·7 `⊢ . Clʻα ∈ Cls²` -/
def b60_7 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (bCl ʻₖ α) fun κ => symDesc bClsSq fun μ => κ ∈ₖ μ)

/- ✱60·71 `⊢ . Cls² = ClʻCls` -/
def b60_71 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (bClsSq (k := k)) fun μ =>
      symDesc (bCl ʻₖ 𝐂𝐥𝐬ₖ) fun ν => μ =ₖ ν)

/- ✱60·72 `⊢ . Cls³ = ClʻCls²` -/
def b60_72 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (bClsCube (k := k)) fun μ =>
      symDesc (symFnVia bCl (fun X => X) bClsSq) fun ν => μ =ₖ ν)

/- ## ✱61 -/

/- ✱61·01 `Rl = λ̂P̂{λ = R̂(R ⪽ P)}  Df` -/
@[reducible] def bRl : Sym V (.rel (.cls (.rel k l)) (.rel k l)) :=
  fun lam P => symEq lam (fun R => R ⪽ₖ P)

/- ✱61·02 `Rl ex = λ̂P̂{λ = R̂(R ⪽ P . ∃̇!R)}  Df` -/
@[reducible] def bRlEx : Sym V (.rel (.cls (.rel k l)) (.rel k l)) :=
  fun lam P => symEq lam (fun R => QF.and (R ⪽ₖ P) (∃̇!ₖ R))

/- ✱61·03 `Rel² = Rlʻ(Rel ↑ Rel)  Df` -/
@[reducible] def bRelSq : Sym V (.cls (.rel (.rel k l) (.rel m n))) → QF V :=
  bRl ʻₖ (𝐑𝐞𝐥ₖ ⇡ₖ 𝐑𝐞𝐥ₖ)

/- ✱61·04 `Rel³ = Rlʻ(Rel² ↑ Rel²)  Df` -/
@[reducible] def bRelCube :
    Sym V (.cls (.rel (.rel (.rel k l) (.rel m n)) (.rel (.rel a b) (.rel c d)))) → QF V :=
  fun X => symDesc bRelSq fun A => symDesc bRelSq fun B => symHolds X bRl (A ⇡ₖ B)

/- ✱61·1 `⊢ : λ Rl P . ≡ . λ = R̂(R ⪽ P)` -/
def b61_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (iff (symHolds lam bRl P) (lam =ₖ fun R => R ⪽ₖ P))

/- ✱61·11 `⊢ : λ Rl ex P . ≡ . λ = R̂(R ⪽ P . ∃̇!R)` -/
def b61_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (iff (symHolds lam bRlEx P) (lam =ₖ fun R => QF.and (R ⪽ₖ P) (∃̇!ₖ R)))

/- ✱61·12 `⊢ . RlʻP = R̂(R ⪽ P)` -/
def b61_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symDesc (bRl ʻₖ P) fun lam => lam =ₖ fun R => R ⪽ₖ P)

/- ✱61·13 `⊢ . Rl exʻP = R̂(R ⪽ P . ∃̇!R)` -/
def b61_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symDesc (bRlEx ʻₖ P) fun lam => lam =ₖ fun R => QF.and (R ⪽ₖ P) (∃̇!ₖ R))

/- ✱61·14 `⊢ . ∃!RlʻP` -/
def b61_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symE (bRl ʻₖ P))

/- ✱61·15 `⊢ . ∃!Rl exʻP` -/
def b61_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symE (bRlEx ʻₖ P))

/- ✱61·2 `⊢ : R ∈ RlʻP . ≡ . R ⪽ P` -/
def b61_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P R : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (hR : QThm S (symGiven R)),
    QThm S (iff (symDesc (bRl ʻₖ P) fun lam => R ∈ₖ lam) (R ⪽ₖ P))

/- ✱61·21 `⊢ : R ∈ Rl exʻP . ≡ . R ⪽ P . ∃̇!R` -/
def b61_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P R : Sym V (.rel k l)),
    QThm S (iff (symDesc (bRlEx ʻₖ P) fun lam => R ∈ₖ lam) (QF.and (R ⪽ₖ P) (∃̇!ₖ R)))

/- ✱61·22 `⊢ : R ∈ Rl exʻP . ≡ . R ∈ RlʻP . ∃̇!R` -/
def b61_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P R : Sym V (.rel k l)),
    QThm S (iff (symDesc (bRlEx ʻₖ P) fun lam => R ∈ₖ lam)
      (QF.and (symDesc (bRl ʻₖ P) fun lam => R ∈ₖ lam) (∃̇!ₖ R)))

/- ✱61·23 `⊢ : R ∈ Rl exʻP . ≡ . R ∈ RlʻP − ιʻΛ̇` -/
def b61_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P R : Sym V (.rel k l)),
    QThm S (iff (symDesc (bRlEx ʻₖ P) fun lam => R ∈ₖ lam)
      (symDesc (bRl ʻₖ P) fun lam => symDesc (ιₖ ʻₖ Λ̇ₖ) fun μ => R ∈ₖ lam −ₖ μ))

/- ✱61·24 `⊢ . Rl exʻP = RlʻP − ιʻΛ̇` -/
def b61_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symDesc (bRlEx ʻₖ P) fun lam => symDesc (bRl ʻₖ P) fun μ =>
      symDesc (ιₖ ʻₖ Λ̇ₖ) fun ν => lam =ₖ μ −ₖ ν)

/- ✱61·3 `⊢ . Λ̇ ∈ RlʻP` -/
def b61_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symDesc (bRl ʻₖ P) fun lam => Λ̇ₖ ∈ₖ lam)

/- ✱61·31 `⊢ . Λ̇ ∈ RlʻP` -/
def b61_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symDesc (bRl ʻₖ P) fun lam => ∃!ₖ lam)

/- ✱61·32 `⊢ . RlʻΛ̇ = ιʻΛ̇` -/
def b61_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (bRl ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun lam => symDesc (ιₖ ʻₖ Λ̇ₖ) fun μ => lam =ₖ μ)

/- ✱61·321 `⊢ : P = Λ̇ . ≡ . RlʻP = ιʻP` -/
def b61_321 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)),
    QThm S (iff (P =ₖ Λ̇ₖ) (symDesc (bRl ʻₖ P) fun lam => symDesc (ιₖ ʻₖ P) fun μ => lam =ₖ μ))

/- ✱61·33 `⊢ . Rl exʻΛ̇ = Λ ∩ Rel` -/
def b61_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (bRlEx ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun lam => lam =ₖ Λₖ ∩ₖ 𝐑𝐞𝐥ₖ)

/- ✱61·34 `⊢ . P ∈ RlʻP` -/
def b61_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symDesc (bRl ʻₖ P) fun lam => P ∈ₖ lam)

/- ✱61·35 `⊢ : ∃̇!P . ⊃ . P ∈ Rl exʻP` -/
def b61_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)),
    QThm S (imp (∃̇!ₖ P) (symDesc (bRlEx ʻₖ P) fun lam => P ∈ₖ lam))

/- ✱61·36 `⊢ : ∃̇!P . ⊃ . ∃!Rl exʻP` -/
def b61_36 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)),
    QThm S (imp (∃̇!ₖ P) (symDesc (bRlEx ʻₖ P) fun lam => ∃!ₖ lam))

/- ✱61·361 `⊢ : ∃̇!P . ≡ . ∃!Rl exʻP` -/
def b61_361 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)),
    QThm S (iff (∃̇!ₖ P) (symDesc (bRlEx ʻₖ P) fun lam => ∃!ₖ lam))

/- ✱61·362 `⊢ . Rlʻ(x ↓ y) = ιʻΛ̇ ∪ ιʻ(x ↓ y)` -/
def b61_362 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (symDesc (symFnCouple bRl x y) fun lam => symDesc (ιₖ ʻₖ Λ̇ₖ) fun μ =>
      symDesc (symFnCouple ιₖ x y) fun ν => lam =ₖ μ ∪ₖ ν)

/- ✱61·37 `⊢ . Rl exʻ(x ↓ y) = ιʻ(x ↓ y)` -/
def b61_37 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (symDesc (symFnCouple bRlEx x y) fun lam =>
      symDesc (symFnCouple ιₖ x y) fun μ => lam =ₖ μ)

/- ✱61·371 `⊢ : R ∈ 2̇ . ⊃ . RlʻR = ιʻΛ̇ ∪ ιʻR` -/
def b61_371 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ 𝟐̇ₖ) (symDesc (bRl ʻₖ R) fun lam =>
      symDesc (ιₖ ʻₖ Λ̇ₖ) fun μ => symDesc (ιₖ ʻₖ R) fun ν => lam =ₖ μ ∪ₖ ν))

/- ✱61·372 `⊢ : R ∈ 2̇ . ⊃ . RlʻR ⊂ 0ᵣ ∪ 2̇` -/
def b61_372 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ 𝟐̇ₖ) (symDesc (bRl ʻₖ R) fun lam => symDesc 𝟎ᵣₖ fun μ => lam ⊂ₖ μ ∪ₖ 𝟐̇ₖ))

/- ✱61·373 `⊢ : R ∈ 2ᵣ . ⊃ . RlʻR ⊂ 0ᵣ ∪ 2ᵣ` -/
def b61_373 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (imp (R ∈ₖ 𝟐ᵣₖ) (symDesc (bRl ʻₖ R) fun lam => symDesc 𝟎ᵣₖ fun μ => lam ⊂ₖ μ ∪ₖ 𝟐ᵣₖ))

/- ✱61·38 `⊢ : R ∈ 2̇ . ≡ . Rl exʻR = ιʻR` -/
def b61_38 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ 𝟐̇ₖ) (symDesc (bRlEx ʻₖ R) fun lam => symDesc (ιₖ ʻₖ R) fun μ => lam =ₖ μ))

/- ✱61·39 `⊢ . Rlʻ(x ↓ y ⊍ z ↓ w) = ιʻΛ̇ ∪ ιʻ(x ↓ y) ∪ ιʻ(z ↓ w) ∪ ιʻ(x ↓ y ⊍ z ↓ w)` -/
def b61_39 : Prop :=
  ∀ (S : Sys V) [Reducibility S]
    {x : Sym V k} {y : Sym V l} {z : Sym V k} {w : Sym V l}
    (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) (hz : QThm S (symGiven z)) (hw : QThm S (symGiven w)),
    QThm S (symDesc (symFnCouples bRl x y z w) fun lam => symDesc (ιₖ ʻₖ Λ̇ₖ) fun μ =>
      symDesc (symFnCouple ιₖ x y) fun ν => symDesc (symFnCouple ιₖ z w) fun ξ =>
      symDesc (symFnCouples ιₖ x y z w) fun π => lam =ₖ μ ∪ₖ ν ∪ₖ ξ ∪ₖ π)

/- ✱61·391 `⊢ : P, Q ∈ 2 . ⊃ . Rlʻ(P ⊍ Q) = ιʻΛ̇ ∪ ιʻP ∪ ιʻQ ∪ ιʻ(P ⊍ Q)` -/
def b61_391 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P Q : Sym V (.rel k l)),
    QThm S (imp (QF.and (P ∈ₖ 𝟐̇ₖ) (Q ∈ₖ 𝟐̇ₖ))
      (symDesc (bRl ʻₖ (P ⊍ₖ Q)) fun lam => symDesc (ιₖ ʻₖ Λ̇ₖ) fun μ =>
        symDesc (ιₖ ʻₖ P) fun ν => symDesc (ιₖ ʻₖ Q) fun ξ =>
        symDesc (ιₖ ʻₖ (P ⊍ₖ Q)) fun π => lam =ₖ μ ∪ₖ ν ∪ₖ ξ ∪ₖ π))

/- ✱61·4 `⊢ : Q ∈ RlʻP . R ⪽ Q . ⊃ . R ∈ RlʻP` -/
def b61_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P Q : Sym V (.rel k l)) {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (imp (QF.and (symDesc (bRl ʻₖ P) fun lam => Q ∈ₖ lam) (R ⪽ₖ Q))
      (symDesc (bRl ʻₖ P) fun lam => R ∈ₖ lam))

/- ✱61·41 `⊢ : Q ∈ RlʻP . ⊃ . Q ∩̇ R ∈ RlʻP` -/
def b61_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P Q R : Sym V (.rel k l)),
    QThm S (imp (symDesc (bRl ʻₖ P) fun lam => Q ∈ₖ lam)
      (symDesc (bRl ʻₖ P) fun lam => Q ∩̇ₖ R ∈ₖ lam))

/- ✱61·42 `⊢ : Q ∈ RlʻP . R ⪽ Q . ∃̇!R . ⊃ . R ∈ Rl exʻP` -/
def b61_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P Q R : Sym V (.rel k l)),
    QThm S (imp (QF.and (QF.and (symDesc (bRl ʻₖ P) fun lam => Q ∈ₖ lam) (R ⪽ₖ Q)) (∃̇!ₖ R))
      (symDesc (bRlEx ʻₖ P) fun lam => R ∈ₖ lam))

/- ✱61·43 `⊢ : Q, R ∈ RlʻP . ≡ . Q ⊍ R ∈ RlʻP` -/
def b61_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S]
    (P : Sym V (.rel k l)) {Q R : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) (hR : QThm S (symGiven R)),
    QThm S (iff (QF.and (symDesc (bRl ʻₖ P) fun lam => Q ∈ₖ lam) (symDesc (bRl ʻₖ P) fun lam => R ∈ₖ lam))
      (symDesc (bRl ʻₖ P) fun lam => Q ⊍ₖ R ∈ₖ lam))

/- ✱61·44 `⊢ : Q ∈ RlʻP . R ∈ Rl exʻP . ⊃ . Q ⊍ R ∈ Rl exʻP` -/
def b61_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P Q R : Sym V (.rel k l)),
    QThm S (imp (QF.and (symDesc (bRl ʻₖ P) fun lam => Q ∈ₖ lam) (symDesc (bRlEx ʻₖ P) fun lam => R ∈ₖ lam))
      (symDesc (bRlEx ʻₖ P) fun lam => Q ⊍ₖ R ∈ₖ lam))

/- ✱61·5 `⊢ . ṡʻRlʻP = P` -/
def b61_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symDesc (bRl ʻₖ P) fun lam => ṡʻlam =ₖ P)

/- ✱61·501 `⊢ . ṡʻRl exʻP = P` -/
def b61_501 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symDesc (bRlEx ʻₖ P) fun lam => ṡʻlam =ₖ P)

/- ✱61·51 `⊢ . ṗʻRlʻP = Λ̇` -/
def b61_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symDesc (bRl ʻₖ P) fun lam => ṗʻlam =ₖ Λ̇ₖ)

/- ✱61·52 `⊢ : ṡʻλ ⪽ Q . ≡ . λ ⊂ RlʻQ` -/
def b61_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)),
    QThm S (iff (ṡʻlam ⪽ₖ Q) (symDesc (bRl ʻₖ Q) fun μ => lam ⊂ₖ μ))

/- ✱61·53 `⊢ : Q ⪽ ṗʻλ . ≡ . Q ∈ pʻRlʻʻλ` -/
def b61_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) (lam : Sym V (.cls (.rel k l))),
    QThm S (iff (Q ⪽ₖ ṗʻlam) (Q ∈ₖ pʻ(bRl ʻʻₖ lam)))

/- ✱61·54 `⊢ . Rlʻṗʻλ = pʻRlʻʻλ` -/
def b61_54 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (symDesc (bRl ʻₖ ṗʻlam) fun μ => μ =ₖ pʻ(bRl ʻʻₖ lam))

/- ✱61·55 `⊢ . RlʻP = RlʻQ . ≡ . P = Q` -/
def b61_55 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P Q : Sym V (.rel k l)),
    QThm S (iff (symDesc (bRl ʻₖ P) fun lam => symDesc (bRl ʻₖ Q) fun μ => lam =ₖ μ) (P =ₖ Q))

/- ✱61·56 `⊢ . Rl exʻP = Rl exʻQ . ≡ . P = Q` -/
def b61_56 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P Q : Sym V (.rel k l)),
    QThm S (iff (symDesc (bRlEx ʻₖ P) fun lam => symDesc (bRlEx ʻₖ Q) fun μ => lam =ₖ μ) (P =ₖ Q))

/- ✱61·6 `⊢ : x P y . ⊃ . x ↓ y ∈ Rl exʻP` -/
def b61_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (P : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp (symHolds x P y) (symCouple x y fun Q => symDesc (bRlEx ʻₖ P) fun lam => Q ∈ₖ lam))

/- ✱61·62 `⊢ : x P y . z P w . ⊃ . x ↓ y ⊍ z ↓ w ∈ Rl exʻP` -/
def b61_62 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (P : Sym V (.rel k l)) (y : Sym V l) (z : Sym V k) (w : Sym V l),
    QThm S (imp (QF.and (symHolds x P y) (symHolds z P w))
      (symCouple x y fun Q => symCouple z w fun R => symDesc (bRlEx ʻₖ P) fun lam => Q ⊍ₖ R ∈ₖ lam))

/- ✱61·7 `⊢ . RlʻP ∈ ClʻRel` -/
def b61_7 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)),
    QThm S (symDesc (bRl ʻₖ P) fun lam => symDesc (bCl ʻₖ 𝐑𝐞𝐥ₖ) fun κ => lam ∈ₖ κ)

/- ## ✱62 -/

/- ✱62·01 `∈ = x̂α̂(x ∈ α)  Df` -/
@[reducible] def bMemRel : Sym V (.rel k (.cls k)) := fun x α => x ∈ₖ α

/- ✱62·1 `⊢ : x ∈ α . ≡ . x ∈ α` -/
def b62_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)),
    QThm S (iff (symHolds x bMemRel α) (x ∈ₖ α))

/- ✱62·2 `⊢ . ∈⃗ʻα = α` -/
def b62_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (symDesc (symReferents bMemRel ʻₖ α) fun β => β =ₖ α)

/- ✱62·21 `⊢ . ∈⃖ʻx = α̂(x ∈ α)` -/
def b62_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (symRelata bMemRel ʻₖ x) fun κ => κ =ₖ fun α => x ∈ₖ α)

/- ✱62·22 `⊢ . Dʻ∈ = V` -/
def b62_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (𝐃ₖ ʻₖ (bMemRel (k := k))) fun α => α =ₖ 𝐕ₖ)

/- ✱62·23 `⊢ . ᗡʻ∈ = Cls − ιʻΛ` -/
def b62_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (ᗡₖ ʻₖ (bMemRel (k := k))) fun κ =>
      symDesc (ιₖ ʻₖ Λₖ) fun μ => κ =ₖ 𝐂𝐥𝐬ₖ −ₖ μ)

/- ✱62·231 `⊢ : κ ⊂ ᗡʻ∈ . ≡ . Λ ∼∈ κ` -/
def b62_231 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (iff (symDesc (ᗡₖ ʻₖ bMemRel) fun μ => κ ⊂ₖ μ) (Λₖ ∼∈ₖ κ))

/- ✱62·24 `⊢ . ∈ | ∈̆ = V̇` -/
def b62_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((bMemRel (k := k)) ❘ₖ symConv bMemRel =ₖ 𝐕̇ₖ)

/- ✱62·25 `⊢ . ∈̆ | ∈ = α̂β̂{∃!(α ∩ β)}` -/
def b62_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symConv (bMemRel (k := k)) ❘ₖ bMemRel =ₖ fun α β => ∃!ₖ (α ∩ₖ β))

/- ✱62·26 `⊢ . R = ∈ | R⃗` -/
def b62_26 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (R =ₖ bMemRel ❘ₖ R⃗ₖ)

/- ✱62·3 `⊢ . ∈ʻʻκ = sʻκ` -/
def b62_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (bMemRel ʻʻₖ κ =ₖ sʻκ)

/- ✱62·31 `⊢ . (∈²)⃗ʻκ = sʻκ` -/
def b62_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)),
    QThm S (symDesc (symReferents (bMemRel ❘ₖ bMemRel) ʻₖ κ) fun α => α =ₖ sʻκ)

/- ✱62·32 `⊢ . s = ∈_∈ = (∈²)⃗` -/
def b62_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (QF.and (𝐬ₖ =ₖ symEps (bMemRel (k := k)))
      (symEps (bMemRel (k := k)) =ₖ symReferents (bMemRel ❘ₖ bMemRel)))

/- ✱62·33 `⊢ . ∈⃗ = I ↾ Cls` -/
def b62_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symReferents (bMemRel (k := k)) =ₖ 𝐈ₖ ↾ₖ 𝐂𝐥𝐬ₖ)

/- ✱62·34 `⊢ . P_∈ = sgʻ(P | ∈)` -/
def b62_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)),
    QThm S (symDesc (𝐬𝐠ₖ ʻₖ (P ❘ₖ bMemRel)) fun T => symEps P =ₖ T)

/- ✱62·4 `⊢ . ∈ ↾ κ = x̂α̂(x ∈ α . α ∈ κ)` -/
def b62_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (bMemRel ↾ₖ κ =ₖ fun x α => QF.and (x ∈ₖ α) (α ∈ₖ κ))

/- ✱62·41 `⊢ . ᗡʻ∈ ↾ κ = κ − ιʻΛ` -/
def b62_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (symDesc (ᗡₖ ʻₖ (bMemRel ↾ₖ κ)) fun μ =>
      symDesc (ιₖ ʻₖ Λₖ) fun ν => μ =ₖ κ −ₖ ν)

/- ✱62·42 `⊢ : Λ ∼∈ κ . ⊃ . ᗡʻ∈ ↾ κ = κ` -/
def b62_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)),
    QThm S (imp (Λₖ ∼∈ₖ κ) (symDesc (ᗡₖ ʻₖ (bMemRel ↾ₖ κ)) fun μ => μ =ₖ κ))

/- ✱62·43 `⊢ . Dʻ∈ ↾ κ = sʻκ` -/
def b62_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (symDesc (𝐃ₖ ʻₖ (bMemRel ↾ₖ κ)) fun α => α =ₖ sʻκ)

/- ✱62·44 `⊢ : R ⪽ ∈ . ≡ . (α) . R⃗ʻα ⊂ α` -/
def b62_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k (.cls k))),
    QThm S (iff (R ⪽ₖ bMemRel)
      (symAll fun α => symDesc (R⃗ₖ ʻₖ α) fun β => β ⊂ₖ α))

/- ✱62·45 `⊢ :. R ⪽ ∈ . E‼RʻʻᗡʻR . ≡ : α ∈ ᗡʻR . ⊃_α . Rʻα ∈ α` -/
def b62_45 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k (.cls k))} (hR : QThm S (symGiven R)),
    QThm S (iff (QF.and (R ⪽ₖ bMemRel) (symDesc (ᗡₖ ʻₖ R) fun κ => E‼ₖ R ʻʻ κ))
      (symAll fun α => imp (symDesc (ᗡₖ ʻₖ R) fun κ => α ∈ₖ κ)
        (symDesc (R ʻₖ α) fun x => x ∈ₖ α)))

/- ✱62·5 `⊢ . ῐ ⪽ ∈` -/
def b62_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (ιₖ̆ₖ ⪽ₖ (bMemRel (k := k)))

/- ✱62·51 `⊢ : E!ῐʻα . ⊃ . ῐʻα = ∈ʻα` -/
def b62_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (imp (symE (ιₖ̆ₖ ʻₖ α))
      (symDesc (ιₖ̆ₖ ʻₖ α) fun x => symDesc (bMemRel ʻₖ α) fun y => x =ₖ y))

/- ✱62·52 `⊢ : E! ∈ʻα . ≡ . α ∈ 1 . ≡ . E!ῐʻα` -/
def b62_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (QF.and (iff (symE (bMemRel ʻₖ α)) (α ∈ₖ 𝟏ₖ))
      (iff (α ∈ₖ 𝟏ₖ) (symE (ιₖ̆ₖ ʻₖ α))))

/- ✱62·53 `⊢ : E! ∈ʻα . ⊃ . ∈ʻα = ῐʻα` -/
def b62_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (imp (symE (bMemRel ʻₖ α))
      (symDesc (bMemRel ʻₖ α) fun x => symDesc (ιₖ̆ₖ ʻₖ α) fun y => x =ₖ y))

/- ✱62·54 `⊢ : α ∈ 1 . ⊃ . ∈ʻα = ῐʻα` -/
def b62_54 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (imp (α ∈ₖ 𝟏ₖ)
      (symDesc (bMemRel ʻₖ α) fun x => symDesc (ιₖ̆ₖ ʻₖ α) fun y => x =ₖ y))

/- ✱62·55 `⊢ : κ ⊂ 1 . ⊃ . ∈ ↾ κ = ῐ ↾ κ` -/
def b62_55 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (κ : Sym V (.cls (.cls k))),
    QThm S (imp (κ ⊂ₖ 𝟏ₖ) (bMemRel ↾ₖ κ =ₖ ιₖ̆ₖ ↾ₖ κ))

/- ✱62·56 `⊢ . ∈ ↾ ιʻʻα = ῐ ↾ ιʻʻα = α ↿ ῐ` -/
def b62_56 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (QF.and (bMemRel ↾ₖ (ιₖ ʻʻₖ α) =ₖ ιₖ̆ₖ ↾ₖ (ιₖ ʻʻₖ α))
      (ιₖ̆ₖ ↾ₖ (ιₖ ʻʻₖ α) =ₖ α ↿ₖ ιₖ̆ₖ))

/- ✱62·57 `⊢ . ῐ = ∈ ↾ 1` -/
def b62_57 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (ιₖ̆ₖ =ₖ (bMemRel (k := k)) ↾ₖ 𝟏ₖ)

end PM

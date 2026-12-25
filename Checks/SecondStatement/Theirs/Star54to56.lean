import PM.KindUnits
/- ✱54 to ✱56: PM's propositions as another AI model put them in Lean, not of the maker of the one that wrote the library.
README.md in this folder says from what it worked, what of ours it saw, and what was changed in its text. The numbered propositions
are definitions of propositions here. Their proofs are not supplied. -/

/- Independent statements from PM, vol. I (1910), pp. 376–403. See 54b.txt for readings. -/
namespace PM
open QF
open Arg (Sym)

variable {V : Ty → Type} {k l m n : Arg}

-- Earlier signs from ✱50·01–02, ✱51·01 and ✱52·01.
@[reducible] def b54Id : Sym V (.rel k k) := fun x y => x =ₖ y

@[reducible] def b54J : Sym V (.rel k k) := ∸ₖb54Id

@[reducible] def b54Iota : Sym V (.rel (.cls k) k) := symReferents b54Id

@[reducible] def b54One : Sym V (.cls (.cls k)) :=
  fun α => symEx fun x => symDesc (b54Iota ʻₖ x) fun σ => α =ₖ σ

/- ## ✱54 -/

/- ✱54·01 `0 = ιʻΛ Df` -/
@[reducible] def b54Zero : Sym V (.cls (.cls k)) → QF V := b54Iota ʻₖ (Λₖ : Sym V (.cls k))

/- ✱54·02 `2 = α̂{(∃x,y) . x ≠ y . α = ιʻx ∪ ιʻy} Df` -/
@[reducible] def b54Two : Sym V (.cls (.cls k)) := fun α =>
  symEx fun (x : Sym V k) => symEx fun (y : Sym V k) => QF.and (x ≠ₖ y)
    (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => α =ₖ σ ∪ₖ τ)

/- ✱54·1 `⊢ . 0 = ιʻΛ` -/
def b54_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (b54Zero (k := k)) fun κ => symDesc (b54Iota ʻₖ (Λₖ : Sym V (.cls k))) fun μ => κ =ₖ μ)

/- ✱54·101 `⊢ : α ∈ 2 . ≡ . (∃x,y) . x ≠ y . α = ιʻx ∪ ιʻy` -/
def b54_101 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (α ∈ₖ b54Two) (symEx fun x => symEx fun y => QF.and (x ≠ₖ y)
        (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => α =ₖ σ ∪ₖ τ)))

/- ✱54·102 `⊢ : α ∈ 0 . ≡ . α = Λ` -/
def b54_102 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (symDesc b54Zero fun κ => α ∈ₖ κ) (α =ₖ Λₖ))

/- ✱54·21 `⊢ : ιʻx ∪ ιʻy = ιʻx ∪ ιʻz . ≡ . y = z` -/
def b54_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (y : Sym V k) (z : Sym V k),
    QThm S (iff (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => symDesc (b54Iota ʻₖ x) fun ρ =>
          symDesc (b54Iota ʻₖ z) fun υ => σ ∪ₖ τ =ₖ ρ ∪ₖ υ) (y =ₖ z))

/- ✱54·22 `⊢ :. ιʻx ∪ ιʻy = ιʻz ∪ ιʻw . ≡ : x = z . y = w . ∨ . x = w . y = z` -/
def b54_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (y : Sym V k) (z : Sym V k) (w : Sym V k),
    QThm S (iff (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ =>
          symDesc (b54Iota ʻₖ z) fun ρ => symDesc (b54Iota ʻₖ w) fun υ => σ ∪ₖ τ =ₖ ρ ∪ₖ υ)
      (.or (QF.and (x =ₖ z) (y =ₖ w)) (QF.and (x =ₖ w) (y =ₖ z))))

/- ✱54·25 `⊢ : ιʻx ∪ ιʻy ∈ 1 . ≡ . x = y` -/
def b54_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (y : Sym V k),
    QThm S (iff (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => σ ∪ₖ τ ∈ₖ b54One) (x =ₖ y))

/- ✱54·26 `⊢ : ιʻx ∪ ιʻy ∈ 2 . ≡ . x ≠ y` -/
def b54_26 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)),
    QThm S (iff (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => σ ∪ₖ τ ∈ₖ b54Two) (x ≠ₖ y))

/- ✱54·27 `⊢ . ιʻx ∪ ιʻy ∈ 1 ∪ 2` -/
def b54_27 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)),
    QThm S (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => σ ∪ₖ τ ∈ₖ b54One ∪ₖ b54Two)

/- ✱54·271 `⊢ . 1 ∪ 2 = α̂{(∃x,y) . α = ιʻx ∪ ιʻy}` -/
def b54_271 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((b54One (k := k)) ∪ₖ b54Two =ₖ fun α => symEx fun x => symEx fun y =>
        symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => α =ₖ σ ∪ₖ τ)

/- ✱54·3 `⊢ . 2 = α̂{(∃x) . x ∈ α . α - ιʻx ∈ 1}` -/
def b54_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((b54Two (k := k)) =ₖ fun α => symEx fun x => QF.and (x ∈ₖ α)
      (symDesc (b54Iota ʻₖ x) fun σ => α −ₖ σ ∈ₖ b54One))

/- ✱54·4 `⊢ :. β ⊂ ιʻx ∪ ιʻy . ≡ : β = Λ . ∨ . β = ιʻx . ∨ . β = ιʻy . ∨ . β = ιʻx ∪ ιʻy` -/
def b54_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {β : Sym V (.cls k)} (hβ : QThm S (symGiven β))
    {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V k} (hy : QThm S (symGiven y)),
    QThm S (iff (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => β ⊂ₖ σ ∪ₖ τ)
      (.or (.or (.or (β =ₖ Λₖ) (symDesc (b54Iota ʻₖ x) fun σ => β =ₖ σ)) (symDesc (b54Iota ʻₖ y) fun σ => β =ₖ σ))
        (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => β =ₖ σ ∪ₖ τ)))

/- ✱54.41 `⊢ :: α ∈ 2 . ⊃ :. β ⊂ α . ⊃ : β = Λ . ∨ . β ∈ 1 . ∨ . β ∈ 2` -/
def b54_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)),
    QThm S (imp (α ∈ₖ b54Two) (imp (β ⊂ₖ α) (.or (.or (β =ₖ Λₖ) (β ∈ₖ b54One)) (β ∈ₖ b54Two))))

/- ✱54·411 `⊢ :. α ∈ 2 . ⊃ : β ⊂ α . ⊃ . β ∈ 0 ∪ 1 ∪ 2` -/
def b54_411 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)),
    QThm S (imp (α ∈ₖ b54Two) (imp (β ⊂ₖ α) (symDesc b54Zero fun κ => β ∈ₖ κ ∪ₖ b54One ∪ₖ b54Two)))

/- ✱54·42 `⊢ :: α ∈ 2 . ⊃ :. β ⊂ α . ∃!β . β ≠ α . ≡ . β ∈ ιʻʻα` -/
def b54_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (α ∈ₖ b54Two) (iff (QF.and (QF.and (β ⊂ₖ α) (∃!ₖ β)) (β ≠ₖ α)) (β ∈ₖ b54Iota ʻʻₖ α)))

/- ✱54·43 `⊢ :. α,β ∈ 1 . ⊃ : α ∩ β = Λ . ≡ . α ∪ β ∈ 2` -/
def b54_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (QF.and (α ∈ₖ b54One) (β ∈ₖ b54One)) (iff (α ∩ₖ β =ₖ Λₖ) (α ∪ₖ β ∈ₖ b54Two)))

-- PairExt from PM.KindPairs, restated here to keep the import at PM.KindUnits.
def b54At (S : Sys V) (φ : Sym V k → Sym V l → QF V) (x : Sym V k) (y : Sym V l) : Prop :=
  ∀ u v, QThm S (imp (QF.and (Arg.app k u =ₖ x) (Arg.app l v =ₖ y))
    (iff (φ (Arg.app k u) (Arg.app l v)) (φ x y)))

/- ✱54·44 `⊢ :. z,w ∈ ιʻx ∪ ιʻy . ⊃_{z,w} . φ(z,w) : ≡ . φ(x,x) . φ(x,y) . φ(y,x) . φ(y,y)` -/
def b54_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)) (φ : Sym V k → Sym V k → QF V) (hxx : b54At S φ x x)
    (hxy : b54At S φ x y) (hyx : b54At S φ y x) (hyy : b54At S φ y y),
    QThm S (iff (symAll fun z => symAll fun w => imp (QF.and (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ =>
              z ∈ₖ σ ∪ₖ τ) (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => w ∈ₖ σ ∪ₖ τ)) (φ z w))
      (QF.and (QF.and (QF.and (φ x x) (φ x y)) (φ y x)) (φ y y)))

/- ✱54·441 `⊢ :: z,w ∈ ιʻx ∪ ιʻy . z ≠ w . ⊃_{z,w} . φ(z,w) : ≡ :. x = y : ∨ : φ(x,y) . φ(y,x)` -/
def b54_441 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)) (φ : Sym V k → Sym V k → QF V) (hxy : b54At S φ x y)
    (hyx : b54At S φ y x),
    QThm S (iff (symAll fun z => symAll fun w => imp (QF.and (QF.and (symDesc (b54Iota ʻₖ x) fun σ =>
                symDesc (b54Iota ʻₖ y) fun τ => z ∈ₖ σ ∪ₖ τ) (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ =>
                w ∈ₖ σ ∪ₖ τ)) (z ≠ₖ w)) (φ z w)) (.or (x =ₖ y) (QF.and (φ x y) (φ y x))))

/- ✱54·442 `⊢ :: x ≠ y . ⊃ :. z,w ∈ ιʻx ∪ ιʻy . z ≠ w . ⊃_{z,w} . φ(z,w) : ≡ . φ(x,y) . φ(y,x)` -/
def b54_442 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)) (φ : Sym V k → Sym V k → QF V) (hxy : b54At S φ x y)
    (hyx : b54At S φ y x),
    QThm S (imp (x ≠ₖ y) (iff (symAll fun z => symAll fun w => imp (QF.and (QF.and (symDesc (b54Iota ʻₖ x) fun σ =>
                  symDesc (b54Iota ʻₖ y) fun τ => z ∈ₖ σ ∪ₖ τ) (symDesc (b54Iota ʻₖ x) fun σ =>
                  symDesc (b54Iota ʻₖ y) fun τ => w ∈ₖ σ ∪ₖ τ)) (z ≠ₖ w)) (φ z w)) (QF.and (φ x y) (φ y x))))

/- ✱54·443 `⊢ :: x ≠ y : φ(x,y) . ≡ . φ(y,x) : ⊃ :. z,w ∈ ιʻx ∪ ιʻy . z ≠ w . ⊃_{z,w} . φ(z,w) : ≡ . φ(x,y)` -/
def b54_443 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)) (φ : Sym V k → Sym V k → QF V) (hxy : b54At S φ x y)
    (hyx : b54At S φ y x),
    QThm S (imp (QF.and (x ≠ₖ y) (iff (φ x y) (φ y x))) (iff (symAll fun z => symAll fun w => imp (QF.and (QF.and
              (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => z ∈ₖ σ ∪ₖ τ) (symDesc (b54Iota ʻₖ x) fun σ =>
                  symDesc (b54Iota ʻₖ y) fun τ => w ∈ₖ σ ∪ₖ τ)) (z ≠ₖ w)) (φ z w)) (φ x y)))

/- ✱54·45 `⊢ :. (∃z,w) . z,w ∈ ιʻx ∪ ιʻy . φ(z,w) . ≡ : φ(x,x) . ∨ . φ(x,y) . ∨ . φ(y,x) . ∨ . φ(y,y)` -/
def b54_45 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)) (φ : Sym V k → Sym V k → QF V) (hxx : b54At S φ x x)
    (hxy : b54At S φ x y) (hyx : b54At S φ y x) (hyy : b54At S φ y y),
    QThm S (iff (symEx fun z => symEx fun w => QF.and (QF.and (symDesc (b54Iota ʻₖ x) fun σ =>
              symDesc (b54Iota ʻₖ y) fun τ => z ∈ₖ σ ∪ₖ τ) (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ =>
              w ∈ₖ σ ∪ₖ τ)) (φ z w)) (.or (.or (.or (φ x x) (φ x y)) (φ y x)) (φ y y)))

/- ✱54·451 `⊢ :: ∼φ(x,x) . ∼φ(y,y) . ⊃ :. (∃z,w) . z,w ∈ ιʻx ∪ ιʻy . φ(z,w) . ≡ : φ(x,y) . ∨ . φ(y,x)` -/
def b54_451 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)) (φ : Sym V k → Sym V k → QF V) (hxx : b54At S φ x x)
    (hxy : b54At S φ x y) (hyx : b54At S φ y x) (hyy : b54At S φ y y),
    QThm S (imp (QF.and (.neg (φ x x)) (.neg (φ y y))) (iff (symEx fun z => symEx fun w => QF.and (QF.and
            (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => z ∈ₖ σ ∪ₖ τ) (symDesc (b54Iota ʻₖ x) fun σ =>
                symDesc (b54Iota ʻₖ y) fun τ => w ∈ₖ σ ∪ₖ τ)) (φ z w)) (.or (φ x y) (φ y x))))

/- ✱54·452 `⊢ :: ∼φ(x,x) . ∼φ(y,y) : φ(x,y) . ≡ . φ(y,x) : ⊃ : (∃z,w) . z,w ∈ ιʻx ∪ ιʻy . φ(z,w) . ≡ . φ(x,y)` -/
def b54_452 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)) (φ : Sym V k → Sym V k → QF V) (hxx : b54At S φ x x)
    (hxy : b54At S φ x y) (hyx : b54At S φ y x) (hyy : b54At S φ y y),
    QThm S (imp (QF.and (QF.and (.neg (φ x x)) (.neg (φ y y))) (iff (φ x y) (φ y x))) (iff (symEx fun z =>
            symEx fun w => QF.and (QF.and (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => z ∈ₖ σ ∪ₖ τ)
            (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => w ∈ₖ σ ∪ₖ τ)) (φ z w)) (φ x y)))

/- ✱54·46 `⊢ : (∃z,w) . z,w ∈ ιʻx ∪ ιʻy . z ≠ w . ≡ . x ≠ y` -/
def b54_46 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)),
    QThm S (iff (symEx fun z => symEx fun w => QF.and (QF.and (symDesc (b54Iota ʻₖ x) fun σ =>
              symDesc (b54Iota ʻₖ y) fun τ => z ∈ₖ σ ∪ₖ τ) (symDesc (b54Iota ʻₖ x) fun σ =>
              symDesc (b54Iota ʻₖ y) fun τ => w ∈ₖ σ ∪ₖ τ)) (z ≠ₖ w)) (x ≠ₖ y))

/- ✱54·5 `⊢ :. α ∈ 2 . ⊃ : α ⊂ ιʻz ∪ ιʻw . ≡ . α = ιʻz ∪ ιʻw` -/
def b54_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (z : Sym V k) (w : Sym V k),
    QThm S (imp (α ∈ₖ b54Two) (iff (symDesc (b54Iota ʻₖ z) fun σ => symDesc (b54Iota ʻₖ w) fun τ => α ⊂ₖ σ ∪ₖ τ)
        (symDesc (b54Iota ʻₖ z) fun σ => symDesc (b54Iota ʻₖ w) fun τ => α =ₖ σ ∪ₖ τ)))

/- ✱54·51 `⊢ :. α ∈ 2 . β ∈ 1 ∪ 2 . ⊃ : α ⊂ β . ≡ . α = β` -/
def b54_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (QF.and (α ∈ₖ b54Two) (β ∈ₖ b54One ∪ₖ b54Two)) (iff (α ⊂ₖ β) (α =ₖ β)))

/- ✱54·52 `⊢ :. α,β ∈ 2 . ⊃ : α ⊂ β . ≡ . α = β . ≡ . β ⊂ α` -/
def b54_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (QF.and (α ∈ₖ b54Two) (β ∈ₖ b54Two)) (QF.and (iff (α ⊂ₖ β) (α =ₖ β)) (iff (α =ₖ β) (β ⊂ₖ α))))

/- ✱54·53 `⊢ : α ∈ 2 . x,y ∈ α . x ≠ y . ⊃ . α = ιʻx ∪ ιʻy` -/
def b54_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) (y : Sym V k),
    QThm S (imp (QF.and (QF.and (α ∈ₖ b54Two) (QF.and (x ∈ₖ α) (y ∈ₖ α))) (x ≠ₖ y))
      (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => α =ₖ σ ∪ₖ τ))

/- ✱54·531 `⊢ :. α ∈ 2 . ⊃ : x,y ∈ α . x ≠ y . ≡ . α = ιʻx ∪ ιʻy` -/
def b54_531 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) (y : Sym V k),
    QThm S (imp (α ∈ₖ b54Two) (iff (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y))
        (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => α =ₖ σ ∪ₖ τ)))

/- ✱54·54 `⊢ :. α ∈ 2 . ≡ : x,y ∈ α . x ≠ y . ⊃_{x,y} . α = ιʻx ∪ ιʻy : (∃x,y) . x,y ∈ α . x ≠ y` -/
def b54_54 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)),
    QThm S (iff (α ∈ₖ b54Two) (QF.and (symAll fun x => symAll fun y => imp (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y))
          (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => α =ₖ σ ∪ₖ τ))
        (symEx fun x => symEx fun y => QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y))))

/- ✱54·55 `⊢ . 0 ∪ 1 ∪ 2 = α̂{x,y ∈ α . x ≠ y . ⊃_{x,y} . α = ιʻx ∪ ιʻy}` -/
def b54_55 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (b54Zero (k := k)) fun κ =>
      κ ∪ₖ b54One ∪ₖ b54Two =ₖ fun α =>
        symAll fun x => symAll fun y => imp (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y))
          (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => α =ₖ σ ∪ₖ τ))

/- ✱54·56 `⊢ : α ∼∈ 0 ∪ 1 ∪ 2 . ≡ . (∃x,y,z) . x,y,z ∈ α . x ≠ y . x ≠ z . y ≠ z` -/
def b54_56 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (iff (symDesc b54Zero fun κ => α ∼∈ₖ κ ∪ₖ b54One ∪ₖ b54Two) (symEx fun x => symEx fun y => symEx fun z =>
          QF.and (QF.and (QF.and (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (z ∈ₖ α)) (x ≠ₖ y)) (x ≠ₖ z)) (y ≠ₖ z)))

/- ✱54·6 `⊢ :. α ∩ β = Λ . x,xʻ ∈ α . y,yʻ ∈ β . ⊃ : ιʻx ∪ ιʻy = ιʻxʻ ∪ ιʻyʻ . ≡ . x = xʻ . y = yʻ` -/
def b54_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)) (x : Sym V k) (x' : Sym V k)
    (y : Sym V k) (y' : Sym V k),
    QThm S (imp (QF.and (QF.and (α ∩ₖ β =ₖ Λₖ) (QF.and (x ∈ₖ α) (x' ∈ₖ α))) (QF.and (y ∈ₖ β) (y' ∈ₖ β)))
      (iff (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => symDesc (b54Iota ʻₖ x') fun ρ =>
            symDesc (b54Iota ʻₖ y') fun υ => σ ∪ₖ τ =ₖ ρ ∪ₖ υ) (QF.and (x =ₖ x') (y =ₖ y'))))

/- ## ✱55 -/

/- ✱55·01 `x ↓ y = ιʻx ↑ ιʻy Df` -/
@[reducible] def b55Couple (x : Sym V k) (y : Sym V l) (G : Sym V (.rel k l) → QF V) : QF V :=
  symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => G (σ ⇡ₖ τ)

/- ✱55·02 `Rʻx ↓ y = Rʻ(x ↓ y) Df` -/
@[reducible] def b55Fn (R : Sym V (.rel m (.rel k l))) (x : Sym V k) (y : Sym V l) : Sym V m → QF V :=
  fun u => b55Couple x y fun P => symHolds u R P

-- The two relations of ✱38·01–02.
@[reducible] def b55Left (x : Sym V k) : Sym V (.rel (.rel k l) l) :=
  fun R y => b55Couple x y fun P => R =ₖ P

@[reducible] def b55Right (y : Sym V l) : Sym V (.rel (.rel k l) k) :=
  fun R x => b55Couple x y fun P => R =ₖ P

/- ✱55·1 `⊢ . x ↓ y = ιʻx ↑ ιʻy` -/
def b55_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (b55Couple x y fun P => symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => P =ₖ σ ⇡ₖ τ)

/- ✱55·11 `⊢ . x ↓ʻy = ↓ ιʻx = x ↓ y = ιʻx ↑ ιʻy` -/
def b55_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (QF.and (QF.and (symDesc (b55Left x ʻₖ y) fun P => symDesc (b55Right y ʻₖ x) fun Q => P =ₖ Q)
        (symDesc (b55Right y ʻₖ x) fun Q => b55Couple x y fun P => Q =ₖ P))
      (b55Couple x y fun P => symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => P =ₖ σ ⇡ₖ τ))

/- ✱55·12 `⊢ . E!x ↓ʻy` -/
def b55_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (symE (b55Left x ʻₖ y))

/- ✱55·121 `⊢ . E!x ↓ yʻx` -/
def b55_121 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (symE (b55Right y ʻₖ x))

/- ✱55·122 `⊢ : R(x ↓)y . ≡ . R = x ↓ y` -/
def b55_122 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (iff (symHolds R (b55Left x) y) (b55Couple x y fun P => R =ₖ P))

/- ✱55·123 `⊢ : R(↓ y)x . ≡ . R = x ↓ y` -/
def b55_123 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (iff (symHolds R (b55Right y) x) (b55Couple x y fun P => R =ₖ P))

/- ✱55·13 `⊢ : z(x ↓ y)w . ≡ . z = x . w = y` -/
def b55_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (y : Sym V l) (z : Sym V k) (w : Sym V l),
    QThm S (iff (b55Couple x y fun P => symHolds z P w) (QF.and (z =ₖ x) (w =ₖ y)))

/- ✱55·132 `⊢ . x(x ↓ y)y` -/
def b55_132 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (b55Couple x y fun P => symHolds x P y)

/- ✱55·134 `⊢ . ∃̇!(x ↓ y)` -/
def b55_134 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (b55Couple x y fun P => ∃̇!ₖ P)

/- ✱55·14 `⊢ . x ↓ y = Cnvʻy ↓ x` -/
def b55_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (b55Couple x y fun P => symDesc (b55Fn 𝐂𝐧𝐯ₖ y x) fun Q => P =ₖ Q)

/- ✱55·15 `⊢ . Dʻx ↓ y = ιʻx . ᗡʻx ↓ y = ιʻy . Cʻx ↓ y = ιʻx ∪ ιʻy` -/
def b55_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)),
    QThm S (QF.and (QF.and (symDesc (b55Fn 𝐃ₖ x y) fun γ => symDesc (b54Iota ʻₖ x) fun σ => γ =ₖ σ)
        (symDesc (b55Fn ᗡₖ x y) fun γ => symDesc (b54Iota ʻₖ y) fun σ => γ =ₖ σ)) (symDesc (b55Fn 𝐂ₖ x y) fun γ =>
          symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => γ =ₖ σ ∪ₖ τ))

/- ✱55·16 `⊢ : DʻR = ιʻx . ᗡʻR = ιʻy . ≡ . R = x ↓ y` -/
def b55_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (iff (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (b54Iota ʻₖ x) fun σ => γ =ₖ σ)
        (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (b54Iota ʻₖ y) fun σ => γ =ₖ σ)) (b55Couple x y fun P => R =ₖ P))

/- ✱55·161 `⊢ . x ↓ y = ῐʻR̂(DʻR = ιʻx . ᗡʻR = ιʻy)` -/
def b55_161 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (b55Couple x y fun P =>
      symDesc (b54Iotăₖ ʻₖ (fun (R : Sym V (.rel k l)) =>
        QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (b54Iota ʻₖ x) fun σ => γ =ₖ σ)
          (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (b54Iota ʻₖ y) fun σ => γ =ₖ σ))) fun Q => P =ₖ Q)

/- ✱55·17 `⊢ . x ↓ y = ῐʻ(D⃖ʻιʻx ∩ ᗡ⃖ʻιʻy)` -/
def b55_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (b55Couple x y fun P =>
      symDesc (fun (Q : Sym V (.rel k l)) =>
        symDesc (symFnVia ((𝐃ₖ)⃖ₖ) (fun σ => σ) (b54Iota ʻₖ x)) fun κ =>
          symDesc (symFnVia ((ᗡₖ)⃖ₖ) (fun σ => σ) (b54Iota ʻₖ y)) fun μ =>
            symHolds Q (b54Iotăₖ) (κ ∩ₖ μ)) fun U => P =ₖ U)

/- ✱55·2 `⊢ : x ↓ y = x ↓ z . ≡ . y = z` -/
def b55_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (y : Sym V l) (z : Sym V l),
    QThm S (iff (b55Couple x y fun P => b55Couple x z fun Q => P =ₖ Q) (y =ₖ z))

/- ✱55·201 `⊢ : x ↓ z = y ↓ z . ≡ . x = y` -/
def b55_201 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (y : Sym V k) {z : Sym V l} (hz : QThm S (symGiven z)),
    QThm S (iff (b55Couple x z fun P => b55Couple y z fun Q => P =ₖ Q) (x =ₖ y))

/- ✱55·202 `⊢ : x ↓ y = z ↓ w . ≡ . x = z . y = w . ≡ . y ↓ x = w ↓ z` -/
def b55_202 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (y : Sym V l) (z : Sym V k) (w : Sym V l),
    QThm S (QF.and (iff (b55Couple x y fun P => b55Couple z w fun Q => P =ₖ Q) (QF.and (x =ₖ z) (y =ₖ w)))
      (iff (QF.and (x =ₖ z) (y =ₖ w)) (b55Couple y x fun P => b55Couple w z fun Q => P =ₖ Q)))

/- ✱55·21 `⊢ . ᗡʻx ↓ = V . ᗡʻ ↓ x = V` -/
def b55_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (QF.and (symDesc (ᗡₖ ʻₖ b55Left (l := l) x) fun γ => γ =ₖ 𝐕ₖ)
      (symDesc (ᗡₖ ʻₖ b55Right (k := m) x) fun γ => γ =ₖ 𝐕ₖ))

/- ✱55·22 `⊢ . Dʻx ↓ = R̆{(∃y) . R = x ↓ y}` -/
def b55_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k),
    QThm S (symDesc (𝐃ₖ ʻₖ b55Left (l := l) x) fun γ => γ =ₖ fun R => symEx fun y => b55Couple x y fun P => R =ₖ P)

/- ✱55·221 `⊢ . Dʻ ↓ x = R̆{(∃y) . R = y ↓ x}` -/
def b55_221 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V l),
    QThm S (symDesc (𝐃ₖ ʻₖ b55Right (k := k) x) fun γ => γ =ₖ fun R => symEx fun y => b55Couple y x fun P => R =ₖ P)

/- ✱55·222 `⊢ : R ∈ Dʻx ↓ . ≡ . DʻR = ιʻx . ᗡʻR ∈ 1` -/
def b55_222 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k),
    QThm S (iff (symDesc (𝐃ₖ ʻₖ b55Left x) fun γ => R ∈ₖ γ) (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ =>
            symDesc (b54Iota ʻₖ x) fun σ => γ =ₖ σ) (symDesc (ᗡₖ ʻₖ R) fun γ => γ ∈ₖ b54One)))

/- ✱55·223 `⊢ : R ∈ Dʻ ↓ x . ≡ . ᗡʻR = ιʻx . DʻR ∈ 1` -/
def b55_223 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V l),
    QThm S (iff (symDesc (𝐃ₖ ʻₖ b55Right x) fun γ => R ∈ₖ γ) (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ =>
            symDesc (b54Iota ʻₖ x) fun σ => γ =ₖ σ) (symDesc (𝐃ₖ ʻₖ R) fun γ => γ ∈ₖ b54One)))

/- ✱55·224 `⊢ . Dʻx ↓ ∩ Dʻ ↓ y = ιʻ(x ↓ y)` -/
def b55_224 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (symDesc (𝐃ₖ ʻₖ b55Left x) fun κ => symDesc (𝐃ₖ ʻₖ b55Right y) fun μ =>
        symDesc (b55Fn b54Iota x y) fun ν => κ ∩ₖ μ =ₖ ν)

/- ✱55·23 `⊢ . x ↓ʻʻα = R̂{(∃y) . y ∈ α . R = x ↓ y}` -/
def b55_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (α : Sym V (.cls l)),
    QThm S (b55Left x ʻʻₖ α =ₖ fun R => symEx fun y => QF.and (y ∈ₖ α) (b55Couple x y fun P => R =ₖ P))

/- ✱55·231 `⊢ . ↓ xʻʻα = R̂{(∃y) . y ∈ α . R = y ↓ x}` -/
def b55_231 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V l) (α : Sym V (.cls k)),
    QThm S (b55Right x ʻʻₖ α =ₖ fun R => symEx fun y => QF.and (y ∈ₖ α) (b55Couple y x fun P => R =ₖ P))

/- ✱55·232 `⊢ : ∃! ↓ xʻʻα ∩ ↓ yʻʻβ . ≡ . x = y . ∃!α ∩ β` -/
def b55_232 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V l) (y : Sym V l) (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (iff (∃!ₖ (b55Right x ʻʻₖ α ∩ₖ b55Right y ʻʻₖ β)) (QF.and (x =ₖ y) (∃!ₖ (α ∩ₖ β))))

/- ✱55·233 `⊢ : x ≠ y . ⊃ . ↓ xʻʻα ∩ ↓ yʻʻβ = Λ` -/
def b55_233 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V l) (y : Sym V l) (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (x ≠ₖ y) (b55Right x ʻʻₖ α ∩ₖ b55Right y ʻʻₖ β =ₖ Λₖ))

/- ✱55·24 `⊢ . ṡʻx ↓ʻʻα = ιʻx ↑ α` -/
def b55_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls l)),
    QThm S (symDesc (b54Iota ʻₖ x) fun σ => ṡʻ(b55Left x ʻʻₖ α) =ₖ σ ⇡ₖ α)

/- ✱55·241 `⊢ . ṡʻ ↓ xʻʻα = α ↑ ιʻx` -/
def b55_241 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)),
    QThm S (symDesc (b54Iota ʻₖ x) fun σ => ṡʻ(b55Right x ʻʻₖ α) =ₖ α ⇡ₖ σ)

/- ✱55·25 `⊢ : ∃!α . ⊃ . Dʻʻx ↓ʻʻα = ιʻιʻx` -/
def b55_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls l)),
    QThm S (imp (∃!ₖ α) (symDesc (symFnVia b54Iota (fun σ => σ) (b54Iota ʻₖ x)) fun κ => 𝐃ₖ ʻʻₖ b55Left x ʻʻₖ α =ₖ κ))

/- ✱55·251 `⊢ : ∃!α . ⊃ . ᗡʻʻ ↓ xʻʻα = ιʻιʻx` -/
def b55_251 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)),
    QThm S (imp (∃!ₖ α) (symDesc (symFnVia b54Iota (fun σ => σ) (b54Iota ʻₖ x)) fun κ => ᗡₖ ʻʻₖ b55Right x ʻʻₖ α =ₖ κ))

/- ✱55·26 `⊢ . ᗡʻʻx ↓ʻʻα = ιʻʻα` -/
def b55_26 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls l)),
    QThm S (ᗡₖ ʻʻₖ b55Left x ʻʻₖ α =ₖ b54Iota ʻʻₖ α)

/- ✱55·261 `⊢ . Dʻʻ ↓ xʻʻα = ιʻʻα` -/
def b55_261 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)),
    QThm S (𝐃ₖ ʻʻₖ b55Right x ʻʻₖ α =ₖ b54Iota ʻʻₖ α)

/- ✱55·262 `⊢ . ↓ xʻʻα = ↓ yʻʻβ . ⊃ . α = β` -/
def b55_262 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)),
    QThm S (imp (b55Right x ʻʻₖ α =ₖ b55Right y ʻʻₖ β) (α =ₖ β))

/- ✱55·27 `⊢ . Cʻʻ ↓ xʻʻα = Cʻʻx ↓ʻʻα = β̂{(∃y) . y ∈ α . β = ιʻx ∪ ιʻy}` -/
def b55_27 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)),
    QThm S (QF.and (𝐂ₖ ʻʻₖ b55Right x ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ b55Left x ʻʻₖ α) (𝐂ₖ ʻʻₖ b55Left x ʻʻₖ α =ₖ fun β => symEx fun y =>
          QF.and (y ∈ₖ α) (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => β =ₖ σ ∪ₖ τ)))

/- ✱55·28 `⊢ . ᗡʻx ↓ y = ᗡʻx ↓ z . ≡ . y = z . ≡ . x ↓ y = x ↓ z` -/
def b55_28 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (y : Sym V l) (z : Sym V l),
    QThm S (QF.and (iff (symDesc (b55Fn ᗡₖ x y) fun α => symDesc (b55Fn ᗡₖ x z) fun β => α =ₖ β) (y =ₖ z))
      (iff (y =ₖ z) (b55Couple x y fun P => b55Couple x z fun Q => P =ₖ Q)))

/- ✱55·281 `⊢ . Dʻy ↓ x = Dʻz ↓ x . ≡ . y = z . ≡ . y ↓ x = z ↓ x` -/
def b55_281 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)) (y : Sym V k) (z : Sym V k),
    QThm S (QF.and (iff (symDesc (b55Fn 𝐃ₖ y x) fun α => symDesc (b55Fn 𝐃ₖ z x) fun β => α =ₖ β) (y =ₖ z))
      (iff (y =ₖ z) (b55Couple y x fun P => b55Couple z x fun Q => P =ₖ Q)))

/- ✱55·282 `⊢ : Cʻx ↓ y = Cʻx ↓ z . ≡ . y = z . ≡ . x ↓ y = x ↓ z` -/
def b55_282 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (y : Sym V k) (z : Sym V k),
    QThm S (QF.and (iff (symDesc (b55Fn 𝐂ₖ x y) fun α => symDesc (b55Fn 𝐂ₖ x z) fun β => α =ₖ β) (y =ₖ z))
      (iff (y =ₖ z) (b55Couple x y fun P => b55Couple x z fun Q => P =ₖ Q)))

/- ✱55·283 `⊢ : Cʻy ↓ x = Cʻz ↓ x . ≡ . y = z . ≡ . y ↓ x = z ↓ x` -/
def b55_283 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (y : Sym V k) (z : Sym V k),
    QThm S (QF.and (iff (symDesc (b55Fn 𝐂ₖ y x) fun α => symDesc (b55Fn 𝐂ₖ z x) fun β => α =ₖ β) (y =ₖ z))
      (iff (y =ₖ z) (b55Couple y x fun P => b55Couple z x fun Q => P =ₖ Q)))

/- ✱55·29 `⊢ . ᗡ | (x ↓) = ι` -/
def b55_29 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (ᗡₖ ❘ₖ b55Left (l := l) x =ₖ b54Iota)

/- ✱55·291 `⊢ . D | (↓ x) = ι` -/
def b55_291 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)),
    QThm S (𝐃ₖ ❘ₖ b55Right (k := k) x =ₖ b54Iota)

/- ✱55·292 `⊢ . C | (x ↓) = C | (↓ x) = α̂ŷ(α = ιʻx ∪ ιʻy)` -/
def b55_292 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k),
    QThm S (QF.and (𝐂ₖ ❘ₖ b55Left x =ₖ 𝐂ₖ ❘ₖ b55Right x) (𝐂ₖ ❘ₖ b55Right x =ₖ fun α y =>
          symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => α =ₖ σ ∪ₖ τ))

/- ✱55·3 `⊢ : xRy . ≡ . x ↓ y ⪽ R . ≡ . ∃̇!(x ↓ y) ⊍ R` -/
def b55_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (QF.and (iff (symHolds x R y) (b55Couple x y fun P => P ⪽ₖ R))
      (iff (b55Couple x y fun P => P ⪽ₖ R) (b55Couple x y fun P => ∃̇!ₖ (P ∩̇ₖ R))))

/- ✱55·31 `⊢ : x ↓ y = z ↓ w . ≡ . z(x ↓ y)w . ≡ . x(z ↓ w)y . ≡ . x = z . y = w` -/
def b55_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (y : Sym V l) (z : Sym V k) (w : Sym V l),
    QThm S (QF.and (QF.and
      (iff (b55Couple x y fun P => b55Couple z w fun Q => P =ₖ Q) (b55Couple x y fun P => symHolds z P w))
      (iff (b55Couple x y fun P => symHolds z P w) (b55Couple z w fun P => symHolds x P y)))
      (iff (b55Couple z w fun P => symHolds x P y) (QF.and (x =ₖ z) (y =ₖ w))))

/- ✱55·32 `⊢ :. x ↓ y ∩̇ z ↓ w = Λ̇ . ≡ : x ≠ z . ∨ . y ≠ w` -/
def b55_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)) {z : Sym V k} (hz : QThm S (symGiven z))
    {w : Sym V l} (hw : QThm S (symGiven w)),
    QThm S (iff (b55Couple x y fun P => b55Couple z w fun Q => P ∩̇ₖ Q =ₖ Λ̇ₖ) (.or (x ≠ₖ z) (y ≠ₖ w)))

/- ✱55·33 `⊢ : xRy . ≡ . x ↓ y ∩̇ R = x ↓ y` -/
def b55_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (iff (symHolds x R y) (b55Couple x y fun P => b55Couple x y fun Q => P ∩̇ₖ R =ₖ Q))

/- ✱55·34 `⊢ : ∃̇!R . R ⪽ x ↓ y . ≡ . R = x ↓ y` -/
def b55_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (iff (QF.and (∃̇!ₖ R) (b55Couple x y fun P => R ⪽ₖ P)) (b55Couple x y fun P => R =ₖ P))

/- ✱55·341 `⊢ :. R ⪽ x ↓ y . ≡ : R = Λ̇ . ∨ . R = x ↓ y` -/
def b55_341 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (iff (b55Couple x y fun P => R ⪽ₖ P) (.or (R =ₖ Λ̇ₖ) (b55Couple x y fun P => R =ₖ P)))

/- ✱55·35 `⊢ : R ∩̇ x ↓ y = Λ . R ⊍ x ↓ y = S . ≡ . xSy . R = S ∸ x ↓ y` -/
def b55_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (T : Sym V (.rel k l))
    (x : Sym V k) (y : Sym V l),
    QThm S (iff (QF.and (b55Couple x y fun P => R ∩̇ₖ P =ₖ Λ̇ₖ) (b55Couple x y fun P => R ⊍ₖ P =ₖ T))
      (QF.and (symHolds x T y) (b55Couple x y fun P => R =ₖ T ∩̇ₖ ∸ₖP)))

/- ✱55·36 `⊢ : xRy . ≡ . (R ∸ x ↓ y) ⊍ x ↓ y = R` -/
def b55_36 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l),
    QThm S (iff (symHolds x R y) (b55Couple x y fun P => b55Couple x y fun Q => (R ∩̇ₖ ∸ₖP) ⊍ₖ Q =ₖ R))

/- ✱55·37 `⊢ : x ∈ α . y ∈ β . ≡ . x ↓ y ⪽ α ↑ β` -/
def b55_37 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (y : Sym V l) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (iff (QF.and (x ∈ₖ α) (y ∈ₖ β)) (b55Couple x y fun P => P ⪽ₖ α ⇡ₖ β))

/- ✱55·4 `⊢ :. a{x ↓ y ⊍ z ↓ w}b . ≡ : a = x . b = y . ∨ . a = z . b = w` -/
def b55_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (a : Sym V k) (b : Sym V l) {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)) {z : Sym V k} (hz : QThm S (symGiven z))
    {w : Sym V l} (hw : QThm S (symGiven w)),
    QThm S (iff (b55Couple x y fun P => b55Couple z w fun Q => symHolds a (P ⊍ₖ Q) b)
      (.or (QF.and (a =ₖ x) (b =ₖ y)) (QF.and (a =ₖ z) (b =ₖ w))))

/- ✱55·41 `⊢ :: R = x ↓ y ⊍ z ↓ w . ⊃ :. aRb . ⊃_{a,b} . φ(a,b) : ≡ . φ(x,y) . φ(z,w)` -/
def b55_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) (z : Sym V k)
    (w : Sym V l) (φ : Sym V k → Sym V l → QF V) (hxy : b54At S φ x y) (hzw : b54At S φ z w),
    QThm S (imp (b55Couple x y fun P => b55Couple z w fun Q => R =ₖ P ⊍ₖ Q)
      (iff (symAll fun a => symAll fun b => imp (symHolds a R b) (φ a b)) (QF.and (φ x y) (φ z w))))

/- ✱55·42 `⊢ :: R = x ↓ y ⊍ z ↓ w . ⊃ :. (∃a,b) . aRb . φ(a,b) . ≡ : φ(x,y) . ∨ . φ(z,w)` -/
def b55_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) (z : Sym V k)
    (w : Sym V l) (φ : Sym V k → Sym V l → QF V) (hxy : b54At S φ x y) (hzw : b54At S φ z w),
    QThm S (imp (b55Couple x y fun P => b55Couple z w fun Q => R =ₖ P ⊍ₖ Q)
      (iff (symEx fun a => symEx fun b => QF.and (symHolds a R b) (φ a b)) (.or (φ x y) (φ z w))))

/- ✱55·43 `⊢ : x ↓ y ⊍ z ↓ w = x ↓ y ⊍ c ↓ d . ≡ . z = c . w = d . ≡ . z ↓ w = c ↓ d` -/
def b55_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)) (z : Sym V k) (w : Sym V l) (c : Sym V k) (d : Sym V l),
    QThm S (QF.and (iff (b55Couple x y fun P => b55Couple z w fun Q => b55Couple x y fun U =>
            b55Couple c d fun W => P ⊍ₖ Q =ₖ U ⊍ₖ W) (QF.and (z =ₖ c) (w =ₖ d)))
      (iff (QF.and (z =ₖ c) (w =ₖ d)) (b55Couple z w fun P => b55Couple c d fun Q => P =ₖ Q)))

/- ✱55·431 `⊢ :. x ↓ y ⊍ z ↓ w = a ↓ b ⊍ c ↓ d . ⊃ : x = a . y = b . z = c . w = d . ∨ . x = c . y = d . z = a . w = b` -/
def b55_431 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (y : Sym V l) (z : Sym V k) (w : Sym V l) (a : Sym V k)
    (b : Sym V l) (c : Sym V k) (d : Sym V l),
    QThm S (imp (b55Couple x y fun P => b55Couple z w fun Q => b55Couple a b fun U => b55Couple c d fun W =>
          P ⊍ₖ Q =ₖ U ⊍ₖ W) (.or (QF.and (QF.and (QF.and (x =ₖ a) (y =ₖ b)) (z =ₖ c)) (w =ₖ d))
        (QF.and (QF.and (QF.and (x =ₖ c) (y =ₖ d)) (z =ₖ a)) (w =ₖ b))))

/- ✱55·44 `⊢ :. x ↓ y ⊍ z ↓ w = a ↓ b ⊍ c ↓ d . ≡ : x = a . y = b . z = c . w = d . ∨ . x = c . y = d . z = a . w = b
    : ≡ : x ↓ y = a ↓ b . z ↓ w = c ↓ d . ∨ . x ↓ y = c ↓ d . z ↓ w = a ↓ b` -/
def b55_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (y : Sym V l) (z : Sym V k) (w : Sym V l) (a : Sym V k)
    (b : Sym V l) (c : Sym V k) (d : Sym V l),
    QThm S (QF.and (iff (b55Couple x y fun P => b55Couple z w fun Q => b55Couple a b fun U => b55Couple c d fun W =>
            P ⊍ₖ Q =ₖ U ⊍ₖ W) (.or (QF.and (QF.and (QF.and (x =ₖ a) (y =ₖ b)) (z =ₖ c)) (w =ₖ d))
          (QF.and (QF.and (QF.and (x =ₖ c) (y =ₖ d)) (z =ₖ a)) (w =ₖ b))))
      (iff (.or (QF.and (QF.and (QF.and (x =ₖ a) (y =ₖ b)) (z =ₖ c)) (w =ₖ d)) (QF.and (QF.and (QF.and (x =ₖ c)
                (y =ₖ d)) (z =ₖ a)) (w =ₖ b))) (.or (QF.and (b55Couple x y fun P => b55Couple a b fun Q => P =ₖ Q)
            (b55Couple z w fun P => b55Couple c d fun Q => P =ₖ Q)) (QF.and (b55Couple x y fun P =>
                b55Couple c d fun Q => P =ₖ Q) (b55Couple z w fun P => b55Couple a b fun Q => P =ₖ Q)))))

/- ✱55·5 `⊢ :. R ⪽ x ↓ y ⊍ z ↓ w . ≡ : R = Λ̇ . ∨ . R = x ↓ y . ∨ . R = z ↓ w . ∨ . R = x ↓ y ⊍ z ↓ w` -/
def b55_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y))
    {z : Sym V k} (hz : QThm S (symGiven z)) {w : Sym V l} (hw : QThm S (symGiven w)),
    QThm S (iff (b55Couple x y fun P => b55Couple z w fun Q => R ⪽ₖ P ⊍ₖ Q)
      (.or (.or (.or (R =ₖ Λ̇ₖ) (b55Couple x y fun P => R =ₖ P)) (b55Couple z w fun P => R =ₖ P))
        (b55Couple x y fun P => b55Couple z w fun Q => R =ₖ P ⊍ₖ Q)))

/- ✱55·51 `⊢ :. R ⪽ x ↓ y ⊍ S . ⊃ : xRy . ∨ . R ⪽ S` -/
def b55_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (x : Sym V k)
    (y : Sym V l),
    QThm S (imp (b55Couple x y fun P => R ⪽ₖ P ⊍ₖ T) (.or (symHolds x R y) (R ⪽ₖ T)))

/- ✱55·52 `⊢ . (ιʻx ∪ ιʻy) ↑ (ιʻz ∪ ιʻw) = x ↓ z ⊍ x ↓ w ⊍ y ↓ z ⊍ y ↓ w` -/
def b55_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)) {z : Sym V l} (hz : QThm S (symGiven z))
    {w : Sym V l} (hw : QThm S (symGiven w)),
    QThm S (symDesc (b54Iota ʻₖ x) fun σ => symDesc (b54Iota ʻₖ y) fun τ => symDesc (b54Iota ʻₖ z) fun ρ =>
        symDesc (b54Iota ʻₖ w) fun υ => b55Couple x z fun P => b55Couple x w fun Q =>
        b55Couple y z fun U => b55Couple y w fun W => (σ ∪ₖ τ) ⇡ₖ (ρ ∪ₖ υ) =ₖ P ⊍ₖ Q ⊍ₖ U ⊍ₖ W)

/- ✱55·521 `⊢ : x ≠ y . ≡ . x ↓ y ⪽ J` -/
def b55_521 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)),
    QThm S (iff (x ≠ₖ y) (b55Couple x y fun P => P ⪽ₖ b54J))

/- ✱55·53 `⊢ :. x ≠ y . ⊃ : CʻR = ιʻx ∪ ιʻy . R ⪽ J . ≡ . ∃̇!R . R ⪽ x ↓ y ⊍ y ↓ x` -/
def b55_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) (y : Sym V k),
    QThm S (imp (x ≠ₖ y) (iff (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => symDesc (b54Iota ʻₖ x) fun σ =>
              symDesc (b54Iota ʻₖ y) fun τ => γ =ₖ σ ∪ₖ τ) (R ⪽ₖ b54J)) (QF.and (∃̇!ₖ R)
          (b55Couple x y fun P => b55Couple y x fun Q => R ⪽ₖ P ⊍ₖ Q))))

/- ✱55·54 `⊢ :: x ≠ y . ⊃ :. CʻR = ιʻx ∪ ιʻy . R ∩̇ R̆ = Λ̇ . ≡ : R = x ↓ y . ∨ . R = y ↓ x` -/
def b55_54 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) (y : Sym V k),
    QThm S (imp (x ≠ₖ y) (iff (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => symDesc (b54Iota ʻₖ x) fun σ =>
              symDesc (b54Iota ʻₖ y) fun τ => γ =ₖ σ ∪ₖ τ) (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ))
        (.or (b55Couple x y fun P => R =ₖ P) (b55Couple y x fun P => R =ₖ P))))

/- ✱55·57 `⊢ . R | (x ↓ y) = R⃗ʻx ↑ ιʻy` -/
def b55_57 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {x : Sym V l} (hx : QThm S (symGiven x))
    {y : Sym V m} (hy : QThm S (symGiven y)),
    QThm S (b55Couple x y fun P => symDesc (R⃗ₖ ʻₖ x) fun α => symDesc (b54Iota ʻₖ y) fun β => R ❘ₖ P =ₖ α ⇡ₖ β)

/- ✱55·571 `⊢ . (x ↓ y) | S = ιʻx ↑ S⃖ʻy` -/
def b55_571 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (T : Sym V (.rel m n)) {x : Sym V l} (hx : QThm S (symGiven x))
    {y : Sym V m} (hy : QThm S (symGiven y)),
    QThm S (b55Couple x y fun P => symDesc (b54Iota ʻₖ x) fun α => symDesc (T⃖ₖ ʻₖ y) fun β => P ❘ₖ T =ₖ α ⇡ₖ β)

/- ✱55·572 `⊢ . R | (x ↓ y) | S = R⃗ʻx ↑ S⃖ʻy` -/
def b55_572 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n))
    {x : Sym V l} (hx : QThm S (symGiven x)) {y : Sym V m} (hy : QThm S (symGiven y)),
    QThm S (b55Couple x y fun P => symDesc (R⃗ₖ ʻₖ x) fun α => symDesc (T⃖ₖ ʻₖ y) fun β => R ❘ₖ P ❘ₖ T =ₖ α ⇡ₖ β)

/- ✱55·573 `⊢ . R | (x ↓ y) | S̆ = R⃗ʻx ↑ S⃗ʻy` -/
def b55_573 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel n m))
    {x : Sym V l} (hx : QThm S (symGiven x)) {y : Sym V m} (hy : QThm S (symGiven y)),
    QThm S (b55Couple x y fun P => symDesc (R⃗ₖ ʻₖ x) fun α => symDesc (T⃗ₖ ʻₖ y) fun β => R ❘ₖ P ❘ₖ T̆ₖ =ₖ α ⇡ₖ β)

/- ✱55·58 `⊢ : E!Rʻx . ⊃ . R | (x ↓ y) = (Rʻx) ↓ y` -/
def b55_58 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V l)
    {y : Sym V m} (hy : QThm S (symGiven y)),
    QThm S (imp (symE (R ʻₖ x)) (b55Couple x y fun P => symDesc (R ʻₖ x) fun u => b55Couple u y fun Q => R ❘ₖ P =ₖ Q))

/- ✱55·581 `⊢ : E!S̆ʻy . ⊃ . (x ↓ y) | S = x ↓ (S̆ʻy)` -/
def b55_581 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (T : Sym V (.rel m n)) {x : Sym V l} (hx : QThm S (symGiven x))
    (y : Sym V m),
    QThm S (imp (symE (T̆ₖ ʻₖ y)) (b55Couple x y fun P => symDesc (T̆ₖ ʻₖ y) fun v =>
          b55Couple x v fun Q => P ❘ₖ T =ₖ Q))

/- ✱55·582 `⊢ : E!Rʻx . E!S̆ʻy . ⊃ . R | (x ↓ y) | S = (Rʻx) ↓ (S̆ʻy)` -/
def b55_582 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m n)) (x : Sym V l)
    (y : Sym V m),
    QThm S (imp (QF.and (symE (R ʻₖ x)) (symE (T̆ₖ ʻₖ y))) (b55Couple x y fun P => symDesc (R ʻₖ x) fun u =>
          symDesc (T̆ₖ ʻₖ y) fun v => b55Couple u v fun Q => R ❘ₖ P ❘ₖ T =ₖ Q))

/- ✱55·583 `⊢ : E!Rʻx . E!Sʻy . ⊃ . R | (x ↓ y) | S̆ = (Rʻx) ↓ (Sʻy)` -/
def b55_583 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel n m)) (x : Sym V l)
    (y : Sym V m),
    QThm S (imp (QF.and (symE (R ʻₖ x)) (symE (T ʻₖ y))) (b55Couple x y fun P => symDesc (R ʻₖ x) fun u =>
          symDesc (T ʻₖ y) fun v => b55Couple u v fun Q => R ❘ₖ P ❘ₖ T̆ₖ =ₖ Q))

/- ✱55·6 `⊢ . (R ‖ S̆)ʻ(z ↓ w) = R⃗ʻz ↑ S⃗ʻw` -/
def b55_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel n m))
    {z : Sym V l} (hz : QThm S (symGiven z)) {w : Sym V m} (hw : QThm S (symGiven w)),
    QThm S (symDesc (b55Fn (R ‖ₖ T̆ₖ) z w) fun P => symDesc (R⃗ₖ ʻₖ z) fun α =>
        symDesc (T⃗ₖ ʻₖ w) fun β => P =ₖ α ⇡ₖ β)

/- ✱55·61 `⊢ : E!Rʻz . E!Sʻw . ⊃ . (R ‖ S̆)ʻ(z ↓ w) = (Rʻz) ↓ (Sʻw)` -/
def b55_61 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel n m)) (z : Sym V l)
    (w : Sym V m),
    QThm S (imp (QF.and (symE (R ʻₖ z)) (symE (T ʻₖ w))) (symDesc (b55Fn (R ‖ₖ T̆ₖ) z w) fun P =>
          symDesc (R ʻₖ z) fun u => symDesc (T ʻₖ w) fun v => b55Couple u v fun Q => P =ₖ Q))

/- ✱55·62 `⊢ : z ≠ w . S = x ↓ z ⊍ y ↓ w . ⊃ . Sʻz = x . Sʻw = y` -/
def b55_62 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (T : Sym V (.rel k l)) (x : Sym V k) (y : Sym V k) (z : Sym V l)
    (w : Sym V l),
    QThm S (imp (QF.and (z ≠ₖ w) (b55Couple x z fun P => b55Couple y w fun Q => T =ₖ P ⊍ₖ Q))
      (QF.and (symDesc (T ʻₖ z) fun u => u =ₖ x) (symDesc (T ʻₖ w) fun u => u =ₖ y)))

/- ✱55·621 `⊢ : x ≠ y . S = x ↓ z ⊍ y ↓ w . ⊃ . S̆ʻx = z . S̆ʻy = w` -/
def b55_621 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (T : Sym V (.rel k l)) (x : Sym V k) (y : Sym V k) (z : Sym V l)
    (w : Sym V l),
    QThm S (imp (QF.and (x ≠ₖ y) (b55Couple x z fun P => b55Couple y w fun Q => T =ₖ P ⊍ₖ Q))
      (QF.and (symDesc (T̆ₖ ʻₖ x) fun u => u =ₖ z) (symDesc (T̆ₖ ʻₖ y) fun u => u =ₖ w)))

/- ✱55·63 `⊢ : ∃̇!Q ∩̇ S . P ‖ Q = R ‖ S . ⊃ . P = R` -/
def b55_63 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (Q : Sym V (.rel m n))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (T : Sym V (.rel m n)),
    QThm S (imp (QF.and (∃̇!ₖ (Q ∩̇ₖ T)) (P ‖ₖ Q =ₖ R ‖ₖ T)) (P =ₖ R))

/- ✱55·631 `⊢ : ∃̇!P ∩̇ R . P ‖ Q = R ‖ S . ⊃ . Q = S` -/
def b55_631 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l))
    {Q : Sym V (.rel m n)} (hQ : QThm S (symGiven Q)) (R : Sym V (.rel k l))
    {T : Sym V (.rel m n)} (hT : QThm S (symGiven T)),
    QThm S (imp (QF.and (∃̇!ₖ (P ∩̇ₖ R)) (P ‖ₖ Q =ₖ R ‖ₖ T)) (Q =ₖ T))

/- ✱55·632 `⊢ : P ‖ Q = R ‖ S . ∃̇!P . ∃̇!Q . ⊃ . ∃̇!P ∩̇ R . ∃̇!Q ∩̇ S` -/
def b55_632 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel m n)) (R : Sym V (.rel k l))
    (T : Sym V (.rel m n)),
    QThm S (imp (QF.and (QF.and (P ‖ₖ Q =ₖ R ‖ₖ T) (∃̇!ₖ P)) (∃̇!ₖ Q)) (QF.and (∃̇!ₖ (P ∩̇ₖ R)) (∃̇!ₖ (Q ∩̇ₖ T))))

/- ✱55·64 `⊢ :. ∃̇!P . ∃̇!Q . ∨ . ∃̇!R . ∃̇!S : ⊃ : P ‖ Q = R ‖ S . ≡ . P = R . Q = S` -/
def b55_64 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel m n)) (R : Sym V (.rel k l))
    (T : Sym V (.rel m n)),
    QThm S (imp (.or (QF.and (∃̇!ₖ P) (∃̇!ₖ Q)) (QF.and (∃̇!ₖ R) (∃̇!ₖ T)))
      (iff (P ‖ₖ Q =ₖ R ‖ₖ T) (QF.and (P =ₖ R) (Q =ₖ T))))

/- ## ✱56 -/

/- ✱56·01 `2̇ = R̂{(∃x,y) . R = x ↓ y} Df` -/
@[reducible] def b56Dot : Sym V (.cls (.rel k l)) := fun R =>
  symEx fun (x : Sym V k) => symEx fun (y : Sym V l) => b55Couple x y fun P => R =ₖ P

/- ✱56·02 `2ᵣ = R̂{(∃x,y) . x ≠ y . R = x ↓ y} Df` -/
@[reducible] def b56Ord : Sym V (.cls (.rel k k)) := fun R =>
  symEx fun (x : Sym V k) => symEx fun (y : Sym V k) => QF.and (x ≠ₖ y) (b55Couple x y fun P => R =ₖ P)

/- ✱56·03 `0ᵣ = ιʻΛ̇ Df` -/
@[reducible] def b56Zero : Sym V (.cls (.rel k l)) → QF V := b54Iota ʻₖ (Λ̇ₖ : Sym V (.rel k l))

/- ✱56·1 `⊢ : R ∈ 2̇ . ≡ . (∃x,y) . R = x ↓ y` -/
def b56_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ b56Dot) (symEx fun x => symEx fun y => b55Couple x y fun P => R =ₖ P))

/- ✱56·101 `⊢ : R ∈ 2̇ . ≡ . DʻR,ᗡʻR ∈ 1` -/
def b56_101 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ b56Dot) (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => γ ∈ₖ b54One)
        (symDesc (ᗡₖ ʻₖ R) fun γ => γ ∈ₖ b54One)))

/- ✱56·102 `⊢ . 2̇ = D̆ʻʻ1 ∩ ᗡ̆ʻʻ1` -/
def b56_102 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((b56Dot (k := k) (l := l)) =ₖ (𝐃ₖ)̆ₖ ʻʻₖ b54One ∩ₖ (ᗡₖ)̆ₖ ʻʻₖ b54One)

/- ✱56·103 `⊢ : R ∈ 2̇ . ⊃ . ∃̇!R` -/
def b56_103 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b56Dot) (∃̇!ₖ R))

/- ✱56·104 `⊢ : R ∈ 0ᵣ . ≡ . R = Λ̇` -/
def b56_104 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (symDesc b56Zero fun μ => R ∈ₖ μ) (R =ₖ Λ̇ₖ))

/- ✱56·11 `⊢ : R ∈ 2ᵣ . ≡ . (∃x,y) . x ≠ y . R = x ↓ y` -/
def b56_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (iff (R ∈ₖ b56Ord) (symEx fun x => symEx fun y => QF.and (x ≠ₖ y) (b55Couple x y fun P => R =ₖ P)))

/- ✱56·111 `⊢ : R ∈ 2ᵣ . ≡ . DʻR,ᗡʻR ∈ 1 . DʻR ∩ ᗡʻR = Λ` -/
def b56_111 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (iff (R ∈ₖ b56Ord) (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => γ ∈ₖ b54One) (symDesc (ᗡₖ ʻₖ R) fun γ =>
              γ ∈ₖ b54One)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ∩ₖ β =ₖ Λₖ)))

/- ✱56·112 `⊢ : R ∈ 2ᵣ . ≡ . DʻR,ᗡʻR ∈ 1 . CʻR ∈ 2` -/
def b56_112 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (iff (R ∈ₖ b56Ord) (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => γ ∈ₖ b54One)
          (symDesc (ᗡₖ ʻₖ R) fun γ => γ ∈ₖ b54One)) (symDesc (𝐂ₖ ʻₖ R) fun γ => γ ∈ₖ b54Two)))

/- ✱56·113 `⊢ . 2ᵣ = 2̇ ∩ C̆ʻʻ2` -/
def b56_113 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((b56Ord (k := k)) =ₖ b56Dot ∩ₖ (𝐂ₖ)̆ₖ ʻʻₖ b54Two)

/- ✱56·114 `⊢ . 2ᵣ = D̆ʻʻ1 ∩ ᗡ̆ʻʻ1 ∩ C̆ʻʻ2` -/
def b56_114 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((b56Ord (k := k)) =ₖ (𝐃ₖ)̆ₖ ʻʻₖ b54One ∩ₖ (ᗡₖ)̆ₖ ʻʻₖ b54One ∩ₖ (𝐂ₖ)̆ₖ ʻʻₖ b54Two)

/- ✱56·12 `⊢ : R ∈ 2ᵣ . ≡ . R ∈ 2̇ . R ⪽ J` -/
def b56_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (iff (R ∈ₖ b56Ord) (QF.and (R ∈ₖ b56Dot) (R ⪽ₖ b54J)))

/- ✱56·121 `⊢ . 2ᵣ ⪽ 2̇` -/
def b56_121 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((b56Ord (k := k)) ⊂ₖ b56Dot)

/- ✱56·122 `⊢ : R ∈ 2ᵣ . ⊃ . ∃̇!R` -/
def b56_122 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (imp (R ∈ₖ b56Ord) (∃̇!ₖ R))

/- ✱56·13 `⊢ . 2̇ - 2ᵣ = R̂{(∃a) . R = a ↓ a}` -/
def b56_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((b56Dot (k := k) (l := k)) −ₖ b56Ord =ₖ fun R => symEx fun a => b55Couple a a fun P => R =ₖ P)

/- ✱56·14 `⊢ . Dʻ(x ↓) = 2̇ ∩ D⃖ʻιʻx` -/
def b56_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (𝐃ₖ ʻₖ b55Left (l := l) x) fun κ =>
      symDesc (symFnVia ((𝐃ₖ)⃖ₖ) (fun σ => σ) (b54Iota ʻₖ x)) fun μ => κ =ₖ b56Dot ∩ₖ μ)

/- ✱56·141 `⊢ . Dʻ ↓ x = 2̇ ∩ ᗡ⃖ʻιʻx` -/
def b56_141 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)),
    QThm S (symDesc (𝐃ₖ ʻₖ b55Right (k := k) x) fun κ =>
      symDesc (symFnVia ((ᗡₖ)⃖ₖ) (fun σ => σ) (b54Iota ʻₖ x)) fun μ => κ =ₖ b56Dot ∩ₖ μ)

/- ✱56·15 `⊢ . Dʻ(x ↓) - ιʻ(x ↓ x) = 2ᵣ ∩ D⃖ʻιʻx` -/
def b56_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (𝐃ₖ ʻₖ b55Left x) fun κ => symDesc (b55Fn b54Iota x x) fun ν =>
        symDesc (symFnVia ((𝐃ₖ)⃖ₖ) (fun σ => σ) (b54Iota ʻₖ x)) fun μ => κ −ₖ ν =ₖ b56Ord ∩ₖ μ)

/- ✱56·151 `⊢ . Dʻ(↓ x) - ιʻ(x ↓ x) = 2ᵣ ∩ ᗡ⃖ʻιʻx` -/
def b56_151 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (symDesc (𝐃ₖ ʻₖ b55Right x) fun κ => symDesc (b55Fn b54Iota x x) fun ν =>
        symDesc (symFnVia ((ᗡₖ)⃖ₖ) (fun σ => σ) (b54Iota ʻₖ x)) fun μ => κ −ₖ ν =ₖ b56Ord ∩ₖ μ)

/- ✱56·16 `⊢ . x ↓ y ∈ 2̇` -/
def b56_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (b55Couple x y fun P => P ∈ₖ b56Dot)

/- ✱56·17 `⊢ : x ↓ y ∈ 2ᵣ . ≡ . y ↓ x ∈ 2ᵣ . ≡ . x ≠ y` -/
def b56_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)),
    QThm S (QF.and (iff (b55Couple x y fun P => P ∈ₖ b56Ord) (b55Couple y x fun P => P ∈ₖ b56Ord))
      (iff (b55Couple y x fun P => P ∈ₖ b56Ord) (x ≠ₖ y)))

/- ✱56·18 `⊢ : x ∼∈ α . ≡ . x ↓ʻʻα ⊂ 2ᵣ . ≡ . ↓ xʻʻα ⊂ 2ᵣ` -/
def b56_18 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)),
    QThm S (QF.and (iff (x ∼∈ₖ α) (b55Left x ʻʻₖ α ⊂ₖ b56Ord))
      (iff (b55Left x ʻʻₖ α ⊂ₖ b56Ord) (b55Right x ʻʻₖ α ⊂ₖ b56Ord)))

/- ✱56·19 `⊢ : R ∈ 2ᵣ . x ∈ DʻR . ≡ . (∃y) . x ≠ y . R = x ↓ y . ≡ . R ∈ x ↓ʻʻ - ιʻx` -/
def b56_19 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k),
    QThm S (QF.and (iff (QF.and (R ∈ₖ b56Ord) (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
        (symEx fun y => QF.and (x ≠ₖ y) (b55Couple x y fun P => R =ₖ P))) (iff (symEx fun y => QF.and (x ≠ₖ y)
          (b55Couple x y fun P => R =ₖ P)) (symDesc (b54Iota ʻₖ x) fun σ => R ∈ₖ b55Left x ʻʻₖ (−ₖσ))))

/- ✱56·191 `⊢ : R ∈ 2ᵣ . x ∈ ᗡʻR . ≡ . (∃y) . x ≠ y . R = y ↓ x . ≡ . R ∈ ↓ xʻʻ - ιʻx` -/
def b56_191 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k),
    QThm S (QF.and (iff (QF.and (R ∈ₖ b56Ord) (symDesc (ᗡₖ ʻₖ R) fun γ => x ∈ₖ γ))
        (symEx fun y => QF.and (x ≠ₖ y) (b55Couple y x fun P => R =ₖ P))) (iff (symEx fun y => QF.and (x ≠ₖ y)
          (b55Couple y x fun P => R =ₖ P)) (symDesc (b54Iota ʻₖ x) fun σ => R ∈ₖ b55Right x ʻʻₖ (−ₖσ))))

/- ✱56·2 `⊢ :. R ∈ 2̇ . ≡ : (∃x,y) : zRw . ≡_{z,w} . z = x . w = y` -/
def b56_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ b56Dot) (symEx fun x => symEx fun y => symAll fun z =>
          symAll fun w => iff (symHolds z R w) (QF.and (z =ₖ x) (w =ₖ y))))

/- ✱56·21 `⊢ :. R ∈ 2̇ . ≡ : ∃̇!R : xRy . zRw . ⊃_{x,y,z,w} . x = z . y = w` -/
def b56_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ b56Dot) (QF.and (∃̇!ₖ R) (symAll fun x => symAll fun y => symAll fun z =>
            symAll fun w => imp (QF.and (symHolds x R y) (symHolds z R w)) (QF.and (x =ₖ z) (y =ₖ w)))))

/- ✱56·22 `⊢ . Λ̇ ∼∈ 2̇` -/
def b56_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (Λ̇ₖ ∼∈ₖ (b56Dot (k := k) (l := l)))

/- ✱56·24 `⊢ . ∃!2̇ . ∃! - 2̇` -/
def b56_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : V k.ty) (y : V l.ty),
    QThm S (QF.and (∃!ₖ (b56Dot (k := k) (l := l))) (∃!ₖ (−ₖ(b56Dot (k := k) (l := l)))))

/- ✱56·25 `⊢ . 2̇ ≠ Λ ∩ Rel . 2̇ ≠ V ∩ Rel` -/
def b56_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : V k.ty) (y : V l.ty),
    QThm S (QF.and ((b56Dot (k := k) (l := l)) ≠ₖ Λₖ ∩ₖ 𝐑𝐞𝐥ₖ) ((b56Dot (k := k) (l := l)) ≠ₖ 𝐕ₖ ∩ₖ 𝐑𝐞𝐥ₖ))

/- ✱56·26 `⊢ :. R ∈ 2̇ ∪ ιʻΛ̇ . ≡ : xRy . zRw . ⊃_{x,y,z,w} . x = z . y = w` -/
def b56_26 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (iff (symDesc (b54Iota ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun μ => R ∈ₖ b56Dot ∪ₖ μ)
      (symAll fun x => symAll fun y => symAll fun z => symAll fun w => imp (QF.and (symHolds x R y)
          (symHolds z R w)) (QF.and (x =ₖ z) (y =ₖ w))))

/- ✱56·261 `⊢ :: R ∈ 2̇ . ⊃ :. S ⪽ R . ≡ : S = Λ . ∨ . S = R` -/
def b56_261 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l))
    {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (imp (R ∈ₖ b56Dot) (iff (T ⪽ₖ R) (.or (T =ₖ Λ̇ₖ) (T =ₖ R))))

/- ✱56·262 `⊢ :. R ∈ 2̇ . ⊃ : S ⪽ R . ∃̇!S . ≡ . S = R` -/
def b56_262 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b56Dot) (iff (QF.and (T ⪽ₖ R) (∃̇!ₖ T)) (T =ₖ R)))

/- ✱56·27 `⊢ :. R ∈ 2̇ . ⊃ : ∃̇!R ∩̇ S . ≡ . R ∩̇ S ∈ 2̇` -/
def b56_27 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b56Dot) (iff (∃̇!ₖ (R ∩̇ₖ T)) (R ∩̇ₖ T ∈ₖ b56Dot)))

/- ✱56·28 `⊢ :. R ∈ 2̇ . ⊃ : ∃̇!R ∩̇ S . ≡ . R ⪽ S . ≡ . R ∩̇ S = R` -/
def b56_28 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ b56Dot) (QF.and (iff (∃̇!ₖ (R ∩̇ₖ T)) (R ⪽ₖ T)) (iff (R ⪽ₖ T) (R ∩̇ₖ T =ₖ R))))

/- ✱56·281 `⊢ :. R ∈ 2ᵣ . ⊃ : ∃̇!R ∩̇ S . ≡ . R ⪽ S . ≡ . R ∩̇ S = R . ≡ . R ∩̇ S ∈ 2ᵣ` -/
def b56_281 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k k)),
    QThm S (imp (R ∈ₖ b56Ord) (QF.and (QF.and (iff (∃̇!ₖ (R ∩̇ₖ T)) (R ⪽ₖ T))
          (iff (R ⪽ₖ T) (R ∩̇ₖ T =ₖ R))) (iff (R ∩̇ₖ T =ₖ R) (R ∩̇ₖ T ∈ₖ b56Ord))))

/- ✱56·29 `⊢ :: P,Q ∈ 2̇ . ⊃ :. P ⪽ Q ⊍ R . ≡ : P = Q . ∨ . P ⪽ R` -/
def b56_29 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)) (R : Sym V (.rel k l)),
    QThm S (imp (QF.and (P ∈ₖ b56Dot) (Q ∈ₖ b56Dot)) (iff (P ⪽ₖ Q ⊍ₖ R) (.or (P =ₖ Q) (P ⪽ₖ R))))

/- ✱56·3 `⊢ :. P,Q ∈ 2̇ . ⊃ : P ⪽ Q . ≡ . P = Q . ≡ . ∃̇!P ∩̇ Q` -/
def b56_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)),
    QThm S (imp (QF.and (P ∈ₖ b56Dot) (Q ∈ₖ b56Dot)) (QF.and (iff (P ⪽ₖ Q) (P =ₖ Q)) (iff (P =ₖ Q) (∃̇!ₖ (P ∩̇ₖ Q)))))

/- ✱56·31 `⊢ :. P,Q ∈ 2̇ . ⊃ : P ≠ Q . ≡ . P ∩̇ Q = Λ̇` -/
def b56_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)),
    QThm S (imp (QF.and (P ∈ₖ b56Dot) (Q ∈ₖ b56Dot)) (iff (P ≠ₖ Q) (P ∩̇ₖ Q =ₖ Λ̇ₖ)))

/- ✱56·32 `⊢ : P ∈ 2̇ . ⊃ . P ∩̇ Q ∈ 2̇ ∪ ιʻΛ̇` -/
def b56_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)),
    QThm S (imp (P ∈ₖ b56Dot) (symDesc (b54Iota ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun μ => P ∩̇ₖ Q ∈ₖ b56Dot ∪ₖ μ))

/- ✱56·33 `⊢ :: P,Q ∈ 2̇ . ⊃ :. R ⪽ P ⊍ Q . ≡ : R = Λ̇ . ∨ . R = P . ∨ . R = Q . ∨ . R = P ⊍ Q` -/
def b56_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)),
    QThm S (imp (QF.and (P ∈ₖ b56Dot) (Q ∈ₖ b56Dot)) (iff (R ⪽ₖ P ⊍ₖ Q)
        (.or (.or (.or (R =ₖ Λ̇ₖ) (R =ₖ P)) (R =ₖ Q)) (R =ₖ P ⊍ₖ Q))))

/- ✱56·34 `⊢ :: P,Q ∈ 2̇ . P ≠ Q . ⊃ :. R ⪽ P ⊍ Q . ∃̇!R . R ≠ P ⊍ Q . ≡ : R = P . ∨ . R = Q` -/
def b56_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k l)) (R : Sym V (.rel k l)),
    QThm S (imp (QF.and (QF.and (P ∈ₖ b56Dot) (Q ∈ₖ b56Dot)) (P ≠ₖ Q))
      (iff (QF.and (QF.and (R ⪽ₖ P ⊍ₖ Q) (∃̇!ₖ R)) (R ≠ₖ P ⊍ₖ Q)) (.or (R =ₖ P) (R =ₖ Q))))

/- ✱56·35 `⊢ : CʻR ∈ 2 . R ∩̇ R̆ = Λ̇ . ⊃ . R ∈ 2ᵣ` -/
def b56_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => γ ∈ₖ b54Two) (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ)) (R ∈ₖ b56Ord))

/- ✱56·36 `⊢ : R ∈ 2ᵣ . ⊃ . CʻR ∈ 2 . R ∩̇ R̆ = Λ̇` -/
def b56_36 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (imp (R ∈ₖ b56Ord) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => γ ∈ₖ b54Two) (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ)))

/- ✱56·37 `⊢ : R ∈ 2ᵣ . ≡ . CʻR ∈ 2 . R ∩̇ R̆ = Λ̇` -/
def b56_37 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)),
    QThm S (iff (R ∈ₖ b56Ord) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => γ ∈ₖ b54Two) (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ)))

/- ✱56·38 `⊢ . 2ᵣ = C̆ʻʻ2 ∩ R̂(R ∩̇ R̆ = Λ̇)` -/
def b56_38 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((b56Ord (k := k)) =ₖ (𝐂ₖ)̆ₖ ʻʻₖ b54Two ∩ₖ (fun R => R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ))

/- ✱56·381 `⊢ : CʻR = ιʻx . ≡ . R = x ↓ x` -/
def b56_381 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k),
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun γ => symDesc (b54Iota ʻₖ x) fun σ => γ =ₖ σ) (b55Couple x x fun P => R =ₖ P))

/- ✱56·39 `⊢ . 2̇ - 2ᵣ = C̆ʻʻ1` -/
def b56_39 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((b56Dot (k := k) (l := k)) −ₖ b56Ord =ₖ (𝐂ₖ)̆ₖ ʻʻₖ b54One)

/- ✱56·4 `⊢ :. μ ⊂ 2̇ . ⊃ : x ↓ y ∈ μ . ≡ . x(ṡʻμ)y` -/
def b56_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (μ : Sym V (.cls (.rel k l))) (x : Sym V k) (y : Sym V l),
    QThm S (imp (μ ⊂ₖ b56Dot) (iff (b55Couple x y fun P => P ∈ₖ μ) (symHolds x (ṡʻμ) y)))

end PM

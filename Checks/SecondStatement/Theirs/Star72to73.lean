import PM.Star71
/- ✱72 and ✱73: PM's propositions as another AI model put them in Lean, not of the maker of the one that wrote the library.
README.md in this folder says from what it worked, what of ours it saw, and what was changed in its text. The numbered propositions
are definitions of propositions here. Their proofs are not supplied. -/

namespace PM
open QF
open Arg (Sym)

variable {V : Ty → Type} {k l m : Arg}

/- *32·04 at arbitrary kinds, for *72·121. -/
@[reducible] def b72Gs : Sym V (.rel (.rel (.cls l) k) (.rel k l)) :=
  fun A R => symEq A (symRelata R)

/- *72·1 `⊢ . Λ̇ ∈ 1 → 1` -/
def b72_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((Λ̇ₖ : Sym V (.rel k l)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)

/- *72·11 `⊢ . Cnv ∈ 1 → 1` -/
def b72_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((𝐂𝐧𝐯ₖ : Sym V (.rel (.rel l k) (.rel k l))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)

/- *72·12 `⊢ . R⃗, R⃖ ∈ 1 → Cls` -/
def b72_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (QF.and (R⃗ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R⃖ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))

/- *72·121 `⊢ . sg, gs ∈ 1 → 1` -/
def b72_121 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (QF.and ((𝐬𝐠ₖ : Sym V (.rel (.rel (.cls k) l) (.rel k l))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      ((b72Gs : Sym V (.rel (.rel (.cls l) k) (.rel k l))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))

/- *72·13 `⊢ . D ∈ 1 → Cls` -/
def b72_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((𝐃ₖ : Sym V (.rel (.cls k) (.rel k l))) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)

/- *72·131 `⊢ . ᗡ ∈ 1 → Cls` -/
def b72_131 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((ᗡₖ : Sym V (.rel (.cls l) (.rel k l))) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)

/- *72·132 `⊢ : C ∈ 1 → Cls` -/
def b72_132 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((𝐂ₖ : Sym V (.rel (.cls k) (.rel k k))) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)

/- *72·14 `⊢ . x♀, ♀x ∈ 1 → Cls` -/
def b72_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S]
    {op : Sym V k → Sym V l → Sym V m} (h : Double S op) (x : Sym V k) (y : Sym V l),
    QThm S (QF.and ((opLeft op x) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ((opRight op y) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))

/- *72·15 `⊢ . P_∈ ∈ 1 → Cls` -/
def b72_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)),
    QThm S (symEps P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)

/- *72·16 `⊢ . p ∈ 1 → Cls` -/
def b72_16 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((𝐩ₖ : Sym V (.rel (.cls k) (.cls (.cls k)))) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)

/- *72·161 `⊢ . s ∈ 1 → Cls` -/
def b72_161 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((𝐬ₖ : Sym V (.rel (.cls k) (.cls (.cls k)))) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)

/- *72·162 `⊢ . ṗ ∈ 1 → Cls` -/
def b72_162 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((𝐩̇ₖ : Sym V (.rel (.rel k l) (.cls (.rel k l)))) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)

/- *72·163 `⊢ . ṡ ∈ 1 → Cls` -/
def b72_163 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((𝐬̇ₖ : Sym V (.rel (.rel k l) (.cls (.rel k l)))) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)

/- *72·17 `⊢ . I ∈ 1 → 1` -/
def b72_17 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((𝐈ₖ : Sym V (.rel k k)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)

/- *72·18 `⊢ . ι ∈ 1 → 1` -/
def b72_18 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((ιₖ : Sym V (.rel (.cls k) k)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)

/- *72·181 `⊢ . ῐ ∈ 1 → 1` -/
def b72_181 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((ιₖ̆ₖ : Sym V (.rel k (.cls k))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)

/- *72·182 `⊢ . x ↓ y ∈ 1 → 1` -/
def b72_182 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (symCouple x y fun P => P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)

/- *72·184 `⊢ . x↓, ↓x ∈ 1 → 1` -/
def b72_184 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k),
    QThm S (QF.and ((symDownL x : Sym V (.rel (.rel k l) l)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      ((symDownR x : Sym V (.rel (.rel m k) m)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))

/- *72·185 `⊢ . (↓x)_∈ ∈ 1 → 1` -/
def b72_185 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)),
    QThm S (symEps (symDownR x : Sym V (.rel (.rel k l) k)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)

/- *72·19 `⊢ . Cl ∈ 1 → 1` -/
def b72_19 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((𝐂𝐥ₖ : Sym V (.rel (.cls (.cls k)) (.cls k))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)

/- *72·191 `⊢ . Rl ∈ 1 → 1` -/
def b72_191 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((𝐑𝐥ₖ : Sym V (.rel (.cls (.rel k l)) (.rel k l))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)

/- *72·192 `⊢ . Cl ex ∈ 1 → 1` -/
def b72_192 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((𝐂𝐥𝐞𝐱ₖ : Sym V (.rel (.cls (.cls k)) (.cls k))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)

/- *72·193 `⊢ . Rl ex ∈ 1 → 1` -/
def b72_193 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((𝐑𝐥𝐞𝐱ₖ : Sym V (.rel (.cls (.rel k l)) (.rel k l))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)

/- *72·2 `⊢ :. R, S ∈ 1 → Cls . ⊃ : x = RʻSʻz . ≡ . x(R | S)z . ≡ . x = (R | S)ʻz` -/
def b72_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (x : Sym V k) (z : Sym V m),
    QThm S (imp
      (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (QF.and
        (iff (symDesc (symFnVia R (fun w => w) (T ʻₖ z)) fun u => x =ₖ u) (symHolds x (R ❘ₖ T) z))
        (iff (symHolds x (R ❘ₖ T) z) (symDesc ((R ❘ₖ T) ʻₖ z) fun u => x =ₖ u))))

/- *72·201 `⊢ :. R, S ∈ Cls → 1 . ⊃ : z = S̆ʻR̆ʻx . ≡ . x(R | S)z . ≡ . z = (S̆ | R̆)ʻx` -/
def b72_201 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (x : Sym V k) (z : Sym V m),
    QThm S (imp
      (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
      (QF.and
        (iff (symDesc (symFnVia T̆ₖ (fun w => w) (R̆ₖ ʻₖ x)) fun u => z =ₖ u) (symHolds x (R ❘ₖ T) z))
        (iff (symHolds x (R ❘ₖ T) z) (symDesc ((T̆ₖ ❘ₖ R̆ₖ) ʻₖ x) fun u => z =ₖ u))))

/- *72·202 `⊢ :. R, S ∈ 1 → 1 . ⊃ : x = RʻSʻz . ≡ . x(R | S)z . ≡ . z = S̆ʻR̆ʻx` -/
def b72_202 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (x : Sym V k) (z : Sym V m),
    QThm S (imp
      (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (QF.and
        (iff (symDesc (symFnVia R (fun w => w) (T ʻₖ z)) fun u => x =ₖ u) (symHolds x (R ❘ₖ T) z))
        (iff (symHolds x (R ❘ₖ T) z) (symDesc (symFnVia T̆ₖ (fun w => w) (R̆ₖ ʻₖ x)) fun u => z =ₖ u))))

/- *72·21 `⊢ :. R, S ∈ 1 → Cls . ⊃ : z ∈ S̆ʻʻᗡʻR . ≡ . E!RʻSʻz . ≡ . E!(R | S)ʻz` -/
def b72_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (z : Sym V m),
    QThm S (imp
      (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (QF.and
        (iff (symDesc (ᗡₖ ʻₖ R) fun σ => z ∈ₖ T̆ₖ ʻʻₖ σ) (symE (symFnVia R (fun w => w) (T ʻₖ z))))
        (iff (symE (symFnVia R (fun w => w) (T ʻₖ z))) (symE ((R ❘ₖ T) ʻₖ z)))))

/- *72·211 `⊢ :. R, S ∈ Cls → 1 . ⊃ : x ∈ RʻʻDʻS . ≡ . E!S̆ʻR̆ʻx . ≡ . E!(S̆ | R̆)ʻx` -/
def b72_211 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (x : Sym V k),
    QThm S (imp
      (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
      (QF.and
        (iff (symDesc (𝐃ₖ ʻₖ T) fun σ => x ∈ₖ R ʻʻₖ σ) (symE (symFnVia T̆ₖ (fun w => w) (R̆ₖ ʻₖ x))))
        (iff (symE (symFnVia T̆ₖ (fun w => w) (R̆ₖ ʻₖ x))) (symE ((T̆ₖ ❘ₖ R̆ₖ) ʻₖ x)))))

/- *72·22 `⊢ : R, S ∈ 1 → Cls . z ∈ S̆ʻʻᗡʻR . ⊃ . RʻSʻz = (R | S)ʻz` -/
def b72_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (z : Sym V m),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (ᗡₖ ʻₖ R) fun σ => z ∈ₖ T̆ₖ ʻʻₖ σ))
      (symDesc (symFnVia R (fun w => w) (T ʻₖ z)) fun u => symDesc ((R ❘ₖ T) ʻₖ z) fun v => u =ₖ v))

/- *72·221 `⊢ : R, S ∈ Cls → 1 . x ∈ RʻʻDʻS . ⊃ . S̆ʻR̆ʻx = (S̆ | R̆)ʻx` -/
def b72_221 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (x : Sym V k),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (symDesc (𝐃ₖ ʻₖ T) fun σ => x ∈ₖ R ʻʻₖ σ))
      (symDesc (symFnVia T̆ₖ (fun w => w) (R̆ₖ ʻₖ x)) fun u =>
        symDesc ((T̆ₖ ❘ₖ R̆ₖ) ʻₖ x) fun v => u =ₖ v))

/- *72·23 `⊢ : R, S ∈ 1 → Cls . ⊃ . RʻʻSʻʻγ = x̂{(∃z) . z ∈ γ . x = RʻSʻγ}` -/
def b72_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (γ : Sym V (.cls m)),
    QThm S (imp
      (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (R ʻʻₖ (T ʻʻₖ γ) =ₖ
        (fun (x : Sym V k) =>
          symEx fun (z : Sym V m) =>
            QF.and (z ∈ₖ γ) (symDesc (symFnVia R (fun w => w) (T ʻₖ z)) fun u => x =ₖ u))))

/- *72·24 `⊢ :. R ∈ 1 → 1 . ⊃ : x ∈ DʻR . ≡ . x = RʻR̆ʻx` -/
def b72_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k),
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (iff (symDesc (𝐃ₖ ʻₖ R) fun σ => x ∈ₖ σ)
        (symDesc (symFnVia R (fun w => w) (R̆ₖ ʻₖ x)) fun u => x =ₖ u)))

/- *72·241 `⊢ :. R ∈ 1 → 1 . ⊃ : y ∈ ᗡʻR . ≡ . y = R̆ʻRʻy` -/
def b72_241 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (iff (symDesc (ᗡₖ ʻₖ R) fun σ => y ∈ₖ σ)
        (symDesc (symFnVia R̆ₖ (fun w => w) (R ʻₖ y)) fun u => y =ₖ u)))

/- *72·242 `⊢ :. R ∈ 1 → 1 . ⊃ : φ(RʻR̆ʻz) . ≡ . z ∈ DʻR . φ z : φ(R̆ʻRʻz) . ≡ . z ∈ ᗡʻR . φ z` -/
def b72_242 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (z : Sym V k) (w : Sym V l)
    {φ : Sym V k → QF V} (hφ : Kind.Ext S (Arg.el k) φ)
    {ψ : Sym V l → QF V} (hψ : Kind.Ext S (Arg.el l) ψ),
    QThm S (imp
      (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (QF.and
        (iff (symDesc (symFnVia R (fun w => w) (R̆ₖ ʻₖ z)) φ) (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => z ∈ₖ σ) (φ z)))
        (iff (symDesc (symFnVia R̆ₖ (fun w => w) (R ʻₖ w)) ψ)
          (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => w ∈ₖ σ) (ψ w)))))

/- *72·243 `⊢ :: R ∈ 1 → 1 . ⊃ :. z ∈ DʻR . φ z . ≡_{z} . ψ(R̆ʻz) : ≡ : φ(Rʻw) . ≡_{w} . w ∈ ᗡʻR . ψ w` -/
def b72_243 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l))
    {φ : Sym V k → QF V} (hφ : Kind.Ext S (Arg.el k) φ)
    {ψ : Sym V l → QF V} (hψ : Kind.Ext S (Arg.el l) ψ),
    QThm S (imp
      (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (iff
        (symAll fun (z : Sym V k) => iff (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => z ∈ₖ σ) (φ z)) (symDesc (R̆ₖ ʻₖ z) ψ))
        (symAll fun (w : Sym V l) =>
          iff (symDesc (R ʻₖ w) φ) (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => w ∈ₖ σ) (ψ w)))))

/- *72·25 `⊢ :. R → 1 : (y) E! ⊃ . (y) . = R̆ʻRʻy` -/
def b72_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symAll fun (y : Sym V l) => symE (R ʻₖ y)))
      (symAll fun (y : Sym V l) => symDesc (symFnVia R̆ₖ (fun w => w) (R ʻₖ y)) fun u => y =ₖ u))

/- *72·26 `⊢ : (y) . E!Rʻy . ⊃ . R = (∈ | R)⃗` -/
def b72_26 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel (.cls k) l)),
    QThm S (imp (symAll fun (y : Sym V l) => symE (R ʻₖ y)) (R =ₖ symReferents (ϵₖ ❘ₖ R)))

/- *72·27 `⊢ . D = (∈ | D)⃗ . ᗡ = (∈ · ᗡ)⃗` -/
def b72_27 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (QF.and
      ((𝐃ₖ : Sym V (.rel (.cls k) (.rel k l))) =ₖ symReferents (ϵₖ ❘ₖ 𝐃ₖ))
      ((ᗡₖ : Sym V (.rel (.cls l) (.rel k l))) =ₖ symReferents (ϵₖ ❘ₖ ᗡₖ)))

/- *72·3 `⊢ : ∃! λ ∩ (1 → Cls) . ⊃ . ṗʻλ ∈ 1 → Cls` -/
def b72_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (∃!ₖ (lam ∩ₖ (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) (ṗʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))

/- *72·301 `⊢ : ∃! λ ∩ (Cls → 1) . ⊃ . ṗʻλ ∈ Cls → 1` -/
def b72_301 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (∃!ₖ (lam ∩ₖ (𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (ṗʻlam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))

/- *72·302 `⊢ : ∃! λ ∩ (1 → 1) . ⊃ . ṗʻλ ∈ 1 → 1` -/
def b72_302 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (∃!ₖ (lam ∩ₖ (𝟏ₖ ⟶ₖ 𝟏ₖ))) (ṗʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))

/- *72·303 `⊢ : ∃! λ ∩ (1 → Cls) . ∃! λ ∩ (Cls → 1) . ⊃ . ṗʻλ ∈ 1 → 1` -/
def b72_303 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (QF.and (∃!ₖ (lam ∩ₖ (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) (∃!ₖ (lam ∩ₖ (𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))) (ṗʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))

/- *72·31 `⊢ : ṡʻλ ∈ 1 → Cls . ⊃ . λ ⊂ 1 → Cls` -/
def b72_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))

/- *72·311 `⊢ : ṡʻλ ∈ Cls → 1 . ⊃ . λ ⊂ Cls → 1` -/
def b72_311 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (ṡʻlam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (lam ⊂ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))

/- *72·312 `⊢ : ṡʻλ ∈ 1 → 1 . ⊃ . λ ⊂ 1 → 1` -/
def b72_312 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))

/- *72·32 `⊢ :. λ ⊂ 1 → Cls : P, Q ∈ λ . ∃!ᗡʻP ∩ ᗡʻQ . ⊃_{P,Q} . P = Q : ⊃ . ṡʻλ ∈ 1 → Cls` -/
def b72_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp
      (QF.and
        (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
        (symAll fun (P : Sym V (.rel k l)) =>
          symAll fun (Q : Sym V (.rel k l)) =>
            imp
              (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ lam))
                (symDesc (ᗡₖ ʻₖ P) fun σ => symDesc (ᗡₖ ʻₖ Q) fun τ => ∃!ₖ (σ ∩ₖ τ)))
              (P =ₖ Q)))
      (ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))

/- *72·321 `⊢ :. λ ⊂ Cls → 1 : P, Q ∈ λ . ∃!DʻP ∩ DʻQ . ⊃_{P,Q} . P = Q : ⊃ . ṡʻλ ∈ Cls → 1` -/
def b72_321 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp
      (QF.and
        (lam ⊂ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
        (symAll fun (P : Sym V (.rel k l)) =>
          symAll fun (Q : Sym V (.rel k l)) =>
            imp
              (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ lam))
                (symDesc (𝐃ₖ ʻₖ P) fun σ => symDesc (𝐃ₖ ʻₖ Q) fun τ => ∃!ₖ (σ ∩ₖ τ)))
              (P =ₖ Q)))
      (ṡʻlam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))

/- *72·322 `⊢ :. λ ⊂ 1 → 1 : P, Q ∈ λ . ∃!ᗡʻP ∩ ᗡʻQ . ⊃_{P,Q} . P = Q : P, Q ∈ λ . ∃!DʻP ∩ DʻQ . ⊃_{P,Q} . P = Q : ⊃ . ṡʻλ ∈ 1 → 1` -/
def b72_322 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k l))),
    QThm S (imp
      (QF.and
        (QF.and
          (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
          (symAll fun (P : Sym V (.rel k l)) =>
            symAll fun (Q : Sym V (.rel k l)) =>
              imp
                (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ lam))
                  (symDesc (ᗡₖ ʻₖ P) fun σ => symDesc (ᗡₖ ʻₖ Q) fun τ => ∃!ₖ (σ ∩ₖ τ)))
                (P =ₖ Q)))
        (symAll fun (P : Sym V (.rel k l)) =>
          symAll fun (Q : Sym V (.rel k l)) =>
            imp
              (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ lam))
                (symDesc (𝐃ₖ ʻₖ P) fun σ => symDesc (𝐃ₖ ʻₖ Q) fun τ => ∃!ₖ (σ ∩ₖ τ)))
              (P =ₖ Q)))
      (ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))

/- *72·323 `⊢ :. λ ⊂ 1 → 1 : P, Q ∈ λ . ∃!CʻP ∩ CʻQ . ⊃_{P,Q} . P = Q : ⊃ . ṡʻλ ∈ 1 → 1` -/
def b72_323 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (lam : Sym V (.cls (.rel k k))),
    QThm S (imp
      (QF.and
        (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
        (symAll fun (P : Sym V (.rel k k)) =>
          symAll fun (Q : Sym V (.rel k k)) =>
            imp
              (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ lam))
                (symDesc (𝐂ₖ ʻₖ P) fun σ => symDesc (𝐂ₖ ʻₖ Q) fun τ => ∃!ₖ (σ ∩ₖ τ)))
              (P =ₖ Q)))
      (ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))

/- *72·34 `⊢ : R ∈ 1 → Cls . ∃!κ . ⊃ . pʻR̆ʻʻʻκ = R̆ʻʻpʻκ` -/
def b72_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls k))),
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (∃!ₖ κ)) (pʻ(R̆ₖ ʻʻʻₖ κ) =ₖ R̆ₖ ʻʻₖ (pʻκ)))

/- *72·341 `⊢ : R ∈ Cls → 1 . ∃!κ . ⊃ . pʻRʻʻʻκ = Rʻʻpʻκ` -/
def b72_341 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))),
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (∃!ₖ κ)) (pʻ(R ʻʻʻₖ κ) =ₖ R ʻʻₖ (pʻκ)))

/- *72·4 `⊢ : R ∈ 1 → Cls . ⊃ . R̆ʻʻα ∩ R̆ʻʻβ = R̆ʻʻ(α ∩ β)` -/
def b72_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R̆ₖ ʻʻₖ α ∩ₖ R̆ₖ ʻʻₖ β =ₖ R̆ₖ ʻʻₖ (α ∩ₖ β)))

/- *72·401 `⊢ : R ∈ Cls → 1 . ⊃ . Rʻʻα ∩ Rʻʻβ = Rʻʻ(α ∩ β)` -/
def b72_401 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ʻʻₖ α ∩ₖ R ʻʻₖ β =ₖ R ʻʻₖ (α ∩ₖ β)))

/- *72·41 `⊢ : R ∈ 1 → Cls . α ∩ β = Λ . ⊃ . R̆ʻʻα ∩ R̆ʻʻβ = Λ` -/
def b72_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (α ∩ₖ β =ₖ Λₖ)) (R̆ₖ ʻʻₖ α ∩ₖ R̆ₖ ʻʻₖ β =ₖ Λₖ))

/- *72·411 `⊢ : R ∈ Cls → 1 . α ∩ β = Λ . ⊃ . Rʻʻα ∩ Rʻʻβ = Λ` -/
def b72_411 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (α ∩ₖ β =ₖ Λₖ)) (R ʻʻₖ α ∩ₖ R ʻʻₖ β =ₖ Λₖ))

/- *72·42 `⊢ : R ∈ 1 → Cls . ∃!R̆ʻʻα ∩ R̆ʻʻβ . ⊃ . ∃!α ∩ β` -/
def b72_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (∃!ₖ (R̆ₖ ʻʻₖ α ∩ₖ R̆ₖ ʻʻₖ β))) (∃!ₖ (α ∩ₖ β)))

/- *72·421 `⊢ : R ∈ Cls → 1 . ∃!Rʻʻα ∩ Rʻʻβ . ⊃ . ∃!α ∩ β` -/
def b72_421 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (∃!ₖ (R ʻʻₖ α ∩ₖ R ʻʻₖ β))) (∃!ₖ (α ∩ₖ β)))

/- *72·43 `⊢ : R ∈ 1 → Cls . R̆ʻʻα = R̆ʻʻβ . ⊃ . α ∩ DʻR = β ∩ DʻR` -/
def b72_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R̆ₖ ʻʻₖ α =ₖ R̆ₖ ʻʻₖ β))
      (symDesc (𝐃ₖ ʻₖ R) fun σ => symDesc (𝐃ₖ ʻₖ R) fun τ => α ∩ₖ σ =ₖ β ∩ₖ τ))

/- *72·431 `⊢ : R ∈ Cls → 1 . Rʻʻα = Rʻʻβ . ⊃ . α ∩ ᗡʻR = β ∩ ᗡʻR` -/
def b72_431 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ʻʻₖ α =ₖ R ʻʻₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun σ => symDesc (ᗡₖ ʻₖ R) fun τ => α ∩ₖ σ =ₖ β ∩ₖ τ))

/- *72·44 `⊢ : R ∈ 1 → Cls . α ⊂ DʻR . β ⊂ DʻR . R̆ʻʻα = R̆ʻʻβ . ⊃ . α = β` -/
def b72_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)),
    QThm S (imp
      (QF.and
        (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ)) (symDesc (𝐃ₖ ʻₖ R) fun σ => β ⊂ₖ σ))
        (R̆ₖ ʻʻₖ α =ₖ R̆ₖ ʻʻₖ β))
      (α =ₖ β))

/- *72·441 `⊢ : R ∈ Cls → 1 . α ⊂ ᗡʻR . β ⊂ ᗡʻR . Rʻʻα = Rʻʻβ . ⊃ . α = β` -/
def b72_441 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls l)} (hα : QThm S (symGiven α))
    {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (imp
      (QF.and
        (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => α ⊂ₖ σ)) (symDesc (ᗡₖ ʻₖ R) fun σ => β ⊂ₖ σ))
        (R ʻʻₖ α =ₖ R ʻʻₖ β))
      (α =ₖ β))

/- *72·45 `⊢ : R ∈ 1 → Cls . ⊃ . (R̆)_∈ ↾ ClʻDʻR ∈ 1 → 1` -/
def b72_45 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
      (symDesc (symFnVia 𝐂𝐥ₖ (fun w => w) (𝐃ₖ ʻₖ R)) fun μ => symEps R̆ₖ ↾ₖ μ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))

/- *72·451 `⊢ : R ∈ Cls → 1 . ⊃ . R_∈ ↾ ClʻᗡʻR ∈ 1 → 1` -/
def b72_451 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (symDesc (symFnVia 𝐂𝐥ₖ (fun w => w) (ᗡₖ ʻₖ R)) fun μ => symEps R ↾ₖ μ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))

/- *72·46 `⊢ :. R ∈ 1 → Cls . ⊃ : R̆ʻʻα = R̆ʻʻβ . ≡ . α ∩ DʻR = β ∩ DʻR` -/
def b72_46 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
      (iff (R̆ₖ ʻʻₖ α =ₖ R̆ₖ ʻʻₖ β)
        (symDesc (𝐃ₖ ʻₖ R) fun σ => symDesc (𝐃ₖ ʻₖ R) fun τ => α ∩ₖ σ =ₖ β ∩ₖ τ)))

/- *72·461 `⊢ :. R ∈ Cls → 1 . ⊃ : Rʻʻα = Rʻʻβ . ≡ . α ∩ ᗡʻR = β ∩ ᗡʻR` -/
def b72_461 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (iff (R ʻʻₖ α =ₖ R ʻʻₖ β) (symDesc (ᗡₖ ʻₖ R) fun σ => symDesc (ᗡₖ ʻₖ R) fun τ => α ∩ₖ σ =ₖ β ∩ₖ τ)))

/- *72·47 `⊢ :. R ∈ 1 → Cls . ⊃ : R̆ʻʻα = ᗡʻR . ≡ . DʻR ⊂ α` -/
def b72_47 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
      (iff (symDesc (ᗡₖ ʻₖ R) fun σ => R̆ₖ ʻʻₖ α =ₖ σ) (symDesc (𝐃ₖ ʻₖ R) fun σ => σ ⊂ₖ α)))

/- *72·471 `⊢ :. R ∈ Cls → 1 . ⊃ : Rʻʻα = DʻR . ≡ . ᗡʻR ⊂ α` -/
def b72_471 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (iff (symDesc (𝐃ₖ ʻₖ R) fun σ => R ʻʻₖ α =ₖ σ) (symDesc (ᗡₖ ʻₖ R) fun σ => σ ⊂ₖ α)))

/- *72·48 `⊢ :. R ∈ 1 → Cls . α, β ∈ ClʻDʻR . ⊃ : R̆ʻʻα = R̆ʻʻβ . ≡ . α = β` -/
def b72_48 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls k)),
    QThm S (imp
      (QF.and
        (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
        (QF.and (symDesc (symFnVia 𝐂𝐥ₖ (fun w => w) (𝐃ₖ ʻₖ R)) fun μ => α ∈ₖ μ)
          (symDesc (symFnVia 𝐂𝐥ₖ (fun w => w) (𝐃ₖ ʻₖ R)) fun μ => β ∈ₖ μ)))
      (iff (R̆ₖ ʻʻₖ α =ₖ R̆ₖ ʻʻₖ β) (α =ₖ β)))

/- *72·481 `⊢ :. R ∈ Cls → 1 . α, β ∈ ClʻᗡʻR . ⊃ : Rʻʻα = Rʻʻβ . ≡ . α = β` -/
def b72_481 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls l)),
    QThm S (imp
      (QF.and
        (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
        (QF.and (symDesc (symFnVia 𝐂𝐥ₖ (fun w => w) (ᗡₖ ʻₖ R)) fun μ => α ∈ₖ μ)
          (symDesc (symFnVia 𝐂𝐥ₖ (fun w => w) (ᗡₖ ʻₖ R)) fun μ => β ∈ₖ μ)))
      (iff (R ʻʻₖ α =ₖ R ʻʻₖ β) (α =ₖ β)))

/- *72·49 `⊢ :. Q ∈ 1 → Cls . ⊃ : ᗡʻ(P | Q) = ᗡʻQ . ≡ . DʻQ ⊂ ᗡʻP` -/
def b72_49 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (Q : Sym V (.rel l m)),
    QThm S (imp
      (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
      (iff (symDesc (ᗡₖ ʻₖ (P ❘ₖ Q)) fun σ => symDesc (ᗡₖ ʻₖ Q) fun τ => σ =ₖ τ)
        (symDesc (𝐃ₖ ʻₖ Q) fun σ => symDesc (ᗡₖ ʻₖ P) fun τ => σ ⊂ₖ τ)))

/- *72·491 `⊢ :. P ∈ Cls → 1 . ⊃ : Dʻ(P | Q) = DʻP . ≡ . ᗡʻP ⊂ DʻQ` -/
def b72_491 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) {Q : Sym V (.rel l m)} (hQ : QThm S (symGiven Q)),
    QThm S (imp
      (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (iff (symDesc (𝐃ₖ ʻₖ (P ❘ₖ Q)) fun σ => symDesc (𝐃ₖ ʻₖ P) fun τ => σ =ₖ τ)
        (symDesc (ᗡₖ ʻₖ P) fun σ => symDesc (𝐃ₖ ʻₖ Q) fun τ => σ ⊂ₖ τ)))

/- *72·492 `⊢ :. P ∈ Cls → 1 . Q ∈ 1 → Cls . ⊃ : Dʻ(P | Q) = DʻP . ᗡʻ(P | Q) = ᗡʻQ . ≡ . ᗡʻP = DʻQ` -/
def b72_492 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)),
    QThm S (imp
      (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (iff
        (QF.and (symDesc (𝐃ₖ ʻₖ (P ❘ₖ Q)) fun σ => symDesc (𝐃ₖ ʻₖ P) fun τ => σ =ₖ τ)
          (symDesc (ᗡₖ ʻₖ (P ❘ₖ Q)) fun σ => symDesc (ᗡₖ ʻₖ Q) fun τ => σ =ₖ τ))
        (symDesc (ᗡₖ ʻₖ P) fun σ => symDesc (𝐃ₖ ʻₖ Q) fun τ => σ =ₖ τ)))

/- *72·5 `⊢ : R ∈ 1 → Cls . ⊃ . RʻʻR̆ʻʻα = α ∩ DʻR` -/
def b72_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun σ => R ʻʻₖ (R̆ₖ ʻʻₖ α) =ₖ α ∩ₖ σ))

/- *72·501 `⊢ : R ∈ Cls → 1 . ⊃ . R̆ʻʻRʻʻα = α ∩ ᗡʻR` -/
def b72_501 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => R̆ₖ ʻʻₖ (R ʻʻₖ α) =ₖ α ∩ₖ σ))

/- *72·502 `⊢ : R ∈ 1 → Cls . α ⊂ DʻR . ⊃ . RʻʻR̆ʻʻα = α` -/
def b72_502 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ)) (R ʻʻₖ (R̆ₖ ʻʻₖ α) =ₖ α))

/- *72·503 `⊢ : R ∈ Cls → 1 . α ⊂ ᗡʻR . ⊃ . R̆ʻʻRʻʻα = α` -/
def b72_503 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls l)} (hα : QThm S (symGiven α)),
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => α ⊂ₖ σ)) (R̆ₖ ʻʻₖ (R ʻʻₖ α) =ₖ α))

/- *72·504 `⊢ : λ ⊂ DʻR_∈ . ⊃ . R_∈ʻʻR̆_∈ʻʻλ = λ` -/
def b72_504 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ (symEps R)) fun σ => lam ⊂ₖ σ)
      (symDesc (𝐂𝐧𝐯ₖ ʻₖ (symEps R)) fun P => symEps R ʻʻₖ (P ʻʻₖ lam) =ₖ lam))

/- *72·51 `⊢ : R ∈ 1 → Cls . α ⊂ DʻR . β = R̆ʻʻα . ⊃ . α = Rʻʻβ` -/
def b72_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    (β : Sym V (.cls l)),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ)) (β =ₖ R̆ₖ ʻʻₖ α))
      (α =ₖ R ʻʻₖ β))

/- *72·511 `⊢ : R ∈ Cls → 1 . β ⊂ ᗡʻR . α = Rʻʻβ . ⊃ . β = R̆ʻʻα` -/
def b72_511 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k))
    {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => β ⊂ₖ σ)) (α =ₖ R ʻʻₖ β))
      (β =ₖ R̆ₖ ʻʻₖ α))

/- *72·512 `⊢ :. R ∈ 1 → 1 . β ⊂ ᗡʻR . ⊃ : y ∈ β . ≡ . Rʻy ∈ Rʻʻβ` -/
def b72_512 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (y : Sym V l),
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => β ⊂ₖ σ))
      (iff (y ∈ₖ β) (symDesc (R ʻₖ y) fun x => x ∈ₖ R ʻʻₖ β)))

/- *72·513 `⊢ :. R ∈ 1 → 1 : (y) . E!Rʻy : ⊃ : y ∈ β . ≡ . Rʻy ∈ Rʻʻβ` -/
def b72_513 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) (y : Sym V l),
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symAll fun (y : Sym V l) => symE (R ʻₖ y)))
      (iff (y ∈ₖ β) (symDesc (R ʻₖ y) fun x => x ∈ₖ R ʻʻₖ β)))

/- *72·52 `⊢ :. R ∈ 1 → 1 . α ⊂ DʻR . β ⊂ ᗡʻR . ⊃ : α = Rʻʻβ . ≡ . β = R̆ʻʻα` -/
def b72_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ)) (symDesc (ᗡₖ ʻₖ R) fun σ => β ⊂ₖ σ))
      (iff (α =ₖ R ʻʻₖ β) (β =ₖ R̆ₖ ʻʻₖ α)))

/- *72·53 `⊢ :. R ∈ 1 → 1 . ⊃ : β ⊂ ᗡʻR . α = Rʻʻβ . ≡ . α ⊂ DʻR . β = R̆ʻʻα` -/
def b72_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (imp
      (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (iff (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => β ⊂ₖ σ) (α =ₖ R ʻʻₖ β))
        (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ) (β =ₖ R̆ₖ ʻʻₖ α))))

/- *72·54 `⊢ : R ∈ 1 → 1 . ⊃ . Cnvʻ(R_∈ ↾ ClʻᗡʻR) = (R̆)_∈ ↾ ClʻDʻR` -/
def b72_54 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp
      (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (symDesc (symFnVia 𝐂𝐧𝐯ₖ (fun σ => symEps R ↾ₖ σ) (symFnVia 𝐂𝐥ₖ (fun w => w) (ᗡₖ ʻₖ R))) fun P =>
        symDesc (symFnVia 𝐂𝐥ₖ (fun w => w) (𝐃ₖ ʻₖ R)) fun ν => P =ₖ symEps R̆ₖ ↾ₖ ν))

/- *72·541 `⊢ : R ∈ 1 → 1 . S = R̆ . ⊃ . Cnvʻ(R_∈ ↾ DʻS_∈) = S_∈ ↾ DʻR_∈` -/
def b72_541 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)),
    QThm S (imp
      (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T =ₖ R̆ₖ))
      (symDesc (symFnVia 𝐂𝐧𝐯ₖ (fun σ => symEps R ↾ₖ σ) (𝐃ₖ ʻₖ (symEps T))) fun P =>
        symDesc (𝐃ₖ ʻₖ (symEps R)) fun ν => P =ₖ symEps T ↾ₖ ν))

/- *72·55 `⊢ : R ∈ 1 → Cls . ⊃ . α ↿ R = R ↾ R̆ʻʻα = α ↿ R ↾ R̆ʻʻα` -/
def b72_55 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)),
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
      (QF.and (α ↿ₖ R =ₖ R ↾ₖ (R̆ₖ ʻʻₖ α)) (R ↾ₖ (R̆ₖ ʻʻₖ α) =ₖ symLimBoth α R (R̆ₖ ʻʻₖ α))))

/- *72·551 `⊢ : R ∈ Cls → 1 . ⊃ . R ↾ β = (Rʻʻβ) ↿ R = (Rʻʻβ) ↿ R ↾ β` -/
def b72_551 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)),
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (QF.and (R ↾ₖ β =ₖ (R ʻʻₖ β) ↿ₖ R) ((R ʻʻₖ β) ↿ₖ R =ₖ symLimBoth (R ʻʻₖ β) R β)))

/- *72·57 `⊢ : Q ↾ λ ∈ 1 → Cls . λ = Q̆ʻʻμ . ⊃ . μ ∩ DʻQ = Qʻʻλ` -/
def b72_57 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) (lam : Sym V (.cls l))
    (μ : Sym V (.cls k)),
    QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (lam =ₖ Q̆ₖ ʻʻₖ μ))
      (symDesc (𝐃ₖ ʻₖ Q) fun σ => μ ∩ₖ σ =ₖ Q ʻʻₖ lam))

/- *72·59 `⊢ : R ∈ 1 → Cls . ⊃ . S | R | R̆ = S ↾ DʻR` -/
def b72_59 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m k)),
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun σ => T ❘ₖ R ❘ₖ R̆ₖ =ₖ T ↾ₖ σ))

/- *72·591 `⊢ : R ∈ Cls → 1 . ⊃ . S | R̆ | R = S ↾ ᗡʻR` -/
def b72_591 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m l)),
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => T ❘ₖ R̆ₖ ❘ₖ R =ₖ T ↾ₖ σ))

/- *72·6 `⊢ : R ∈ 1 → Cls . ᗡʻS ⊂ DʻR . ⊃ . S | R | R̆ = S` -/
def b72_6 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m k)),
    QThm S (imp
      (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ T) fun σ => symDesc (𝐃ₖ ʻₖ R) fun τ => σ ⊂ₖ τ))
      (T ❘ₖ R ❘ₖ R̆ₖ =ₖ T))

/- *72·601 `⊢ : R ∈ Cls → 1 . ᗡʻS ⊂ ᗡʻR . ⊃ . S | R̆ | R = S` -/
def b72_601 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m l)),
    QThm S (imp
      (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ T) fun σ => symDesc (ᗡₖ ʻₖ R) fun τ => σ ⊂ₖ τ))
      (T ❘ₖ R̆ₖ ❘ₖ R =ₖ T))

/- *72·61 `⊢ : R ∈ 1 → Cls . ᗡʻSʻ ⊂ DʻR . ⊃ . S | R | R̆ | S̆ = S | S̆` -/
def b72_61 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m k)),
    QThm S (imp
      (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ T) fun σ => symDesc (𝐃ₖ ʻₖ R) fun τ => σ ⊂ₖ τ))
      (T ❘ₖ R ❘ₖ R̆ₖ ❘ₖ T̆ₖ =ₖ T ❘ₖ T̆ₖ))

/- *72·611 `⊢ : R ∈ Cls → 1 . ᗡʻS ⊂ ᗡʻR . ⊃ . S | R̆ | R | S̆ = S | S̆` -/
def b72_611 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel m l)),
    QThm S (imp
      (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ T) fun σ => symDesc (ᗡₖ ʻₖ R) fun τ => σ ⊂ₖ τ))
      (T ❘ₖ R̆ₖ ❘ₖ R ❘ₖ T̆ₖ =ₖ T ❘ₖ T̆ₖ))

/- *72·62 `⊢ : R ∈ 1 → Cls . S = R | R̆ . ⊃ . S² = S . S = S̆` -/
def b72_62 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k k)),
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T =ₖ R ❘ₖ R̆ₖ)) (QF.and (T ❘ₖ T =ₖ T) (T =ₖ T̆ₖ)))

/- *72·621 `⊢ :. R ∈ 1 → Cls . ⊃ : y(R̆ | R)z . ≡ . Rʻy = Rʻz` -/
def b72_621 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V l) (z : Sym V l),
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
      (iff (symHolds y (R̆ₖ ❘ₖ R) z) (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v)))

/- *72·622 `⊢ :. R ∈ Cls → 1 . ⊃ : y(R | R̆)z . ≡ . R̆ʻy = R̆ʻz` -/
def b72_622 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (y : Sym V k) (z : Sym V k),
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (iff (symHolds y (R ❘ₖ R̆ₖ) z) (symDesc (R̆ₖ ʻₖ y) fun u => symDesc (R̆ₖ ʻₖ z) fun v => u =ₖ v)))

/- *72·63 `⊢ : R ∈ Cls → 1 . S = R | R̆ . ⊃ . S² = S . S = S̆` -/
def b72_63 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k k)),
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T =ₖ R ❘ₖ R̆ₖ)) (QF.and (T ❘ₖ T =ₖ T) (T =ₖ T̆ₖ)))

/- *72·64 `⊢ : S² = S . S = S̆ . R = Cnvʻ(S⃖ ↾ DʻS) . ⊃ . R ∈ Cls → 1 . S = R | R̆` -/
def b72_64 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (T : Sym V (.rel k k)) (R : Sym V (.rel k (.cls k))),
    QThm S (imp
      (QF.and (QF.and (T ❘ₖ T =ₖ T) (T =ₖ T̆ₖ))
        (symDesc (symFnVia 𝐂𝐧𝐯ₖ (fun σ => T⃖ₖ ↾ₖ σ) (𝐃ₖ ʻₖ T)) fun u => R =ₖ u))
      (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T =ₖ R ❘ₖ R̆ₖ)))

/- *72·65 `⊢ : S² = S . S = S̆ . ≡ . (∃R) . R ∈ Cls → 1 . S = R | R̆` -/
def b72_65 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (T : Sym V (.rel k k)),
    QThm S (iff (QF.and (T ❘ₖ T =ₖ T) (T =ₖ T̆ₖ))
      (symEx fun (R : Sym V (.rel k (.cls k))) => QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T =ₖ R ❘ₖ R̆ₖ)))

/- *72·66 `⊢ : S² ⪽ S . S = S̆ . ≡ . (∃R) . R ∈ Cls → 1 . S = R | R̆` -/
def b72_66 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (T : Sym V (.rel k k)),
    QThm S (iff (QF.and (T ❘ₖ T ⪽ₖ T) (T =ₖ T̆ₖ))
      (symEx fun (R : Sym V (.rel k (.cls k))) => QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T =ₖ R ❘ₖ R̆ₖ)))

/- *72·7 `⊢ : R ∈ 1 → Cls . ⊃ . R⃖ ↾ DʻR ∈ 1 → 1` -/
def b72_7 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun σ => R⃖ₖ ↾ₖ σ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))

/- *72·71 `⊢ : R ∈ Cls → 1 . ⊃ . R⃗ ↾ ᗡʻR ∈ 1 → 1` -/
def b72_71 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => R⃗ₖ ↾ₖ σ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))

/- *72·72 `⊢ : R ∈ 1 → 1 . ⊃ . R⃗ ↾ ᗡʻR, R⃖ ↾ DʻR ∈ 1 → 1` -/
def b72_72 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => R⃗ₖ ↾ₖ σ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
        (symDesc (𝐃ₖ ʻₖ R) fun σ => R⃖ₖ ↾ₖ σ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))

/- *72·8 `⊢ : λ ⊂ Dʻx↓ . ⊃ . ᗡ ↾ λ ∈ 1 → 1` -/
def b72_8 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ (symDownL x)) fun σ => lam ⊂ₖ σ) (ᗡₖ ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))

/- *72·81 `⊢ : λ ⊂ Dʻ↓x . ⊃ . D ↾ λ ∈ 1 → 1` -/
def b72_81 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V l) (lam : Sym V (.cls (.rel k l))),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ (symDownR x)) fun σ => lam ⊂ₖ σ) (𝐃ₖ ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))

/- *72·9 `⊢ :. R ∈ 1 → Cls . S ⪽ R . ⊃ : E!Sʻy . ≡ . Rʻy = Sʻy . ≡ . y ∈ ᗡʻS` -/
def b72_9 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (y : Sym V l),
    QThm S (imp
      (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R))
      (QF.and
        (iff (symE (T ʻₖ y)) (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v))
        (iff (symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v)
          (symDesc (ᗡₖ ʻₖ T) fun σ => y ∈ₖ σ))))

/- *72·91 `⊢ : R ∈ 1 → Cls . S ⪽ R . ⊃ . ᗡʻ(R -̇ S) = ᗡʻR - ᗡʻS` -/
def b72_91 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R))
      (symDesc (ᗡₖ ʻₖ (R ∩̇ₖ ∸ₖT)) fun ρ =>
        symDesc (ᗡₖ ʻₖ R) fun σ => symDesc (ᗡₖ ʻₖ T) fun τ => ρ =ₖ σ −ₖ τ))

/- *72·911 `⊢ : R ∈ Cls → 1 . S ⪽ R . ⊃ . Dʻ(R -̇ S) = DʻR - DʻS` -/
def b72_911 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ⪽ₖ R))
      (symDesc (𝐃ₖ ʻₖ (R ∩̇ₖ ∸ₖT)) fun ρ =>
        symDesc (𝐃ₖ ʻₖ R) fun σ => symDesc (𝐃ₖ ʻₖ T) fun τ => ρ =ₖ σ −ₖ τ))

/- *72·92 `⊢ : R ∈ 1 → Cls . S ⪽ R . ⊃ . S = R ↾ ᗡʻS` -/
def b72_92 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R)) (symDesc (ᗡₖ ʻₖ T) fun σ => T =ₖ R ↾ₖ σ))

/- *72·921 `⊢ : R ∈ Cls → 1 . S ⪽ R . ⊃ . S = (DʻS) ↿ R` -/
def b72_921 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)),
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ⪽ₖ R)) (symDesc (𝐃ₖ ʻₖ T) fun σ => T =ₖ σ ↿ₖ R))

/- *72·93 `⊢ :. R ∈ 1 → Cls . R ⪽ S . ≡ : y ∈ ᗡʻR . ⊃_{y} . (Rʻy)Sy` -/
def b72_93 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (T : Sym V (.rel k l)),
    QThm S (iff
      (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ⪽ₖ T))
      (symAll fun (y : Sym V l) =>
        imp (symDesc (ᗡₖ ʻₖ R) fun σ => y ∈ₖ σ) (symDesc (R ʻₖ y) fun x => symHolds x T y)))

/- *72·931 `⊢ :. R ∈ Cls → 1 . R ⪽ S . ≡ : x ∈ DʻR . ⊃_{x} . xS(R̆ʻx)` -/
def b72_931 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (T : Sym V (.rel k l)),
    QThm S (iff
      (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ⪽ₖ T))
      (symAll fun (x : Sym V k) =>
        imp (symDesc (𝐃ₖ ʻₖ R) fun σ => x ∈ₖ σ) (symDesc (R̆ₖ ʻₖ x) fun y => symHolds x T y)))

/- *72·94 `⊢ :. R, S ∈ 1 → Cls . ⊃ : ∃̇!R ∩̇ S . ≡ . (∃y) . Rʻy = Sʻy` -/
def b72_94 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)),
    QThm S (imp
      (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (iff (∃̇!ₖ (R ∩̇ₖ T))
        (symEx fun (y : Sym V l) => symDesc (R ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v)))

/- *73·01 `α s̅m̅ β = 1 → 1 ∩ D⃖ʻα ∩ ᗡ⃖ʻβ Df` -/
@[reducible] def b73Corr (α : Sym V (.cls k)) (β : Sym V (.cls l))
    (G : Sym V (.cls (.rel k l)) → QF V) : QF V :=
  symDesc (symRelata (𝐃ₖ : Sym V (.rel (.cls k) (.rel k l))) ʻₖ α) fun μ =>
    symDesc (symRelata (ᗡₖ : Sym V (.rel (.cls l) (.rel k l))) ʻₖ β) fun ν =>
      G ((𝟏ₖ ⟶ₖ 𝟏ₖ) ∩ₖ μ ∩ₖ ν)

/- *73·02 `sm = α̂β̂(∃!α s̅m̅ β) Df` -/
@[reducible] def b73Sm : Sym V (.rel (.cls k) (.cls l)) :=
  fun α β => b73Corr α β fun ρ => ∃!ₖ ρ

/- *73·03 `⊢ : R ∈ α s̅m̅ β . ≡ . R ∈ 1 → 1 . α = DʻR . β = ᗡʻR` -/
def b73_03 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (iff (b73Corr α β fun ρ => R ∈ₖ ρ)
      (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun u => α =ₖ u))
        (symDesc (ᗡₖ ʻₖ R) fun u => β =ₖ u)))

/- *73·04 `⊢ : α sm β . ≡ . ∃!α s̅m̅ β` -/
def b73_04 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (iff (symHolds α b73Sm β) (b73Corr α β fun ρ => ∃!ₖ ρ))

/- *73·1 `⊢ : α sm β . ≡ . (∃R) . R ∈ 1 → 1 . α = DʻR . β = ᗡʻR` -/
def b73_1 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (iff
      (symHolds α b73Sm β)
      (symEx fun (R : Sym V (.rel k l)) =>
        QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun u => α =ₖ u))
          (symDesc (ᗡₖ ʻₖ R) fun u => β =ₖ u)))

/- *73·11 `⊢ : α sm β . ≡ . (∃R) . R ∈ 1 → 1 . α ⊂ DʻR . β = R̆ʻʻα` -/
def b73_11 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (β : Sym V (.cls l)),
    QThm S (iff
      (symHolds α b73Sm β)
      (symEx fun (R : Sym V (.rel k l)) =>
        QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ)) (β =ₖ R̆ₖ ʻʻₖ α)))

/- *73·12 `⊢ : α sm β . ≡ . (∃R) . R ∈ 1 → 1 . β ⊂ ᗡʻR . α = Rʻʻβ` -/
def b73_12 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (iff
      (symHolds α b73Sm β)
      (symEx fun (R : Sym V (.rel k l)) =>
        QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => β ⊂ₖ σ)) (α =ₖ R ʻʻₖ β)))

/- *73·13 `⊢ : α sm β . ≡ . (∃R) . R ∈ 1 → Cls . R ↾ β ∈ Cls → 1 . β ⊂ ᗡʻR . α = Rʻʻβ` -/
def b73_13 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (iff
      (symHolds α b73Sm β)
      (symEx fun (R : Sym V (.rel k l)) =>
        QF.and
          (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ R) fun σ => β ⊂ₖ σ))
          (α =ₖ R ʻʻₖ β)))

/- *73·131 `⊢ : α sm β . ≡ . (∃R) . R ∈ Cls → 1 . α ↿ R ∈ 1 → Cls . α ⊂ DʻR . β = R̆ʻʻα` -/
def b73_131 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (β : Sym V (.cls l)),
    QThm S (iff
      (symHolds α b73Sm β)
      (symEx fun (R : Sym V (.rel k l)) =>
        QF.and
          (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ))
          (β =ₖ R̆ₖ ʻʻₖ α)))

/- *73·14 `⊢ :. α sm β . ≡ : (∃R) : R ∈ 1 → Cls . β ⊂ ᗡʻR . α = Rʻʻβ : y, z ∈ β . Rʻy = Rʻz . ⊃_{y,z} . y = z` -/
def b73_14 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (iff
      (symHolds α b73Sm β)
      (symEx fun (R : Sym V (.rel k l)) =>
        QF.and
          (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => β ⊂ₖ σ)) (α =ₖ R ʻʻₖ β))
          (symAll fun (y : Sym V l) =>
            symAll fun (z : Sym V l) =>
              imp
                (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β)) (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v))
                (y =ₖ z))))

/- *73·141 `⊢ :. α sm β . ≡ : (∃R) : R ∈ Cls → 1 . α ⊂ DʻR . β = R̆ʻʻα : y, z ∈ α . R̆ʻy = R̆ʻz . ⊃_{y,z} . y = z` -/
def b73_141 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (β : Sym V (.cls l)),
    QThm S (iff
      (symHolds α b73Sm β)
      (symEx fun (R : Sym V (.rel k l)) =>
        QF.and
          (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ)) (β =ₖ R̆ₖ ʻʻₖ α))
          (symAll fun (y : Sym V k) =>
            symAll fun (z : Sym V k) =>
              imp
                (QF.and (QF.and (y ∈ₖ α) (z ∈ₖ α)) (symDesc (R̆ₖ ʻₖ y) fun u => symDesc (R̆ₖ ʻₖ z) fun v => u =ₖ v))
                (y =ₖ z))))

/- *73·142 `⊢ : R ↾ β ∈ α s̅m̅ β . ≡ . R ↾ β ∈ 1 → 1 . β ⊂ ᗡʻR . α = Rʻʻβ` -/
def b73_142 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k))
    {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (iff (b73Corr α β fun ρ => R ↾ₖ β ∈ₖ ρ)
      (QF.and (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => β ⊂ₖ σ)) (α =ₖ R ʻʻₖ β)))

/- *73·15 `⊢ : α sm β . ≡ . (∃R) . R ↾ β ∈ 1 → 1 . β ⊂ ᗡʻR . α = Rʻʻβ` -/
def b73_15 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (iff
      (symHolds α b73Sm β)
      (symEx fun (R : Sym V (.rel k l)) =>
        QF.and (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => β ⊂ₖ σ)) (α =ₖ R ʻʻₖ β)))

/- *73·2 `⊢ : R ∈ 1 → 1 . ⊃ . DʻR sm ᗡʻR . ᗡʻR sm DʻR` -/
def b73_2 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (imp
      (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (QF.and
        (symDesc (𝐃ₖ ʻₖ R) fun σ => symDesc (ᗡₖ ʻₖ R) fun τ => symHolds σ b73Sm τ)
        (symDesc (ᗡₖ ʻₖ R) fun σ => symDesc (𝐃ₖ ʻₖ R) fun τ => symHolds σ b73Sm τ)))

/- *73·21 `⊢ : R ∈ 1 → 1 . α ⊂ DʻR . ⊃ . α sm R̆ʻʻα . α ↿ R ∈ α s̅m̅ (R̆ʻʻα)` -/
def b73_21 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ))
      (QF.and (symHolds α b73Sm (R̆ₖ ʻʻₖ α)) (b73Corr α (R̆ₖ ʻʻₖ α) fun ρ => α ↿ₖ R ∈ₖ ρ)))

/- *73·22 `⊢ : R ∈ 1 → 1 . β ⊂ ᗡʻR . ⊃ . Rʻʻβ sm β . R ↾ β ∈ (Rʻʻβ) s̅m̅ β` -/
def b73_22 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => β ⊂ₖ σ))
      (QF.and (symHolds (R ʻʻₖ β) b73Sm β) (b73Corr (R ʻʻₖ β) β fun ρ => R ↾ₖ β ∈ₖ ρ)))

/- *73·23 `⊢ : R ∈ 1 → Cls . β ⊂ ᗡʻR . R ↾ β ∈ Cls → 1 . ⊃ . Rʻʻβ sm β . R ↾ β ∈ (Rʻʻβ) s̅m̅ β` -/
def b73_23 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => β ⊂ₖ σ)) (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
      (QF.and (symHolds (R ʻʻₖ β) b73Sm β) (b73Corr (R ʻʻₖ β) β fun ρ => R ↾ₖ β ∈ₖ ρ)))

/- *73·231 `⊢ : R ∈ Cls → 1 . α ⊂ DʻR . α ↿ R ∈ 1 → Cls . ⊃ . α sm R̆ʻʻα . α ↿ R ∈ α s̅m̅ (R̆ʻʻα)` -/
def b73_231 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ)) (α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (QF.and (symHolds α b73Sm (R̆ₖ ʻʻₖ α)) (b73Corr α (R̆ₖ ʻʻₖ α) fun ρ => α ↿ₖ R ∈ₖ ρ)))

/- *73·24 `⊢ :. R ∈ 1 → Cls . β ⊂ ᗡʻR : y, z ∈ β . Rʻy = Rʻz . ⊃_{y,z} . y = z : ⊃ . Rʻʻβ sm β . R ↾ β ∈ (Rʻʻβ) s̅m̅ β` -/
def b73_24 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (imp
      (QF.and
        (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => β ⊂ₖ σ))
        (symAll fun (y : Sym V l) =>
          symAll fun (z : Sym V l) =>
            imp
              (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β)) (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v))
              (y =ₖ z)))
      (QF.and (symHolds (R ʻʻₖ β) b73Sm β) (b73Corr (R ʻʻₖ β) β fun ρ => R ↾ₖ β ∈ₖ ρ)))

/- *73·241 `⊢ :. R ∈ Cls → 1 . α ⊂ DʻR : y, z ∈ α . R̆ʻy = R̆ʻz . ⊃_{y,z} . y = z : ⊃ . α sm R̆ʻʻα . α ↿ R ∈ α s̅m̅ R̆ʻʻα` -/
def b73_241 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (imp
      (QF.and
        (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ))
        (symAll fun (y : Sym V k) =>
          symAll fun (z : Sym V k) =>
            imp
              (QF.and (QF.and (y ∈ₖ α) (z ∈ₖ α)) (symDesc (R̆ₖ ʻₖ y) fun u => symDesc (R̆ₖ ʻₖ z) fun v => u =ₖ v))
              (y =ₖ z)))
      (QF.and (symHolds α b73Sm (R̆ₖ ʻʻₖ α)) (b73Corr α (R̆ₖ ʻʻₖ α) fun ρ => α ↿ₖ R ∈ₖ ρ)))

/- *73·25 `⊢ :. (y) . E!Rʻy : y, z ∈ β . Rʻy = Rʻz . ⊃_{y,z} . y = z : ⊃ . Rʻʻβ sm β` -/
def b73_25 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (imp
      (QF.and
        (symAll fun (y : Sym V l) => symE (R ʻₖ y))
        (symAll fun (y : Sym V l) =>
          symAll fun (z : Sym V l) =>
            imp
              (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β)) (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v))
              (y =ₖ z)))
      (symHolds (R ʻʻₖ β) b73Sm β))

/- *73·26 `⊢ :. (y) . E!Rʻy : R ∈ 1 → 1 : ⊃ . Rʻʻβ sm β . R ↾ β ∈ (Rʻʻβ) s̅m̅ β` -/
def b73_26 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (imp (QF.and (symAll fun (y : Sym V l) => symE (R ʻₖ y)) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (QF.and (symHolds (R ʻʻₖ β) b73Sm β) (b73Corr (R ʻʻₖ β) β fun ρ => R ↾ₖ β ∈ₖ ρ)))

/- *73·27 `⊢ :. Rʻy = Rʻz . ≡_{y,z} . y = z : ⊃ . Rʻʻβ sm β . R ↾ β ∈ (Rʻʻβ) s̅m̅ β` -/
def b73_27 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (imp
      (symAll fun (y : Sym V l) =>
        symAll fun (z : Sym V l) => iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z))
      (QF.and (symHolds (R ʻʻₖ β) b73Sm β) (b73Corr (R ʻʻₖ β) β fun ρ => R ↾ₖ β ∈ₖ ρ)))

/- *73·28 `⊢ :: y, z ∈ β . ⊃_{y,z} : Rʻy = Rʻz . ≡ . y = z :. ⊃ . Rʻʻβ sm β . R ↾ β ∈ (Rʻʻβ) s̅m̅ β` -/
def b73_28 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)),
    QThm S (imp
      (symAll fun (y : Sym V l) =>
        symAll fun (z : Sym V l) =>
          imp (QF.and (y ∈ₖ β) (z ∈ₖ β)) (iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z)))
      (QF.and (symHolds (R ʻʻₖ β) b73Sm β) (b73Corr (R ʻʻₖ β) β fun ρ => R ↾ₖ β ∈ₖ ρ)))

/- *73·3 `⊢ . α sm α . I ↾ α ∈ α s̅m̅ α` -/
def b73_3 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (QF.and (symHolds α b73Sm α) (b73Corr α α fun ρ => 𝐈ₖ ↾ₖ α ∈ₖ ρ))

/- *73·301 `⊢ : R ∈ α s̅m̅ β . ≡ . R̆ ∈ β s̅m̅ α` -/
def b73_301 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k))
    (β : Sym V (.cls l)),
    QThm S (iff (b73Corr α β fun ρ => R ∈ₖ ρ) (b73Corr β α fun ρ => R̆ₖ ∈ₖ ρ))

/- *73·31 `⊢ : α sm β . ≡ . β sm α` -/
def b73_31 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (iff (symHolds α b73Sm β) (symHolds β b73Sm α))

/- *73·311 `⊢ : R ∈ α s̅m̅ β . S ∈ β s̅m̅ γ . ⊃ . R | S ∈ α s̅m̅ γ` -/
def b73_311 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (α : Sym V (.cls k))
    (β : Sym V (.cls l)) (γ : Sym V (.cls m)),
    QThm S (imp (QF.and (b73Corr α β fun ρ => R ∈ₖ ρ) (b73Corr β γ fun ρ => T ∈ₖ ρ))
      (b73Corr α γ fun ρ => R ❘ₖ T ∈ₖ ρ))

/- *73·32 `⊢ : α sm β . β sm γ . ⊃ . α sm γ` -/
def b73_32 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) (γ : Sym V (.cls m)),
    QThm S (imp (QF.and (symHolds α b73Sm β) (symHolds β b73Sm γ)) (symHolds α b73Sm γ))

/- *73·33 `⊢ . Cnvʻ sm = sm` -/
def b73_33 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (b73Sm : Sym V (.rel (.cls k) (.cls l)))) fun U => U =ₖ b73Sm)

/- *73·34 `⊢ . sm² = sm` -/
def b73_34 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S ((b73Sm : Sym V (.rel (.cls k) (.cls k))) ❘ₖ (b73Sm : Sym V (.rel (.cls k) (.cls k))) =ₖ b73Sm)

/- *73·35 `⊢ . Dʻ sm = ᗡʻ sm = Cls` -/
def b73_35 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (QF.and
      (symDesc (𝐃ₖ ʻₖ (b73Sm : Sym V (.rel (.cls k) (.cls k)))) fun σ =>
        symDesc (ᗡₖ ʻₖ (b73Sm : Sym V (.rel (.cls k) (.cls k)))) fun τ => σ =ₖ τ)
      (symDesc (ᗡₖ ʻₖ (b73Sm : Sym V (.rel (.cls k) (.cls k)))) fun σ => σ =ₖ 𝐂𝐥𝐬ₖ))

/- *73·36 `⊢ :. α sm β . ⊃ : ∃!α . ≡ . ∃!β` -/
def b73_36 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (imp (symHolds α b73Sm β) (iff (∃!ₖ α) (∃!ₖ β)))

/- *73·37 `⊢ :. α sm β . ⊃ : γ sm α . ≡ . γ sm β` -/
def b73_37 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) (γ : Sym V (.cls m)),
    QThm S (imp (symHolds α b73Sm β) (iff (symHolds γ b73Sm α) (symHolds γ b73Sm β)))

/- *73·4 `⊢ . Cnvʻʻλ sm λ . Cnv ↾ λ ∈ (Cnvʻʻλ) s̅m̅ λ` -/
def b73_4 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {lam : Sym V (.cls (.rel k l))} (hlam : QThm S (symGiven lam)),
    QThm S (QF.and (symHolds (𝐂𝐧𝐯ₖ ʻʻₖ lam) b73Sm lam)
      (b73Corr (𝐂𝐧𝐯ₖ ʻʻₖ lam) lam fun ρ => 𝐂𝐧𝐯ₖ ↾ₖ lam ∈ₖ ρ))

/- *73·41 `⊢ . ιʻʻα sm α . ι ↾ α ∈ (ιʻʻα) s̅m̅ α` -/
def b73_41 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (QF.and (symHolds (ιₖ ʻʻₖ α) b73Sm α) (b73Corr (ιₖ ʻʻₖ α) α fun ρ => ιₖ ↾ₖ α ∈ₖ ρ))

/- *73·42 `⊢ : α ⊂ 1 . ⊃ . α sm ῐʻʻα` -/
def b73_42 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls (.cls k))} (hα : QThm S (symGiven α)),
    QThm S (imp (α ⊂ₖ 𝟏ₖ) (symHolds α b73Sm (ιₖ̆ₖ ʻʻₖ α)))

/- *73·43 `⊢ . ιʻx sm ιʻy . x ↓ y ∈ (ιʻx) s̅m̅ (ιʻy)` -/
def b73_43 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V l} (hy : QThm S (symGiven y)),
    QThm S (QF.and
      (symDesc (ιₖ ʻₖ x) fun σ => symDesc (ιₖ ʻₖ y) fun τ => symHolds σ b73Sm τ)
      (symCouple x y fun P =>
        symDesc (symFnVia 𝐃ₖ⃖ₖ (fun w => w) (ιₖ ʻₖ x)) fun μ =>
          symDesc (symFnVia ᗡₖ⃖ₖ (fun w => w) (ιₖ ʻₖ y)) fun ν => P ∈ₖ (𝟏ₖ ⟶ₖ 𝟏ₖ) ∩ₖ μ ∩ₖ ν))

/- *73·44 `⊢ :. α ∈ 1 . ⊃ : β sm α . ≡ . β ∈ 1` -/
def b73_44 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)),
    QThm S (imp (α ∈ₖ 𝟏ₖ) (iff (symHolds β b73Sm α) (β ∈ₖ 𝟏ₖ)))

/- *73·45 `⊢ . 1 = β̂(β sm ιʻx)` -/
def b73_45 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)),
    QThm S ((𝟏ₖ : Sym V (.cls (.cls k))) =ₖ
      (fun (β : Sym V (.cls k)) => symDesc (ιₖ ʻₖ x) fun σ => symHolds β b73Sm σ))

/- *73·46 `⊢ . Λ sm Λ` -/
def b73_46 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symHolds (Λₖ : Sym V (.cls k)) b73Sm (Λₖ : Sym V (.cls l)))

/- *73·47 `⊢ : β sm Λ . ≡ . β = Λ` -/
def b73_47 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (β : Sym V (.cls k)),
    QThm S (iff (symHolds β b73Sm (Λₖ : Sym V (.cls l))) (β =ₖ Λₖ))

/- *73·48 `⊢ . 0 = β̂(β sm Λ)` -/
def b73_48 : Prop :=
  ∀ (S : Sys V) [Reducibility S],
    QThm S (symDesc (𝟎ₖ : Sym V (.cls (.cls k)) → QF V) fun κ =>
      κ =ₖ (fun (β : Sym V (.cls k)) => symHolds β b73Sm (Λₖ : Sym V (.cls l))))

/- *73·5 `⊢ : R ∈ 1 → 1 . ≡ . R_∈ ↾ ClʻᗡʻR ⪽ sm` -/
def b73_5 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (symDesc (symFnVia 𝐂𝐥ₖ (fun w => w) (ᗡₖ ʻₖ R)) fun μ => symEps R ↾ₖ μ ⪽ₖ b73Sm))

/- *73·501 `⊢ : R ∈ 1 → 1 . ≡ . (R̆)_∈ ↾ ClʻDʻR ⪽ sm` -/
def b73_501 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)),
    QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (symDesc (symFnVia 𝐂𝐥ₖ (fun w => w) (𝐃ₖ ʻₖ R)) fun μ => symEps R̆ₖ ↾ₖ μ ⪽ₖ b73Sm))

/- *73·51 `⊢ : R ∈ 1 → Cls . α ⊂ DʻR . ⊃ . R⃖ʻʻα sm α` -/
def b73_51 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ))
      (symHolds (R⃖ₖ ʻʻₖ α) b73Sm α))

/- *73·511 `⊢ : R ∈ Cls → 1 . α ⊂ ᗡʻR . ⊃ . R⃗ʻʻα sm α` -/
def b73_511 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls l)} (hα : QThm S (symGiven α)),
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => α ⊂ₖ σ))
      (symHolds (R⃗ₖ ʻʻₖ α) b73Sm α))

/- *73·52 `⊢ : R ∈ 1 → Cls . α ⊂ ClsʻDʻR . ⊃ . (R̆)_∈ʻʻα sm α` -/
def b73_52 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls (.cls k))} (hα : QThm S (symGiven α)),
    QThm S (imp
      (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun w => w) (𝐃ₖ ʻₖ R)) fun μ => α ⊂ₖ μ))
      (symHolds (symEps R̆ₖ ʻʻₖ α) b73Sm α))

/- *73·521 `⊢ : R ∈ Cls → 1 . β ⊂ ClʻᗡʻR . ⊃ . R_∈ʻʻβ sm β` -/
def b73_521 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l))
    {β : Sym V (.cls (.cls l))} (hβ : QThm S (symGiven β)),
    QThm S (imp
      (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun w => w) (ᗡₖ ʻₖ R)) fun μ => β ⊂ₖ μ))
      (symHolds (symEps R ʻʻₖ β) b73Sm β))

/- *73·53 `⊢ : R ∈ 1 → Cls . α ⊂ ClʻDʻR . ⊃ . R̆ʻʻʻα sm α` -/
def b73_53 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls (.cls k))} (hα : QThm S (symGiven α)),
    QThm S (imp
      (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun w => w) (𝐃ₖ ʻₖ R)) fun μ => α ⊂ₖ μ))
      (symHolds (R̆ₖ ʻʻʻₖ α) b73Sm α))

/- *73·531 `⊢ : R ∈ Cls → 1 . β ⊂ ClʻᗡʻR . ⊃ . Rʻʻʻβ sm β` -/
def b73_531 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l))
    {β : Sym V (.cls (.cls l))} (hβ : QThm S (symGiven β)),
    QThm S (imp
      (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun w => w) (ᗡₖ ʻₖ R)) fun μ => β ⊂ₖ μ))
      (symHolds (R ʻʻʻₖ β) b73Sm β))

/- *73·61 `⊢ . x↓ʻʻα sm α . (x↓) ↾ α ∈ (x↓ʻʻα) s̅m̅ α` -/
def b73_61 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x))
    {α : Sym V (.cls l)} (hα : QThm S (symGiven α)),
    QThm S (QF.and (symHolds ((symDownL x) ʻʻₖ α) b73Sm α)
      (b73Corr ((symDownL x) ʻʻₖ α) α fun ρ => (symDownL x) ↾ₖ α ∈ₖ ρ))

/- *73·611 `⊢ . ↓xʻʻα sm α . (↓x) ↾ α ∈ (↓xʻʻα) s̅m̅ α` -/
def b73_611 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)),
    QThm S (QF.and (symHolds ((symDownR x) ʻʻₖ α) b73Sm α)
      (b73Corr ((symDownR x) ʻʻₖ α) α fun ρ => (symDownR x) ↾ₖ α ∈ₖ ρ))

/- *73·62 `⊢ : λ ⊂ Dʻx↓ . ⊃ . ᗡʻʻλ sm λ . ᗡ ↾ λ ∈ (ᗡʻʻλ) s̅m̅ λ` -/
def b73_62 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V k) {lam : Sym V (.cls (.rel k l))} (hlam : QThm S (symGiven lam)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ (symDownL x)) fun σ => lam ⊂ₖ σ)
      (QF.and (symHolds (ᗡₖ ʻʻₖ lam) b73Sm lam) (b73Corr (ᗡₖ ʻʻₖ lam) lam fun ρ => ᗡₖ ↾ₖ lam ∈ₖ ρ)))

/- *73·621 `⊢ : λ ⊂ Dʻ↓x . ⊃ . Dʻʻλ sm λ . D ↾ λ ∈ (Dʻʻλ) s̅m̅ λ` -/
def b73_621 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (x : Sym V l) {lam : Sym V (.cls (.rel k l))} (hlam : QThm S (symGiven lam)),
    QThm S (imp (symDesc (𝐃ₖ ʻₖ (symDownR x)) fun σ => lam ⊂ₖ σ)
      (QF.and (symHolds (𝐃ₖ ʻʻₖ lam) b73Sm lam) (b73Corr (𝐃ₖ ʻʻₖ lam) lam fun ρ => 𝐃ₖ ↾ₖ lam ∈ₖ ρ)))

/- *73·63 `⊢ : S ∈ α s̅m̅ β . T ↾ α, T ↾ β ∈ 1 → 1 . α ∪ β ⊂ ᗡʻT . ⊃ . T | S | T̆ ∈ (Tʻʻα) s̅m̅ (Tʻʻβ)` -/
def b73_63 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (U : Sym V (.rel k k)) (T : Sym V (.rel l k)) (α : Sym V (.cls k))
    (β : Sym V (.cls k)),
    QThm S (imp
      (QF.and
        (QF.and (b73Corr α β fun ρ => U ∈ₖ ρ) (QF.and (T ↾ₖ α ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
        (symDesc (ᗡₖ ʻₖ T) fun σ => α ∪ₖ β ⊂ₖ σ))
      (b73Corr (T ʻʻₖ α) (T ʻʻₖ β) fun ρ => T ❘ₖ U ❘ₖ T̆ₖ ∈ₖ ρ))

/- *73·69 `⊢ : R ∈ α s̅m̅ β . α ∩ γ = Λ . β ∩ γ = Λ . ⊃ . R ⊍ I ↾ γ ∈ (α ∪ γ) s̅m̅ (β ∪ γ)` -/
def b73_69 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) (β : Sym V (.cls k))
    (γ : Sym V (.cls k)),
    QThm S (imp
      (QF.and (QF.and (b73Corr α β fun ρ => R ∈ₖ ρ) (α ∩ₖ γ =ₖ Λₖ)) (β ∩ₖ γ =ₖ Λₖ))
      (b73Corr (α ∪ₖ γ) (β ∪ₖ γ) fun ρ => R ⊍ₖ (𝐈ₖ ↾ₖ γ) ∈ₖ ρ))

/- *73·7 `⊢ : α sm β . α ∩ γ = Λ . β ∩ γ = Λ . ⊃ . (α ∪ γ) sm (β ∪ γ)` -/
def b73_7 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls k)) (γ : Sym V (.cls k)),
    QThm S (imp (QF.and (QF.and (symHolds α b73Sm β) (α ∩ₖ γ =ₖ Λₖ)) (β ∩ₖ γ =ₖ Λₖ))
      (symHolds (α ∪ₖ γ) b73Sm (β ∪ₖ γ)))

/- *73·701 `⊢ : R ∈ α s̅m̅ β . S ∈ γ s̅m̅ δ . α ∩ γ = Λ . β ∩ δ = Λ . ⊃ . R ⊍ S ∈ (α ∪ γ) s̅m̅ (β ∪ δ)` -/
def b73_701 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel k l)) (α : Sym V (.cls k))
    (β : Sym V (.cls l)) (γ : Sym V (.cls k)) (δ : Sym V (.cls l)),
    QThm S (imp
      (QF.and
        (QF.and (QF.and (b73Corr α β fun ρ => R ∈ₖ ρ) (b73Corr γ δ fun ρ => T ∈ₖ ρ)) (α ∩ₖ γ =ₖ Λₖ))
        (β ∩ₖ δ =ₖ Λₖ))
      (b73Corr (α ∪ₖ γ) (β ∪ₖ δ) fun ρ => R ⊍ₖ T ∈ₖ ρ))

/- *73·71 `⊢ : α sm β . γ sm δ . α ∩ γ = Λ . β ∩ δ = Λ . ⊃ . (α ∪ γ) sm (β ∪ δ)` -/
def b73_71 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) (γ : Sym V (.cls k))
    (δ : Sym V (.cls l)),
    QThm S (imp
      (QF.and (QF.and (QF.and (symHolds α b73Sm β) (symHolds γ b73Sm δ)) (α ∩ₖ γ =ₖ Λₖ)) (β ∩ₖ δ =ₖ Λₖ))
      (symHolds (α ∪ₖ γ) b73Sm (β ∪ₖ δ)))

/- *73·72 `⊢ : α ∪ ιʻx sm β ∪ ιʻy . x ∼∈ α . y ∼∈ β . ⊃ . α sm β` -/
def b73_72 : Prop :=
  ∀ (S : Sys V) [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)) (x : Sym V k) (y : Sym V l),
    QThm S (imp
      (QF.and
        (QF.and (symDesc (ιₖ ʻₖ x) fun σ => symDesc (ιₖ ʻₖ y) fun τ => symHolds (α ∪ₖ σ) b73Sm (β ∪ₖ τ)) (x ∼∈ₖ α))
        (y ∼∈ₖ β))
      (symHolds α b73Sm β))

/- *73·8 `⊢ : (ᗡʻR ⊂ β . β ⊂ DʻR . κ = α̂(α ⊂ DʻR . β - ᗡʻR ⊂ α . R̆ʻʻα ⊂ α) . ⊃ . DʻR ∈ κ . pʻκ ⊂ DʻR` -/
def b73_8 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))),
    QThm S (imp
      (QF.and
        (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => σ ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ R) fun σ => β ⊂ₖ σ))
        (κ =ₖ
          (fun (α : Sym V (.cls k)) =>
            QF.and
              (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ) (symDesc (ᗡₖ ʻₖ R) fun σ => β −ₖ σ ⊂ₖ α))
              (R̆ₖ ʻʻₖ α ⊂ₖ α))))
      (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => σ ∈ₖ κ) (symDesc (𝐃ₖ ʻₖ R) fun σ => pʻκ ⊂ₖ σ)))

/- *73·801 `⊢ : Hp*73·8 . ⊃ . β - ᗡʻR pʻκ` -/
def b73_801 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))),
    QThm S (imp
      (QF.and
        (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => σ ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ R) fun σ => β ⊂ₖ σ))
        (κ =ₖ
          (fun (α : Sym V (.cls k)) =>
            QF.and
              (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ) (symDesc (ᗡₖ ʻₖ R) fun σ => β −ₖ σ ⊂ₖ α))
              (R̆ₖ ʻʻₖ α ⊂ₖ α))))
      (symDesc (ᗡₖ ʻₖ R) fun σ => β −ₖ σ ⊂ₖ pʻκ))

/- *73·802 `⊢ : Hp*73·8 . ⊃ . R̆ʻʻpʻκ ⊂ pʻκ` -/
def b73_802 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))),
    QThm S (imp
      (QF.and
        (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => σ ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ R) fun σ => β ⊂ₖ σ))
        (κ =ₖ
          (fun (α : Sym V (.cls k)) =>
            QF.and
              (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ) (symDesc (ᗡₖ ʻₖ R) fun σ => β −ₖ σ ⊂ₖ α))
              (R̆ₖ ʻʻₖ α ⊂ₖ α))))
      (R̆ₖ ʻʻₖ (pʻκ) ⊂ₖ pʻκ))

/- *73·81 `⊢ : Hp*73·8 . ⊃ . pʻκ ∈ κ` -/
def b73_81 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))),
    QThm S (imp
      (QF.and
        (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => σ ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ R) fun σ => β ⊂ₖ σ))
        (κ =ₖ
          (fun (α : Sym V (.cls k)) =>
            QF.and
              (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ) (symDesc (ᗡₖ ʻₖ R) fun σ => β −ₖ σ ⊂ₖ α))
              (R̆ₖ ʻʻₖ α ⊂ₖ α))))
      (pʻκ ∈ₖ κ))

/- *73·811 `⊢ : Hp*73·8 . ⊃ . R̆ʻʻpʻκ ⊂ pʻκ - (β - ᗡʻR)` -/
def b73_811 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))),
    QThm S (imp
      (QF.and
        (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => σ ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ R) fun σ => β ⊂ₖ σ))
        (κ =ₖ
          (fun (α : Sym V (.cls k)) =>
            QF.and
              (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ) (symDesc (ᗡₖ ʻₖ R) fun σ => β −ₖ σ ⊂ₖ α))
              (R̆ₖ ʻʻₖ α ⊂ₖ α))))
      (symDesc (ᗡₖ ʻₖ R) fun σ => R̆ₖ ʻʻₖ (pʻκ) ⊂ₖ (pʻκ) −ₖ (β −ₖ σ)))

/- *73·812 `⊢ : Hp*73·8 . x ∼∈ (β - ᗡʻR) ∪ R̆ʻʻpʻκ . ⊃ . R̆ʻʻ(pʻκ - ιʻx) ⊂ pʻκ - ιʻx` -/
def b73_812 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (κ : Sym V (.cls (.cls k)))
    {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (imp
      (QF.and
        (QF.and
          (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => σ ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ R) fun σ => β ⊂ₖ σ))
          (κ =ₖ
            (fun (α : Sym V (.cls k)) =>
              QF.and
                (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ) (symDesc (ᗡₖ ʻₖ R) fun σ => β −ₖ σ ⊂ₖ α))
                (R̆ₖ ʻʻₖ α ⊂ₖ α))))
        (symDesc (ᗡₖ ʻₖ R) fun σ => x ∼∈ₖ (β −ₖ σ) ∪ₖ R̆ₖ ʻʻₖ (pʻκ)))
      (symDesc (ιₖ ʻₖ x) fun μ => symDesc (ιₖ ʻₖ x) fun ν => R̆ₖ ʻʻₖ ((pʻκ) −ₖ μ) ⊂ₖ (pʻκ) −ₖ ν))

/- *73·82 `⊢ : Hp*73·812 . ⊃ . pʻκ - ιʻx = pʻκ . x ∼∈ pʻκ` -/
def b73_82 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (κ : Sym V (.cls (.cls k)))
    {x : Sym V k} (hx : QThm S (symGiven x)),
    QThm S (imp
      (QF.and
        (QF.and
          (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => σ ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ R) fun σ => β ⊂ₖ σ))
          (κ =ₖ
            (fun (α : Sym V (.cls k)) =>
              QF.and
                (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ) (symDesc (ᗡₖ ʻₖ R) fun σ => β −ₖ σ ⊂ₖ α))
                (R̆ₖ ʻʻₖ α ⊂ₖ α))))
        (symDesc (ᗡₖ ʻₖ R) fun σ => x ∼∈ₖ (β −ₖ σ) ∪ₖ R̆ₖ ʻʻₖ (pʻκ)))
      (QF.and (symDesc (ιₖ ʻₖ x) fun μ => (pʻκ) −ₖ μ =ₖ pʻκ) (x ∼∈ₖ pʻκ)))

/- *73·821 `⊢ : Hp*73·8 . x ∈ pʻκ - (β - ᗡʻR) . ⊃ . x ∈ R̆ʻʻpʻκ` -/
def b73_821 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (κ : Sym V (.cls (.cls k)))
    (x : Sym V k),
    QThm S (imp
      (QF.and
        (QF.and
          (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => σ ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ R) fun σ => β ⊂ₖ σ))
          (κ =ₖ
            (fun (α : Sym V (.cls k)) =>
              QF.and
                (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ) (symDesc (ᗡₖ ʻₖ R) fun σ => β −ₖ σ ⊂ₖ α))
                (R̆ₖ ʻʻₖ α ⊂ₖ α))))
        (symDesc (ᗡₖ ʻₖ R) fun σ => x ∈ₖ (pʻκ) −ₖ (β −ₖ σ)))
      (x ∈ₖ R̆ₖ ʻʻₖ (pʻκ)))

/- *73·83 `⊢ : Hp*73·8 . ⊃ . pʻκ - (β - ᗡʻR) = R̆ʻʻpʻκ . pʻκ = (β - ᗡʻR) ∪ R̆ʻʻpʻκ` -/
def b73_83 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))),
    QThm S (imp
      (QF.and
        (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => σ ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ R) fun σ => β ⊂ₖ σ))
        (κ =ₖ
          (fun (α : Sym V (.cls k)) =>
            QF.and
              (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ) (symDesc (ᗡₖ ʻₖ R) fun σ => β −ₖ σ ⊂ₖ α))
              (R̆ₖ ʻʻₖ α ⊂ₖ α))))
      (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => (pʻκ) −ₖ (β −ₖ σ) =ₖ R̆ₖ ʻʻₖ (pʻκ))
        (symDesc (ᗡₖ ʻₖ R) fun σ => pʻκ =ₖ (β −ₖ σ) ∪ₖ R̆ₖ ʻʻₖ (pʻκ))))

/- *73·84 `⊢ : Hp*73·8 . ⊃ . β = pʻκ ∪ (ᗡʻR - R̆ʻʻpʻκ)` -/
def b73_84 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β))
    (κ : Sym V (.cls (.cls k))),
    QThm S (imp
      (QF.and
        (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => σ ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ R) fun σ => β ⊂ₖ σ))
        (κ =ₖ
          (fun (α : Sym V (.cls k)) =>
            QF.and
              (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ) (symDesc (ᗡₖ ʻₖ R) fun σ => β −ₖ σ ⊂ₖ α))
              (R̆ₖ ʻʻₖ α ⊂ₖ α))))
      (symDesc (ᗡₖ ʻₖ R) fun σ => β =ₖ pʻκ ∪ₖ (σ −ₖ R̆ₖ ʻʻₖ (pʻκ))))

/- *73·841 `⊢ : Hp*73·8 . R ∈ 1 → 1 . ⊃ . β sm ᗡʻR . β sm DʻR` -/
def b73_841 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β))
    (κ : Sym V (.cls (.cls k))),
    QThm S (imp
      (QF.and
        (QF.and
          (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => σ ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ R) fun σ => β ⊂ₖ σ))
          (κ =ₖ
            (fun (α : Sym V (.cls k)) =>
              QF.and
                (QF.and (symDesc (𝐃ₖ ʻₖ R) fun σ => α ⊂ₖ σ) (symDesc (ᗡₖ ʻₖ R) fun σ => β −ₖ σ ⊂ₖ α))
                (R̆ₖ ʻʻₖ α ⊂ₖ α))))
        (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => symHolds β b73Sm σ)
        (symDesc (𝐃ₖ ʻₖ R) fun σ => symHolds β b73Sm σ)))

/- *73·85 `⊢ : R ∈ 1 → 1 . ᗡʻR ⊂ β . β ⊂ DʻR . ⊃ . β sm ᗡʻR . β sm DʻR` -/
def b73_85 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k k)) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)),
    QThm S (imp
      (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun σ => σ ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun σ => β ⊂ₖ σ))
      (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => symHolds β b73Sm σ)
        (symDesc (𝐃ₖ ʻₖ R) fun σ => symHolds β b73Sm σ)))

/- *73·86 `⊢ : ᗡʻR ⊂ DʻS . ᗡʻS ⊂ DʻR . ⊃ . Dʻ(R | S) = DʻR . ᗡʻ(R | S) ⊂ ᗡʻS . ᗡʻS ⊂ Dʻ(R | S)` -/
def b73_86 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)),
    QThm S (imp
      (QF.and (symDesc (ᗡₖ ʻₖ R) fun σ => symDesc (𝐃ₖ ʻₖ T) fun τ => σ ⊂ₖ τ)
        (symDesc (ᗡₖ ʻₖ T) fun σ => symDesc (𝐃ₖ ʻₖ R) fun τ => σ ⊂ₖ τ))
      (QF.and
        (QF.and (symDesc (𝐃ₖ ʻₖ (R ❘ₖ T)) fun σ => symDesc (𝐃ₖ ʻₖ R) fun τ => σ =ₖ τ)
          (symDesc (ᗡₖ ʻₖ (R ❘ₖ T)) fun σ => symDesc (ᗡₖ ʻₖ T) fun τ => σ ⊂ₖ τ))
        (symDesc (ᗡₖ ʻₖ T) fun σ => symDesc (𝐃ₖ ʻₖ (R ❘ₖ T)) fun τ => σ ⊂ₖ τ)))

/- *73·87 `⊢ : R, S ∈ 1 → 1 . ᗡʻR ⊂ DʻS . ᗡʻS ⊂ DʻR . ⊃ . DʻR sm DʻS` -/
def b73_87 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)),
    QThm S (imp
      (QF.and
        (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
          (symDesc (ᗡₖ ʻₖ R) fun σ => symDesc (𝐃ₖ ʻₖ T) fun τ => σ ⊂ₖ τ))
        (symDesc (ᗡₖ ʻₖ T) fun σ => symDesc (𝐃ₖ ʻₖ R) fun τ => σ ⊂ₖ τ))
      (symDesc (𝐃ₖ ʻₖ R) fun σ => symDesc (𝐃ₖ ʻₖ T) fun τ => symHolds σ b73Sm τ))

/- *73·88 `⊢ : α sm γ . β sm δ . γ ⊂ β . δ ⊂ α . ⊃ . α sm β` -/
def b73_88 : Prop :=
  ∀ (S : Sys V) [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) (γ : Sym V (.cls l))
    (δ : Sym V (.cls k)),
    QThm S (imp
      (QF.and (QF.and (QF.and (symHolds α b73Sm γ) (symHolds β b73Sm δ)) (γ ⊂ₖ β)) (δ ⊂ₖ α))
      (symHolds α b73Sm β))

end PM

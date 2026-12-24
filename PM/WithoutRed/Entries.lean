import PM.WithoutRed.Written
import PM.WithoutRed.Struct
/-!
  ✱20·112, ✱20·7, ✱20·703, ✱21·112, ✱21·7, ✱21·703, ✱21·704 and ✱21·705: "the axiom of reducibility still holds for
  classes as arguments" (p. 200). Each says that a function f of classes or relations has the values of a predicative one.
  Whether they need ✱12·1 or ✱12·11 depends on what else is counted predicative (docs/REDUCIBILITY_MAP.md).

  They fail with comprehension for matrices (`MatricesOnly`, `not_20_112_matrices` and the rest), where f{α} is
  `(x) . x ∈ α`, even if every function of individuals is predicative. PM's text goes both ways about `(x) . φ!x` as a
  function of φ!ẑ: it is among the values of f!(φ!ẑ) on p. 55, and is no matrix by p. 171.

  They hold if f{ẑ(φ!z)}, as a function of φ!ẑ, has a predicative function equivalent to it, or, where f has two arguments,
  if f{ẑ(φ!z), ẑ(ψ!z)} has one as a function of both (`rep_20_112` and the rest), and so where every formula that can be written is counted predicative, f itself occurring in it as a letter
  of any order (`written_20_112` and the rest): φ stands in f{ẑ(φ!z)} only in φ!z.

  The structure. The individuals are the natural numbers, and every function of individuals is predicative. A predicative
  function of such functions takes its value, at each of them, from finitely many of the values of that function. Every
  other function type has every function. So `(x) . φ!x` is no predicative function of φ!ẑ: it takes its value from all.
-/
namespace PM
namespace WithoutRed
open QF

/-- The system `S` has neither ✱12·1 nor ✱12·11, and its comprehension, if it has any, admits only matrices as a predicative
    function where an argument is a function. What it admits as a function of individuals only, or at a type that is not
    predicative, is not restricted. -/
structure MatricesOnly {V : Ty → Type} (S : Sys V) : Prop where
  red : S.red = false
  one : S.compr = true → ∀ {a : Ty}, a ≠ .ind → ∀ ψ : V a → QF V, S.style.adm1 0 ψ → Written false ψ
  two : S.compr = true → ∀ {a b : Ty}, (a = .ind → b = .ind → False) → ∀ ψ : V a → V b → QF V, S.style.adm2 0 ψ → Written2 false ψ
theorem matricesOnly_matrices {V : Ty → Type} : MatricesOnly (sysMatrices (V := V)) :=
  ⟨rfl, fun _ _ _ _ h => h.2, fun _ _ _ _ _ h => h.2⟩
theorem matricesOnly_built {V : Ty → Type} : MatricesOnly (sysBuilt (V := V) false) :=
  ⟨rfl, fun _ _ _ _ h => h.2.written, fun _ _ _ _ _ h => h.2.written⟩

namespace Entries
open Cohen
/-! ## The structure -/
/-- The functions of a number, two of them being near, to the degree n, when they agree below n; and those of two numbers. -/
def seqs : Dom := ⟨Nat → TV, fun _ n φ θ => ∀ x, x < n → Same (φ x) (θ x)⟩
def seqs2 : Dom := ⟨Nat → Nat → TV, fun _ n φ θ => ∀ x y, x < n → y < n → Same (φ x y) (θ x y)⟩
/-- The predicative functions of an argument of type a, A being its values. -/
def dom1 : Ty → Dom → Dom
  | .ind, _ => seqs
  | .fn1 _ _, A => rigid { f : A.T → TV // Local1 A f }
  | .fn2 _ _ _, A => rigid { f : A.T → TV // Local1 A f }
def dom2 : Ty → Ty → Dom → Dom → Dom
  | .ind, .ind, _, _ => seqs2
  | .ind, .fn1 _ _, A, B => rigid { f : A.T → B.T → TV // Local2 A B f }
  | .ind, .fn2 _ _ _, A, B => rigid { f : A.T → B.T → TV // Local2 A B f }
  | .fn1 _ _, _, A, B => rigid { f : A.T → B.T → TV // Local2 A B f }
  | .fn2 _ _ _, _, A, B => rigid { f : A.T → B.T → TV // Local2 A B f }
/-- The values of each type. -/
def dom : Ty → Dom
  | .ind => rigid Nat
  | .fn1 a 0 => dom1 a (dom a)
  | .fn1 a (_ + 1) => rigid ((dom a).T → TV)
  | .fn2 a b 0 => dom2 a b (dom a) (dom b)
  | .fn2 a b (_ + 1) => rigid ((dom a).T → (dom b).T → TV)
def ap1 : {a : Ty} → {k : Nat} → (dom (.fn1 a k)).T → (dom a).T → TV
  | .ind, 0, f, x => (f : Nat → TV) x
  | .fn1 a k, 0, f, x => Subtype.val (p := Local1 (dom (.fn1 a k))) f x
  | .fn2 a b k, 0, f, x => Subtype.val (p := Local1 (dom (.fn2 a b k))) f x
  | a, _ + 1, f, x => (f : (dom a).T → TV) x
def ap2 : {a b : Ty} → {k : Nat} → (dom (.fn2 a b k)).T → (dom a).T → (dom b).T → TV
  | .ind, .ind, 0, f, x, y => (f : Nat → Nat → TV) x y
  | .ind, .fn1 b k, 0, f, x, y => Subtype.val (p := Local2 (dom .ind) (dom (.fn1 b k))) f x y
  | .ind, .fn2 b c k, 0, f, x, y => Subtype.val (p := Local2 (dom .ind) (dom (.fn2 b c k))) f x y
  | .fn1 a k, b, 0, f, x, y => Subtype.val (p := Local2 (dom (.fn1 a k)) (dom b)) f x y
  | .fn2 a c k, b, 0, f, x, y => Subtype.val (p := Local2 (dom (.fn2 a c k)) (dom b)) f x y
  | a, b, _ + 1, f, x, y => (f : (dom a).T → (dom b).T → TV) x y
def struct : TStruct := ⟨fun τ => (dom τ).T, ap1, ap2⟩
abbrev den : Ty → Type := struct.den
abbrev eval : QF den → TV := struct.eval

/-- Every function that meets the condition is there. -/
theorem lam1 : (a : Ty) → (k : Nat) → (g : (dom a).T → TV) → (k = 0 → a ≠ .ind → Local1 (dom a) g) →
    ∃ f : den (.fn1 a k), ∀ x, Same (g x) (struct.ap1 f x)
  | .ind, 0, g, _ => ⟨(g : Nat → TV), fun _ => Same.refl _⟩
  | .fn1 _ _, 0, g, h => ⟨Subtype.mk g (h rfl nofun), fun _ => Same.refl _⟩
  | .fn2 _ _ _, 0, g, h => ⟨Subtype.mk g (h rfl nofun), fun _ => Same.refl _⟩
  | .ind, _ + 1, g, _ => ⟨g, fun _ => Same.refl _⟩
  | .fn1 _ _, _ + 1, g, _ => ⟨g, fun _ => Same.refl _⟩
  | .fn2 _ _ _, _ + 1, g, _ => ⟨g, fun _ => Same.refl _⟩
theorem lam2 : (a b : Ty) → (k : Nat) → (g : (dom a).T → (dom b).T → TV) →
    (k = 0 → (a = .ind → b = .ind → False) → Local2 (dom a) (dom b) g) →
    ∃ f : den (.fn2 a b k), ∀ x y, Same (g x y) (struct.ap2 f x y)
  | .ind, .ind, 0, g, _ => ⟨(g : Nat → Nat → TV), fun _ _ => Same.refl _⟩
  | .ind, .fn1 _ _, 0, g, h => ⟨Subtype.mk g (h rfl fun _ => nofun), fun _ _ => Same.refl _⟩
  | .ind, .fn2 _ _ _, 0, g, h => ⟨Subtype.mk g (h rfl fun _ => nofun), fun _ _ => Same.refl _⟩
  | .fn1 _ _, _, 0, g, h => ⟨Subtype.mk g (h rfl nofun), fun _ _ => Same.refl _⟩
  | .fn2 _ _ _, _, 0, g, h => ⟨Subtype.mk g (h rfl nofun), fun _ _ => Same.refl _⟩
  | .ind, .ind, _ + 1, g, _ => ⟨g, fun _ _ => Same.refl _⟩
  | .ind, .fn1 _ _, _ + 1, g, _ => ⟨g, fun _ _ => Same.refl _⟩
  | .ind, .fn2 _ _ _, _ + 1, g, _ => ⟨g, fun _ _ => Same.refl _⟩
  | .fn1 _ _, _, _ + 1, g, _ => ⟨g, fun _ _ => Same.refl _⟩
  | .fn2 _ _ _, _, _ + 1, g, _ => ⟨g, fun _ _ => Same.refl _⟩

/-! ## Matrices do not tell apart what is near -/
/-- Near is reflexive, and near to a degree is near to any lower one. -/
def Good (A : Dom) : Prop := (∀ x n, A.near x n x x) ∧ ∀ {x₀ x y : A.T} {m n : Nat}, n ≤ m → A.near x₀ m x y → A.near x₀ n x y
theorem good_rigid (T : Type) : Good (rigid T) := ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ h => h⟩
theorem good : (a : Ty) → Good (dom a)
  | .ind => good_rigid _
  | .fn1 .ind 0 => ⟨fun _ _ _ _ => Same.refl _, fun h k x hx => k x (Nat.lt_of_lt_of_le hx h)⟩
  | .fn1 (.fn1 _ _) 0 => good_rigid _
  | .fn1 (.fn2 _ _ _) 0 => good_rigid _
  | .fn1 _ (_ + 1) => good_rigid _
  | .fn2 .ind .ind 0 => ⟨fun _ _ _ _ _ _ => Same.refl _, fun h k x y hx hy => k x y (Nat.lt_of_lt_of_le hx h) (Nat.lt_of_lt_of_le hy h)⟩
  | .fn2 .ind (.fn1 _ _) 0 => good_rigid _
  | .fn2 .ind (.fn2 _ _ _) 0 => good_rigid _
  | .fn2 (.fn1 _ _) _ 0 => good_rigid _
  | .fn2 (.fn2 _ _ _) _ 0 => good_rigid _
  | .fn2 _ _ (_ + 1) => good_rigid _
theorem near_refl (a : Ty) (x : den a) (n : Nat) : (dom a).near x n x x := (good a).1 x n
/-- `φ!x`, as a function of φ and x -/
theorem app1_near : (a : Ty) → (f₀ : den (Ty.pred1 a)) → (x₀ : den a) → ∃ n, ∀ f f' x x',
    (dom (Ty.pred1 a)).near f₀ n f f' → (dom a).near x₀ n x x' → Same (struct.ap1 f x) (struct.ap1 f' x')
  | .ind, _, x₀ => ⟨Nat.succ x₀, fun _ _ _ _ h k => by
      have ⟨e, e'⟩ := k
      subst e; subst e'; exact h _ (Nat.lt_succ_self _)⟩
  | .fn1 a k, f₀, x₀ => have ⟨n, h⟩ := Subtype.property (p := Local1 (dom (.fn1 a k))) f₀ x₀
    ⟨n, fun _ _ x x' hf hx => by have ⟨e, e'⟩ := hf; subst e; subst e'; exact h x x' hx⟩
  | .fn2 a b k, f₀, x₀ => have ⟨n, h⟩ := Subtype.property (p := Local1 (dom (.fn2 a b k))) f₀ x₀
    ⟨n, fun _ _ x x' hf hx => by have ⟨e, e'⟩ := hf; subst e; subst e'; exact h x x' hx⟩
/-- `φ!(x, y)`, as a function of φ, x and y -/
theorem app2_near : (a b : Ty) → (f₀ : den (Ty.pred2 a b)) → (x₀ : den a) → (y₀ : den b) → ∃ n, ∀ f f' x x' y y',
    (dom (Ty.pred2 a b)).near f₀ n f f' → (dom a).near x₀ n x x' → (dom b).near y₀ n y y' →
    Same (struct.ap2 f x y) (struct.ap2 f' x' y')
  | .ind, .ind, _, x₀, y₀ => ⟨Nat.succ (Nat.add x₀ y₀), fun _ _ _ _ _ _ h k l => by
      have ⟨e, e'⟩ := k
      have ⟨u, u'⟩ := l
      subst e; subst e'; subst u; subst u'
      exact h _ _ (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (Nat.lt_succ_of_le (Nat.le_add_left _ _))⟩
  | .ind, .fn1 b k, f₀, x₀, y₀ => have ⟨n, h⟩ := Subtype.property (p := Local2 (dom .ind) (dom (.fn1 b k))) f₀ x₀ y₀
    ⟨n, fun _ _ x x' y y' hf hx hy => by have ⟨e, e'⟩ := hf; subst e; subst e'; exact h x x' y y' hx hy⟩
  | .ind, .fn2 b c k, f₀, x₀, y₀ => have ⟨n, h⟩ := Subtype.property (p := Local2 (dom .ind) (dom (.fn2 b c k))) f₀ x₀ y₀
    ⟨n, fun _ _ x x' y y' hf hx hy => by have ⟨e, e'⟩ := hf; subst e; subst e'; exact h x x' y y' hx hy⟩
  | .fn1 a k, b, f₀, x₀, y₀ => have ⟨n, h⟩ := Subtype.property (p := Local2 (dom (.fn1 a k)) (dom b)) f₀ x₀ y₀
    ⟨n, fun _ _ x x' y y' hf hx hy => by have ⟨e, e'⟩ := hf; subst e; subst e'; exact h x x' y y' hx hy⟩
  | .fn2 a c k, b, f₀, x₀, y₀ => have ⟨n, h⟩ := Subtype.property (p := Local2 (dom (.fn2 a c k)) (dom b)) f₀ x₀ y₀
    ⟨n, fun _ _ x x' y y' hf hx hy => by have ⟨e, e'⟩ := hf; subst e; subst e'; exact h x x' y y' hx hy⟩
/-- the same for a function of any order, its arguments fixed -/
theorem arg1_near (b : Ty) : (k : Nat) → (z : den b) → Local1 (dom (.fn1 b k)) fun x => struct.ap1 x z
  | 0, z => fun x₀ => have ⟨n, h⟩ := app1_near b x₀ z; ⟨n, fun _ _ hx => h _ _ _ _ hx (near_refl b z n)⟩
  | _ + 1, _ => local1_rigid _
theorem arg2_near (b c : Ty) : (k : Nat) → (z : den b) → (w : den c) → Local1 (dom (.fn2 b c k)) fun x => struct.ap2 x z w
  | 0, z, w => fun x₀ => have ⟨n, h⟩ := app2_near b c x₀ z w
    ⟨n, fun _ _ hx => h _ _ _ _ _ _ hx (near_refl b z n) (near_refl c w n)⟩
  | _ + 1, _, _ => local1_rigid _
theorem written_local {a : Ty} {ψ : den a → QF den} (h : Written false ψ) : Local1 (dom a) fun x => eval (ψ x) := by
  induction h with
  | const _ => exact fun _ => ⟨0, fun _ _ _ => Same.refl _⟩
  | atom _ _ => exact fun _ => ⟨0, fun _ _ _ => Same.refl _⟩
  | @app1 a f => exact fun x₀ => have ⟨n, h⟩ := app1_near a f x₀; ⟨n, fun _ _ hx => h _ _ _ _ (near_refl _ f n) hx⟩
  | @left a b f z => exact fun x₀ => have ⟨n, h⟩ := app2_near a b f x₀ z
                     ⟨n, fun _ _ hx => h _ _ _ _ _ _ (near_refl _ f n) hx (near_refl b z n)⟩
  | @right a b f z => exact fun x₀ => have ⟨n, h⟩ := app2_near b a f z x₀
                      ⟨n, fun _ _ hx => h _ _ _ _ _ _ (near_refl _ f n) (near_refl b z n) hx⟩
  | @both a f => exact fun x₀ => have ⟨n, h⟩ := app2_near a a f x₀ x₀
                 ⟨n, fun _ _ hx => h _ _ _ _ _ _ (near_refl _ f n) hx hx⟩
  | @arg1 b k z => exact arg1_near b k z
  | @arg2 b c k z w => exact arg2_near b c k z w
  | neg _ ih => exact fun x₀ => have ⟨n, h⟩ := ih x₀; ⟨n, fun _ _ hx => (h _ _ hx).neg⟩
  | @or a _ _ _ _ ih1 ih2 =>
    exact fun x₀ => have ⟨n, h⟩ := ih1 x₀; have ⟨m, k⟩ := ih2 x₀
      ⟨n + m, fun _ _ hx => (h _ _ ((good a).2 (Nat.le_add_right n m) hx)).or (k _ _ ((good a).2 (Nat.le_add_left m n) hx))⟩
  | all hq => cases hq
theorem written2_local {a b : Ty} {ψ : den a → den b → QF den} (h : Written2 false ψ) :
    Local2 (dom a) (dom b) fun x y => eval (ψ x y) := by
  induction h with
  | fst h => exact fun x₀ _ => have ⟨n, k⟩ := written_local h x₀; ⟨n, fun _ _ _ _ hx _ => k _ _ hx⟩
  | snd h => exact fun _ y₀ => have ⟨n, k⟩ := written_local h y₀; ⟨n, fun _ _ _ _ _ hy => k _ _ hy⟩
  | atom _ _ _ _ => exact fun _ _ => ⟨0, fun _ _ _ _ _ _ => Same.refl _⟩
  | @app2 a b f => exact fun x₀ y₀ => have ⟨n, h⟩ := app2_near a b f x₀ y₀; ⟨n, fun _ _ _ _ hx hy => h _ _ _ _ _ _ (near_refl _ f n) hx hy⟩
  | @swap a b f => exact fun x₀ y₀ => have ⟨n, h⟩ := app2_near b a f y₀ x₀; ⟨n, fun _ _ _ _ hx hy => h _ _ _ _ _ _ (near_refl _ f n) hy hx⟩
  | @on1 b => exact fun x₀ y₀ => have ⟨n, h⟩ := app1_near b x₀ y₀; ⟨n, fun _ _ _ _ hx hy => h _ _ _ _ hx hy⟩
  | @on1' a => exact fun x₀ y₀ => have ⟨n, h⟩ := app1_near a y₀ x₀; ⟨n, fun _ _ _ _ hx hy => h _ _ _ _ hy hx⟩
  | @onL b c w => exact fun x₀ y₀ => have ⟨n, h⟩ := app2_near b c x₀ y₀ w; ⟨n, fun _ _ _ _ hx hy => h _ _ _ _ _ _ hx hy (near_refl c w n)⟩
  | @onR b c w => exact fun x₀ y₀ => have ⟨n, h⟩ := app2_near c b x₀ w y₀; ⟨n, fun _ _ _ _ hx hy => h _ _ _ _ _ _ hx (near_refl c w n) hy⟩
  | @onB b => exact fun x₀ y₀ => have ⟨n, h⟩ := app2_near b b x₀ y₀ y₀; ⟨n, fun _ _ _ _ hx hy => h _ _ _ _ _ _ hx hy hy⟩
  | @onL' a c w => exact fun x₀ y₀ => have ⟨n, h⟩ := app2_near a c y₀ x₀ w; ⟨n, fun _ _ _ _ hx hy => h _ _ _ _ _ _ hy hx (near_refl c w n)⟩
  | @onR' a c w => exact fun x₀ y₀ => have ⟨n, h⟩ := app2_near c a y₀ w x₀; ⟨n, fun _ _ _ _ hx hy => h _ _ _ _ _ _ hy (near_refl c w n) hx⟩
  | @onB' a => exact fun x₀ y₀ => have ⟨n, h⟩ := app2_near a a y₀ x₀ x₀; ⟨n, fun _ _ _ _ hx hy => h _ _ _ _ _ _ hy hx hx⟩
  | neg _ ih => exact fun x₀ y₀ => have ⟨n, h⟩ := ih x₀ y₀; ⟨n, fun _ _ _ _ hx hy => (h _ _ _ _ hx hy).neg⟩
  | @or a b _ _ _ _ ih1 ih2 =>
    exact fun x₀ y₀ => have ⟨n, h⟩ := ih1 x₀ y₀; have ⟨m, k⟩ := ih2 x₀ y₀
      ⟨n + m, fun _ _ _ _ hx hy =>
        (h _ _ _ _ ((good a).2 (Nat.le_add_right n m) hx) ((good b).2 (Nat.le_add_right n m) hy)).or
          (k _ _ _ _ ((good a).2 (Nat.le_add_left m n) hx) ((good b).2 (Nat.le_add_left m n) hy))⟩
  | all hq => cases hq
/-- Every theorem of such a system, at the structure's own variables, is true in it. -/
theorem sound {S : Sys den} (hS : MatricesOnly S) {p : QF den} (h : QThm S p) : (eval p).Valid :=
  struct.sound hS.red
    (fun hc {a k} ψ hψ => lam1 a k (fun x => eval (ψ x)) fun hk ha => by
      subst hk; exact written_local (hS.one hc ha ψ hψ))
    (fun hc {a b k} ψ hψ => lam2 a b k (fun x y => eval (ψ x y)) fun hk h => by
      subst hk; exact written2_local (hS.two hc h ψ hψ)) h

/-! ## `(x) . φ!x` depends on every value -/
/-- A function `at_` of φ and an index i stands for the values of φ, `P n` for the indices below n, E(χ, φ) for the formal
    equivalence of χ and φ. If F φ says that every value holds, and G φ depends only on the values below some n, then
    `(∃χ) . E(χ, φ) . F χ` and `(∃χ) . E(χ, φ) . G χ` are not equivalent for every φ. -/
theorem no_all {τ : Ty} {I : Type} (at_ : den τ → I → TV) (mk : (I → TV) → den τ) (hmk : ∀ f i, Same (at_ (mk f) i) (f i))
    (P : Nat → I → Prop) (dec : ∀ n i, Decidable (P n i)) (out : ∀ n, ∃ i, ¬ P n i) (E : den τ → den τ → QF den)
    (hE : ∀ χ φ s, (eval (E χ φ)).val s ↔ ∀ i t, Ext t s → ((at_ χ i).val t ↔ (at_ φ i).val t))
    (F G : den τ → QF den) (hF : ∀ χ s, (eval (F χ)).val s ↔ ∀ i, (at_ χ i).val s)
    (hG : ∃ n, ∀ χ χ', (∀ i, P n i → Same (at_ χ i) (at_ χ' i)) → Same (eval (G χ)) (eval (G χ'))) {s : List Bool}
    (h : ∀ φ, (eval (iff (ex fun χ => QF.and (E χ φ) (F χ)) (ex fun χ => QF.and (E χ φ) (G χ)))).val s) : False := by
  have ⟨n, hn⟩ := hG
  -- φ true everywhere
  have hall : ∀ i t, (at_ (mk fun _ => ofProp True) i).val t := fun i t => (hmk _ i t).mpr fun h => h trivial
  have h1 := (struct.iff_val.mp (h (mk fun _ => ofProp True)) s (Ext.refl s)).mp
    (struct.ex_intro _ (struct.and_intro ((hE _ _ _).mpr fun _ _ _ => Iff.rfl) ((hF _ s).mpr fun i => hall i s)))
  refine struct.ex_absurd h1 fun χ t ht k => ?_
  have ⟨k1, k2⟩ := struct.and_elim k
  -- χ below n, and false from n on; and the function true below n only
  let χ' : I → TV := fun i => match dec n i with | .isTrue _ => at_ χ i | .isFalse _ => TV.bot
  have e1 : ∀ i, P n i → Same (at_ χ i) (at_ (mk χ') i) := fun i hi => Same.symm ((hmk χ' i).trans (by
    show Same (match dec n i with | .isTrue _ => at_ χ i | .isFalse _ => TV.bot) _
    cases dec n i with
    | isTrue _ => exact Same.refl _
    | isFalse h => exact (h hi).elim))
  have e2 : (eval (E (mk χ') (mk fun i => ofProp (P n i)))).val t := (hE _ _ _).mpr fun i r hr =>
    (hmk χ' i r).trans (Iff.trans (by
      show (match dec n i with | .isTrue _ => at_ χ i | .isFalse _ => TV.bot).val r ↔ (ofProp (P n i)).val r
      cases dec n i with
      | isTrue hi => exact ⟨fun _ hn => hn hi, fun _ => ((hE χ _ t).mp k1 i r hr).mpr (hall i r)⟩
      | isFalse hi => exact ⟨fun h => h.elim, fun h => (h hi).elim⟩) (hmk _ i r).symm)
  have h2 := (struct.iff_val.mp (h (mk fun i => ofProp (P n i))) t ht).mpr
    (struct.ex_intro _ (struct.and_intro e2 ((hn χ _ e1 t).mp k2)))
  refine struct.ex_absurd h2 fun θ r _ m => ?_
  have ⟨m1, m2⟩ := struct.and_elim m
  have ⟨i, hi⟩ := out n
  exact (hmk _ i r).mp (((hE θ _ r).mp m1 i r (Ext.refl r)).mp ((hF θ r).mp m2 i)) hi
/-- For classes, … -/
theorem no_all1 (F G : den (Ty.pred1 .ind) → QF den) (hF : ∀ χ s, (eval (F χ)).val s ↔ ∀ x : Nat, ((χ : Nat → TV) x).val s)
    (hG : ∃ n, ∀ χ χ', seqs.near χ n χ χ' → Same (eval (G χ)) (eval (G χ'))) {s : List Bool}
    (h : ∀ φ : den (Ty.pred1 .ind), (eval (iff (cls (pf φ) F) (cls (pf φ) G))).val s) : False :=
  no_all (τ := Ty.pred1 .ind) (I := Nat) (fun χ x => (χ : Nat → TV) x) (fun f => (f : Nat → TV)) (fun _ _ => Same.refl _)
    (fun n x => x < n) (fun n x => Nat.decLt x n) (fun n => ⟨n, Nat.lt_irrefl n⟩) (fun χ φ => fiff (pf χ) (pf φ))
    (fun _ _ _ => ⟨fun h (i : Nat) => struct.iff_val.mp (h i), fun h (i : Nat) => struct.iff_val.mpr (h i)⟩) F G hF hG h
/-- … and for relations. -/
theorem no_all2 (F G : den (Ty.pred2 .ind .ind) → QF den)
    (hF : ∀ χ s, (eval (F χ)).val s ↔ ∀ x y : Nat, ((χ : Nat → Nat → TV) x y).val s)
    (hG : ∃ n, ∀ χ χ', seqs2.near χ n χ χ' → Same (eval (G χ)) (eval (G χ'))) {s : List Bool}
    (h : ∀ φ : den (Ty.pred2 .ind .ind), (eval (iff (rel (pf2 φ) F) (rel (pf2 φ) G))).val s) : False :=
  no_all (τ := Ty.pred2 .ind .ind) (I := Nat × Nat) (fun χ i => (χ : Nat → Nat → TV) i.1 i.2)
    (fun f => (fun x y => f (x, y) : Nat → Nat → TV))
    (fun _ i => match i with | (_, _) => Same.refl _)  -- a match, for a checker without eta for pairs
    (fun n i => i.1 < n ∧ i.2 < n)
    (fun n i => match Nat.decLt i.1 n, Nat.decLt i.2 n with
      | .isTrue h, .isTrue k => .isTrue ⟨h, k⟩
      | .isFalse h, _ => .isFalse fun a => h a.1
      | _, .isFalse k => .isFalse fun a => k a.2)
    (fun n => ⟨(n, n), fun h => Nat.lt_irrefl n h.1⟩) (fun χ φ => fiff2 (pf2 χ) (pf2 φ))
    (fun _ _ _ => ⟨fun h (i : Nat × Nat) => struct.iff_val.mp (h i.1 i.2), fun h (x y : Nat) => struct.iff_val.mpr (h (x, y))⟩) F G
    (fun χ s => (hF χ s).trans ⟨fun h i => h i.1 i.2, fun h x y => h (x, y)⟩)
    (have ⟨n, h⟩ := hG; ⟨n, fun χ χ' k => h χ χ' fun x y hx hy => k (x, y) ⟨hx, hy⟩⟩) h
/-! A predicative function of functions depends on the values below some n: one of one function, and one of two, the second
    in a class context or a relation context of its own. -/
def some1 : den (Ty.pred1 .ind) := (fun _ => TV.bot : Nat → TV)
def some2 : den (Ty.pred2 .ind .ind) := (fun _ _ => TV.bot : Nat → Nat → TV)
theorem dep1 (g : den (Ty.pred1 (Ty.pred1 .ind))) :
    ∃ n, ∀ χ χ', seqs.near χ n χ χ' → Same (eval (.app1 g χ)) (eval (.app1 g χ')) :=
  Subtype.property (p := Local1 (dom (Ty.pred1 .ind))) g some1
theorem dep1' (g : den (Ty.pred1 (Ty.pred2 .ind .ind))) :
    ∃ n, ∀ χ χ', seqs2.near χ n χ χ' → Same (eval (.app1 g χ)) (eval (.app1 g χ')) :=
  Subtype.property (p := Local1 (dom (Ty.pred2 .ind .ind))) g some2
theorem dep2 {τ : Ty} (d : den τ) (u : ∀ n θ, (dom τ).near d n θ θ) (A : den τ → QF den) (g : den (Ty.pred2 (Ty.pred1 .ind) τ)) :
    ∃ n, ∀ χ χ', seqs.near χ n χ χ' →
      Same (eval (ex fun θ => QF.and (A θ) (.app2 g χ θ))) (eval (ex fun θ => QF.and (A θ) (.app2 g χ' θ))) :=
  have ⟨n, h⟩ := Subtype.property (p := Local2 (dom (Ty.pred1 .ind)) (dom τ)) g some1 d
  ⟨n, fun _ _ k => struct.same_ex fun θ => struct.same_and (Same.refl _) (h _ _ θ θ k (u n θ))⟩
theorem dep2' {τ : Ty} (d : den τ) (u : ∀ n θ, (dom τ).near d n θ θ) (A : den τ → QF den) (g : den (Ty.pred2 (Ty.pred2 .ind .ind) τ)) :
    ∃ n, ∀ χ χ', seqs2.near χ n χ χ' →
      Same (eval (ex fun θ => QF.and (A θ) (.app2 g χ θ))) (eval (ex fun θ => QF.and (A θ) (.app2 g χ' θ))) :=
  have ⟨n, h⟩ := Subtype.property (p := Local2 (dom (Ty.pred2 .ind .ind)) (dom τ)) g some2 d
  ⟨n, fun _ _ k => struct.same_ex fun θ => struct.same_and (Same.refl _) (h _ _ θ θ k (u n θ))⟩
end Entries

/-! ## The eight fail at `(x) . x ∈ α`, and at `(x, y) . xRy` for relations, with comprehension for matrices -/
section
variable (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, MatricesOnly (Sf V))
include hS
open Entries
theorem not_20_112_matrices : ¬ ∀ V : Ty → Type, QThm (Sf V) (ex (τ := Ty.pred1 (Ty.pred1 .ind)) fun g =>
    fiff (fun φ => cls (pf φ) fun χ => .all fun x => .app1 χ x) fun φ => cls (pf φ) fun χ => .app1 g χ) := fun h =>
  struct.ex_absurd (Entries.sound (hS _) (h den) []) fun g _ _ k => no_all1 _ _ (fun _ _ => Iff.rfl) (dep1 g) k
theorem not_20_7_matrices : ¬ ∀ V : Ty → Type, QThm (Sf V) (ex (τ := Ty.pred1 (Ty.pred1 .ind)) fun g =>
    clsAll fun α => iff (cls α fun χ => .all fun x => .app1 χ x) (cls α fun χ => .app1 g χ)) := not_20_112_matrices Sf hS
theorem not_20_703_matrices : ¬ ∀ V : Ty → Type, QThm (Sf V) (ex (τ := Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)) fun g =>
    fiff2 (fun φ ψ => cls (pf φ) fun χ => cls (pf ψ) fun _ => .all fun x => .app1 χ x)
      fun φ ψ => cls (pf φ) fun χ => cls (pf ψ) fun θ => .app2 g χ θ) := fun h =>
  struct.ex_absurd (Entries.sound (hS _) (h den) []) fun g _ _ k => no_all1 _ _ (fun _ _ => struct.ex_idle some1 (struct.fiff_refl _))
    (dep2 some1 (fun _ _ _ _ => Same.refl _) _ g) fun φ => k φ some1
theorem not_21_112_matrices : ¬ ∀ V : Ty → Type, QThm (Sf V) (ex (τ := Ty.pred1 (Ty.pred2 .ind .ind)) fun g =>
    fiff (fun φ => rel (pf2 φ) fun χ => .all fun x => .all fun y => .app2 χ x y) fun φ => rel (pf2 φ) fun χ => .app1 g χ) := fun h =>
  struct.ex_absurd (Entries.sound (hS _) (h den) []) fun g _ _ k => no_all2 _ _ (fun _ _ => Iff.rfl) (dep1' g) k
theorem not_21_7_matrices : ¬ ∀ V : Ty → Type, QThm (Sf V) (ex (τ := Ty.pred1 (Ty.pred2 .ind .ind)) fun g =>
    relAll fun R => iff (rel R fun χ => .all fun x => .all fun y => .app2 χ x y) (rel R fun χ => .app1 g χ)) := not_21_112_matrices Sf hS
theorem not_21_703_matrices : ¬ ∀ V : Ty → Type, QThm (Sf V) (ex (τ := Ty.pred2 (Ty.pred2 .ind .ind) (Ty.pred2 .ind .ind)) fun g =>
    fiff2 (fun φ ψ => rel (pf2 φ) fun χ => rel (pf2 ψ) fun _ => .all fun x => .all fun y => .app2 χ x y)
      fun φ ψ => rel (pf2 φ) fun χ => rel (pf2 ψ) fun θ => .app2 g χ θ) := fun h =>
  struct.ex_absurd (Entries.sound (hS _) (h den) []) fun g _ _ k => no_all2 _ _ (fun _ _ => struct.ex_idle some2 (struct.fiff2_refl _))
    (dep2' some2 (fun _ _ _ _ _ _ => Same.refl _) _ g) fun φ => k φ some2
theorem not_21_704_matrices : ¬ ∀ V : Ty → Type, QThm (Sf V) (ex (τ := Ty.pred2 (Ty.pred2 .ind .ind) (Ty.pred1 .ind)) fun g =>
    fiff2 (fun φ ψ => rel (pf2 φ) fun χ => cls (pf ψ) fun _ => .all fun x => .all fun y => .app2 χ x y)
      fun φ ψ => rel (pf2 φ) fun χ => cls (pf ψ) fun θ => .app2 g χ θ) := fun h =>
  struct.ex_absurd (Entries.sound (hS _) (h den) []) fun g _ _ k => no_all2 _ _ (fun _ _ => struct.ex_idle some1 (struct.fiff_refl _))
    (dep2' some1 (fun _ _ _ _ => Same.refl _) _ g) fun φ => k φ some1
theorem not_21_705_matrices : ¬ ∀ V : Ty → Type, QThm (Sf V) (ex (τ := Ty.pred2 (Ty.pred1 .ind) (Ty.pred2 .ind .ind)) fun g =>
    fiff2 (fun φ ψ => cls (pf φ) fun χ => rel (pf2 ψ) fun _ => .all fun x => .app1 χ x)
      fun φ ψ => cls (pf φ) fun χ => rel (pf2 ψ) fun θ => .app2 g χ θ) := fun h =>
  struct.ex_absurd (Entries.sound (hS _) (h den) []) fun g _ _ k => no_all1 _ _ (fun _ _ => struct.ex_idle some2 (struct.fiff2_refl _))
    (dep2 some2 (fun _ _ _ _ _ _ => Same.refl _) _ g) fun φ => k φ some2
end
/-! ## They hold where `f{ẑ(φ!z)}`, as a function of φ!ẑ, has an equivalent predicative function -/
section
variable {V : Ty → Type} {S : Sys V} {σ τ : Ty}
/-- E(χ, φ) is an equivalence under which a context `(∃θ) . E(θ, φ) . Kθ` carries over. -/
structure Elim (S : Sys V) (E : V σ → V σ → QF V) : Prop where
  refl : ∀ φ, QThm S (E φ φ)
  congr : ∀ χ φ (K : V σ → QF V), QThm S (imp (E χ φ) (iff (ex fun θ => QF.and (E θ χ) (K θ)) (ex fun θ => QF.and (E θ φ) (K θ))))
/-- So it is for the contexts of ✱20·01 and ✱21·01. -/
theorem elim_cls {a : Ty} : Elim S fun χ φ : V (Ty.pred1 a) => fiff (pf χ) (pf φ) :=
  ⟨fun _ => q10_11 fun _ => QL.t4_2 _, fun χ φ K => q20_11 (pf χ) (pf φ) K⟩
theorem elim_rel {a b : Ty} : Elim S fun χ φ : V (Ty.pred2 a b) => fiff2 (pf2 χ) (pf2 φ) :=
  ⟨fun _ => q11_11 fun _ _ => QL.t4_2 _, fun χ φ K => q21_11 (pf2 χ) (pf2 φ) K⟩
theorem idem1 {E : V σ → V σ → QF V} (hE : Elim S E) (f : V σ → QF V) (φ : V σ) :
    QThm S (iff (ex fun χ => QF.and (E χ φ) (f χ))
      (ex fun χ => QF.and (E χ φ) (ex fun θ => QF.and (E θ χ) (f θ)))) :=
  qiffSymm (ex_elim' (fun χ => E χ φ) (fun χ => ex fun θ => QF.and (E θ χ) (f θ)) _ (fun χ => hE.congr χ φ f)
    (QThm.mp (hE.refl φ) (q10_24 (fun χ => E χ φ) φ)))
/-- If a predicative function has the values of `f{φ}`, then a predicative g has `f{φ} . ≡_φ . g!{φ}`. -/
theorem rep1_elim {E : V σ → V σ → QF V} (hE : Elim S E) (f : V σ → QF V) (h : Rep1 S fun φ => ex fun χ => QF.and (E χ φ) (f χ)) :
    QThm S (ex (τ := Ty.pred1 σ) fun g => fiff (fun φ => ex fun χ => QF.and (E χ φ) (f χ))
      fun φ => ex fun χ => QF.and (E χ φ) (.app1 g χ)) :=
  QThm.mp h (q10_11_28 fun g => qsyl
    (q10_11_21 fun φ => qsyl (q10_11_27 fun χ => qandCongrRImp (ex fun θ => QF.and (E θ χ) (f θ)) (.app1 g χ) (E χ φ)) (q10_281 _ _))
    (fiff_step (idem1 hE f) _))
theorem idem2 {E : V σ → V σ → QF V} {E' : V τ → V τ → QF V} (hE : Elim S E) (hE' : Elim S E') (f : V σ → V τ → QF V) (φ : V σ) (ψ : V τ) :
    let H : V σ → V τ → QF V := fun φ ψ => ex fun χ => QF.and (E χ φ) (ex fun θ => QF.and (E' θ ψ) (f χ θ))
    QThm S (iff (H φ ψ) (ex fun χ => QF.and (E χ φ) (ex fun θ => QF.and (E' θ ψ) (H χ θ)))) :=
  let H : V σ → V τ → QF V := fun φ ψ => ex fun χ => QF.and (E χ φ) (ex fun θ => QF.and (E' θ ψ) (f χ θ))
  have inner (χ : V σ) : QThm S (iff (ex fun θ => QF.and (E' θ ψ) (H χ θ)) (H χ ψ)) :=
    ex_elim' (fun θ => E' θ ψ) (H χ) (H χ ψ)
      (fun θ => qsyl (q10_11_21 fun χ' => qsyl (hE'.congr θ ψ (f χ')) (qandCongrRImp _ _ (E χ' χ))) (q10_281 _ _))
      (QThm.mp (hE'.refl ψ) (q10_24 (fun θ => E' θ ψ) ψ))
  qiffSymm (qiffTrans (q10_11_281 fun χ => qandCongrR (E χ φ) (inner χ))
    (ex_elim' (fun χ => E χ φ) (fun χ => H χ ψ) (H φ ψ) (fun χ => hE.congr χ φ _)
      (QThm.mp (hE.refl φ) (q10_24 (fun χ => E χ φ) φ))))
theorem rep2_elim {E : V σ → V σ → QF V} {E' : V τ → V τ → QF V} (hE : Elim S E) (hE' : Elim S E') (f : V σ → V τ → QF V)
    (h : Rep2 S fun φ ψ => ex fun χ => QF.and (E χ φ) (ex fun θ => QF.and (E' θ ψ) (f χ θ))) :
    QThm S (ex (τ := Ty.pred2 σ τ) fun g => fiff2 (fun φ ψ => ex fun χ => QF.and (E χ φ) (ex fun θ => QF.and (E' θ ψ) (f χ θ)))
      fun φ ψ => ex fun χ => QF.and (E χ φ) (ex fun θ => QF.and (E' θ ψ) (.app2 g χ θ))) :=
  QThm.mp h (q10_11_28 fun g => qsyl (qelim2 E E' _ fun χ θ => .app2 g χ θ)
    (q10_11_27 fun φ => fiff_step (fun ψ => idem2 hE hE' f φ ψ) _))

/-- Comprehension for every formula written with predicative function variables, whatever its apparent variables. A letter
    of any order may stand in such a formula where it is not applied to its argument. -/
structure AllWritten (S : Sys V) : Prop where
  compr : S.compr = true
  b1 : ∀ {a : Ty} (ψ : V a → QF V), Written true ψ → S.style.adm1 0 ψ
  b2 : ∀ {a b : Ty} (ψ : V a → V b → QF V), Written2 true ψ → S.style.adm2 0 ψ
/-- φ stands in `f{ẑ(φ!z)}` only in φ!z. -/
theorem written_cls {a : Ty} (f : V (Ty.pred1 a) → QF V) : Written true fun φ => cls (pf φ) f := .cls (fun x => .arg1 x) f
theorem written_rel {a b : Ty} (f : V (Ty.pred2 a b) → QF V) : Written true fun φ => rel (pf2 φ) f := .rel (fun x y => .arg2 x y) f
/-- So it is with two. -/
theorem written2_ctx {E : V σ → V σ → QF V} (hE : ∀ χ, Written true (E χ)) {K : V σ → V τ → QF V} (hK : ∀ χ, Written true (K χ)) :
    Written2 true fun φ ψ => ex fun χ => QF.and (E χ φ) (K χ ψ) :=
  .neg (.all rfl fun χ => .neg (.neg (.or (.neg (.fst (hE χ))) (.neg (.snd (hK χ))))))
theorem written_fiff {a : Ty} (χ : V (Ty.pred1 a)) : Written true fun φ : V (Ty.pred1 a) => fiff (pf χ) (pf φ) :=
  .all rfl fun x => .iff_right _ nofun (.arg1 x)
theorem written_fiff2 {a b : Ty} (χ : V (Ty.pred2 a b)) : Written true fun φ : V (Ty.pred2 a b) => fiff2 (pf2 χ) (pf2 φ) :=
  .all rfl fun x => .all rfl fun y => .iff_right _ nofun (.arg2 x y)

/-! The eight, f being any function: from the condition, and with comprehension for all written formulas. -/
variable {a b c d : Ty}
theorem rep_20_112 (f : V (Ty.pred1 a) → QF V) (h : Rep1 S fun φ => cls (pf φ) f) : QThm S (ex (τ := Ty.pred1 (Ty.pred1 a)) fun g =>
    fiff (fun φ => cls (pf φ) f) fun φ => cls (pf φ) fun χ => .app1 g χ) := rep1_elim elim_cls f h
theorem rep_20_703 (f : V (Ty.pred1 a) → V (Ty.pred1 b) → QF V) (h : Rep2 S fun φ ψ => cls (pf φ) fun χ => cls (pf ψ) fun θ => f χ θ) :
    QThm S (ex (τ := Ty.pred2 (Ty.pred1 a) (Ty.pred1 b)) fun g => fiff2 (fun φ ψ => cls (pf φ) fun χ => cls (pf ψ) fun θ => f χ θ)
      fun φ ψ => cls (pf φ) fun χ => cls (pf ψ) fun θ => .app2 g χ θ) := rep2_elim elim_cls elim_cls f h
theorem rep_21_112 (f : V (Ty.pred2 a b) → QF V) (h : Rep1 S fun φ => rel (pf2 φ) f) : QThm S (ex (τ := Ty.pred1 (Ty.pred2 a b)) fun g =>
    fiff (fun φ => rel (pf2 φ) f) fun φ => rel (pf2 φ) fun χ => .app1 g χ) := rep1_elim elim_rel f h
theorem rep_21_703 (f : V (Ty.pred2 a b) → V (Ty.pred2 c d) → QF V) (h : Rep2 S fun φ ψ => rel (pf2 φ) fun χ => rel (pf2 ψ) fun θ => f χ θ) :
    QThm S (ex (τ := Ty.pred2 (Ty.pred2 a b) (Ty.pred2 c d)) fun g => fiff2 (fun φ ψ => rel (pf2 φ) fun χ => rel (pf2 ψ) fun θ => f χ θ)
      fun φ ψ => rel (pf2 φ) fun χ => rel (pf2 ψ) fun θ => .app2 g χ θ) := rep2_elim elim_rel elim_rel f h
theorem rep_21_704 (f : V (Ty.pred2 a b) → V (Ty.pred1 c) → QF V) (h : Rep2 S fun φ ψ => rel (pf2 φ) fun χ => cls (pf ψ) fun θ => f χ θ) :
    QThm S (ex (τ := Ty.pred2 (Ty.pred2 a b) (Ty.pred1 c)) fun g => fiff2 (fun φ ψ => rel (pf2 φ) fun χ => cls (pf ψ) fun θ => f χ θ)
      fun φ ψ => rel (pf2 φ) fun χ => cls (pf ψ) fun θ => .app2 g χ θ) := rep2_elim elim_rel elim_cls f h
theorem rep_21_705 (f : V (Ty.pred1 c) → V (Ty.pred2 a b) → QF V) (h : Rep2 S fun φ ψ => cls (pf φ) fun χ => rel (pf2 ψ) fun θ => f χ θ) :
    QThm S (ex (τ := Ty.pred2 (Ty.pred1 c) (Ty.pred2 a b)) fun g => fiff2 (fun φ ψ => cls (pf φ) fun χ => rel (pf2 ψ) fun θ => f χ θ)
      fun φ ψ => cls (pf φ) fun χ => rel (pf2 ψ) fun θ => .app2 g χ θ) := rep2_elim elim_cls elim_rel f h
theorem written_20_112 (hS : AllWritten S) (f : V (Ty.pred1 a) → QF V) : QThm S (ex (τ := Ty.pred1 (Ty.pred1 a)) fun g =>
    fiff (fun φ => cls (pf φ) f) fun φ => cls (pf φ) fun χ => .app1 g χ) :=
  rep_20_112 f (.compr1 hS.compr _ (hS.b1 _ (written_cls f)))
theorem written_20_7 (hS : AllWritten S) (f : V (Ty.pred1 a) → QF V) : QThm S (ex (τ := Ty.pred1 (Ty.pred1 a)) fun g =>
    clsAll fun α => iff (cls α f) (cls α fun χ => .app1 g χ)) := written_20_112 hS f
theorem written_20_703 (hS : AllWritten S) (f : V (Ty.pred1 a) → V (Ty.pred1 b) → QF V) :
    QThm S (ex (τ := Ty.pred2 (Ty.pred1 a) (Ty.pred1 b)) fun g => fiff2 (fun φ ψ => cls (pf φ) fun χ => cls (pf ψ) fun θ => f χ θ)
      fun φ ψ => cls (pf φ) fun χ => cls (pf ψ) fun θ => .app2 g χ θ) :=
  rep_20_703 f (.compr2 hS.compr _ (hS.b2 _ (written2_ctx written_fiff fun χ => written_cls (f χ))))
theorem written_21_112 (hS : AllWritten S) (f : V (Ty.pred2 a b) → QF V) : QThm S (ex (τ := Ty.pred1 (Ty.pred2 a b)) fun g =>
    fiff (fun φ => rel (pf2 φ) f) fun φ => rel (pf2 φ) fun χ => .app1 g χ) :=
  rep_21_112 f (.compr1 hS.compr _ (hS.b1 _ (written_rel f)))
theorem written_21_7 (hS : AllWritten S) (f : V (Ty.pred2 a b) → QF V) : QThm S (ex (τ := Ty.pred1 (Ty.pred2 a b)) fun g =>
    relAll fun R => iff (rel R f) (rel R fun χ => .app1 g χ)) := written_21_112 hS f
theorem written_21_703 (hS : AllWritten S) (f : V (Ty.pred2 a b) → V (Ty.pred2 c d) → QF V) :
    QThm S (ex (τ := Ty.pred2 (Ty.pred2 a b) (Ty.pred2 c d)) fun g => fiff2 (fun φ ψ => rel (pf2 φ) fun χ => rel (pf2 ψ) fun θ => f χ θ)
      fun φ ψ => rel (pf2 φ) fun χ => rel (pf2 ψ) fun θ => .app2 g χ θ) :=
  rep_21_703 f (.compr2 hS.compr _ (hS.b2 _ (written2_ctx written_fiff2 fun χ => written_rel (f χ))))
theorem written_21_704 (hS : AllWritten S) (f : V (Ty.pred2 a b) → V (Ty.pred1 c) → QF V) :
    QThm S (ex (τ := Ty.pred2 (Ty.pred2 a b) (Ty.pred1 c)) fun g => fiff2 (fun φ ψ => rel (pf2 φ) fun χ => cls (pf ψ) fun θ => f χ θ)
      fun φ ψ => rel (pf2 φ) fun χ => cls (pf ψ) fun θ => .app2 g χ θ) :=
  rep_21_704 f (.compr2 hS.compr _ (hS.b2 _ (written2_ctx written_fiff2 fun χ => written_cls (f χ))))
theorem written_21_705 (hS : AllWritten S) (f : V (Ty.pred1 c) → V (Ty.pred2 a b) → QF V) :
    QThm S (ex (τ := Ty.pred2 (Ty.pred1 c) (Ty.pred2 a b)) fun g => fiff2 (fun φ ψ => cls (pf φ) fun χ => rel (pf2 ψ) fun θ => f χ θ)
      fun φ ψ => cls (pf φ) fun χ => rel (pf2 ψ) fun θ => .app2 g χ θ) :=
  rep_21_705 f (.compr2 hS.compr _ (hS.b2 _ (written2_ctx written_fiff fun χ => written_rel (f χ))))
end
end WithoutRed
end PM

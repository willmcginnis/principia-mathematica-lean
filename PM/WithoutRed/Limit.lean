import PM.WithoutRed.Written
import PM.WithoutRed.Struct
/-!
  The class `x̂{(∃y) . xRy}`, which PM proves to be the domain of R (✱33·11), where comprehension is granted for matrices only
  (docs/REDUCIBILITY_MAP_RELATIONS.md).

  Comprehension. `MatrixIndividuals S`: the system S has neither ✱12·1 nor ✱12·11, and counts as predicative, among the
  functions of individuals, matrices only (p. 172), F!(φ!ẑ, x) with F and φ assigned being one of them (p. 55). What S admits
  as a function of functions only, or at a type that is not predicative, is not restricted. So the system that grants every matrix of
  `Written`, in which each argument is a variable, and nothing else, is one of them (`matrixIndividuals_matrices`).

  The structure. The individuals are c, a₀, a₁, a₂, … and b₀, b₁, b₂, …. A predicative function of an individual has at every
  aₙ, from some n on, the value that it has at c (`local1_pt`). A predicative function of two individuals has this property in
  both at once: near each pair (x, y) it is constant, what is near c being the aₙ from some n on, and near any other individual
  only itself. Every type of functions without an individual among its arguments has every function. Matrices have the property
  if the functions in them do (`written_near`).

  The relation of aₙ to bₙ, for each n, is predicative (`pairs`): near a pair (c, bₖ) it is false, since the aₙ with n > k do
  not have it to bₖ. Its domain consists of the aₙ, and is no predicative class (`no_dom`): a predicative function that is true
  of every aₙ is true of c. So for this relation `(∃y) . xRy` is no predicative function of x.
-/
namespace PM
namespace WithoutRed
open QF

/-- The system `S` has neither ✱12·1 nor ✱12·11, and its comprehension, if it has any, admits only matrices as a predicative
    function of one or of two individuals, or of an individual and a function, the function being given. -/
structure MatrixIndividuals {V : Ty → Type} (S : Sys V) : Prop where
  red : S.red = false
  one : S.compr = true → ∀ ψ : V .ind → QF V, S.style.adm1 0 ψ → Written false ψ
  two : S.compr = true → ∀ ψ : V .ind → V .ind → QF V, S.style.adm2 0 ψ → Written2 false ψ
  left : S.compr = true → ∀ {b : Ty}, b ≠ .ind → ∀ ψ : V .ind → V b → QF V, S.style.adm2 0 ψ → ∀ y, Written false fun x => ψ x y
  right : S.compr = true → ∀ {a : Ty}, a ≠ .ind → ∀ ψ : V a → V .ind → QF V, S.style.adm2 0 ψ → ∀ x, Written false (ψ x)
theorem matrixIndividuals_matrices {V : Ty → Type} : MatrixIndividuals (sysMatrices (V := V)) :=
  ⟨rfl, fun _ _ h => h.2, fun _ _ h => h.2, fun _ _ _ _ h => h.2.sections.1, fun _ _ _ _ h => h.2.sections.2⟩
theorem matrixIndividuals_built {V : Ty → Type} : MatrixIndividuals (sysBuilt (V := V) false) :=
  ⟨rfl, fun _ _ h => h.2.written, fun _ _ h => h.2.written, fun _ _ _ _ h => h.2.written.sections.1,
    fun _ _ _ _ h => h.2.written.sections.2⟩

namespace Limit
open Cohen
/-! ## What the programs use, as formulas of any family

  Stated for a family V and values of it that are only named after those of the structure below, so that no theorem about proofs
  mentions the structure. -/
section
variable {V : Ty → Type}
section
variable (true1 false1 : V (Ty.pred1 .ind)) (true2 false2 pairs conv : V (Ty.pred2 .ind .ind)) (oneA oneB : V (Ty.pred1 .ind))
  (onePair : V (Ty.pred2 .ind .ind)) (c : V .ind) (a b : Nat → V .ind)
/-- What the programs use of the two relations and the individuals, for one n. -/
def Basic (n : Nat) : QF V :=
  QF.and (QF.and (QF.and (.all fun x => .app1 true1 x) (.all fun x => .neg (.app1 false1 x)))
    (QF.and (.all fun x => .all fun y => .app2 true2 x y) (.all fun x => .all fun y => .neg (.app2 false2 x y))))
  (QF.and (QF.and (.app2 pairs (a n) (b n)) (.app2 conv (b n) (a n)))
    (QF.and (QF.and (.all fun y => .neg (.app2 pairs c y)) (.all fun x => .neg (.app2 pairs x c)))
      (QF.and (.all fun y => .neg (.app2 conv c y)) (.all fun x => .neg (.app2 conv x c)))))
/-- and of the two classes of one member and the relation of the one to the other -/
def Ones : QF V :=
  QF.and (QF.and (QF.and (.app1 oneA (a 0)) (.all fun x => imp (.app1 oneA x) (ident x (a 0))))
      (QF.and (.app1 oneB (b 0)) (.all fun x => imp (.app1 oneB x) (ident x (b 0)))))
    (QF.and (.all fun x => .all fun y => iff (.app2 onePair x y) (QF.and (.app1 oneA x) (.app1 oneB y)))
      (QF.and (QF.and (.neg (.app1 oneA c)) (.neg (.app1 oneB c))) (QF.and (.neg (.app1 oneA (b 0))) (.neg (.app1 oneB (a 0))))))
/-- What identity makes of the two relations. -/
def Extra (n : Nat) : QF V :=
  QF.and (QF.and (.all fun x => iff (.app2 pairs x (b n)) (ident x (a n))) (.all fun y => iff (.app2 pairs (a n) y) (ident y (b n))))
    (QF.and (.all fun x => iff (.app2 conv x (a n)) (ident x (b n))) (.all fun y => iff (.app2 conv (b n) y) (ident y (a n))))
def Facts0 (n : Nat) : QF V := QF.and (Basic true1 false1 true2 false2 pairs conv c a b n) (Ones oneA oneB onePair c a b)
def Facts (n : Nat) : QF V := QF.and (Facts0 true1 false1 true2 false2 pairs conv oneA oneB onePair c a b n) (Extra pairs conv a b n)
variable {true1 false1 true2 false2 pairs conv oneA oneB onePair c a b}
variable {S : Sys V} {n : Nat} {e : QF V}
private theorem l_ {p q : QF V} (h : QThm S (imp e (QF.and p q))) : QThm S (imp e p) := qsyl h (QL.t3_26 _ _)
private theorem r_ {p q : QF V} (h : QThm S (imp e (QF.and p q))) : QThm S (imp e q) := qsyl h (QL.t3_27 _ _)
private theorem all_ {τ : Ty} {φ : V τ → QF V} (h : QThm S (imp e (.all φ))) (x : V τ) : QThm S (imp e (φ x)) := qsyl h (q10_1 φ x)
/-- Identity with the one member of either class, where comprehension for matrices is granted. -/
theorem at_is (hS : Low false S) {f : V (Ty.pred1 .ind)} {d : V .ind} (h1 : QThm S (imp e (.app1 f d)))
    (h2 : ∀ x, QThm S (imp e (imp (.app1 f x) (ident x d)))) (x : V .ind) : QThm S (imp e (iff (ident x d) (.app1 f x))) :=
  iff_of_imp (qsyl h1 (QThm.mp (mono_rep_neg (fun x => .app1 f x) (rep1_built hS _ (.neg (.app1 f))) x d) (QL.t2_04 _ _ _))) (h2 x)
section
variable (h : QThm S (imp e (Facts0 true1 false1 true2 false2 pairs conv oneA oneB onePair c a b n)))
include h
theorem at_true1 (x : V .ind) : QThm S (imp e (.app1 true1 x)) := all_ (l_ (l_ (l_ (l_ h)))) x
theorem at_false1 (x : V .ind) : QThm S (imp e (.neg (.app1 false1 x))) := all_ (r_ (l_ (l_ (l_ h)))) x
theorem at_true2 (x y : V .ind) : QThm S (imp e (.app2 true2 x y)) := all_ (all_ (l_ (r_ (l_ (l_ h)))) x) y
theorem at_false2 (x y : V .ind) : QThm S (imp e (.neg (.app2 false2 x y))) := all_ (all_ (r_ (r_ (l_ (l_ h)))) x) y
theorem at_pairs : QThm S (imp e (.app2 pairs (a n) (b n))) := l_ (l_ (r_ (l_ h)))
theorem at_conv : QThm S (imp e (.app2 conv (b n) (a n))) := r_ (l_ (r_ (l_ h)))
theorem at_pairs_left (y : V .ind) : QThm S (imp e (.neg (.app2 pairs c y))) := all_ (l_ (l_ (r_ (r_ (l_ h))))) y
theorem at_pairs_right (x : V .ind) : QThm S (imp e (.neg (.app2 pairs x c))) := all_ (r_ (l_ (r_ (r_ (l_ h))))) x
theorem at_conv_left (y : V .ind) : QThm S (imp e (.neg (.app2 conv c y))) := all_ (l_ (r_ (r_ (r_ (l_ h))))) y
theorem at_conv_right (x : V .ind) : QThm S (imp e (.neg (.app2 conv x c))) := all_ (r_ (r_ (r_ (r_ (l_ h))))) x
theorem at_ones : QThm S (imp e (Ones oneA oneB onePair c a b)) := r_ h
theorem at_oneA : QThm S (imp e (.app1 oneA (a 0))) := l_ (l_ (l_ (at_ones h)))
theorem at_oneA_eq (x : V .ind) : QThm S (imp e (imp (.app1 oneA x) (ident x (a 0)))) := all_ (r_ (l_ (l_ (at_ones h)))) x
theorem at_oneB : QThm S (imp e (.app1 oneB (b 0))) := l_ (r_ (l_ (at_ones h)))
theorem at_oneB_eq (x : V .ind) : QThm S (imp e (imp (.app1 oneB x) (ident x (b 0)))) := all_ (r_ (r_ (l_ (at_ones h)))) x
theorem at_onePair (x y : V .ind) : QThm S (imp e (iff (.app2 onePair x y) (QF.and (.app1 oneA x) (.app1 oneB y)))) :=
  all_ (all_ (l_ (r_ (at_ones h))) x) y
theorem at_oneA_c : QThm S (imp e (.neg (.app1 oneA c))) := l_ (l_ (r_ (r_ (at_ones h))))
theorem at_oneB_c : QThm S (imp e (.neg (.app1 oneB c))) := r_ (l_ (r_ (r_ (at_ones h))))
theorem at_oneA_b : QThm S (imp e (.neg (.app1 oneA (b 0)))) := l_ (r_ (r_ (r_ (at_ones h))))
theorem at_oneB_a : QThm S (imp e (.neg (.app1 oneB (a 0)))) := r_ (r_ (r_ (r_ (at_ones h))))
/-- x = a₀ has the values of a matrix, x ∈ {a₀}, and the same for b₀. -/
theorem at_is_a (hS : Low false S) (x : V .ind) : QThm S (imp e (iff (ident x (a 0)) (.app1 oneA x))) := at_is hS (at_oneA h) (at_oneA_eq h) x
theorem at_is_b (hS : Low false S) (x : V .ind) : QThm S (imp e (iff (ident x (b 0)) (.app1 oneB x))) := at_is hS (at_oneB h) (at_oneB_eq h) x
end
theorem at_facts0 (h : QThm S (imp e (Facts true1 false1 true2 false2 pairs conv oneA oneB onePair c a b n))) :
    QThm S (imp e (Facts0 true1 false1 true2 false2 pairs conv oneA oneB onePair c a b n)) := l_ h
variable (h : QThm S (imp e (Facts true1 false1 true2 false2 pairs conv oneA oneB onePair c a b n)))
include h
theorem at_pairs_b (x : V .ind) : QThm S (imp e (iff (.app2 pairs x (b n)) (ident x (a n)))) := all_ (l_ (l_ (r_ h))) x
theorem at_pairs_a (y : V .ind) : QThm S (imp e (iff (.app2 pairs (a n) y) (ident y (b n)))) := all_ (r_ (l_ (r_ h))) y
theorem at_conv_a (x : V .ind) : QThm S (imp e (iff (.app2 conv x (a n)) (ident x (b n)))) := all_ (l_ (r_ (r_ h))) x
theorem at_conv_b (y : V .ind) : QThm S (imp e (iff (.app2 conv (b n) y) (ident y (a n)))) := all_ (r_ (r_ (r_ h))) y
end
/-- `(y) . By` is B at the one value of which P is true, if By follows from ∼Py, and an identity carries over B. -/
theorem one_point {S : Sys V} {e : QF V} (P B : V .ind → QF V) (d : V .ind) (h : ∀ y, QThm S (imp e (imp (P y) (ident y d))))
    (h1 : ∀ y, QThm S (imp (.neg (P y)) (B y))) (h2 : ∀ y, QThm S (imp (ident y d) (imp (B d) (B y)))) :
    QThm S (imp e (iff (.all B) (B d))) :=
  have k (y : V .ind) : QThm S (imp e (imp (B d) (B y))) :=
    have k1 : QThm S (imp e (imp (P y) (imp (B d) (B y)))) := qsyl (h y) (QThm.mp (h2 y) (QL.t2_05 _ _ _))
    have k2 : QThm S (imp e (imp (.neg (P y)) (imp (B d) (B y)))) := QThm.mp (qsyl (h1 y) (QL.t2_02 _ _)) (QL.t2_02 _ _)
    qsyl (qcomp k1 (qsyl k2 (QL.t2_6 _ _))) (QL.t3_35 _ _)
  qcomp (QThm.mp (q10_1 B d) (QL.t2_02 _ _)) (qsyl (q10_11_21 k) (qiffMp (q10_21 _ _)))
end

/-! ## The structure -/
-- No injectivity lemmas are generated: none is used.
set_option genInjectivity false in
/-- the individuals -/
inductive Pt where
  | c
  | a (n : Nat)
  | b (n : Nat)
/-- c and the aₖ from n on -/
def Tail (n : Nat) : Pt → Prop
  | .c => True
  | .a k => n ≤ k
  | .b _ => False
/-- What is near c is in `Tail n`; near aₖ and bₖ there is nothing else. -/
def pts : Dom := ⟨Pt, fun
  | .c, n, x, y => Tail n x ∧ Tail n y
  | .a k, _, x, y => x = .a k ∧ y = .a k
  | .b k, _, x, y => x = .b k ∧ y = .b k⟩
/-- The values of each type. -/
def dom : Ty → Dom
  | .ind => pts
  | .fn1 a 0 => rigid { f : (dom a).T → TV // Local1 (dom a) f }
  | .fn1 a (_ + 1) => rigid ((dom a).T → TV)
  | .fn2 a b 0 => rigid { f : (dom a).T → (dom b).T → TV // Local2 (dom a) (dom b) f }
  | .fn2 a b (_ + 1) => rigid ((dom a).T → (dom b).T → TV)
def struct : TStruct where
  den τ := (dom τ).T
  ap1 {a k} f x := match k, f with
    | 0, f => Subtype.val (p := Local1 (dom a)) f x
    | _ + 1, f => (f : (dom a).T → TV) x
  ap2 {a b k} f x y := match k, f with
    | 0, f => Subtype.val (p := Local2 (dom a) (dom b)) f x y
    | _ + 1, f => (f : (dom a).T → (dom b).T → TV) x y
abbrev den : Ty → Type := struct.den
abbrev eval : QF den → TV := struct.eval
theorem prop1 {a : Ty} (f : den (Ty.pred1 a)) : Local1 (dom a) (struct.ap1 f) := Subtype.property (p := Local1 (dom a)) f
theorem prop2 {a b : Ty} (f : den (Ty.pred2 a b)) : Local2 (dom a) (dom b) (struct.ap2 f) :=
  Subtype.property (p := Local2 (dom a) (dom b)) f

/-- The predicative functions of an individual are those that have at every aₙ, from some n on, the value that they have
    at c. -/
theorem local1_pt (f : Pt → TV) : Local1 pts f ↔ ∃ n, ∀ k, n ≤ k → Same (f (.a k)) (f .c) := by
  constructor
  · intro h
    have ⟨n, h⟩ := h Pt.c
    exact ⟨n, fun k hk => h _ _ ⟨hk, trivial⟩⟩
  · intro ⟨n, h⟩ x₀
    have at_ : ∀ x, Tail n x → Same (f x) (f .c) := fun
      | .c, _ => Same.refl _
      | .a k, hk => h k hk
      | .b _, hk => hk.elim
    exact match x₀ with
      | .c => ⟨n, fun x y e => (at_ x e.1).trans (at_ y e.2).symm⟩
      | .a k => ⟨0, fun x y (e : x = .a k ∧ y = .a k) => by rw [e.1, e.2]; exact Same.refl _⟩
      | .b k => ⟨0, fun x y (e : x = .b k ∧ y = .b k) => by rw [e.1, e.2]; exact Same.refl _⟩

theorem near_refl : (a : Ty) → (x : (dom a).T) → (n : Nat) → (dom a).near x n x x
  | .ind, .c, _ => ⟨trivial, trivial⟩
  | .ind, .a _, _ => ⟨rfl, rfl⟩
  | .ind, .b _, _ => ⟨rfl, rfl⟩
  | .fn1 _ 0, _, _ => ⟨rfl, rfl⟩
  | .fn1 _ (_ + 1), _, _ => ⟨rfl, rfl⟩
  | .fn2 _ _ 0, _, _ => ⟨rfl, rfl⟩
  | .fn2 _ _ (_ + 1), _, _ => ⟨rfl, rfl⟩
theorem tail_mono {m n : Nat} (h : n ≤ m) : ∀ x, Tail m x → Tail n x
  | .c, _ => trivial
  | .a _, k => Nat.le_trans h k
  | .b _, k => k
/-- Near to a degree is near to any lower one. -/
theorem near_mono {m n : Nat} (h : n ≤ m) : ∀ {x₀ x y : Pt}, pts.near x₀ m x y → pts.near x₀ n x y
  | .c, _, _, k => ⟨tail_mono h _ k.1, tail_mono h _ k.2⟩
  | .a _, _, _, k => k
  | .b _, _, _, k => k
theorem dom_rigid : (a : Ty) → a ≠ .ind → ∃ T, dom a = rigid T
  | .ind, h => (h rfl).elim
  | .fn1 _ 0, _ => ⟨_, rfl⟩
  | .fn1 _ (_ + 1), _ => ⟨_, rfl⟩
  | .fn2 _ _ 0, _ => ⟨_, rfl⟩
  | .fn2 _ _ (_ + 1), _ => ⟨_, rfl⟩

/-! ## Matrices do not tell apart what is near -/
theorem Local1.neg' {A : Dom} {f : A.T → TV} (h : Local1 A f) : Local1 A fun x => (f x).neg :=
  fun x₀ => have ⟨n, h⟩ := h x₀; ⟨n, fun x y e => (h x y e).neg⟩
theorem written_near {a : Ty} {ψ : den a → QF den} (h : Written false ψ) : (ha : a = .ind) → Local1 pts fun x => eval (ψ (ha ▸ x)) := by
  induction h with
  | const _ => exact fun _ _ => ⟨0, fun _ _ _ => Same.refl _⟩
  | atom _ _ => exact fun _ _ => ⟨0, fun _ _ _ => Same.refl _⟩
  | app1 f => intro ha; subst ha; exact prop1 f
  | @left _ b f z => intro ha x₀; subst ha; have ⟨n, h⟩ := prop2 f x₀ z; exact ⟨n, fun _ _ e => h _ _ _ _ e (near_refl b z n)⟩
  | @right _ b f z => intro ha x₀; subst ha; have ⟨n, h⟩ := prop2 f z x₀; exact ⟨n, fun _ _ e => h _ _ _ _ (near_refl b z n) e⟩
  | both f => intro ha x₀; subst ha; have ⟨n, h⟩ := prop2 f x₀ x₀; exact ⟨n, fun _ _ e => h _ _ _ _ e e⟩
  | arg1 _ => intro ha; cases ha
  | arg2 _ _ => intro ha; cases ha
  | neg _ ih => intro ha x₀; have ⟨n, h⟩ := ih ha x₀; exact ⟨n, fun _ _ e => (h _ _ e).neg⟩
  | or _ _ ih1 ih2 =>
    intro ha x₀
    have ⟨n, h⟩ := ih1 ha x₀; have ⟨m, k⟩ := ih2 ha x₀
    exact ⟨n + m, fun _ _ e => (h _ _ (near_mono (Nat.le_add_right n m) e)).or (k _ _ (near_mono (Nat.le_add_left m n) e))⟩
  | all hq => cases hq
theorem written2_near {a b : Ty} {ψ : den a → den b → QF den} (h : Written2 false ψ) : (ha : a = .ind) → (hb : b = .ind) →
    Local2 pts pts fun x y => eval (ψ (ha ▸ x) (hb ▸ y)) := by
  induction h with
  | fst h => intro ha _ x₀ _; have ⟨n, h⟩ := written_near h ha x₀; exact ⟨n, fun _ _ _ _ e _ => h _ _ e⟩
  | snd h => intro _ hb _ y₀; have ⟨n, h⟩ := written_near h hb y₀; exact ⟨n, fun _ _ _ _ _ e => h _ _ e⟩
  | atom _ _ _ _ => exact fun _ _ _ _ => ⟨0, fun _ _ _ _ _ _ => Same.refl _⟩
  | app2 f => intro ha hb; subst ha; subst hb; exact prop2 f
  | swap f => intro ha hb x₀ y₀; subst ha; subst hb; have ⟨n, h⟩ := prop2 f y₀ x₀; exact ⟨n, fun _ _ _ _ e e' => h _ _ _ _ e' e⟩
  | on1 => intro ha; cases ha
  | on1' => intro _ hb; cases hb
  | onL _ => intro ha; cases ha
  | onR _ => intro ha; cases ha
  | onB => intro ha; cases ha
  | onL' _ => intro _ hb; cases hb
  | onR' _ => intro _ hb; cases hb
  | onB' => intro _ hb; cases hb
  | neg _ ih => intro ha hb x₀ y₀; have ⟨n, h⟩ := ih ha hb x₀ y₀; exact ⟨n, fun _ _ _ _ e e' => (h _ _ _ _ e e').neg⟩
  | or _ _ ih1 ih2 =>
    intro ha hb x₀ y₀
    have ⟨n, h⟩ := ih1 ha hb x₀ y₀; have ⟨m, k⟩ := ih2 ha hb x₀ y₀
    exact ⟨n + m, fun _ _ _ _ e e' =>
      (h _ _ _ _ (near_mono (Nat.le_add_right n m) e) (near_mono (Nat.le_add_right n m) e')).or
        (k _ _ _ _ (near_mono (Nat.le_add_left m n) e) (near_mono (Nat.le_add_left m n) e'))⟩
  | all hq => cases hq

/-! ## Soundness -/
theorem local1_fn {a : Ty} (h : a ≠ .ind) : ∀ f : (dom a).T → TV, Local1 (dom a) f := by
  have ⟨T, e⟩ := dom_rigid a h
  rw [e]; exact local1_rigid
theorem local2_fn {a : Ty} {B : Dom} (h : a ≠ .ind) : ∀ f : (dom a).T → B.T → TV, (∀ x, Local1 B (f x)) → Local2 (dom a) B f := by
  have ⟨T, e⟩ := dom_rigid a h
  rw [e]; exact fun _ => local2_right
theorem local2_fn' {A : Dom} {b : Ty} (h : b ≠ .ind) :
    ∀ f : A.T → (dom b).T → TV, (∀ y, Local1 A fun x => f x y) → Local2 A (dom b) f := by
  have ⟨T, e⟩ := dom_rigid b h
  rw [e]; exact fun _ => local2_left
/-- Every theorem of such a system, at the structure's own variables, is true in it. -/
theorem sound {S : Sys den} (hS : MatrixIndividuals S) {p : QF den} (h : QThm S p) : (eval p).Valid :=
  struct.sound hS.red
    (fun hc {a k} ψ hψ => match k, hψ with
      | _ + 1, _ => ⟨fun x => eval (ψ x), fun _ => Same.refl _⟩
      | 0, hψ => ⟨⟨fun x => eval (ψ x), by
          cases ind_or a with
          | inl h => subst h; exact written_near (hS.one hc ψ hψ) rfl
          | inr h => exact local1_fn h _⟩, fun _ => Same.refl _⟩)
    (fun hc {a b k} ψ hψ => match k, hψ with
      | _ + 1, _ => ⟨fun x y => eval (ψ x y), fun _ _ => Same.refl _⟩
      | 0, hψ => ⟨⟨fun x y => eval (ψ x y), by
          cases ind_or a with
          | inl h => cases ind_or b with
            | inl k => subst h; subst k; exact written2_near (hS.two hc ψ hψ) rfl rfl
            | inr k => subst h; exact local2_fn' k _ fun y => written_near (hS.left hc k ψ hψ y) rfl
          | inr h => cases ind_or b with
            | inl k => subst k; exact local2_fn h _ fun x => written_near (hS.right hc h ψ hψ x) rfl
            | inr k => exact local2_fn h _ fun _ => local1_fn k _⟩, fun _ _ => Same.refl _⟩) h

/-! ## The relation of aₙ to bₙ -/
/-- aₙ to bₙ, for each n -/
def Pairs : Pt → Pt → Prop
  | .a n, y => match y with
    | .b m => n = m
    | .c => False
    | .a _ => False
  | .b _, _ => False
  | .c, _ => False
theorem not_pairs_tail {n : Nat} {x y : Pt} (k : Tail n y) : ¬ Pairs x y := by
  cases y with
  | c => cases x <;> exact fun h => h
  | a _ => cases x <;> exact fun h => h
  | b _ => exact k.elim
/-- It is a predicative relation. -/
theorem pairs_near : Local2 pts pts fun x y => ofProp (Pairs x y) := fun
  | .c, .c => ⟨0, fun _ _ _ _ _ e => Same.ofProp ⟨fun h => (not_pairs_tail e.1 h).elim, fun h => (not_pairs_tail e.2 h).elim⟩⟩
  | .c, .b k => ⟨k + 1, fun x x' y y' e (e' : y = .b k ∧ y' = .b k) => by
      have no : ∀ x, Tail (k + 1) x → ¬ Pairs x (.b k) := fun
        | .a n, h, h' => Nat.lt_irrefl k (h' ▸ h : k + 1 ≤ k)
        | .c, _, h' => h'
        | .b _, _, h' => h'
      rw [e'.1, e'.2]
      exact Same.ofProp ⟨fun h => (no x e.1 h).elim, fun h => (no x' e.2 h).elim⟩⟩
  | .c, .a k => ⟨0, fun x x' y y' _ (e' : y = .a k ∧ y' = .a k) => by
      have no : ∀ x, ¬ Pairs x (.a k) := fun | .a _, h => h | .c, h => h | .b _, h => h
      rw [e'.1, e'.2]
      exact Same.ofProp ⟨fun h => (no x h).elim, fun h => (no x' h).elim⟩⟩
  | .a k, y₀ => ⟨0, fun x x' y y' (e : x = .a k ∧ x' = .a k) e' => by
      rw [e.1, e.2]
      exact match y₀, e' with
        | .c, e' => Same.ofProp ⟨fun h => (not_pairs_tail e'.1 h).elim, fun h => (not_pairs_tail e'.2 h).elim⟩
        | .a _, e' => by have ⟨u, v⟩ := e'; rw [u, v]; exact Same.refl _
        | .b _, e' => by have ⟨u, v⟩ := e'; rw [u, v]; exact Same.refl _⟩
  | .b k, _ => ⟨0, fun x x' y y' (e : x = .b k ∧ x' = .b k) _ => by
      rw [e.1, e.2]
      exact Same.ofProp ⟨fun h => h.elim, fun h => h.elim⟩⟩
def pairs : den (Ty.pred2 .ind .ind) := Subtype.mk (p := Local2 pts pts) (fun x y => ofProp (Pairs x y)) pairs_near
/-- `(∃y) . xRy` is true of every aₙ … -/
theorem dom_a (n : Nat) (s : List Bool) : (eval (ex fun y : den .ind => .app2 pairs (.a n : Pt) y)).val s :=
  struct.ex_intro (φ := fun y : den .ind => .app2 pairs (.a n : Pt) y) (.b n : Pt) fun h => h (rfl : n = n)
/-- … and false of c. -/
theorem dom_c (s : List Bool) : ¬ (eval (ex fun y : den .ind => .app2 pairs (.c : Pt) y)).val s := fun h =>
  struct.ex_absurd h fun _ _ _ k => k fun h => h
/-- No predicative function has the values of `(∃y) . xRy`. -/
theorem no_dom : (eval (.neg (ex (τ := Ty.pred1 .ind) fun f =>
    fiff (fun x => .app1 f x) fun x : den .ind => ex fun y => .app2 pairs x y))).Valid :=
  fun s t _ hv => hv t (Ext.refl t) fun f u _ ht => by
    have ⟨n, h⟩ := prop1 f Pt.c
    have h1 := (struct.iff_val.mp (ht (.a n : Pt)) u (Ext.refl u)).mpr (dom_a n u)
    exact dom_c u ((struct.iff_val.mp (ht (.c : Pt)) u (Ext.refl u)).mp ((h (.a n) .c ⟨Nat.le_refl n, trivial⟩ u).mp h1))
/-! ## For the programs: which formulas no predicative function has the values of -/
/-- the converse, bₙ to aₙ -/
theorem conv_near : Local2 pts pts fun x y => ofProp (Pairs y x) := fun x₀ y₀ => have ⟨n, h⟩ := pairs_near y₀ x₀; ⟨n, fun _ _ _ _ e e' => h _ _ _ _ e' e⟩
def conv : den (Ty.pred2 .ind .ind) := Subtype.mk (p := Local2 pts pts) (fun x y => ofProp (Pairs y x)) conv_near
/-- the class and the relation of everything, and of nothing -/
def true1 : den (Ty.pred1 .ind) := Subtype.mk (p := Local1 pts) (fun _ => ofProp True) fun _ => ⟨0, fun _ _ _ => Same.refl _⟩
def false1 : den (Ty.pred1 .ind) := Subtype.mk (p := Local1 pts) (fun _ => TV.bot) fun _ => ⟨0, fun _ _ _ => Same.refl _⟩
def true2 : den (Ty.pred2 .ind .ind) := Subtype.mk (p := Local2 pts pts) (fun _ _ => ofProp True) fun _ _ => ⟨0, fun _ _ _ _ _ _ => Same.refl _⟩
def false2 : den (Ty.pred2 .ind .ind) := Subtype.mk (p := Local2 pts pts) (fun _ _ => TV.bot) fun _ _ => ⟨0, fun _ _ _ _ _ _ => Same.refl _⟩
def c : den .ind := Pt.c
def a (n : Nat) : den .ind := Pt.a n
def b (n : Nat) : den .ind := Pt.b n
theorem valid_not {P : Prop} (h : ¬ P) : (ofProp P).neg.Valid := fun _ _ _ k => k h
/-- the class of a₀ alone, that of b₀ alone, and the relation of a₀ to b₀ alone -/
def Is0a : Pt → Prop
  | .a n => n = 0
  | .b _ => False
  | .c => False
def Is0b : Pt → Prop
  | .b n => n = 0
  | .a _ => False
  | .c => False
theorem is0a_near : Local1 pts fun x => ofProp (Is0a x) := (local1_pt _).mpr ⟨1, fun _ hk => Same.ofProp ⟨fun h => Nat.not_succ_le_zero 0 (h ▸ hk : 1 ≤ 0), fun h => h.elim⟩⟩
theorem is0b_near : Local1 pts fun x => ofProp (Is0b x) := (local1_pt _).mpr ⟨0, fun _ _ => Same.refl _⟩
def oneA : den (Ty.pred1 .ind) := Subtype.mk (p := Local1 pts) (fun x => ofProp (Is0a x)) is0a_near
def oneB : den (Ty.pred1 .ind) := Subtype.mk (p := Local1 pts) (fun x => ofProp (Is0b x)) is0b_near
def onePair : den (Ty.pred2 .ind .ind) := Subtype.mk (p := Local2 pts pts) (fun x y => ofProp (Is0a x ∧ Is0b y)) fun x₀ y₀ =>
  have ⟨n, h⟩ := is0a_near x₀
  have ⟨m, k⟩ := is0b_near y₀
  have of_ {P Q : Prop} (h : Same (ofProp P) (ofProp Q)) : ¬¬P ↔ ¬¬Q := h []
  have and_ {P Q P' Q' : Prop} (h : ¬¬P → ¬¬P') (k : ¬¬Q → ¬¬Q') (u : ¬¬(P ∧ Q)) : ¬¬(P' ∧ Q') := fun hn =>
    h (fun hp => u fun a => hp a.1) fun p => k (fun hq => u fun a => hq a.2) fun q => hn ⟨p, q⟩
  ⟨n + m, fun _ _ _ _ e e' _ =>
    have u := of_ (h _ _ (near_mono (Nat.le_add_right n m) e))
    have v := of_ (k _ _ (near_mono (Nat.le_add_left m n) e'))
    ⟨and_ u.mp v.mp, and_ u.mpr v.mpr⟩⟩
theorem is0a_eq : ∀ {x : Pt}, Is0a x → x = .a 0
  | .a _, h => congrArg Pt.a h
theorem is0b_eq : ∀ {x : Pt}, Is0b x → x = .b 0
  | .b _, h => congrArg Pt.b h
/-- What is said of them. -/
def ones : QF den := Ones oneA oneB onePair c a b
theorem ones_true : (eval ones).Valid :=
  have id_ {P : Prop} {x y : Pt} (h : P → x = y) : ((ofProp P).neg.or (eval (ident (V := den) (a := .ind) x y))).Valid := fun _ =>
    TV.imp_intro fun _ _ k => TV.negneg_elim fun _ _ hn => k fun p => (h p ▸ hn) _ (Ext.refl _) fun _ => TV.imp_intro fun _ _ k => k
  struct.valid_and
    (struct.valid_and (struct.valid_and (fun _ h => h rfl) fun s _ => id_ (fun h => is0a_eq h) s)
      (struct.valid_and (fun _ h => h rfl) fun s _ => id_ (fun h => is0b_eq h) s))
    (struct.valid_and (fun s x y => TV.valid_iff (x := eval (.app2 onePair x y)) (fun _ => ⟨fun (h : ¬¬ (Is0a x ∧ Is0b y)) =>
        struct.and_intro (p := .app1 oneA x) (q := .app1 oneB y) (fun hn : ¬ Is0a x => h fun a => hn a.1) (fun hn : ¬ Is0b y => h fun a => hn a.2), fun h =>
          have k := struct.and_elim (p := .app1 oneA x) (q := .app1 oneB y) h
          fun hn => k.1 fun p => k.2 fun q => hn ⟨p, q⟩⟩) s)
      (struct.valid_and (struct.valid_and (fun s => valid_not (fun h => h) s) fun s => valid_not (fun h => h) s)
        (struct.valid_and (fun s => valid_not (fun h => h) s) fun s => valid_not (fun h => h) s)))
/-- The facts at the structure. -/
def basic (n : Nat) : QF den := Basic true1 false1 true2 false2 pairs conv c a b n
def facts0 (n : Nat) : QF den := Facts0 true1 false1 true2 false2 pairs conv oneA oneB onePair c a b n
theorem not_pairs_c (x : Pt) : ¬ Pairs x .c := not_pairs_tail (n := 0) trivial
theorem basic_true (n : Nat) : (eval (basic n)).Valid :=
  struct.valid_and
    (struct.valid_and (struct.valid_and (fun _ _ h => h trivial) fun _ _ _ _ h => h) (struct.valid_and (fun _ _ _ h => h trivial) fun _ _ _ _ _ h => h))
    (struct.valid_and (struct.valid_and (fun _ h => h rfl) fun _ h => h rfl)
      (struct.valid_and (struct.valid_and (fun s _ => valid_not (fun h => h) s) fun s x => valid_not (not_pairs_c x) s)
        (struct.valid_and (fun s y => valid_not (not_pairs_c y) s) fun s _ => valid_not (fun h => h) s)))
theorem facts0_true (n : Nat) : (eval (facts0 n)).Valid := struct.valid_and (basic_true n) ones_true
/-- `x = y` is true of aₙ and itself, and of bₙ and itself, only. -/
def isA (n : Nat) : Pt → Prop
  | .a k => k = n
  | .b _ => False
  | .c => False
def isB (n : Nat) : Pt → Prop
  | .b k => k = n
  | .a _ => False
  | .c => False
theorem isA_near (n : Nat) : Local1 pts fun x => ofProp (isA n x) := (local1_pt _).mpr ⟨n + 1, fun _ hk => Same.ofProp ⟨fun h => Nat.lt_irrefl n (h ▸ hk), fun h => h.elim⟩⟩
theorem isB_near (n : Nat) : Local1 pts fun x => ofProp (isB n x) := (local1_pt _).mpr ⟨0, fun _ _ => Same.refl _⟩
theorem isA_eq {n : Nat} : ∀ {x : Pt}, isA n x ↔ x = .a n
  | .a _ => ⟨fun h => congrArg Pt.a h, fun h => match h with | rfl => rfl⟩
  | .b _ => ⟨fun h => h.elim, fun h => Pt.noConfusion h⟩
  | .c => ⟨fun h => h.elim, fun h => Pt.noConfusion h⟩
theorem isB_eq {n : Nat} : ∀ {x : Pt}, isB n x ↔ x = .b n
  | .b _ => ⟨fun h => congrArg Pt.b h, fun h => match h with | rfl => rfl⟩
  | .a _ => ⟨fun h => h.elim, fun h => Pt.noConfusion h⟩
  | .c => ⟨fun h => h.elim, fun h => Pt.noConfusion h⟩
theorem ident_of {x y : Pt} (P : Pt → Prop) (hP : Local1 pts fun x => ofProp (P x)) (e : ∀ {z : Pt}, P z ↔ z = y) (s : List Bool) :
    (eval (ident (V := den) (a := .ind) x y)).val s ↔ ¬¬ P x := by
  constructor
  · intro h hn
    -- the function true of all but y
    have near : Local1 pts fun x => ofProp (¬ P x) := fun x₀ => have ⟨n, h⟩ := hP x₀; ⟨n, fun x x' k s =>
      have u : ¬¬ P x ↔ ¬¬ P x' := h x x' k s
      ⟨fun a b => a fun c => b fun d => u.mpr (fun q => q d) c, fun a b => a fun c => b fun d => u.mp (fun q => q d) c⟩⟩
    have k : ¬¬ ¬ P x → ¬¬ ¬ P y := TV.imp_elim (x := ofProp (¬ P x)) (y := ofProp (¬ P y)) (h (Subtype.mk (p := Local1 pts) _ near)) (Ext.refl s)
    exact k (fun q => q hn) fun q => q (e.mpr rfl)
  · intro h φ
    exact TV.negneg_elim fun _ _ hn => h fun k => hn _ (Ext.refl _) ((e.mp k) ▸ TV.imp_intro fun _ _ k => k)
def extra (n : Nat) : QF den := Extra pairs conv a b n
theorem extra_true (n : Nat) : (eval (extra n)).Valid :=
  have pb : ∀ x : Pt, Pairs x (.b n) ↔ isA n x := fun | .a _ => Iff.rfl | .b _ => Iff.rfl | .c => Iff.rfl
  have pa : ∀ y : Pt, Pairs (.a n) y ↔ isB n y := fun | .b _ => ⟨Eq.symm, Eq.symm⟩ | .a _ => Iff.rfl | .c => Iff.rfl
  have nn {P Q : Prop} (h : P ↔ Q) : ¬¬P ↔ ¬¬Q := not_congr (not_congr h)
  struct.valid_and
    (struct.valid_and
      (fun s (x : Pt) => TV.valid_iff (x := eval (.app2 pairs x (b n))) (fun s => (nn (pb x)).trans (ident_of (isA n) (isA_near n) isA_eq s).symm) s)
      fun s (y : Pt) => TV.valid_iff (x := eval (.app2 pairs (a n) y)) (fun s => (nn (pa y)).trans (ident_of (isB n) (isB_near n) isB_eq s).symm) s)
    (struct.valid_and
      (fun s (x : Pt) => TV.valid_iff (x := eval (.app2 conv x (a n))) (fun s => (nn (pa x)).trans (ident_of (isB n) (isB_near n) isB_eq s).symm) s)
      fun s (y : Pt) => TV.valid_iff (x := eval (.app2 conv (b n) y)) (fun s => (nn (pb y)).trans (ident_of (isA n) (isA_near n) isA_eq s).symm) s)
def facts (n : Nat) : QF den := Facts true1 false1 true2 false2 pairs conv oneA oneB onePair c a b n
theorem facts_true (n : Nat) : (eval (facts n)).Valid := struct.valid_and (facts0_true n) (extra_true n)
/-- No predicative function has the values of ψ, if ψ is true of every aₙ and not of c. -/
theorem none1 (ψ : den .ind → QF den) (h : ∀ n, QThm (sysBuilt false) (imp (facts n) (ψ (a n))))
    (k : QThm (sysBuilt false) (imp (facts 0) (.neg (ψ c)))) :
    (eval (.neg (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 f x) ψ))).Valid :=
  have at_ {p : QF den} {n : Nat} (h : QThm (sysBuilt false) (imp (facts n) p)) : (eval p).Valid :=
    TV.valid_mp (facts_true n) (sound matrixIndividuals_built h)
  fun _ t _ hv => hv t (Ext.refl t) fun f u _ ht =>
    have ⟨n, e⟩ := prop1 f Pt.c
    have h1 := (struct.iff_val.mp (ht (a n)) u (Ext.refl u)).mpr (at_ (h n) u)
    at_ k u u (Ext.refl u) ((struct.iff_val.mp (ht c) u (Ext.refl u)).mp ((e (.a n) .c ⟨Nat.le_refl n, trivial⟩ u).mp h1))
/-- The same for two arguments, the other being given. -/
theorem none2_left (ψ : den .ind → den .ind → QF den) (w : den .ind) (h : ∀ n, QThm (sysBuilt false) (imp (facts n) (ψ (a n) w)))
    (k : QThm (sysBuilt false) (imp (facts 0) (.neg (ψ c w)))) :
    (eval (.neg (ex (τ := Ty.pred2 .ind .ind) fun f => fiff2 (fun x y => .app2 f x y) ψ))).Valid :=
  have at_ {p : QF den} {n : Nat} (h : QThm (sysBuilt false) (imp (facts n) p)) : (eval p).Valid :=
    TV.valid_mp (facts_true n) (sound matrixIndividuals_built h)
  fun _ t _ hv => hv t (Ext.refl t) fun f u _ ht =>
    have ⟨n, e⟩ := prop2 f Pt.c w
    have h1 := (struct.iff_val.mp (ht (a n) w) u (Ext.refl u)).mpr (at_ (h n) u)
    at_ k u u (Ext.refl u) ((struct.iff_val.mp (ht c w) u (Ext.refl u)).mp ((e (.a n) .c w w ⟨Nat.le_refl n, trivial⟩ (near_refl .ind w n) u).mp h1))
theorem none2_right (ψ : den .ind → den .ind → QF den) (w : den .ind) (h : ∀ n, QThm (sysBuilt false) (imp (facts n) (ψ w (a n))))
    (k : QThm (sysBuilt false) (imp (facts 0) (.neg (ψ w c)))) :
    (eval (.neg (ex (τ := Ty.pred2 .ind .ind) fun f => fiff2 (fun x y => .app2 f x y) ψ))).Valid :=
  have at_ {p : QF den} {n : Nat} (h : QThm (sysBuilt false) (imp (facts n) p)) : (eval p).Valid :=
    TV.valid_mp (facts_true n) (sound matrixIndividuals_built h)
  fun _ t _ hv => hv t (Ext.refl t) fun f u _ ht =>
    have ⟨n, e⟩ := prop2 f w Pt.c
    have h1 := (struct.iff_val.mp (ht w (a n)) u (Ext.refl u)).mpr (at_ (h n) u)
    at_ k u u (Ext.refl u) ((struct.iff_val.mp (ht w c) u (Ext.refl u)).mp ((e w w (.a n) .c (near_refl .ind w n) ⟨Nat.le_refl n, trivial⟩ u).mp h1))
/-- p is no theorem where, by the rules and comprehension for matrices, something true in the structure contradicts it. -/
theorem refute {S : Sys den} (hS : MatrixIndividuals S) {e p : QF den} (he : (eval e).Valid)
    (h : QThm (sysBuilt false) (imp e (.neg p))) (hp : QThm S p) : False :=
  struct.absurd (sound matrixIndividuals_built h) he (sound hS hp)
end Limit
end WithoutRed
end PM

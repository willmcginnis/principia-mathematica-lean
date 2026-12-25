import PM.WithoutRed.SchroederBernsteinOrders
/-!
  Two classes may have a correlation of one order and none of the order below, whatever the order, without the axioms of reducibility (docs/SCHROEDER_BERNSTEIN.md).

  Russell writes, in a draft for the second edition: "So far as appears, two classes may have a correlative of the second order without having one of the first, or of the third but not the second order, and so on" (Bernard Linsky, *The Evolution of Principia Mathematica*, 2011, p. 321). For the system of orders,
  `sysOrdersFrm` of PM/WithoutRed/SchroederBernsteinOrders.lean, this is so: for every n ≥ 1 there are two predicative classes of individuals, with no member in common, which have in a structure for the system a correlation of order n + 1, and none of order n or lower (`and_so_on`; the order of a function
  of two individuals of type `fn2 .ind .ind k` is k + 1). So it is a theorem for no n that two classes with a correlation of order n + 1 have one of order n (`no_order_suffices`). Neither of the two classes is here correlated, by a relation of order n or lower, with a part of the other (`none_into`): ✱73·88 is not in question.

  The structure for n. The individuals are a₀, a₁, a₂, … and b₀, b₁, b₂, …. Consider the permutations of the individuals by which each a becomes an a and each b a b. A function of order n at most is one for which there are finitely many individuals such that no permutation that leaves these where they are changes it
  (`Supp1`, `Supp2`); a function that is an argument is changed by a permutation too, and the value for the changed argument is meant. Of an order higher than n there is every function.

  That all that the system grants is true in it (`sound`): what a formula of order n says is changed by no permutation that leaves where they are the finitely many individuals on which its real variables depend, for a permutation takes the values of an apparent variable of lower order to its values. The class of the a's, and that of the b's, is changed by no permutation at all, and
  so is of the first order, as is x = a for each a, so that identity by ✱13·01 is identity. That no relation U of order n correlates the a's with the b's (`none_of_order`): take two a's that are not among the finitely many individuals of U, and let them change places. Then U has the one to a b if it has the other to it, and U is not one-one. That aₘ has
  a relation to bₘ is of order n + 1, because there is every function of that order.
-/
namespace PM
namespace WithoutRed
open QF
namespace Moves
/-! ## Permutations -/
/-- a row, and a number -/
abbrev Pt : Type := Bool × Nat
set_option genInjectivity false in
/-- a permutation of the individuals that leaves each in its row -/
structure Perm where
  f : Pt → Pt
  inv : Pt → Pt
  left : ∀ x, inv (f x) = x
  right : ∀ x, f (inv x) = x
  row : ∀ x, (f x).1 = x.1
  row' : ∀ x, (inv x).1 = x.1
def Perm.symm (g : Perm) : Perm := ⟨g.inv, g.f, g.right, g.left, g.row', g.row⟩
/-- first g, then h -/
def Perm.then (g h : Perm) : Perm := ⟨fun x => h.f (g.f x), fun x => g.inv (h.inv x), fun x => (congrArg g.inv (h.left _)).trans (g.left x), fun x => (congrArg h.f (g.right _)).trans (h.right x),
  fun x => (h.row _).trans (g.row x), fun x => (g.row' _).trans (h.row' x)⟩
/-- g leaves each of these where it is. -/
def Fix (g : Perm) (F : List Pt) : Prop := ∀ x, x ∈ F → g.f x = x
theorem Fix.left {g : Perm} {F G : List Pt} (h : Fix g (F ++ G)) : Fix g F := fun x m => h x (List.mem_append_left _ m)
theorem mem_right {α : Type} {a : α} : (l : List α) → {m : List α} → a ∈ m → a ∈ l ++ m
  | [], _, h => h
  | _ :: l, _, h => .tail _ (mem_right l h)
theorem Fix.right {g : Perm} {F G : List Pt} (h : Fix g (F ++ G)) : Fix g G := fun x m => h x (mem_right F m)

/-! ## The structure -/
set_option genInjectivity false in
/-- the values of a type, and which of them a permutation makes of which -/
structure Dom where
  T : Type
  rel : Perm → T → T → Prop
/-- There are finitely many individuals such that no permutation that leaves them where they are changes f. -/
def Supp1 (A : Dom) (f : A.T → Prop) : Prop := ¬¬ ∃ F, ∀ g, Fix g F → ∀ x x', A.rel g x x' → (¬¬ f x ↔ ¬¬ f x')
def Supp2 (A B : Dom) (f : A.T → B.T → Prop) : Prop := ¬¬ ∃ F, ∀ g, Fix g F → ∀ x x' y y', A.rel g x x' → B.rel g y y' → (¬¬ f x y ↔ ¬¬ f x' y')
def dom (n : Nat) : Ty → Dom
  | .ind => ⟨Pt, fun g x y => y = g.f x⟩
  | .fn1 a k => ⟨{ f : (dom n a).T → Prop // (Ty.fn1 a k).ord ≤ n → Supp1 (dom n a) f }, fun g f f' => ∀ x x', (dom n a).rel g x x' → (¬¬ f.1 x ↔ ¬¬ f'.1 x')⟩
  | .fn2 a b k => ⟨{ f : (dom n a).T → (dom n b).T → Prop // (Ty.fn2 a b k).ord ≤ n → Supp2 (dom n a) (dom n b) f },
      fun g f f' => ∀ x x' y y', (dom n a).rel g x x' → (dom n b).rel g y y' → (¬¬ f.1 x y ↔ ¬¬ f'.1 x' y')⟩
def struct (n : Nat) : PStruct where
  den τ := (dom n τ).T
  ap1 {a k} f x := Subtype.val (p := fun f => (Ty.fn1 a k).ord ≤ n → Supp1 (dom n a) f) f x
  ap2 {a b k} f x y := Subtype.val (p := fun f => (Ty.fn2 a b k).ord ≤ n → Supp2 (dom n a) (dom n b) f) f x y
abbrev den (n : Nat) : Ty → Type := (struct n).den
abbrev holds {n : Nat} : QF (den n) → Prop := (struct n).holds
variable {n : Nat}
theorem supp1 {a : Ty} {k : Nat} (f : den n (.fn1 a k)) : (Ty.fn1 a k).ord ≤ n → Supp1 (dom n a) ((struct n).ap1 f) := Subtype.property (p := fun f => (Ty.fn1 a k).ord ≤ n → Supp1 (dom n a) f) f
theorem supp2 {a b : Ty} {k : Nat} (f : den n (.fn2 a b k)) : (Ty.fn2 a b k).ord ≤ n → Supp2 (dom n a) (dom n b) ((struct n).ap2 f) := Subtype.property (p := fun f => (Ty.fn2 a b k).ord ≤ n → Supp2 (dom n a) (dom n b) f) f

/-! ## What a permutation makes of a function -/
/-- What permutations make of values goes as with permutations; and of every value each makes something. -/
structure Acts (A : Dom) : Prop where
  ext : ∀ {g h : Perm}, (∀ x, g.f x = h.f x) → ∀ {x y}, A.rel g x y → A.rel h x y
  inv : ∀ {g : Perm} {x y}, A.rel g x y → A.rel g.symm y x
  comp : ∀ {g h : Perm} {x y z}, A.rel g x y → A.rel h y z → A.rel (g.then h) x z
  tot : ∀ (g : Perm) x, ∃ y, A.rel g x y
theorem Acts.back {A : Dom} (h : Acts A) (g : Perm) (y : A.T) : ∃ x, A.rel g x y := have ⟨x, k⟩ := h.tot g.symm y; ⟨x, h.inv k⟩
/-- If g then h makes w of u, and g makes v of u, then h makes w of v. -/
theorem Acts.rest {A : Dom} (h : Acts A) {g k : Perm} {u v w : A.T} (p : A.rel (g.then k) u w) (q : A.rel g u v) : A.rel k v w :=
  h.ext (g := g.symm.then (g.then k)) (h := k) (fun x => congrArg k.f (g.right x)) (h.comp (h.inv q) p)
theorem fix_image {g h : Perm} {F : List Pt} (k : Fix h (F.map g.f)) : Fix ((g.then h).then g.symm) F := fun x m =>
  have mem : {l : List Pt} → x ∈ l → g.f x ∈ l.map g.f := fun {l} m => by
    induction m with
    | head => exact .head _
    | tail _ _ ih => exact .tail _ ih
  (congrArg g.inv (k _ (mem m))).trans (g.left x)
theorem acts_fn1 {a : Ty} {k : Nat} (o : (Ty.fn1 a k).ord ≤ n) (A : Acts (dom n a)) : Acts (dom n (.fn1 a k)) where
  ext {g h} e {f f'} q x x' r := q x x' (A.ext (fun x => (e x).symm) r)
  inv {g f f'} h x x' r := (h x' x (A.inv r)).symm
  comp {g h f f' f''} p q x z r := have ⟨y, s⟩ := A.tot g x; (p x y s).trans (q y z (A.rest r s))
  tot g f := by
    refine ⟨⟨fun x' => ∀ x, (dom n a).rel g x x' → ¬¬ (struct n).ap1 f x, fun _ c => supp1 f o fun ⟨F, hF⟩ => c ⟨F.map g.f, fun h hh x' y' r => ?_⟩⟩, fun x x' r => ?_⟩
    · have half {h : Perm} (hh : Fix h (F.map g.f)) {x' y' : (dom n a).T} (r : (dom n a).rel h x' y') (t : ∀ x, (dom n a).rel g x x' → ¬¬ (struct n).ap1 f x) : ∀ x, (dom n a).rel g x y' → ¬¬ (struct n).ap1 f x := fun y s =>
        have ⟨x, q⟩ := A.back g x'
        (hF _ (fix_image hh) x y (A.comp (A.comp q r) (A.inv s))).mp (t x q)
      have hh' : Fix h.symm (F.map g.f) := fun x m => (congrArg h.inv (hh x m).symm).trans (h.left x)
      exact ⟨fun t c => t fun t => c (half hh r t), fun t c => t fun t => c (half hh' (A.inv r) t)⟩
    · refine ⟨fun t c => c fun y s => fun c => supp1 f o fun ⟨F, hF⟩ => (hF (g.then g.symm) (fun x _ => g.left x) x y (A.comp r (A.inv s))).mp t c, fun t c => t fun t => t x r c⟩
theorem acts_fn2 {a b : Ty} {k : Nat} (o : (Ty.fn2 a b k).ord ≤ n) (A : Acts (dom n a)) (B : Acts (dom n b)) : Acts (dom n (.fn2 a b k)) where
  ext {g h} e {f f'} q x x' y y' r s := q x x' y y' (A.ext (fun x => (e x).symm) r) (B.ext (fun x => (e x).symm) s)
  inv {g f f'} h x x' y y' r s := (h x' x y' y (A.inv r) (B.inv s)).symm
  comp {g h f f' f''} p q x z u w r t := have ⟨y, s⟩ := A.tot g x; have ⟨v, s'⟩ := B.tot g u; (p x y u v s s').trans (q y z v w (A.rest r s) (B.rest t s'))
  tot g f := by
    refine ⟨⟨fun x' u' => ∀ x u, (dom n a).rel g x x' → (dom n b).rel g u u' → ¬¬ (struct n).ap2 f x u, fun _ c => supp2 f o fun ⟨F, hF⟩ => c ⟨F.map g.f, fun h hh x' y' u' v' r r' => ?_⟩⟩, fun x x' u u' r r' => ?_⟩
    · have half {h : Perm} (hh : Fix h (F.map g.f)) {x' y' : (dom n a).T} {u' v' : (dom n b).T} (r : (dom n a).rel h x' y') (r' : (dom n b).rel h u' v')
          (t : ∀ x u, (dom n a).rel g x x' → (dom n b).rel g u u' → ¬¬ (struct n).ap2 f x u) : ∀ x u, (dom n a).rel g x y' → (dom n b).rel g u v' → ¬¬ (struct n).ap2 f x u := fun y v s s' =>
        have ⟨x, q⟩ := A.back g x'
        have ⟨u, q'⟩ := B.back g u'
        (hF _ (fix_image hh) x y u v (A.comp (A.comp q r) (A.inv s)) (B.comp (B.comp q' r') (B.inv s'))).mp (t x u q q')
      have hh' : Fix h.symm (F.map g.f) := fun x m => (congrArg h.inv (hh x m).symm).trans (h.left x)
      exact ⟨fun t c => t fun t => c (half hh r r' t), fun t c => t fun t => c (half hh' (A.inv r) (B.inv r') t)⟩
    · refine ⟨fun t c => c fun y v s s' => fun c => supp2 f o fun ⟨F, hF⟩ => (hF (g.then g.symm) (fun x _ => g.left x) x y u v (A.comp r (A.inv s)) (B.comp r' (B.inv s'))).mp t c, fun t c => t fun t => t x u r r' c⟩
theorem acts : (a : Ty) → a.ord ≤ n → Acts (dom n a)
  | .ind, _ => ⟨fun {_ _} e {x y} q => (show y = _ from q).trans (e x), fun {g x y} h => ((congrArg g.inv (show y = _ from h)).trans (g.left x)).symm, fun {_ h _ y z} p q => (show z = _ from q).trans (congrArg h.f (show y = _ from p)), fun g x => ⟨g.f x, rfl⟩⟩
  | .fn1 a k, o => acts_fn1 o (acts a (Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ k) o)))
  | .fn2 a b k, o => have m : max a.ord b.ord ≤ n := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ k) o)
    acts_fn2 o (acts a (Nat.le_trans (le_max_left' _ _) m)) (acts b (Nat.le_trans (le_max_right' _ _) m))

/-! ## A formula of order n is changed by no permutation that leaves finitely many individuals where they are -/
section
variable {Γ : List Ty}
/-- A value of an order not above n is left as it is by such permutations. -/
theorem own : {a : Ty} → a.ord ≤ n → (x : den n a) → ¬¬ ∃ F, ∀ g, Fix g F → (dom n a).rel g x x
  | .ind, _, x => fun c => c ⟨[x], fun _ h => (h x (.head _)).symm⟩
  | .fn1 _ _, o, f => supp1 f o
  | .fn2 _ _ _, o, f => supp2 f o
theorem term_rel {a : Ty} (o : a.ord ≤ n) : (t : Term (den n) Γ a) → ¬¬ ∃ F, ∀ g, Fix g F → ∀ v w : Env (den n) Γ, (∀ {a : Ty} (i : Place Γ a), (dom n a).rel g (i.get v) (i.get w)) → (dom n a).rel g (t.get v) (t.get w)
  | .place i => fun c => c ⟨[], fun _ _ _ _ e => e i⟩
  | .var x => fun c => own o x fun ⟨F, h⟩ => c ⟨F, fun g k _ _ _ => h g k⟩
end
theorem arg_le {m k N : Nat} (h : m + 1 + k ≤ N) : m ≤ N := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ k) h)
theorem frm_supp : {Γ : List Ty} → (A : Frm (den n) Γ) → A.OfOrder n → ¬¬ ∃ F, ∀ g, Fix g F → ∀ v w : Env (den n) Γ, (∀ {a : Ty} (i : Place Γ a), (dom n a).rel g (i.get v) (i.get w)) → (holds (A.den v) ↔ holds (A.den w))
  | _, .atom _ _, _ => fun c => c ⟨[], fun _ _ _ _ _ => Iff.rfl⟩
  | _, .app1 f x, h => fun c => term_rel h.2 f fun ⟨F, hf⟩ => term_rel (arg_le h.2) x fun ⟨G, hx⟩ => c ⟨F ++ G, fun g k v w e => hf g k.left v w e _ _ (hx g k.right v w e)⟩
  | _, @Frm.app2 _ _ a b _ f x y, h => fun c => term_rel h.2 f fun ⟨F, hf⟩ => term_rel (Nat.le_trans (le_max_left' a.ord b.ord) (arg_le h.2)) x fun ⟨G, hx⟩ => term_rel (Nat.le_trans (le_max_right' a.ord b.ord) (arg_le h.2)) y fun ⟨H, hy⟩ =>
      c ⟨F ++ (G ++ H), fun g k v w e => hf g k.left v w e _ _ _ _ (hx g k.right.left v w e) (hy g k.right.right v w e)⟩
  | _, .neg A, h => fun c => frm_supp A h fun ⟨F, hA⟩ => c ⟨F, fun g k v w e => not_congr (hA g k v w e)⟩
  | _, .or A B, h => fun c => frm_supp A ⟨h.1.1, h.2.1⟩ fun ⟨F, hA⟩ => frm_supp B ⟨h.1.2, h.2.2⟩ fun ⟨G, hB⟩ => c ⟨F ++ G, fun g k v w e => not_congr (and_congr (not_congr (hA g k.left v w e)) (not_congr (hB g k.right v w e)))⟩
  | _, .all τ A, h => fun c => frm_supp A ⟨h.1.2, h.2⟩ fun ⟨F, hA⟩ => c ⟨F, fun g k v w e =>
      have T := acts (n := n) τ (Nat.le_of_lt h.1.1)
      have put {z z' : den n τ} (r : (dom n τ).rel g z z') : holds (A.den (z, v)) ↔ holds (A.den (z', w)) := hA g k (z, v) (z', w) fun i => match i with
        | .z => r
        | .s i => e i
      ⟨fun t z' => have ⟨z, r⟩ := T.back g z'; (put r).mp (t z), fun t z => have ⟨z', r⟩ := T.tot g z; (put r).mpr (t z')⟩⟩
theorem Frm.Vars.mono {V : Ty → Type} {P P' : Ty → Prop} (h : ∀ τ, P τ → P' τ) : {Γ : List Ty} → (A : Frm V Γ) → A.Vars P → A.Vars P'
  | _, .atom _ _, _ => trivial
  | _, .app1 _ _, _ => trivial
  | _, .app2 _ _ _, _ => trivial
  | _, .neg A, k => mono h A k
  | _, .or A B, k => ⟨mono h A k.1, mono h B k.2⟩
  | _, .all _ A, k => ⟨h _ k.1, mono h A k.2⟩
theorem Frm.Applied.mono {V : Ty → Type} {P P' : Ty → Prop} (h : ∀ τ, P τ → P' τ) : {Γ : List Ty} → (A : Frm V Γ) → A.Applied P → A.Applied P'
  | _, .atom _ _, _ => trivial
  | _, .app1 _ _, k => h _ k
  | _, .app2 _ _ _, k => h _ k
  | _, .neg A, k => mono h A k
  | _, .or A B, k => ⟨mono h A k.1, mono h B k.2⟩
  | _, .all _ A, k => mono h A k
/-- Every theorem of the system of orders is true in the structure. -/
theorem sound {p : QF (den n)} (h : QThm sysOrdersFrm p) : holds p :=
  have nn (q : QF (den n)) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, (struct n).stable q⟩
  have up {Γ : List Ty} {N : Nat} (o : N ≤ n) (A : Frm (den n) Γ) (h : A.OfOrder N) : A.OfOrder n := ⟨Frm.Vars.mono (fun _ h => Nat.lt_of_lt_of_le h o) A h.1, Frm.Applied.mono (fun _ h => Nat.le_trans h o) A h.2⟩
  (struct n).sound (S := sysOrdersFrm) rfl
    (fun _ => fun {a k} ψ ⟨A, hA, e⟩ => ⟨⟨fun x => holds (ψ x), fun o c => by
        subst e
        exact frm_supp A (up o A hA) fun ⟨F, h⟩ => c ⟨F, fun g k x x' r => not_congr (not_congr (h g k (x, ()) (x', ()) fun i => match i with
          | .z => r))⟩⟩, fun x => nn (ψ x)⟩)
    (fun _ => fun {a b k} ψ ⟨A, hA, e⟩ => ⟨⟨fun x y => holds (ψ x y), fun o c => by
        subst e
        exact frm_supp A (up o A hA) fun ⟨F, h⟩ => c ⟨F, fun g k x x' y y' r s => not_congr (not_congr (h g k (x, y, ()) (x', y', ()) fun i => match i with
          | .z => r
          | .s .z => s))⟩⟩, fun x y => nn (ψ x y)⟩) h

/-! ## The two classes -/
theorem pt_eq {x y : Pt} (h : ¬¬ x = y) : x = y := match (inferInstance : Decidable (x = y)) with
  | .isTrue k => k
  | .isFalse k => (h k).elim
theorem perm_inj (g : Perm) {x y : Pt} : x = y ↔ g.f x = g.f y := ⟨congrArg _, fun e => (g.left x).symm.trans ((congrArg g.inv e).trans (g.left y))⟩
theorem holds_ident {x y : Pt} : holds (n := n) (ident (a := .ind) x y) ↔ ¬¬ x = y :=
  ⟨fun h => (struct n).holds_imp.mp (h ⟨fun z : Pt => x = z, fun _ c => c ⟨[x], fun g k (z : Pt) (z' : Pt) (r : z' = g.f z) => not_congr (not_congr (r ▸ ((perm_inj g (x := x) (y := z)).trans (by rw [k x (.head _)]))))⟩⟩) fun c => c rfl,
    fun h => (struct n).stable _ fun k => h fun h => k (h ▸ fun _ => (struct n).holds_imp.mpr id)⟩
/-- the individuals of the one row, and those of the other; both classes are predicative -/
def ofRow (r : Bool) : den n (Ty.pred1 .ind) := ⟨fun x : Pt => x.1 = r, fun _ c => c ⟨[], fun g _ (x : Pt) (x' : Pt) (e : x' = g.f x) => not_congr (not_congr (iff_of_eq (congrArg (· = r) ((congrArg (fun p : Pt => p.1) e).trans (g.row x)).symm)))⟩⟩
/-- x and y change places. -/
def sw (x y z : Pt) : Pt := match (inferInstance : Decidable (z = x)) with
  | .isTrue _ => y
  | .isFalse _ => match (inferInstance : Decidable (z = y)) with
    | .isTrue _ => x
    | .isFalse _ => z
theorem sw_left (x y : Pt) : sw x y x = y := by
  unfold sw
  cases (inferInstance : Decidable (x = x)) with
  | isTrue _ => rfl
  | isFalse h => exact (h rfl).elim
theorem sw_right (x y : Pt) : sw x y y = x := by
  unfold sw
  cases (inferInstance : Decidable (y = x)) with
  | isTrue h => exact h
  | isFalse _ => cases (inferInstance : Decidable (y = y)) with
    | isTrue _ => rfl
    | isFalse h => exact (h rfl).elim
theorem sw_other {x y z : Pt} (hx : z ≠ x) (hy : z ≠ y) : sw x y z = z := by
  unfold sw
  cases (inferInstance : Decidable (z = x)) with
  | isTrue h => exact (hx h).elim
  | isFalse _ => cases (inferInstance : Decidable (z = y)) with
    | isTrue h => exact (hy h).elim
    | isFalse _ => rfl
theorem sw_sw (x y z : Pt) : sw x y (sw x y z) = z := match (inferInstance : Decidable (z = x)) with
  | .isTrue h => h ▸ (congrArg (sw z y) (sw_left z y)).trans (sw_right z y)
  | .isFalse hx => match (inferInstance : Decidable (z = y)) with
    | .isTrue h => h ▸ (congrArg (sw x z) (sw_right x z)).trans (sw_left x z)
    | .isFalse hy => (congrArg (sw x y) (sw_other hx hy)).trans (sw_other hx hy)
theorem sw_row {x y : Pt} (e : x.1 = y.1) (z : Pt) : (sw x y z).1 = z.1 := match (inferInstance : Decidable (z = x)) with
  | .isTrue h => h ▸ (congrArg (fun p : Pt => p.1) (sw_left z y)).trans (h ▸ e).symm
  | .isFalse hx => match (inferInstance : Decidable (z = y)) with
    | .isTrue h => h ▸ (congrArg (fun p : Pt => p.1) (sw_right x z)).trans (h ▸ e)
    | .isFalse hy => congrArg (fun p : Pt => p.1) (sw_other hx hy)
def swap (x y : Pt) (e : x.1 = y.1) : Perm := ⟨sw x y, sw x y, sw_sw x y, sw_sw x y, sw_row e, sw_row e⟩
theorem above : (F : List Pt) → ∃ N, ∀ x, x ∈ F → x.2 < N
  | [] => ⟨0, fun _ h => (nomatch h)⟩
  | a :: F => have ⟨N, h⟩ := above F; ⟨a.2 + 1 + N, fun x m => by
    cases m with
    | head => exact Nat.le_add_right _ _
    | tail _ m => exact Nat.lt_of_lt_of_le (h x m) (Nat.le_add_left _ _)⟩
/-- the correlation of each individual of the one row with that of the same number in the other; it is a function of order n + 1 -/
def across : den n (.fn2 .ind .ind n) := ⟨fun (x : Pt) (y : Pt) => x = (true, y.2) ∧ y = (false, x.2), fun o => (Nat.not_succ_le_self n (Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 n).symm) o)).elim⟩
theorem units : ∀ x y : den n .ind, holds (ident x y) ↔ ¬¬ x = y := fun _ _ => holds_ident
end Moves

/-! ## What correlation comes to in a structure -/
namespace PStruct
/-- U correlates α with β, individuals being identical if they are the same. -/
structure Matched {T : Type} (U : T → T → Prop) (α β : T → Prop) : Prop where
  left : ∀ {x x' y}, U x y → U x' y → x = x'
  right : ∀ {x y y'}, U x y → U x y' → y = y'
  dom : ∀ x, α x ↔ ¬¬ ∃ y, U x y
  cdom : ∀ y, β y ↔ ¬¬ ∃ x, U x y
section
variable {M : PStruct} (id_ : ∀ x y : M.den .ind, M.holds (ident x y) ↔ ¬¬ x = y) (st : ∀ {x y : M.den .ind}, ¬¬ x = y → x = y)
include id_ st
theorem holds_unit (u : M.den .ind → QF M.den) : (∀ x, M.holds (imp (u x) (ex fun c : M.den .ind => .all fun x' : M.den .ind => iff (u x') (ident x' c)))) ↔ ∀ x x', M.holds (u x) → M.holds (u x') → x = x' := by
  constructor
  · intro h x x' hx hx'
    refine st fun k => M.holds_ex.mp (M.holds_imp.mp (h x) hx) fun ⟨c, hc⟩ => ?_
    exact (id_ _ _).mp ((M.holds_iff.mp (hc x)).mp hx) fun e => (id_ _ _).mp ((M.holds_iff.mp (hc x')).mp hx') fun e' => k (e.trans e'.symm)
  · intro h x
    refine M.holds_imp.mpr fun hx => M.holds_ex.mpr fun k => k ⟨x, fun x' => M.holds_iff.mpr ⟨fun hx' => (id_ _ _).mpr fun k => k (h x' x hx' hx), fun e => ?_⟩⟩
    exact st ((id_ _ _).mp e) ▸ hx
theorem holds_oneOne (U : M.den .ind → M.den .ind → QF M.den) (α β : M.den .ind → QF M.den) : M.holds (oneOne U α β) ↔ Matched (fun x y => M.holds (U x y)) (fun x => M.holds (α x)) fun y => M.holds (β y) := by
  have d (φ : M.den .ind → QF M.den) (W : M.den .ind → M.den .ind → QF M.den) : M.holds (.all fun x => iff (φ x) (ex fun y => W x y)) ↔ ∀ x, M.holds (φ x) ↔ ¬¬ ∃ y, M.holds (W x y) :=
    forall_congr' fun x => M.holds_iff.trans ⟨fun h => h.trans M.holds_ex, fun h => h.trans M.holds_ex.symm⟩
  constructor
  · intro h
    have ⟨h, h4⟩ := M.holds_and.mp h
    have ⟨h, h3⟩ := M.holds_and.mp h
    have ⟨h1, h2⟩ := M.holds_and.mp h
    exact ⟨fun {x x' y} => (holds_unit id_ st fun x => U x y).mp (fun x => h1 x y) x x', fun {x y y'} => (holds_unit id_ st (U x)).mp (h2 x) y y', (d α U).mp h3, (d β fun y x => U x y).mp h4⟩
  · intro h
    exact M.holds_and.mpr ⟨M.holds_and.mpr ⟨M.holds_and.mpr ⟨fun x y => (holds_unit id_ st fun x => U x y).mpr (fun _ _ => h.left) x, fun x => (holds_unit id_ st (U x)).mpr fun _ _ => h.right⟩,
      (d α U).mpr h.dom⟩, (d β fun y x => U x y).mpr h.cdom⟩
end
end PStruct

/-! ## "and so on" -/
/-- Some relation of the type `fn2 .ind .ind k`, which is one of order k + 1, correlates α with β, predicative classes of individuals. -/
@[reducible] def correlated {V : Ty → Type} (k : Nat) (α β : V (Ty.pred1 .ind)) : QF V := ex fun U : V (.fn2 .ind .ind k) => oneOne (fun x y => .app2 U x y) (fun x => .app1 α x) fun y => .app1 β y
/-- Nothing is a member of both. -/
@[reducible] def apart {V : Ty → Type} (α β : V (Ty.pred1 .ind)) : QF V := .all fun x : V .ind => .neg (QF.and (.app1 α x) (.app1 β x))
namespace Moves
variable {n : Nat}
/-- No relation of an order not above n correlates the one row with a class contained in the other. -/
theorem none_into {k : Nat} (o : k < n) {r q : Bool} (rq : r ≠ q) (γ : Pt → QF (den n)) (hγ : ∀ y, holds (γ y) → ¬¬ y.1 = q) :
    ¬ holds (n := n) (ex fun U : den n (.fn2 .ind .ind k) => oneOne (V := den n) (a := .ind) (b := .ind) (fun x y => .app2 U x y) (fun x => .app1 (ofRow r) x) γ) := fun h => (struct n).holds_ex.mp h fun ⟨U, h⟩ => by
  have m := (PStruct.holds_oneOne (M := struct n) units pt_eq _ _ _).mp h
  refine supp2 U (Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 k)) o) fun ⟨F, hF⟩ => ?_
  have ⟨N, hN⟩ := above F
  let x : Pt := (r, N)
  let x' : Pt := (r, N + 1)
  refine (m.dom x).mp (fun c => c rfl) fun ⟨(y : Pt), t⟩ => ?_
  refine hγ y ((m.cdom y).mpr fun c => c ⟨x, t⟩) fun hy => ?_
  have ne {z : Pt} (hz : z.1 = r) : y ≠ z := fun e => rq ((hy.symm.trans ((congrArg (fun p : Pt => p.1) e).trans hz)).symm)
  have fix : Fix (swap x x' rfl) F := fun z m => sw_other (fun e => Nat.lt_irrefl N (Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (fun p : Pt => p.2) e).symm) (hN z m)))
    fun e => Nat.lt_irrefl N (Nat.lt_trans (Nat.lt_succ_self N) (Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (fun p : Pt => p.2) e).symm) (hN z m)))
  have t' := (hF (swap x x' rfl) fix x x' y y (sw_left x x').symm (sw_other (ne rfl) (ne rfl)).symm).mp t
  have e : x = x' := m.left (x := x) (x' := x') (y := y) t t'
  exact Nat.succ_ne_self N (congrArg (fun p : Pt => p.2) e).symm
/-- So none correlates the one row with the other. -/
theorem none_of_order {k : Nat} (o : k < n) : ¬ holds (n := n) (correlated k (ofRow true) (ofRow false)) := none_into o Bool.noConfusion _ fun _ h => h
/-- A relation of order n + 1 does. -/
theorem one_above : holds (n := n) (correlated n (ofRow true) (ofRow false)) := (struct n).holds_ex.mpr fun c => c ⟨across, (PStruct.holds_oneOne (M := struct n) units pt_eq _ _ _).mpr
  { left := fun h h' => pt_eq fun k => h fun h => h' fun h' => k (h.1.trans h'.1.symm)
    right := fun h h' => pt_eq fun k => h fun h => h' fun h' => k (h.2.trans h'.2.symm)
    dom := fun (x : Pt) => ⟨fun h k => h fun h => k ⟨(false, x.2), fun k => k ⟨(congrArg (fun r => (r, x.2)) (show x.1 = true from h) : (x.1, x.2) = (true, x.2)), rfl⟩⟩,
      fun h k => h fun ⟨_, h⟩ => h fun h => k (congrArg (fun p : Pt => p.1) h.1)⟩
    cdom := fun (y : Pt) => ⟨fun h k => h fun h => k ⟨(true, y.2), fun k => k ⟨rfl, (congrArg (fun r => (r, y.2)) (show y.1 = false from h) : (y.1, y.2) = (false, y.2))⟩⟩,
      fun h k => h fun ⟨_, h⟩ => h fun h => k (congrArg (fun p : Pt => p.1) h.2)⟩ }⟩
theorem rows_apart : holds (n := n) (apart (ofRow true) (ofRow false)) := fun _ h => have ⟨h, h'⟩ := (struct n).holds_and.mp h; h fun h => h' fun h' => Bool.noConfusion (h.symm.trans h')
/-- For every n: in the structure for n, in which every theorem of the system of orders is true, two predicative classes with no common member have a correlation of order n + 1 and none of order n or lower. -/
theorem and_so_on (n : Nat) : (∀ p : QF (den n), QThm sysOrdersFrm p → holds p) ∧ holds (n := n) (apart (ofRow true) (ofRow false)) ∧ holds (n := n) (correlated n (ofRow true) (ofRow false)) ∧
    ∀ k, k < n → ¬ holds (n := n) (correlated k (ofRow true) (ofRow false)) := ⟨fun _ => sound, rows_apart, one_above, fun _ => none_of_order⟩
end Moves
/-- For no k is it a theorem of the system of orders that two predicative classes of individuals, with no common member, have a correlation of order k + 1 if they have one of order k + 2. -/
theorem no_order_suffices (k : Nat) : ¬ ∀ (V : Ty → Type) (α β : V (Ty.pred1 .ind)), QThm (sysOrdersFrm (V := V)) (imp (apart α β) (imp (correlated (k + 1) α β) (correlated k α β))) := fun h =>
  Moves.none_of_order (n := k + 1) (Nat.lt_succ_self k) ((Moves.struct (k + 1)).holds_imp.mp ((Moves.struct (k + 1)).holds_imp.mp (Moves.sound (h (Moves.den (k + 1)) (Moves.ofRow true) (Moves.ofRow false))) Moves.rows_apart) Moves.one_above)
end WithoutRed
end PM

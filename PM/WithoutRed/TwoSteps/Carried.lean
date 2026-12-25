import PM.WithoutRed.SimilarNotGiven
import PM.WithoutRed.OneStep.Statement
/-!
  A structure in which both relative products are given, and all that page 57 grants for functions of one and two arguments, but "sm" is not.

  The individuals, the moves and the shift h are those of PM/WithoutRed/Blocks.lean, but a move here moves only finitely many blocks. A map of the individuals carries things of every type (`Dom.rel`): it carries f to g if f x and
  g y have the same truth value wherever it carries x to y. A function of any type is in the structure if from some degree on the moves carry it to itself. A predicative function of two classes of individuals, or of a class and an
  individual, must besides be carried to itself by the shift of every late block.

  What a move carries is again in the structure (`total`): for the first condition by `conj`; for the second, because a move that moves finitely many blocks commutes with the shift of any other. So an apparent variable of any
  type is carried along, and `firm` holds of formulas with constants, places and apparent variables of all types, without regard to orders. For the second condition the apparent variables are classes and individuals; where one
  argument of a constant function is a place and the other constant, only one thing is shifted, and what the shift does to one class, or to two individuals, a move does (`one_class`, `two_points`).
-/
namespace PM
namespace WithoutRed
open QF
namespace Carried
open Blocks (Pt W Mv Act mv sh only Deg Small low isCls Alike)
/-! ## Maps that move finitely many blocks -/
def _root_.PM.WithoutRed.Blocks.Act.comp (β α : Act) : Act := ⟨fun x => β.to (α.to x), fun x => α.of (β.of x), fun x => (congrArg β.to (α.to_of _)).trans (β.to_of x), fun x => (congrArg α.of (β.of_to _)).trans (α.of_to x)⟩
def _root_.PM.WithoutRed.Blocks.Act.inv (α : Act) : Act := ⟨α.of, α.to, α.of_to, α.to_of⟩
def ident : Act := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩
/-- from the block N on nothing is moved -/
def Stops (N : Nat) (u : Nat → Mv) : Prop := ∀ l, N ≤ l → ∀ w, (u l).to w = w ∧ (u l).of w = w
/-- α is a move of degree n, of finitely many blocks -/
def Mo (n : Nat) (α : Act) : Prop := ∃ u, Deg n u ∧ (∃ N, Stops N u) ∧ ∀ x, α.to x = (mv u).to x
theorem of_same {α β : Act} (h : ∀ x, α.to x = β.to x) (x : Pt) : α.of x = β.of x := ((α.of_eq ((h (β.of x)).trans (β.to_of x))) : α.of x = β.of x)
theorem Mo.less {m n : Nat} (h : n ≤ m) {α : Act} : Mo m α → Mo n α := fun ⟨u, d, s, e⟩ => ⟨u, d.less h, s, e⟩
theorem mo_ident (n : Nat) : Mo n ident := ⟨fun _ => .one, fun _ _ => Small.one n, ⟨0, fun _ _ _ => ⟨rfl, rfl⟩⟩, fun _ => rfl⟩
theorem deg0 (u : Nat → Mv) : Deg 0 u := fun _ h => (Nat.not_lt_zero _ h).elim
theorem only_stops (l : Nat) (g : Mv) : ∃ N, Stops N (only l g) := ⟨l + 1, fun l' h' w =>
  have e : only l g l' = .one := ite_eq_right fun q => Nat.lt_irrefl l (Eq.mp (congrArg (l + 1 ≤ ·) q) h')
  ⟨congrArg (fun k : Mv => k.to w) e, congrArg (fun k : Mv => k.of w) e⟩⟩
theorem mo_only {n l : Nat} (h : n ≤ l) (g : Mv) : Mo n (mv (only l g)) := ⟨only l g, Blocks.only_deg h g, only_stops l g, fun _ => rfl⟩
theorem mo_inv {n : Nat} {α : Act} : Mo n α → Mo 0 α.inv := fun ⟨u, _, ⟨N, s⟩, e⟩ => ⟨fun l => (u l).inv, deg0 _, ⟨N, fun l h w => ⟨(s l h w).2, (s l h w).1⟩⟩, fun x => of_same e x⟩
theorem mo_comp {m n : Nat} {α β : Act} : Mo m β → Mo n α → Mo 0 (β.comp α) := fun ⟨u, _, ⟨N, s⟩, e⟩ ⟨v, _, ⟨N', s'⟩, e'⟩ => ⟨fun l => (u l).comp (v l), deg0 _,
  ⟨N + N', fun l h w => ⟨(congrArg (u l).to (s' l (Nat.le_trans (Nat.le_add_left _ _) h) w).1).trans (s l (Nat.le_trans (Nat.le_add_right _ _) h) w).1,
    (congrArg (v l).of (s l (Nat.le_trans (Nat.le_add_right _ _) h) w).2).trans (s' l (Nat.le_trans (Nat.le_add_left _ _) h) w).2⟩⟩, fun x => (e _).trans (congrArg (mv u).to (e' x))⟩
/-- α⁻¹ β α is of degree n, if β is of some great enough degree -/
theorem mo_conj {k : Nat} {α : Act} (h : Mo k α) (n : Nat) : ∃ m, ∀ β, Mo m β → Mo n ((α.inv.comp β).comp α) :=
  have ⟨u, _, ⟨N, s⟩, e⟩ := h
  have ⟨m, c⟩ := Blocks.conj_all u n
  ⟨m, fun _ ⟨v, d, ⟨N', s'⟩, e'⟩ => ⟨_, c v d, ⟨N + N', fun l h w =>
    have a := s l (Nat.le_trans (Nat.le_add_right _ _) h); have b := s' l (Nat.le_trans (Nat.le_add_left _ _) h)
    ⟨(congrArg (fun w => (u l).of ((v l).to w)) (a w).1).trans ((congrArg (u l).of (b w).1).trans (a w).2), (congrArg (fun w => (u l).of ((v l).of w)) (a w).1).trans ((congrArg (u l).of (b w).2).trans (a w).2)⟩⟩,
    fun x => (of_same e _).trans (congrArg (mv u).of ((e' _).trans (congrArg (mv v).to (e x))))⟩⟩
/-- and a shift of a block that α does not move is not changed -/
theorem sh_conj {k : Nat} {α : Act} (h : Mo k α) : ∃ N, ∀ l, N ≤ l → ∀ x, ((α.inv.comp (sh l)).comp α).to x = (sh l).to x :=
  have ⟨u, _, ⟨N, s⟩, e⟩ := h
  ⟨N, fun l hl x =>
    (of_same e _).trans ((congrArg (fun y => (mv u).of ((sh l).to y)) (e x)).trans (
      if q : x.1 = l then by
        have a : (mv u).to x = x := congrArg (Prod.mk x.1) (s x.1 (q ▸ hl) x.2).1
        have b : (sh l).to x = (x.1, Blocks.hTo x.2) := Blocks.sh_in q
        show (mv u).of ((sh l).to ((mv u).to x)) = _
        rw [a, b]; exact congrArg (Prod.mk x.1) (s x.1 (q ▸ hl) _).2
      else by
        have b : (sh l).to ((mv u).to x) = (mv u).to x := Blocks.sh_out q
        show (mv u).of ((sh l).to ((mv u).to x)) = _
        rw [b]; exact ((mv u).of_to x).trans (Blocks.sh_out q).symm))⟩
/-! ## The structure -/
set_option genInjectivity false in
/-- The values of a type, and which a map of the individuals carries to which. -/
structure Dom where
  T : Type
  rel : Act → T → T → Prop
def Sup1 (A : Dom) (f : A.T → Prop) : Prop := ¬¬ ∃ n, ∀ α, Mo n α → ∀ x y, A.rel α x y → Alike (f x) (f y)
def Sup2 (A B : Dom) (f : A.T → B.T → Prop) : Prop := ¬¬ ∃ n, ∀ α, Mo n α → ∀ x x' y y', A.rel α x x' → B.rel α y y' → Alike (f x y) (f x' y')
def Late2 (A B : Dom) (f : A.T → B.T → Prop) : Prop := ¬¬ ∃ n, ∀ l, n ≤ l → ∀ x x' y y', A.rel (sh l) x x' → B.rel (sh l) y y' → Alike (f x y) (f x' y')
/-- two classes, or a class and an individual -/
def shifted (a b : Ty) (k : Nat) : Prop := k = 0 ∧ low a = true ∧ low b = true ∧ (isCls a || isCls b) = true
def dom : Ty → Dom
  | .ind => ⟨Pt, fun α x y => α.to x = y⟩
  | .fn1 a _ => ⟨{ f : (dom a).T → Prop // Sup1 (dom a) f }, fun α f g => ∀ x y, (dom a).rel α x y → Alike (f.1 x) (g.1 y)⟩
  | .fn2 a b k => ⟨{ f : (dom a).T → (dom b).T → Prop // Sup2 (dom a) (dom b) f ∧ (shifted a b k → Late2 (dom a) (dom b) f) }, fun α f g => ∀ x x' y y', (dom a).rel α x x' → (dom b).rel α y y' → Alike (f.1 x y) (g.1 x' y')⟩
abbrev den (a : Ty) : Type := (dom a).T
abbrev Rel {a : Ty} (α : Act) (x y : den a) : Prop := (dom a).rel α x y
theorem alike_symm {p q : Prop} (h : Alike p q) : Alike q p := Iff.symm h
/-! ## Carrying -/
theorem ext : {a : Ty} → {α β : Act} → (∀ x, α.to x = β.to x) → {x y : den a} → Rel α x y → Rel β x y
  | .ind, _, _, h, x, _, r => (h x).symm.trans r
  | .fn1 _ _, _, _, h, _, _, r => fun x y s => r x y (ext (fun x => (h x).symm) s)
  | .fn2 _ _ _, _, _, h, _, _, r => fun x x' y y' s t => r x x' y y' (ext (fun x => (h x).symm) s) (ext (fun x => (h x).symm) t)
theorem inv : {a : Ty} → {α : Act} → {x y : den a} → Rel α x y → Rel α.inv y x
  | .ind, α, _, _, r => α.of_eq r
  | .fn1 _ _, _, _, _, r => fun x y s => alike_symm (r y x (inv s))
  | .fn2 _ _ _, _, _, _, r => fun x x' y y' s t => alike_symm (r x' x y' y (inv s) (inv t))
/-- all that is needed at a type -/
structure Fine (a : Ty) : Prop where
  comp : ∀ {n α β}, Mo n α → ∀ {x y z : den a}, Rel α x y → Rel β y z → Rel (β.comp α) x z
  total : ∀ {n α}, Mo n α → ∀ x : den a, ∃ y, Rel α x y
section
variable {a b : Ty}
theorem Fine.onto (h : Fine a) {n : Nat} {α : Act} (m : Mo n α) (y : den a) : ∃ x, Rel α x y := have ⟨x, r⟩ := h.total (mo_inv m) y; ⟨x, inv r⟩
/-- from what α carries, and what βα carries, what β carries -/
theorem Fine.rest (h : Fine a) {n : Nat} {α β : Act} (m : Mo n α) {x y z : den a} (r : Rel α x y) (s : Rel (β.comp α) x z) : Rel β y z :=
  ext (α := (β.comp α).comp α.inv) (β := β) (fun p => congrArg β.to (α.to_of p)) (h.comp (mo_inv m) (inv r) s)
/-- two things that α carries to the same are carried one to the other by the map that leaves all as it is -/
theorem Fine.same (h : Fine a) {n : Nat} {α : Act} (m : Mo n α) {x x' y : den a} (r : Rel α x y) (s : Rel α x' y) : Rel ident x x' := ext (α := α.inv.comp α) (β := ident) (fun p => α.of_to p) (h.comp m r (inv s))
/-- α⁻¹ β α -/
theorem Fine.round (h : Fine a) {k n : Nat} {α β : Act} (m : Mo n α) (m' : Mo k β) {x x' y y' : den a} (r : Rel α x y) (t : Rel β y y') (s : Rel α x' y') : Rel ((α.inv.comp β).comp α) x x' :=
  h.comp (mo_comp m' m) (h.comp m r t) (inv s)
end
theorem fine_ind : Fine .ind := ⟨fun {_ _ β} _ {_ _ _} r s => (congrArg β.to r).trans s, fun {_ α} _ x => ⟨α.to x, rfl⟩⟩
/-- the class of the y to which α carries some x with f x -/
def image {a : Ty} (α : Act) (f : den a → Prop) (y : den a) : Prop := ∃ x, Rel α x y ∧ f x
theorem respects {a : Ty} {f : den a → Prop} (s : Sup1 (dom a) f) {x x' : den a} (t : Rel ident x x') : Alike (f x) (f x') := Blocks.alike_stable fun c => s fun ⟨n, i⟩ => c (i _ (mo_ident n) _ _ t)
theorem image_iff {a : Ty} (h : Fine a) {n : Nat} {α : Act} (m : Mo n α) {f : den a → Prop} (s : Sup1 (dom a) f) {x y : den a} (r : Rel α x y) : Alike (f x) (image α f y) :=
  ⟨fun p c => p fun p => c ⟨x, r, p⟩, fun p c => p fun ⟨_, r', q⟩ => (respects s (h.same m r' r)).mp (fun k => k q) c⟩
theorem image_sup {a : Ty} (h : Fine a) {n : Nat} {α : Act} (m : Mo n α) {f : den a → Prop} (s : Sup1 (dom a) f) : Sup1 (dom a) (image α f) := fun q => s fun ⟨n, i⟩ => by
  have ⟨m', cj⟩ := mo_conj m n
  refine q ⟨m', fun β b y y' t => ?_⟩
  have ⟨x, r⟩ := h.onto m y
  have ⟨x', r'⟩ := h.onto m y'
  exact (image_iff h m s r).symm.trans ((i _ (cj β b) x x' (h.round m b r t r')).trans (image_iff h m s r'))
theorem fine1 {a : Ty} {k : Nat} (h : Fine a) : Fine (.fn1 a k) where
  comp {_ _ _} m {_ _ _} r s := by
    intro x z t
    have ⟨y, u⟩ := h.total m x
    exact (r x y u).trans (s y z (h.rest m u t))
  total {_ α} m f := ⟨⟨image α f.1, image_sup h m f.2⟩, fun _ _ r => image_iff h m f.2 r⟩
/-- composition at the types of classes and individuals, for any maps -/
theorem comp_low : {a : Ty} → low a = true → {α β : Act} → {x y z : den a} → Rel α x y → Rel β y z → Rel (β.comp α) x z
  | .ind, _, _, β, _, _, _, r, s => (congrArg β.to r).trans s
  | .fn1 .ind 0, _, _, _, _, _, _, r, s => fun p _ t => (r p _ rfl).trans (s _ _ t)
theorem fine2 {a b : Ty} {k : Nat} (h : Fine a) (h' : Fine b) : Fine (.fn2 a b k) where
  comp {_ _ _} m {_ _ _} r s := by
    intro x z x' z' t t'
    have ⟨y, u⟩ := h.total m x
    have ⟨y', u'⟩ := h'.total m x'
    exact (r x y x' y' u u').trans (s y z y' z' (h.rest m u t) (h'.rest m u' t'))
  total {_ α} m f := by
    have resp {x x' : den a} {y y' : den b} (t : Rel ident x x') (t' : Rel ident y y') : Alike (f.1 x y) (f.1 x' y') := Blocks.alike_stable fun c => f.2.1 fun ⟨n, i⟩ => c (i _ (mo_ident n) _ _ _ _ t t')
    let g (y : den a) (y' : den b) : Prop := ∃ x x', (Rel α x y ∧ Rel α x' y') ∧ f.1 x x'
    have car {x : den a} {x' : den b} {y y'} (r : Rel α x y) (r' : Rel α x' y') : Alike (f.1 x x') (g y y') :=
      ⟨fun p c => p fun p => c ⟨x, x', ⟨r, r'⟩, p⟩, fun p c => p fun ⟨_, _, ⟨s, s'⟩, q⟩ => (resp (h.same m s r) (h'.same m s' r')).mp (fun k => k q) c⟩
    refine ⟨⟨g, fun q => f.2.1 fun ⟨n, i⟩ => ?_, fun c q => f.2.2 c fun ⟨n, i⟩ => ?_⟩, fun _ _ _ _ => car⟩
    · have ⟨m', cj⟩ := mo_conj m n
      refine q ⟨m', fun β b y y' z z' t t' => ?_⟩
      have ⟨x, r⟩ := h.onto m y
      have ⟨x', r'⟩ := h.onto m y'
      have ⟨w, s⟩ := h'.onto m z
      have ⟨w', s'⟩ := h'.onto m z'
      exact (car r s).symm.trans ((i _ (cj β b) x x' w w' (h.round m b r t r') (h'.round m b s t' s')).trans (car r' s'))
    have ⟨N, e⟩ := sh_conj m
    have ⟨_, la, lb, _⟩ := c
    refine q ⟨n + N, fun l hl y y' z z' t t' => ?_⟩
    have ⟨x, r⟩ := h.onto m y
    have ⟨x', r'⟩ := h.onto m y'
    have ⟨w, s⟩ := h'.onto m z
    have ⟨w', s'⟩ := h'.onto m z'
    have el := e l (Nat.le_trans (Nat.le_add_left _ _) hl)
    exact (car r s).symm.trans ((i l (Nat.le_trans (Nat.le_add_right _ _) hl) x x' w w' (ext el (comp_low la r (comp_low la t (inv r')))) (ext el (comp_low lb s (comp_low lb t' (inv s'))))).trans (car r' s'))
theorem fine : (a : Ty) → Fine a
  | .ind => fine_ind
  | .fn1 a _ => fine1 (fine a)
  | .fn2 a b _ => fine2 (fine a) (fine b)
/-! ## What is carried to itself -/
theorem self : {a : Ty} → (x : den a) → ¬¬ ∃ n, ∀ α, Mo n α → Rel α x x
  | .ind, x => fun q => q ⟨x.1 + 1 + (Blocks.num x.2 + 1), fun _ ⟨_, hu, _, e⟩ => (e x).trans (congrArg (Prod.mk x.1)
      ((hu x.1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))).stays x.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _))))⟩
  | .fn1 _ _, f => f.2
  | .fn2 _ _ _, f => f.2.1
def struct : PStruct where
  den := den
  ap1 {a _} f x := Subtype.val (p := fun f : den a → Prop => Sup1 (dom a) f) f x
  ap2 {a b k} f x y := Subtype.val (p := fun f : den a → den b → Prop => Sup2 (dom a) (dom b) f ∧ (shifted a b k → Late2 (dom a) (dom b) f)) f x y
abbrev holds : QF den → Prop := struct.holds
abbrev Cl : Type := den (Ty.pred1 .ind)
abbrev Rn : Type := den (Rl .ind)
/-! ## Shifting: classes and individuals -/
theorem late {c : Cl} {l : Nat} : ¬¬ ∃ N, Blocks.Late N fun w => ¬¬ c.1 (l, w) := fun q => c.2 fun ⟨n, h⟩ =>
  have one (k : Nat) (hk : n ≤ k) (w w' : W) (e : (Blocks.swap k n).to w = w') : Alike (c.1 (l, w)) (c.1 (l, w')) :=
    h (mv (only l (Blocks.swap k n))) ⟨only l (Blocks.swap k n), fun l' _ => by
        by_cases e : l' = l
        · rw [show only l (Blocks.swap k n) l' = Blocks.swap k n from ite_eq_left e]; exact Blocks.swap_small hk (Nat.le_refl n)
        · rw [show only l (Blocks.swap k n) l' = Mv.one from ite_eq_right e]; exact Small.one n,
      only_stops l _, fun _ => rfl⟩ (l, w) (l, w') ((Blocks.only_in rfl).trans (congrArg (Prod.mk l) e))
  q ⟨n, fun k hk => ⟨one k hk _ _ (congrArg W.a (Blocks.sw_p k n)), one k hk _ _ (congrArg W.d (Blocks.sw_p k n)), one k hk _ _ (congrArg W.f (Blocks.sw_p k n))⟩⟩
theorem of_at {α : Act} {c c' : Cl} (h : Rel α c c') (y : Pt) : Alike (c.1 (α.of y)) (c'.1 y) := h _ _ (α.to_of y)
theorem cls_rel {α : Act} {c c' : Cl} (h : ∀ y : Pt, Alike (c.1 (α.of y)) (c'.1 y)) : Rel α c c' := fun _ y e => (Blocks.alike_eq c.1 (α.of_eq e).symm).trans (h y)
/-- a class shifted is a class moved -/
theorem shifted_as {c : Cl} {l : Nat} : ¬¬ ∃ g : Mv, ∀ x : Pt, Alike (c.1 ((mv (only l g)).of x)) (c.1 ((sh l).of x)) := fun q =>
  late (c := c) (l := l) fun ⟨N, h⟩ => Blocks.one_class N _ h fun ⟨g, h⟩ => q ⟨g, fun x =>
    if e : x.1 = l then (Blocks.alike_eq c.1 ((Blocks.onlyOf_in e).trans (congrArg (fun k => (k, g.of x.2)) e))).trans ((h x.2).trans (Blocks.alike_eq c.1 ((Blocks.shOf_in e).trans (congrArg (fun k => (k, Blocks.hOf x.2)) e)).symm))
    else Blocks.alike_eq c.1 ((Blocks.onlyOf_out e).trans (Blocks.shOf_out e).symm)⟩
theorem shifted_as' {c : Cl} {l : Nat} : ¬¬ ∃ g : Mv, ∀ x : Pt, Alike (c.1 ((mv (only l g)).of x)) (c.1 ((sh l).to x)) := fun q =>
  late (c := c) (l := l) fun ⟨N, h⟩ => Blocks.one_class' N _ h fun ⟨g, h⟩ => q ⟨g, fun x =>
    if e : x.1 = l then (Blocks.alike_eq c.1 ((Blocks.onlyOf_in e).trans (congrArg (fun k => (k, g.of x.2)) e))).trans ((h x.2).trans (Blocks.alike_eq c.1 ((Blocks.sh_in e).trans (congrArg (fun k => (k, Blocks.hTo x.2)) e)).symm))
    else Blocks.alike_eq c.1 ((Blocks.onlyOf_out e).trans (Blocks.sh_out e).symm)⟩
theorem sup_alike {f g : Pt → Prop} (h : ∀ x, Alike (f x) (g x)) (i : Sup1 (dom .ind) f) : Sup1 (dom .ind) g := fun q => i fun ⟨n, i⟩ => q ⟨n, fun α hα x y e => (h x).symm.trans ((i α hα x y e).trans (h y))⟩
/-- the class of the x with α⁻¹ x in c -/
theorem moved (c : Cl) {n : Nat} {α : Act} (m : Mo n α) : Sup1 (dom .ind) fun x : Pt => c.1 (α.of x) :=
  have ⟨c', r⟩ := (fine (Ty.pred1 .ind)).total m c
  sup_alike (fun x => (of_at r x).symm) c'.2
theorem total_sh (l : Nat) : {a : Ty} → low a = true → ∀ x : den a, ∃ y, Rel (sh l) x y
  | .ind, _, x => ⟨(sh l).to x, rfl⟩
  | .fn1 .ind 0, _, c => ⟨⟨fun x => c.1 ((sh l).of x), fun q => shifted_as (c := c) (l := l) fun ⟨g, h⟩ => sup_alike h (moved c (mo_only (Nat.le_refl l) g)) q⟩, cls_rel fun _ => Iff.rfl⟩
theorem onto_sh (l : Nat) : {a : Ty} → low a = true → ∀ y : den a, ∃ x, Rel (sh l) x y
  | .ind, _, y => ⟨(sh l).of y, (sh l).to_of y⟩
  | .fn1 .ind 0, _, c => ⟨⟨fun x => c.1 ((sh l).to x), fun q => shifted_as' (c := c) (l := l) fun ⟨g, h⟩ => sup_alike h (moved c (mo_only (Nat.le_refl l) g)) q⟩, cls_rel fun y => Blocks.alike_eq c.1 ((sh l).to_of y)⟩
/-- on one thing the shift is a move -/
theorem on_one (l : Nat) : {a : Ty} → low a = true → ∀ {x y : den a}, Rel (sh l) x y → ¬¬ ∃ g : Mv, Rel (mv (only l g)) x y
  | .ind, _, x, _, e => fun q => have ⟨g, h, _⟩ := Blocks.on_two l x x; q ⟨g, h.trans e⟩
  | .fn1 .ind 0, _, c, _, e => fun q => shifted_as (c := c) (l := l) fun ⟨g, h⟩ => q ⟨g, cls_rel fun y => (h y).trans (of_at e y)⟩
theorem ind_sh (x : Pt) : ∃ n, ∀ l, n ≤ l → (sh l).to x = x := ⟨x.1 + 1, fun _ hl => Blocks.sh_out fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (e ▸ Nat.lt_succ_self _) hl)⟩
/-! ## The formulas granted -/
/-- places for values, one for one -/
def erel (α : Act) : {Γ : List Ty} → Env den Γ → Env den Γ → Prop
  | [], _, _ => True
  | _ :: _, v, w => Rel α v.1 w.1 ∧ erel α v.2 w.2
theorem erel_get {α : Act} : {Γ : List Ty} → {a : Ty} → (i : Place Γ a) → {v w : Env den Γ} → erel α v w → Rel α (i.get v) (i.get w)
  | _, _, .z, _, _, h => h.1
  | _, _, .s i, _, _, h => erel_get i h.2
theorem term_rel {Γ : List Ty} {a : Ty} : (t : Term den Γ a) → ¬¬ ∃ n, ∀ α, Mo n α → ∀ v w : Env den Γ, erel α v w → Rel α (t.get v) (t.get w)
  | .place i => fun q => q ⟨0, fun _ _ _ _ h => erel_get i h⟩
  | .var x => fun q => self x fun ⟨n, h⟩ => q ⟨n, fun α hα _ _ _ => h α hα⟩
/-- What a formula says of things of any types keeps its truth value under the moves, from some degree on. -/
theorem firm : {Γ : List Ty} → (A : Frm den Γ) → ¬¬ ∃ n, ∀ α, Mo n α → ∀ v w : Env den Γ, erel α v w → (holds (A.den v) ↔ holds (A.den w))
  | _, .atom _ _ => fun q => q ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | _, .app1 f x => fun q => term_rel f fun ⟨n, h⟩ => term_rel x fun ⟨m, k⟩ => q ⟨n + m, fun α hα v w r => h α (hα.less (Nat.le_add_right _ _)) v w r _ _ (k α (hα.less (Nat.le_add_left _ _)) v w r)⟩
  | _, .app2 f x y => fun q => term_rel f fun ⟨n, h⟩ => term_rel x fun ⟨m, k⟩ => term_rel y fun ⟨m', k'⟩ => q ⟨n + (m + m'), fun α hα v w r => h α (hα.less (Nat.le_add_right _ _)) v w r _ _ _ _
      (k α (hα.less (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))) v w r) (k' α (hα.less (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))) v w r)⟩
  | _, .neg A => fun q => firm A fun ⟨n, h⟩ => q ⟨n, fun α hα v w r => not_congr (h α hα v w r)⟩
  | _, .or A B => fun q => firm A fun ⟨n, h⟩ => firm B fun ⟨m, k⟩ => q ⟨n + m, fun α hα v w r =>
      not_congr (and_congr (not_congr (h α (hα.less (Nat.le_add_right _ _)) v w r)) (not_congr (k α (hα.less (Nat.le_add_left _ _)) v w r)))⟩
  | _, .all (τ := τ) A => fun q => firm A fun ⟨n, k⟩ => q ⟨n, fun α hα v w r =>
      ⟨fun a z => have ⟨x, hx⟩ := (fine τ).onto hα z; (k α hα (x, v) (z, w) ⟨hx, r⟩).mp (a x),
       fun a z => have ⟨x, hx⟩ := (fine τ).total hα z; (k α hα (z, v) (x, w) ⟨hx, r⟩).mpr (a x)⟩⟩
theorem get_low {Γ : List Ty} {a : Ty} (h : Blocks.allG low Γ) (i : Place Γ a) : low a = true := Blocks.allG_get i h
/-- a term for an individual is shifted, or stays -/
theorem ind_term {Γ : List Ty} : (t : Term den Γ .ind) → ∃ n, ∀ l, n ≤ l → ∀ v w : Env den Γ, erel (sh l) v w → (sh l).to (t.get v) = t.get w
  | .place i => ⟨0, fun _ _ _ _ h => erel_get i h⟩
  | .var x => have ⟨n, h⟩ := ind_sh x; ⟨n, fun l hl _ _ _ => h l hl⟩
/-- What a formula says of classes and individuals, with none but these for its apparent variables, keeps its truth value when a late block is shifted. -/
theorem firm_sh {P : Ty → Bool} (hP : ∀ τ, P τ = true → low τ = true) {m : Nat} : {Γ : List Ty} → Blocks.allG low Γ → (A : Frm den Γ) → A.Ok P m →
    ¬¬ ∃ n, ∀ l, n ≤ l → ∀ v w : Env den Γ, erel (sh l) v w → (holds (A.den v) ↔ holds (A.den w))
  | _, _, .atom _ _, _ => fun q => q ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | _, _, .app1 (.var _) (.var _), _ => fun q => q ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | _, hΓ, .app1 (.var f) (.place i), _ => fun q => f.2 fun ⟨n, h⟩ => q ⟨n, fun l hl _ _ r => Blocks.alike_stable fun c => on_one l (get_low hΓ i) (erel_get i r) fun ⟨g, k⟩ => c (h _ (mo_only hl g) _ _ k)⟩
  | _, hΓ, .app1 (a := a) (k := k) (.place j) x, _ => by
    have ⟨e, e'⟩ := Blocks.good_fn1 (Blocks.low_good (get_low hΓ j))
    subst e e'
    have ⟨n, h⟩ := ind_term x
    exact fun q => q ⟨n, fun l hl v w r => erel_get j r _ _ (h l hl v w r)⟩
  | _, _, .app2 (.var _) (.var _) (.var _), _ => fun q => q ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | _, hΓ, .app2 (.var f) (.place i) (.var z), _ => fun q => f.2.1 fun ⟨n, h⟩ => self z fun ⟨m, k⟩ => q ⟨n + m, fun l hl _ _ r => Blocks.alike_stable fun c => on_one l (get_low hΓ i) (erel_get i r) fun ⟨g, r⟩ =>
      c (h _ (mo_only (Nat.le_trans (Nat.le_add_right _ _) hl) g) _ _ _ _ r (k _ (mo_only (Nat.le_trans (Nat.le_add_left _ _) hl) g)))⟩
  | _, hΓ, .app2 (.var f) (.var z) (.place i), _ => fun q => f.2.1 fun ⟨n, h⟩ => self z fun ⟨m, k⟩ => q ⟨n + m, fun l hl _ _ r => Blocks.alike_stable fun c => on_one l (get_low hΓ i) (erel_get i r) fun ⟨g, r⟩ =>
      c (h _ (mo_only (Nat.le_trans (Nat.le_add_right _ _) hl) g) _ _ _ _ (k _ (mo_only (Nat.le_trans (Nat.le_add_left _ _) hl) g)) r)⟩
  | _, hΓ, .app2 (a := a) (b := b) (k := k) (.var f) (.place i) (.place j), o => by
    have e : k = 0 := o.2.elim (fun h => (h.1 trivial).elim) id
    have ha := get_low hΓ i
    have hb := get_low hΓ j
    have by_ (c : (isCls a || isCls b) = true) : ¬¬ ∃ n, ∀ l, n ≤ l → ∀ x x' y y', Rel (sh l) x x' → Rel (sh l) y y' → Alike (f.1 x y) (f.1 x' y') := f.2.2 ⟨e, ha, hb, c⟩
    have all : ¬¬ ∃ n, ∀ l, n ≤ l → ∀ x x' y y', Rel (sh l) x x' → Rel (sh l) y y' → Alike (f.1 x y) (f.1 x' y') := match Blocks.cls_or ha, Blocks.cls_or hb with
      | .inr h, _ => by_ (Blocks.or_l h)
      | _, .inr h => by_ (Blocks.or_r h)
      | .inl h, .inl h' => by
        subst h h'
        exact fun q => f.2.1 fun ⟨n, h⟩ => q ⟨n, fun l hl x x' y y' r r' => have ⟨g, k, k'⟩ := Blocks.on_two l x y; h _ (mo_only hl g) x x' y y' (k.trans r) (k'.trans r')⟩
    exact fun q => all fun ⟨n, h⟩ => q ⟨n, fun l hl _ _ r => h l hl _ _ _ _ (erel_get i r) (erel_get j r)⟩
  | _, hΓ, .app2 (.place j) _ _, _ => nomatch get_low hΓ j
  | _, hΓ, .neg A, h => fun q => firm_sh hP hΓ A h fun ⟨n, h⟩ => q ⟨n, fun l hl v w r => not_congr (h l hl v w r)⟩
  | _, hΓ, .or A B, o => fun q => firm_sh hP hΓ A (And.left o) fun ⟨n, h⟩ => firm_sh hP hΓ B (And.right o) fun ⟨m, k⟩ => q ⟨n + m, fun l hl v w r =>
      not_congr (and_congr (not_congr (h l (Nat.le_trans (Nat.le_add_right _ _) hl) v w r)) (not_congr (k l (Nat.le_trans (Nat.le_add_left _ _) hl) v w r)))⟩
  | _, hΓ, .all τ A, h => fun q => firm_sh hP (Γ := τ :: _) ⟨hP τ h.1, hΓ⟩ A h.2 fun ⟨n, k⟩ => q ⟨n, fun l hl v w r =>
      ⟨fun a z => have ⟨x, hx⟩ := onto_sh l (hP τ h.1) z; (k l hl (x, v) (z, w) ⟨hx, r⟩).mp (a x),
       fun a z => have ⟨x, hx⟩ := total_sh l (hP τ h.1) z; (k l hl (z, v) (x, w) ⟨hx, r⟩).mpr (a x)⟩⟩
/-! ## The theorems of the system of page 57 are true there -/
theorem nn (p : QF den) : holds p ↔ ¬¬ holds p := ⟨fun h k => k h, struct.stable p⟩
theorem sound {p : QF den} (h : QThm (sysWithin .presupposed) p) : holds p :=
  struct.sound (S := sysWithin .presupposed) rfl
    (fun _ {a k} ψ hψ => ⟨⟨fun x => holds (ψ x), have ⟨_, A, _, e⟩ := hψ
      fun q => firm A fun ⟨n, h⟩ => q ⟨n, fun α hα x y r => not_congr (not_congr (e ▸ h α hα (x, ()) (y, ()) ⟨r, trivial⟩))⟩⟩, fun x => nn (ψ x)⟩)
    (fun _ {a b k} ψ hψ => ⟨⟨fun x y => holds (ψ x y), have ⟨_, A, ok, e⟩ := hψ
      ⟨fun q => firm A fun ⟨n, h⟩ => q ⟨n, fun α hα x x' y y' r r' => not_congr (not_congr (e ▸ h α hα (x, y, ()) (x', y', ()) ⟨r, r', trivial⟩))⟩,
       fun ⟨_, ha, hb, _⟩ => by
        have w (τ : Ty) (h : (Apparent.presupposed.at_ a τ || Apparent.presupposed.at_ b τ) = true) : low τ = true := match p : Apparent.presupposed.at_ a τ, h with
          | true, _ => Blocks.brings_low ha p
          | false, h => Blocks.brings_low hb h
        exact fun q => firm_sh w (Γ := [a, b]) ⟨ha, hb, trivial⟩ A ok fun ⟨n, h⟩ => q ⟨n, fun l hl x x' y y' r r' => not_congr (not_congr (e ▸ h l hl (x, y, ()) (x', y', ()) ⟨r, r', trivial⟩))⟩⟩⟩, fun x y => nn (ψ x y)⟩) h
theorem holds_imp {p q : QF den} : holds (imp p q) ↔ (holds p → holds q) := struct.holds_imp
theorem holds_and {p q : QF den} : holds (QF.and p q) ↔ (holds p ∧ holds q) := struct.holds_and
theorem holds_iff {p q : QF den} : holds (iff p q) ↔ (holds p ↔ holds q) := struct.holds_iff
theorem holds_ex {τ : Ty} {φ : den τ → QF den} : holds (ex φ) ↔ ¬¬ ∃ d, holds (φ d) := struct.holds_ex
/-! ## Both products are given -/
theorem not_shifted {a : Ty} (h : isCls a = false) {k : Nat} : ¬ shifted a a k := fun ⟨_, _, _, e⟩ => by rw [h] at e; exact nomatch e
/-- through things of any type, between things of one type other than classes of individuals -/
theorem product {a c : Ty} (h : isCls a = false) : holds (prodAt (V := den) a c a) := fun P Q => holds_ex.mpr fun q => q ⟨⟨fun x y => holds (relProd P Q x y),
    fun q => P.2.1 fun ⟨n, i⟩ => Q.2.1 fun ⟨m, j⟩ => q ⟨n + m, fun α hα x x' y y' r r' => by
      have hn := hα.less (Nat.le_add_right n m)
      have hm := hα.less (Nat.le_add_left m n)
      have e {S S' : den c} (s : Rel α S S') : holds (QF.and (.app2 P x S) (.app2 Q S y)) ↔ holds (QF.and (.app2 P x' S') (.app2 Q S' y')) := 
        have k : (holds (.app2 P x S) ∧ holds (.app2 Q S y)) ↔ (holds (.app2 P x' S') ∧ holds (.app2 Q S' y')) := and_congr (i α hn _ _ _ _ r s) (j α hm _ _ _ _ s r')
        holds_and.trans (k.trans holds_and.symm)
      refine not_congr (not_congr (holds_ex.trans (Iff.trans ⟨fun g k => g fun ⟨S, h⟩ => ?_, fun g k => g fun ⟨S', h⟩ => ?_⟩ holds_ex.symm)))
      · have ⟨S', s⟩ := (fine c).total hα S
        exact k ⟨S', (e s).mp h⟩
      · have ⟨S, s⟩ := (fine c).onto hα S'
        exact k ⟨S, (e s).mpr h⟩⟩, fun h' => absurd h' (not_shifted h)⟩, fun _ _ => holds_iff.mpr (nn _)⟩
theorem lu_holds : holds (LU (V := den)) := product rfl
theorem lb_holds : holds (LB (V := den)) := product rfl
/-! ## "sm" is not -/
/-- the classes and the relations of individuals are those of PM/WithoutRed/Blocks.lean: one individual is in one block, and two are in two -/
def near (l l' : Nat) (u : Nat → Mv) (k : Nat) : Mv := if k = l then u k else if k = l' then u k else .one
theorem near_l {l l' : Nat} (u : Nat → Mv) : near l l' u l = u l := ite_eq_left rfl
theorem near_r {l l' : Nat} (u : Nat → Mv) : near l l' u l' = u l' := if h : l' = l then ite_eq_left h else (ite_eq_right h).trans (ite_eq_left rfl)
theorem near_mo {n : Nat} (l l' : Nat) {u : Nat → Mv} (d : Deg n u) : Mo n (mv (near l l' u)) := ⟨near l l' u, fun k hk => by
    by_cases h : k = l
    · rw [show near l l' u k = u k from ite_eq_left h]; exact d k hk
    · by_cases h' : k = l'
      · rw [show near l l' u k = u k from (ite_eq_right h).trans (ite_eq_left h')]; exact d k hk
      · rw [show near l l' u k = .one from (ite_eq_right h).trans (ite_eq_right h')]; exact Small.one n,
  ⟨l + l' + 1, fun k hk w => by
    have h : k ≠ l := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (e ▸ Nat.le_add_right l l')) (e ▸ hk))
    have h' : k ≠ l' := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (e ▸ Nat.le_add_left l' l)) (e ▸ hk))
    rw [show near l l' u k = .one from (ite_eq_right h).trans (ite_eq_right h')]; exact ⟨rfl, rfl⟩⟩, fun _ => rfl⟩
def cls (c : Blocks.Cl) : Cl := ⟨fun x : Pt => Blocks.struct.ap1 (a := .ind) c x, fun q => Blocks.prop1 (a := .ind) c rfl fun ⟨n, h⟩ => q ⟨n, fun _ ⟨u, d, _, e⟩ x _ r => h u d x _ ((e x).symm.trans r)⟩⟩
def cls' (c : Cl) : Blocks.Cl := ⟨fun x : Pt => c.1 x, fun _ _ q => c.2 fun ⟨n, h⟩ => q ⟨n, fun u d x _ r => h _ (near_mo x.1 x.1 d) x _ (Eq.trans (congrArg (fun k : Mv => (x.1, k.to x.2)) (near_l u)) r)⟩⟩
def rel' (r : Rn) : Blocks.Rl := ⟨fun x y : Pt => r.1 x y, fun _ => ⟨fun _ _ q => r.2.1 fun ⟨n, h⟩ => q ⟨n, fun u d x _ y _ e e' => h _ (near_mo x.1 y.1 d) x _ y _
  (Eq.trans (congrArg (fun k : Mv => (x.1, k.to x.2)) (near_l u)) e) (Eq.trans (congrArg (fun k : Mv => (y.1, k.to y.2)) (near_r u)) e')⟩, fun _ _ h => nomatch h⟩⟩
def rel (r : Blocks.Rl) : Rn := ⟨fun x y : Pt => Blocks.struct.ap2 (a := .ind) (b := .ind) r x y, fun q => (Blocks.prop2 (a := .ind) (b := .ind) r).1 rfl rfl fun ⟨n, h⟩ => q ⟨n, fun _ ⟨u, d, _, e⟩ x _ y _ s t => h u d x _ y _ ((e x).symm.trans s) ((e y).symm.trans t)⟩,
  fun ⟨_, _, _, e⟩ => nomatch e⟩
/-- x = y (✱13·01) is true of individuals if x is y, and then only; and identity is given. -/
theorem holds_ident {x y : den .ind} : holds (QF.ident x y) ↔ x = y :=
  ⟨fun h => (Blocks.pt_stable (holds_imp.mp (h (cls (Blocks.unit x))) fun k => k rfl)).symm, fun h => h ▸ fun _ => holds_imp.mpr id⟩
theorem ident_given : holds (IdentGiven den) := holds_ex.mpr fun c => c ⟨rel Blocks.same, fun _ _ => holds_iff.mpr (holds_ident.trans ⟨fun h k => k h, Blocks.pt_stable⟩)⟩
theorem holds_eqI {x y : Pt} : holds (AnyKind.EqI (V := den) x y) ↔ x = y := holds_and.trans ⟨fun h => holds_ident.mp h.2, fun h => ⟨ident_given, holds_ident.mpr h⟩⟩
abbrev Mem (c : Cl) (x : Pt) : Prop := ¬¬ c.1 x
abbrev Holds2 (r : Rn) (x y : Pt) : Prop := ¬¬ r.1 x y
/-- what it comes to that r correlates c and c' -/
theorem holds_pairing {r : Rn} {c c' : Cl} : holds (Pairing (V := den) r c c') ↔
    ((((∀ x x' y, Holds2 r x y → Holds2 r x' y → x = x') ∧ ∀ x y y', Holds2 r x y → Holds2 r x y' → y = y') ∧ ∀ x, Mem c x ↔ ¬¬ ∃ y, Holds2 r x y) ∧ ∀ y, Mem c' y ↔ ¬¬ ∃ x, Holds2 r x y) := by
  refine holds_and.trans (and_congr (holds_and.trans (and_congr (holds_and.trans (and_congr ?_ ?_)) ?_)) ?_)
  · exact ⟨fun h x x' y a b => holds_eqI.mp (holds_imp.mp (holds_imp.mp (holds_imp.mp (h y) (holds_ex.mpr fun c => c ⟨x, a⟩) x x') a) b),
      fun h y => holds_imp.mpr fun _ x x' => holds_imp.mpr fun a => holds_imp.mpr fun b => holds_eqI.mpr (h x x' y a b)⟩
  · exact ⟨fun h x y y' a b => holds_eqI.mp (holds_imp.mp (holds_imp.mp (holds_imp.mp (h x) (holds_ex.mpr fun c => c ⟨y, a⟩) y y') a) b),
      fun h x => holds_imp.mpr fun _ y y' => holds_imp.mpr fun a => holds_imp.mpr fun b => holds_eqI.mpr (h x y y' a b)⟩
  · exact forall_congr' fun x => holds_iff.trans (Blocks.iff_congr' Iff.rfl holds_ex)
  · exact forall_congr' fun y => holds_iff.trans (Blocks.iff_congr' Iff.rfl holds_ex)
/-- The a's of a block are similar to its d's; -/
theorem before (l : Nat) : holds (ex fun z => Pairing (V := den) z (cls (Blocks.rowA l)) (cls (Blocks.rowD l))) := holds_ex.mpr fun c => Blocks.holds_ex.mp (Blocks.before l) fun ⟨r, h⟩ => c ⟨rel r, holds_pairing.mpr (Blocks.holds_pairing.mp h)⟩
/-- but not after the shift. -/
theorem after {l : Nat} {c c' : Cl} (hc : Rel (sh l) (cls (Blocks.rowA l)) c) (hc' : Rel (sh l) (cls (Blocks.rowD l)) c') : ¬ holds (ex fun z => Pairing (V := den) z c c') := fun h =>
  Blocks.after (c := cls' c) (c' := cls' c') hc hc' (Blocks.holds_ex.mpr fun k => holds_ex.mp h fun ⟨r, h⟩ => k ⟨rel' r, Blocks.holds_pairing.mpr (holds_pairing.mp h)⟩)
/-- "sm" is not given. -/
theorem not_given : ¬ holds (SimGiven den) := fun h => holds_ex.mp (holds_imp.mp (sound (sim_form (presupposes_within _))) h) fun ⟨M, h⟩ => by
  -- what M says of the letters themselves, and of the classes they give
  have at_ (α β : Cl) : holds (Arg.app (.rel (.cls (.ind .ind)) (.cls (.ind .ind))) M (Arg.app (.cls (.ind .ind)) α) (Arg.app (.cls (.ind .ind)) β)) ↔
      ¬¬ ∃ χ η : Cl, (∀ x : Pt, Mem α x ↔ Mem χ x) ∧ (∀ x : Pt, Mem β x ↔ Mem η x) ∧ ¬¬ M.1 χ η :=
    (PStruct.holds_el (M := struct) (.cls (.ind .ind)) (Arg.app (.cls (.ind .ind)) α) _).trans
      ⟨fun h c => h fun ⟨χ, e, h⟩ => (PStruct.holds_el (M := struct) (.cls (.ind .ind)) (Arg.app (.cls (.ind .ind)) β) fun η => .app2 M χ η).mp h fun ⟨η, e', h⟩ => c ⟨χ, η, e, e', h⟩,
       fun h c => h fun ⟨χ, η, e, e', h⟩ => c ⟨χ, e, (PStruct.holds_el (M := struct) (.cls (.ind .ind)) (Arg.app (.cls (.ind .ind)) β) fun η => .app2 M χ η).mpr fun c => c ⟨η, e', h⟩⟩⟩
  refine M.2.2 ⟨rfl, rfl, rfl, rfl⟩ fun ⟨n, k⟩ => ?_
  have ⟨c, hc⟩ := total_sh n (a := Ty.pred1 .ind) rfl (cls (Blocks.rowA n))
  have ⟨c', hc'⟩ := total_sh n (a := Ty.pred1 .ind) rfl (cls (Blocks.rowD n))
  refine (at_ _ _).mp ((holds_iff.mp (h (cls (Blocks.rowA n)) (cls (Blocks.rowD n)))).mp (before n)) fun ⟨χ, η, e, e', m⟩ => ?_
  refine after hc hc' ((holds_iff.mp (h c c')).mpr ((at_ c c').mpr fun q => q ⟨c, c', fun _ => Iff.rfl, fun _ => Iff.rfl, ?_⟩))
  exact (k n (Nat.le_refl n) χ c η c' (cls_rel fun y => (e _).symm.trans (of_at hc y)) (cls_rel fun y => (e' _).symm.trans (of_at hc' y))).mp m
end Carried
/-- On the reading of page 57, with functions of one and two arguments: both relative products supposed, "sm" need not be given between classes of individuals. -/
theorem products_not_sim : ¬ ∀ V, QThm (sysWithin (V := V) .presupposed) (imp (QF.and LU LB) (SimGiven V)) := fun h =>
  Carried.not_given (Carried.holds_imp.mp (Carried.sound (h _)) (Carried.holds_and.mpr ⟨Carried.lu_holds, Carried.lb_holds⟩))
end WithoutRed
end PM

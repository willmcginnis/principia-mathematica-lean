import PM.WithoutRed.BlockMoves
import PM.WithoutRed.Presupposed
/-!
  A structure for the systems whose predicative functions of individuals, and of classes and relations of individuals, are within the words of page 57 of the Introduction: the third reading of "predicative"
  (docs/REDUCIBILITY_MAP_RELATIONS.md), in a calculus with functions of one and two arguments. PM/WithoutRed/SimilarNotGiven.lean shows with it that "sm" need not be given between classes of individuals.

  Comprehension. `OnPage57 S`: the system S has neither ✱12·1 nor ✱12·11, and grants, as a predicative function of one or two arguments that are individuals, or classes or relations of individuals given by predicative
  functions, only formulas whose apparent variables are individuals and what the arguments presuppose (`Within .presupposed`). So a function of classes and individuals has no apparent relation. Of other functions nothing is said.

  The structure. The individuals are in blocks 0, 1, 2, …, each of which has three rows, a, d and f (PM/WithoutRed/BlockMoves.lean). A predicative function of one or two arguments of these three types keeps its value when, from
  some degree n on, each block is moved, those with a number below n by a small move of degree n (`Inv1`, `Inv2`); a class or a relation is moved with its terms. If no argument is a relation, and one is a class, it keeps its
  value besides when a block with a number from n on is shifted by h (`HInv2`), which is no move. Every other type has all functions.

  That this is so of every formula granted is `firm`, for the moves and for the shift. For the moves: a class that is moved is again a class of the structure, by `conj`. For the shift: a class that is shifted is moved too, by
  another map (`one_class`); and in φ!(α, R), where R is a constant, α alone varies, so that the same map does for φ!(α, R). In a function F!(α, β, R) of three arguments, with R constant, two would vary, and the argument would fail
  (PM/WithoutRed/ThreePlaces.lean).
-/
namespace PM
namespace WithoutRed
open QF
/-- The system grants, in functions of what is of order 1 at most, no more than page 57 has. -/
structure OnPage57 {V : Ty → Type} (S : Sys V) : Prop where
  red : S.red = false
  one : S.compr = true → ∀ {a : Ty}, a.ord ≤ 1 → ∀ ψ : V a → QF V, S.style.adm1 0 ψ → Within .presupposed ψ
  two : S.compr = true → ∀ {a b : Ty}, a.ord ≤ 1 → b.ord ≤ 1 → ∀ ψ : V a → V b → QF V, S.style.adm2 0 ψ → Within2 .presupposed ψ
theorem onPage57_within {V : Ty → Type} : OnPage57 (sysWithin (V := V) .presupposed) := ⟨rfl, fun _ _ _ _ h => h.2, fun _ _ _ _ _ _ h => h.2⟩
namespace Blocks
abbrev Pt : Type := Nat × W
/-! ## Maps of all individuals -/
-- No injectivity lemmas are generated for the structures here: none is used.
set_option genInjectivity false in
structure Act where
  to : Pt → Pt
  of : Pt → Pt
  to_of : ∀ x, to (of x) = x
  of_to : ∀ x, of (to x) = x
/-- each block moved -/
def mv (u : Nat → Mv) : Act := ⟨fun x => (x.1, (u x.1).to x.2), fun x => (x.1, (u x.1).of x.2), fun x => congrArg (Prod.mk x.1) ((u x.1).to_of x.2), fun x => congrArg (Prod.mk x.1) ((u x.1).of_to x.2)⟩
/-- the block l moved by g -/
def only (l : Nat) (g : Mv) (l' : Nat) : Mv := if l' = l then g else .one
/-- the block l shifted by h -/
def shTo (l : Nat) (x : Pt) : Pt := if x.1 = l then (x.1, hTo x.2) else x
def shOf (l : Nat) (x : Pt) : Pt := if x.1 = l then (x.1, hOf x.2) else x
theorem sh_in {l : Nat} {x : Pt} (h : x.1 = l) : shTo l x = (x.1, hTo x.2) := ite_eq_left h
theorem sh_out {l : Nat} {x : Pt} (h : x.1 ≠ l) : shTo l x = x := ite_eq_right h
theorem shOf_in {l : Nat} {x : Pt} (h : x.1 = l) : shOf l x = (x.1, hOf x.2) := ite_eq_left h
theorem shOf_out {l : Nat} {x : Pt} (h : x.1 ≠ l) : shOf l x = x := ite_eq_right h
def sh (l : Nat) : Act where
  to := shTo l
  of := shOf l
  to_of x := if h : x.1 = l then (congrArg (shTo l) (shOf_in h)).trans ((sh_in (x := (x.1, hOf x.2)) h).trans (congrArg (Prod.mk x.1) (h_to_of x.2))) else (congrArg (shTo l) (shOf_out h)).trans (sh_out h)
  of_to x := if h : x.1 = l then (congrArg (shOf l) (sh_in h)).trans ((shOf_in (x := (x.1, hTo x.2)) h).trans (congrArg (Prod.mk x.1) (h_of_to x.2))) else (congrArg (shOf l) (sh_out h)).trans (shOf_out h)
/-- a move of degree n -/
def Deg (n : Nat) (u : Nat → Mv) : Prop := ∀ l, l < n → Small n (u l)
theorem Deg.less {m n : Nat} (h : n ≤ m) {u : Nat → Mv} (d : Deg m u) : Deg n u := fun l hl => (d l (Nat.lt_of_lt_of_le hl h)).less h
theorem only_deg {l n : Nat} (h : n ≤ l) (g : Mv) : Deg n (only l g) := fun l' hl =>
  Eq.subst (motive := Small n) (ite_eq_right (fun e : l' = l => Nat.not_lt_of_le h (e ▸ hl)) : only l g l' = .one).symm (Small.one n)
theorem only_in {l : Nat} {g : Mv} {x : Pt} (h : x.1 = l) : (mv (only l g)).to x = (x.1, g.to x.2) := congrArg (fun k : Mv => (x.1, k.to x.2)) (ite_eq_left h)
theorem only_out {l : Nat} {g : Mv} {x : Pt} (h : x.1 ≠ l) : (mv (only l g)).to x = x := congrArg (fun k : Mv => (x.1, k.to x.2)) (ite_eq_right h : only l g x.1 = .one)
theorem onlyOf_in {l : Nat} {g : Mv} {x : Pt} (h : x.1 = l) : (mv (only l g)).of x = (x.1, g.of x.2) := congrArg (fun k : Mv => (x.1, k.of x.2)) (ite_eq_left h)
theorem onlyOf_out {l : Nat} {g : Mv} {x : Pt} (h : x.1 ≠ l) : (mv (only l g)).of x = x := congrArg (fun k : Mv => (x.1, k.of x.2)) (ite_eq_right h : only l g x.1 = .one)

/-! ## The structure -/
def isCls : Ty → Bool
  | .ind => false
  | .fn1 a k => isInd a && Nat.beq k 0
  | .fn2 _ _ _ => false
/-- an individual or a class -/
def low : Ty → Bool
  | .ind => true
  | .fn1 a k => isInd a && Nat.beq k 0
  | .fn2 _ _ _ => false
/-- an individual, a class or a relation -/
def good : Ty → Bool
  | .ind => true
  | .fn1 a k => isInd a && Nat.beq k 0
  | .fn2 a b k => isInd a && (isInd b && Nat.beq k 0)
set_option genInjectivity false in
/-- The values of a type, and which a map of the individuals takes to which. -/
structure Dom where
  T : Type
  rel : Act → T → T → Prop
/-- the same truth value -/
abbrev Alike (p q : Prop) : Prop := ¬¬ p ↔ ¬¬ q
def Inv1 (A : Dom) (f : A.T → Prop) : Prop := ¬¬ ∃ n, ∀ u, Deg n u → ∀ x y, A.rel (mv u) x y → Alike (f x) (f y)
def Inv2 (A B : Dom) (f : A.T → B.T → Prop) : Prop := ¬¬ ∃ n, ∀ u, Deg n u → ∀ x x' y y', A.rel (mv u) x x' → B.rel (mv u) y y' → Alike (f x y) (f x' y')
def HInv2 (A B : Dom) (f : A.T → B.T → Prop) : Prop := ¬¬ ∃ n, ∀ l, n ≤ l → ∀ x x' y y', A.rel (sh l) x x' → B.rel (sh l) y y' → Alike (f x y) (f x' y')
def Ok1 (a : Ty) (A : Dom) (f : A.T → Prop) : Prop := good a = true → Inv1 A f
def Ok2 (a b : Ty) (A B : Dom) (f : A.T → B.T → Prop) : Prop := (good a = true → good b = true → Inv2 A B f) ∧ (low a = true → low b = true → (isCls a || isCls b) = true → HInv2 A B f)
def dom : Ty → Dom
  | .ind => ⟨Pt, fun u x y => u.to x = y⟩
  | .fn1 a k => ⟨{ f : (dom a).T → Prop // k = 0 → Ok1 a (dom a) f }, fun u f g => ∀ x y, (dom a).rel u x y → Alike (f.1 x) (g.1 y)⟩
  | .fn2 a b k => ⟨{ f : (dom a).T → (dom b).T → Prop // k = 0 → Ok2 a b (dom a) (dom b) f }, fun u f g => ∀ x x' y y', (dom a).rel u x x' → (dom b).rel u y y' → Alike (f.1 x y) (g.1 x' y')⟩
def struct : PStruct where
  den τ := (dom τ).T
  ap1 {a k} f x := Subtype.val (p := fun f : (dom a).T → Prop => k = 0 → Ok1 a (dom a) f) f x
  ap2 {a b k} f x y := Subtype.val (p := fun f : (dom a).T → (dom b).T → Prop => k = 0 → Ok2 a b (dom a) (dom b) f) f x y
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
abbrev Cl : Type := den (Ty.pred1 .ind)
abbrev Rl : Type := den (Ty.pred2 .ind .ind)
theorem prop1 {a : Ty} (f : den (Ty.pred1 a)) (h : good a = true) : Inv1 (dom a) (struct.ap1 f) := Subtype.property (p := fun f : (dom a).T → Prop => 0 = 0 → Ok1 a (dom a) f) f rfl h
theorem prop2 {a b : Ty} (f : den (Ty.pred2 a b)) : Ok2 a b (dom a) (dom b) (struct.ap2 f) := Subtype.property (p := fun f : (dom a).T → (dom b).T → Prop => 0 = 0 → Ok2 a b (dom a) (dom b) f) f rfl

/-! ## The types -/
theorem low_good : {a : Ty} → low a = true → good a = true
  | .ind, _ => rfl
  | .fn1 .ind 0, _ => rfl
  | .fn1 .ind (_ + 1), h => nomatch h
  | .fn1 (.fn1 _ _) _, h => nomatch h
  | .fn1 (.fn2 _ _ _) _, h => nomatch h
  | .fn2 _ _ _, h => nomatch h
theorem good_fn1 : {a : Ty} → {k : Nat} → good (.fn1 a k) = true → a = .ind ∧ k = 0
  | .ind, 0, _ => ⟨rfl, rfl⟩
  | .ind, _ + 1, h => nomatch h
  | .fn1 _ _, _, h => nomatch h
  | .fn2 _ _ _, _, h => nomatch h
theorem good_fn2 : {a b : Ty} → {k : Nat} → good (.fn2 a b k) = true → a = .ind ∧ b = .ind ∧ k = 0
  | .ind, .ind, 0, _ => ⟨rfl, rfl, rfl⟩
  | .ind, .ind, _ + 1, h => nomatch h
  | .ind, .fn1 _ _, _, h => nomatch h
  | .ind, .fn2 _ _ _, _, h => nomatch h
  | .fn1 _ _, _, _, h => nomatch h
  | .fn2 _ _ _, _, _, h => nomatch h
theorem good_of_ord : {a : Ty} → a.ord ≤ 1 → good a = true
  | .ind, _ => rfl
  | .fn1 a k, h => by
    have e := zero_of_ord h
    subst e
    have e := ind_of_ord (Nat.le_of_succ_le_succ h : a.ord ≤ 0)
    subst e
    rfl
  | .fn2 a b k, h => by
    have e := zero_of_ord h
    subst e
    have m : max a.ord b.ord ≤ 0 := Nat.le_of_succ_le_succ h
    have e := ind_of_ord (Nat.le_trans (le_max_left' _ _) m)
    subst e
    have e := ind_of_ord (Nat.le_trans (le_max_right' _ _) m)
    subst e
    rfl
theorem ord_of_good : {a : Ty} → good a = true → a.ord ≤ 1
  | .ind, _ => Nat.zero_le _
  | .fn1 .ind 0, _ => Nat.le_refl _
  | .fn2 .ind .ind 0, _ => Nat.le_refl _
theorem low_or {a : Ty} (h : good a = true) : low a = true ∨ a = Ty.pred2 .ind .ind := match a, h with
  | .ind, _ => .inl rfl
  | .fn1 .ind 0, _ => .inl rfl
  | .fn2 .ind .ind 0, _ => .inr rfl

/-! ## Moving classes and relations -/
theorem alike_eq {T : Type} (f : T → Prop) {x y : T} (h : x = y) : Alike (f x) (f y) := h ▸ Iff.rfl
theorem Act.of_eq (u : Act) {x y : Pt} (h : u.to x = y) : u.of y = x := (congrArg u.of h.symm).trans (u.of_to x)
theorem conj_all (u : Nat → Mv) (n : Nat) : ∃ m, ∀ v, Deg m v → Deg n fun l => (((u l).inv).comp (v l)).comp (u l) :=
  have h : ∀ N, ∃ m, ∀ v : Nat → Mv, (∀ l, l < N → Small m (v l)) → ∀ l, l < N → Small n ((((u l).inv).comp (v l)).comp (u l)) := fun N => by
    induction N with
    | zero => exact ⟨0, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ N ih =>
      have ⟨m, ih⟩ := ih
      have ⟨m', h⟩ := conj (u N).inv n
      exact ⟨m + m', fun v hv l hl => match Nat.lt_or_ge l N with
        | .inl k => ih v (fun l' hl' => (hv l' (Nat.lt_succ_of_lt hl')).less (Nat.le_add_right _ _)) l k
        | .inr k => (Nat.le_antisymm (Nat.le_of_lt_succ hl) k) ▸ h (v l) ((hv l hl).less (Nat.le_add_left _ _))⟩
  have ⟨m, h⟩ := h n
  ⟨n + m, fun v hv => h v fun l hl => (hv l (Nat.lt_of_lt_of_le hl (Nat.le_add_right _ _))).less (Nat.le_add_left _ _)⟩
/-- the map u⁻¹ v u, where u⁻¹ x is moved to -/
theorem conj_at (u v : Nat → Mv) (x : Pt) : (mv fun l => (((u l).inv).comp (v l)).comp (u l)).to ((mv u).of x) = (mv u).of ((mv v).to x) :=
  congrArg (Prod.mk x.1) (congrArg (fun w => (u x.1).of ((v x.1).to w)) ((u x.1).to_of x.2))
/-- a class moved is one of the structure -/
theorem moved1 (c : Cl) (u : Nat → Mv) : Inv1 (dom .ind) fun x : Pt => struct.ap1 (a := .ind) c ((mv u).of x) := fun q => prop1 (a := .ind) c rfl fun ⟨n, h⟩ =>
  have ⟨m, k⟩ := conj_all u n
  q ⟨m, fun v hv x _ e => (h _ (k v hv) _ _ rfl).trans (alike_eq (struct.ap1 (a := .ind) c) ((conj_at u v x).trans (congrArg (mv u).of e)))⟩
theorem moved2 (r : Rl) (u : Nat → Mv) : Inv2 (dom .ind) (dom .ind) fun x y : Pt => struct.ap2 (a := .ind) (b := .ind) r ((mv u).of x) ((mv u).of y) := fun q => (prop2 (a := .ind) (b := .ind) r).1 rfl rfl fun ⟨n, h⟩ =>
  have ⟨m, k⟩ := conj_all u n
  q ⟨m, fun v hv x x' y _ e e' => (h _ (k v hv) _ _ _ _ rfl rfl).trans ((alike_eq (fun z : Pt => struct.ap2 (a := .ind) (b := .ind) r z _) ((conj_at u v x).trans (congrArg (mv u).of e))).trans
    (alike_eq (fun z : Pt => struct.ap2 (a := .ind) (b := .ind) r ((mv u).of x') z) ((conj_at u v y).trans (congrArg (mv u).of e'))))⟩
/-- How a map takes one class to another, and one relation to another -/
theorem rel_cls {u : Act} {c c' : Cl} (h : ∀ y : Pt, Alike (struct.ap1 (a := .ind) c (u.of y)) (struct.ap1 (a := .ind) c' y)) : (dom (Ty.pred1 .ind)).rel u c c' :=
  fun _ y e => (alike_eq (struct.ap1 (a := .ind) c) (u.of_eq e).symm).trans (h y)
theorem of_rel_cls {u : Act} {c c' : Cl} (h : (dom (Ty.pred1 .ind)).rel u c c') (y : Pt) : Alike (struct.ap1 (a := .ind) c (u.of y)) (struct.ap1 (a := .ind) c' y) := h _ _ (u.to_of y)
theorem rel_rel {u : Act} {r r' : Rl} (h : ∀ x y : Pt, Alike (struct.ap2 (a := .ind) (b := .ind) r (u.of x) (u.of y)) (struct.ap2 (a := .ind) (b := .ind) r' x y)) : (dom (Ty.pred2 .ind .ind)).rel u r r' :=
  fun _ x' _ y' e e' => ((alike_eq (fun z : Pt => struct.ap2 (a := .ind) (b := .ind) r z _) (u.of_eq e).symm).trans (alike_eq (fun z : Pt => struct.ap2 (a := .ind) (b := .ind) r (u.of x') z) (u.of_eq e').symm)).trans (h x' y')
/-- what a map takes to it, and what it takes it to: for the moves -/
theorem total (u : Nat → Mv) : {a : Ty} → good a = true → ∀ x : den a, ∃ y, (dom a).rel (mv u) x y
  | .ind, _, x => ⟨(mv u).to x, rfl⟩
  | .fn1 .ind 0, _, c => ⟨⟨fun x => struct.ap1 (a := .ind) c ((mv u).of x), fun _ _ => moved1 c u⟩, rel_cls (u := mv u) fun _ => Iff.rfl⟩
  | .fn2 .ind .ind 0, _, r => ⟨⟨fun x y => struct.ap2 (a := .ind) (b := .ind) r ((mv u).of x) ((mv u).of y), fun _ => ⟨fun _ _ => moved2 r u, fun _ _ h => nomatch h⟩⟩, rel_rel (u := mv u) fun _ _ => Iff.rfl⟩
theorem onto (u : Nat → Mv) : {a : Ty} → good a = true → ∀ y : den a, ∃ x, (dom a).rel (mv u) x y
  | .ind, _, y => ⟨(mv u).of y, (mv u).to_of y⟩
  | .fn1 .ind 0, _, c => ⟨⟨fun x => struct.ap1 (a := .ind) c ((mv fun l => (u l).inv).of x), fun _ _ => moved1 c _⟩,
      rel_cls (u := mv u) fun y => alike_eq (struct.ap1 (a := .ind) c) ((mv u).to_of y)⟩
  | .fn2 .ind .ind 0, _, r => ⟨⟨fun x y => struct.ap2 (a := .ind) (b := .ind) r ((mv fun l => (u l).inv).of x) ((mv fun l => (u l).inv).of y), fun _ => ⟨fun _ _ => moved2 r _, fun _ _ h => nomatch h⟩⟩,
      rel_rel (u := mv u) fun x y => (alike_eq (fun z : Pt => struct.ap2 (a := .ind) (b := .ind) r z _) ((mv u).to_of x)).trans (alike_eq (fun z : Pt => struct.ap2 (a := .ind) (b := .ind) r x z) ((mv u).to_of y))⟩
/-- From some degree on, a thing of these types is taken to itself. -/
theorem self : {a : Ty} → good a = true → ∀ x : den a, ¬¬ ∃ n, ∀ u, Deg n u → (dom a).rel (mv u) x x
  | .ind, _, x => fun q => q ⟨x.1 + 1 + (num x.2 + 1), fun _ hu =>
      congrArg (Prod.mk x.1) ((hu x.1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))).stays x.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _)))⟩
  | .fn1 .ind 0, _, c => prop1 (a := .ind) c rfl
  | .fn2 .ind .ind 0, _, r => (prop2 (a := .ind) (b := .ind) r).1 rfl rfl

/-! ## Shifting -/
theorem late {c : Cl} {l : Nat} : ¬¬ ∃ N, Late N fun w => ¬¬ struct.ap1 (a := .ind) c (l, w) := fun q => prop1 (a := .ind) c rfl fun ⟨n, h⟩ =>
  have one (k : Nat) (hk : n ≤ k) (w w' : W) (e : (swap k n).to w = w') : Alike (struct.ap1 (a := .ind) c (l, w)) (struct.ap1 (a := .ind) c (l, w')) :=
    h (fun _ => swap k n) (fun _ _ => swap_small hk (Nat.le_refl n)) (l, w) (l, w') (congrArg (Prod.mk l) e)
  q ⟨n, fun k hk => ⟨one k hk _ _ (congrArg W.a (sw_p k n)), one k hk _ _ (congrArg W.d (sw_p k n)), one k hk _ _ (congrArg W.f (sw_p k n))⟩⟩
/-- a class shifted is a class moved -/
theorem shifted_as {c : Cl} {l : Nat} : ¬¬ ∃ g : Mv, ∀ x : Pt, Alike (struct.ap1 (a := .ind) c ((mv (only l g)).of x)) (struct.ap1 (a := .ind) c ((sh l).of x)) := fun q =>
  late (c := c) (l := l) fun ⟨N, h⟩ => one_class N _ h fun ⟨g, h⟩ => q ⟨g, fun x =>
    if e : x.1 = l then (alike_eq (struct.ap1 (a := .ind) c) ((onlyOf_in e).trans (congrArg (fun k => (k, g.of x.2)) e))).trans ((h x.2).trans (alike_eq (struct.ap1 (a := .ind) c) ((shOf_in e).trans (congrArg (fun k => (k, hOf x.2)) e)).symm))
    else alike_eq (struct.ap1 (a := .ind) c) ((onlyOf_out e).trans (shOf_out e).symm)⟩
theorem shifted_as' {c : Cl} {l : Nat} : ¬¬ ∃ g : Mv, ∀ x : Pt, Alike (struct.ap1 (a := .ind) c ((mv (only l g)).of x)) (struct.ap1 (a := .ind) c ((sh l).to x)) := fun q =>
  late (c := c) (l := l) fun ⟨N, h⟩ => one_class' N _ h fun ⟨g, h⟩ => q ⟨g, fun x =>
    if e : x.1 = l then (alike_eq (struct.ap1 (a := .ind) c) ((onlyOf_in e).trans (congrArg (fun k => (k, g.of x.2)) e))).trans ((h x.2).trans (alike_eq (struct.ap1 (a := .ind) c) ((sh_in e).trans (congrArg (fun k => (k, hTo x.2)) e)).symm))
    else alike_eq (struct.ap1 (a := .ind) c) ((onlyOf_out e).trans (sh_out e).symm)⟩
theorem inv1_alike {f g : Pt → Prop} (h : ∀ x, Alike (f x) (g x)) (i : Inv1 (dom .ind) f) : Inv1 (dom .ind) g := fun q => i fun ⟨n, i⟩ => q ⟨n, fun u hu x y e => (h x).symm.trans ((i u hu x y e).trans (h y))⟩
theorem total_sh (l : Nat) : {a : Ty} → low a = true → ∀ x : den a, ∃ y, (dom a).rel (sh l) x y
  | .ind, _, x => ⟨(sh l).to x, rfl⟩
  | .fn1 .ind 0, _, c => ⟨⟨fun x => struct.ap1 (a := .ind) c ((sh l).of x), fun _ _ q => shifted_as (c := c) (l := l) fun ⟨g, h⟩ => inv1_alike h (moved1 c (only l g)) q⟩, rel_cls (u := sh l) fun _ => Iff.rfl⟩
theorem onto_sh (l : Nat) : {a : Ty} → low a = true → ∀ y : den a, ∃ x, (dom a).rel (sh l) x y
  | .ind, _, y => ⟨(sh l).of y, (sh l).to_of y⟩
  | .fn1 .ind 0, _, c => ⟨⟨fun x => struct.ap1 (a := .ind) c ((sh l).to x), fun _ _ q => shifted_as' (c := c) (l := l) fun ⟨g, h⟩ => inv1_alike h (moved1 c (only l g)) q⟩,
      rel_cls (u := sh l) fun y => alike_eq (struct.ap1 (a := .ind) c) ((sh l).to_of y)⟩
/-- on two individuals h is a move -/
theorem on_two (l : Nat) (x y : Pt) : ∃ g : Mv, (mv (only l g)).to x = (sh l).to x ∧ (mv (only l g)).to y = (sh l).to y :=
  have ⟨g, h, h'⟩ := two_points x.2 y.2
  have at_ (z : Pt) (h : g.to z.2 = hTo z.2) : (mv (only l g)).to z = (sh l).to z := if e : z.1 = l then (only_in e).trans ((congrArg (Prod.mk z.1) h).trans (sh_in e).symm) else (only_out e).trans (sh_out e).symm
  ⟨g, at_ x h, at_ y h'⟩
/-- on one thing it is -/
theorem on_one (l : Nat) : {a : Ty} → low a = true → ∀ {x y : den a}, (dom a).rel (sh l) x y → ¬¬ ∃ g : Mv, (dom a).rel (mv (only l g)) x y
  | .ind, _, x, _, e => fun q => have ⟨g, h, _⟩ := on_two l x x; q ⟨g, h.trans e⟩
  | .fn1 .ind 0, _, c, _, e => fun q => shifted_as (c := c) (l := l) fun ⟨g, h⟩ => q ⟨g, rel_cls (u := mv (only l g)) fun y => (h y).trans (of_rel_cls (u := sh l) e y)⟩
theorem self_sh : {a : Ty} → low a = true → ∀ x : den a, ¬¬ ∃ n, ∀ l, n ≤ l → (dom a).rel (sh l) x x
  | .ind, _, x => fun q => q ⟨x.1 + 1, fun _ hl => sh_out fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (e ▸ Nat.lt_succ_self _) hl)⟩
  | .fn1 .ind 0, _, c => fun q => prop1 (a := .ind) c rfl fun ⟨n, h⟩ => q ⟨n, fun l hl x _ e => have ⟨g, k, _⟩ := on_two l x x; h _ (only_deg hl g) _ _ (k.trans e)⟩

/-! ## The formulas granted -/
set_option genInjectivity false in
/-- What is needed of a family of maps, F n being those of degree n, for the types G. -/
structure Family (F : Nat → Act → Prop) (G : Ty → Bool) : Prop where
  good : ∀ {a : Ty}, G a = true → good a = true
  ind : G .ind = true
  less : ∀ {m n : Nat} {u : Act}, n ≤ m → F m u → F n u
  total : ∀ {n : Nat} {u : Act}, F n u → ∀ {a : Ty}, G a = true → ∀ x : den a, ∃ y, (dom a).rel u x y
  onto : ∀ {n : Nat} {u : Act}, F n u → ∀ {a : Ty}, G a = true → ∀ y : den a, ∃ x, (dom a).rel u x y
  self : ∀ {a : Ty}, G a = true → ∀ x : den a, ¬¬ ∃ n, ∀ u, F n u → (dom a).rel u x x
  ap1 : ∀ {a : Ty}, G a = true → ∀ f : den (Ty.pred1 a), ¬¬ ∃ n, ∀ u, F n u → ∀ x y, (dom a).rel u x y → Alike (struct.ap1 f x) (struct.ap1 f y)
  left : ∀ {a b : Ty}, G a = true → Blocks.good b = true → ∀ (f : den (Ty.pred2 a b)) (z : den b), ¬¬ ∃ n, ∀ u, F n u → ∀ x y, (dom a).rel u x y → Alike (struct.ap2 f x z) (struct.ap2 f y z)
  right : ∀ {a b : Ty}, Blocks.good a = true → G b = true → ∀ (f : den (Ty.pred2 a b)) (z : den a), ¬¬ ∃ n, ∀ u, F n u → ∀ x y, (dom b).rel u x y → Alike (struct.ap2 f z x) (struct.ap2 f z y)
  ap2 : ∀ {a b : Ty}, G a = true → G b = true → ∀ f : den (Ty.pred2 a b), ¬¬ ∃ n, ∀ u, F n u → ∀ x x' y y', (dom a).rel u x x' → (dom b).rel u y y' → Alike (struct.ap2 f x y) (struct.ap2 f x' y')
def Moves (n : Nat) (a : Act) : Prop := ∃ u, Deg n u ∧ a = mv u
def Shifts (n : Nat) (a : Act) : Prop := ∃ l, n ≤ l ∧ a = sh l
theorem moves : Family Moves good where
  good h := h
  ind := rfl
  less h := fun ⟨u, d, e⟩ => ⟨u, d.less h, e⟩
  total {_ _} h {_} ha x := have ⟨u, _, e⟩ := h; e ▸ total u ha x
  onto {_ _} h {_} ha x := have ⟨u, _, e⟩ := h; e ▸ onto u ha x
  self ha x := fun q => self ha x fun ⟨n, h⟩ => q ⟨n, fun _ ⟨u, d, e⟩ => e ▸ h u d⟩
  ap1 ha f := fun q => prop1 f ha fun ⟨n, h⟩ => q ⟨n, fun _ ⟨u, d, e⟩ => e ▸ h u d⟩
  left ha hb f z := fun q => (prop2 f).1 ha hb fun ⟨n, h⟩ => self hb z fun ⟨m, k⟩ => q ⟨n + m, fun _ ⟨u, d, e⟩ => e ▸ fun x y r => h u (d.less (Nat.le_add_right _ _)) x y z z r (k u (d.less (Nat.le_add_left _ _)))⟩
  right ha hb f z := fun q => (prop2 f).1 ha hb fun ⟨n, h⟩ => self ha z fun ⟨m, k⟩ => q ⟨n + m, fun _ ⟨u, d, e⟩ => e ▸ fun x y r => h u (d.less (Nat.le_add_right _ _)) z z x y (k u (d.less (Nat.le_add_left _ _))) r⟩
  ap2 ha hb f := fun q => (prop2 f).1 ha hb fun ⟨n, h⟩ => q ⟨n, fun _ ⟨u, d, e⟩ => e ▸ h u d⟩
theorem alike_stable {p q : Prop} (h : ¬¬ Alike p q) : Alike p q := ⟨fun k n => h fun h => h.mp k n, fun k n => h fun h => h.mpr k n⟩
theorem cls_or {a : Ty} (h : low a = true) : a = .ind ∨ isCls a = true := match a, h with
  | .ind, _ => .inl rfl
  | .fn1 .ind 0, _ => .inr rfl
theorem or_l {p q : Bool} (h : p = true) : (p || q) = true := match p, h with
  | true, _ => rfl
theorem or_r {p q : Bool} (h : q = true) : (p || q) = true := match p, h with
  | true, _ => rfl
  | false, h => h
theorem shifts2 {a b : Ty} (ha : low a = true) (hb : low b = true) (f : den (Ty.pred2 a b)) : ¬¬ ∃ n, ∀ u, Shifts n u → ∀ x x' y y', (dom a).rel u x x' → (dom b).rel u y y' → Alike (struct.ap2 f x y) (struct.ap2 f x' y') :=
  have by_ (c : (isCls a || isCls b) = true) : ¬¬ ∃ n, ∀ u, Shifts n u → ∀ x x' y y', (dom a).rel u x x' → (dom b).rel u y y' → Alike (struct.ap2 f x y) (struct.ap2 f x' y') :=
    fun q => (prop2 f).2 ha hb c fun ⟨n, h⟩ => q ⟨n, fun _ ⟨l, hl, e⟩ => e ▸ h l hl⟩
  match cls_or ha, cls_or hb with
  | .inr h, _ => by_ (or_l h)
  | _, .inr h => by_ (or_r h)
  | .inl h, .inl h' => by
    subst h h'
    exact fun q => (prop2 f).1 rfl rfl fun ⟨n, h⟩ => q ⟨n, fun _ ⟨l, hl, e⟩ => e ▸ fun x x' y y' r r' =>
      have ⟨g, k, k'⟩ := on_two l x y
      h _ (only_deg hl g) x x' y y' (k.trans r) (k'.trans r')⟩
theorem shifts : Family Shifts low where
  good h := low_good h
  ind := rfl
  less h := fun ⟨l, d, e⟩ => ⟨l, Nat.le_trans h d, e⟩
  total {_ _} h {_} ha x := have ⟨l, _, e⟩ := h; e ▸ total_sh l ha x
  onto {_ _} h {_} ha x := have ⟨l, _, e⟩ := h; e ▸ onto_sh l ha x
  self ha x := fun q => self_sh ha x fun ⟨n, h⟩ => q ⟨n, fun _ ⟨l, d, e⟩ => e ▸ h l d⟩
  ap1 ha f := fun q => prop1 f (low_good ha) fun ⟨n, h⟩ => q ⟨n, fun _ ⟨l, hl, e⟩ => e ▸ fun x y r => alike_stable fun c => on_one l ha r fun ⟨g, k⟩ => c (h _ (only_deg hl g) x y k)⟩
  left {a b} ha hb f z := match low_or hb with
    | .inl hb => fun q => shifts2 ha hb f fun ⟨n, h⟩ => self_sh hb z fun ⟨m, k⟩ => q ⟨n + m, fun _ ⟨l, hl, e⟩ => e ▸ fun x y r =>
        h _ ⟨l, Nat.le_trans (Nat.le_add_right _ _) hl, rfl⟩ x y z z r (k l (Nat.le_trans (Nat.le_add_left _ _) hl))⟩
    -- z is a relation: x alone is shifted, and what takes it there is a move, which leaves z as it is
    | .inr e' => by
      subst e'
      exact fun q => (prop2 f).1 (low_good ha) rfl fun ⟨n, h⟩ => self (a := Ty.pred2 .ind .ind) rfl z fun ⟨m, k⟩ => q ⟨n + m, fun _ ⟨l, hl, e⟩ => e ▸ fun x y r => alike_stable fun c => on_one l ha r fun ⟨g, r⟩ =>
        c (h _ (only_deg (Nat.le_trans (Nat.le_add_right _ _) hl) g) x y z z r (k _ (only_deg (Nat.le_trans (Nat.le_add_left _ _) hl) g)))⟩
  right {a b} ha hb f z := match low_or ha with
    | .inl ha => fun q => shifts2 ha hb f fun ⟨n, h⟩ => self_sh ha z fun ⟨m, k⟩ => q ⟨n + m, fun _ ⟨l, hl, e⟩ => e ▸ fun x y r =>
        h _ ⟨l, Nat.le_trans (Nat.le_add_right _ _) hl, rfl⟩ z z x y (k l (Nat.le_trans (Nat.le_add_left _ _) hl)) r⟩
    | .inr e' => by
      subst e'
      exact fun q => (prop2 f).1 rfl (low_good hb) fun ⟨n, h⟩ => self (a := Ty.pred2 .ind .ind) rfl z fun ⟨m, k⟩ => q ⟨n + m, fun _ ⟨l, hl, e⟩ => e ▸ fun x y r => alike_stable fun c => on_one l hb r fun ⟨g, r⟩ =>
        c (h _ (only_deg (Nat.le_trans (Nat.le_add_right _ _) hl) g) z z x y (k _ (only_deg (Nat.le_trans (Nat.le_add_left _ _) hl) g)) r)⟩
  ap2 ha hb f := shifts2 ha hb f
/-- places for values, one for one -/
def erel (u : Act) : {Γ : List Ty} → Env den Γ → Env den Γ → Prop
  | [], _, _ => True
  | τ :: _, v, w => (dom τ).rel u v.1 w.1 ∧ erel u v.2 w.2
theorem erel_get {u : Act} : {Γ : List Ty} → {a : Ty} → (i : Place Γ a) → {v w : Env den Γ} → erel u v w → (dom a).rel u (i.get v) (i.get w)
  | _, _, .z, _, _, h => h.1
  | _, _, .s i, _, _, h => erel_get i h.2
def allG (G : Ty → Bool) : List Ty → Prop
  | [] => True
  | τ :: Γ => G τ = true ∧ allG G Γ
theorem allG_get {G : Ty → Bool} : {Γ : List Ty} → {a : Ty} → Place Γ a → allG G Γ → G a = true
  | _, _, .z, h => h.1
  | _, _, .s i, h => allG_get i h.2
section
variable {F : Nat → Act → Prop} {G : Ty → Bool} (φ : Family F G)
include φ
/-- a term: a place, or a constant, which is taken to itself -/
theorem term_rel {Γ : List Ty} {a : Ty} (ha : G a = true) : (t : Term den Γ a) → ¬¬ ∃ n, ∀ u, F n u → ∀ v w : Env den Γ, erel u v w → (dom a).rel u (t.get v) (t.get w)
  | .place i => fun q => q ⟨0, fun _ _ _ _ h => erel_get i h⟩
  | .var x => fun q => φ.self ha x fun ⟨n, h⟩ => q ⟨n, fun u hu _ _ _ => h u hu⟩
theorem firm_app1 {Γ : List Ty} (hΓ : allG G Γ) {a : Ty} {k : Nat} (f : Term den Γ (.fn1 a k)) (x : Term den Γ a) (h : ¬ x.IsPlace ∨ k = 0) :
    ¬¬ ∃ n, ∀ u, F n u → ∀ v w : Env den Γ, erel u v w → Alike (struct.ap1 (f.get v) (x.get v)) (struct.ap1 (f.get w) (x.get w)) :=
  match f, x with
  | .var _, .var _ => fun q => q ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | .var f, .place i => by
    have e : k = 0 := h.elim (fun h => (h trivial).elim) id
    subst e
    exact fun q => φ.ap1 (allG_get i hΓ) f fun ⟨n, h⟩ => q ⟨n, fun u hu _ _ r => h u hu _ _ (erel_get i r)⟩
  | .place j, x => by
    have ⟨e, e'⟩ := good_fn1 (φ.good (allG_get j hΓ))
    subst e e'
    exact fun q => term_rel φ φ.ind x fun ⟨n, h⟩ => q ⟨n, fun u hu v w r => erel_get j r _ _ (h u hu v w r)⟩
theorem firm_app2 {Γ : List Ty} (hΓ : allG G Γ) {a b : Ty} {k : Nat} (o : (Ty.fn2 a b k).ord ≤ 2) (f : Term den Γ (.fn2 a b k)) (x : Term den Γ a) (y : Term den Γ b) (h : (¬ x.IsPlace ∧ ¬ y.IsPlace) ∨ k = 0) :
    ¬¬ ∃ n, ∀ u, F n u → ∀ v w : Env den Γ, erel u v w → Alike (struct.ap2 (f.get v) (x.get v) (y.get v)) (struct.ap2 (f.get w) (x.get w) (y.get w)) :=
  match f, x, y with
  | .var _, .var _, .var _ => fun q => q ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | .var f, .place i, .var z => by
    have e : k = 0 := h.elim (fun h => (h.1 trivial).elim) id
    subst e
    have hb : good b = true := good_of_ord (Nat.le_trans (le_max_right' a.ord b.ord) (Nat.le_of_succ_le_succ o))
    exact fun q => φ.left (allG_get i hΓ) hb f z fun ⟨n, h⟩ => q ⟨n, fun u hu _ _ r => h u hu _ _ (erel_get i r)⟩
  | .var f, .var z, .place i => by
    have e : k = 0 := h.elim (fun h => (h.2 trivial).elim) id
    subst e
    have ha : good a = true := good_of_ord (Nat.le_trans (le_max_left' a.ord b.ord) (Nat.le_of_succ_le_succ o))
    exact fun q => φ.right ha (allG_get i hΓ) f z fun ⟨n, h⟩ => q ⟨n, fun u hu _ _ r => h u hu _ _ (erel_get i r)⟩
  | .var f, .place i, .place j => by
    have e : k = 0 := h.elim (fun h => (h.1 trivial).elim) id
    subst e
    exact fun q => φ.ap2 (allG_get i hΓ) (allG_get j hΓ) f fun ⟨n, h⟩ => q ⟨n, fun u hu _ _ r => h u hu _ _ _ _ (erel_get i r) (erel_get j r)⟩
  | .place j, x, y => by
    have ⟨e, e', e''⟩ := good_fn2 (φ.good (allG_get j hΓ))
    subst e e' e''
    exact fun q => term_rel φ φ.ind x fun ⟨n, h⟩ => term_rel φ φ.ind y fun ⟨m, h'⟩ => q ⟨n + m, fun u hu v w r =>
      erel_get j r _ _ _ _ (h u (φ.less (Nat.le_add_right _ _) hu) v w r) (h' u (φ.less (Nat.le_add_left _ _) hu) v w r)⟩
/-- What the formulas granted say keeps its truth value under the maps of the family, from some degree on. -/
theorem firm {P : Ty → Bool} (hP : ∀ τ, P τ = true → G τ = true) {m : Nat} (hm : m ≤ 1) : {Γ : List Ty} → allG G Γ → (A : Frm den Γ) → A.Ok P m →
    ¬¬ ∃ n, ∀ u, F n u → ∀ v w : Env den Γ, erel u v w → (holds (A.den v) ↔ holds (A.den w))
  | _, _, .atom _ _, _ => fun q => q ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | _, hΓ, .app1 f x, h => firm_app1 φ hΓ f x h.2
  | _, hΓ, .app2 f x y, h => firm_app2 φ hΓ (Nat.le_trans h.1 (Nat.succ_le_succ hm)) f x y h.2
  | _, hΓ, .neg A, h => fun q => firm hP hm hΓ A h fun ⟨n, h⟩ => q ⟨n, fun u hu v w r => not_congr (h u hu v w r)⟩
  | _, hΓ, .or A B, o => fun q => firm hP hm hΓ A (And.left o) fun ⟨n, h⟩ => firm hP hm hΓ B (And.right o) fun ⟨m, k⟩ => q ⟨n + m, fun u hu v w r =>
      not_congr (and_congr (not_congr (h u (φ.less (Nat.le_add_right _ _) hu) v w r)) (not_congr (k u (φ.less (Nat.le_add_left _ _) hu) v w r)))⟩
  | _, hΓ, .all τ A, h => fun q => firm hP hm (Γ := τ :: _) ⟨hP τ h.1, hΓ⟩ A h.2 fun ⟨n, k⟩ => q ⟨n, fun u hu v w r =>
      ⟨fun a z => have ⟨x, hx⟩ := φ.onto hu (hP τ h.1) z; (k u hu (x, v) (z, w) ⟨hx, r⟩).mp (a x),
       fun a z => have ⟨x, hx⟩ := φ.total hu (hP τ h.1) z; (k u hu (z, v) (x, w) ⟨hx, r⟩).mpr (a x)⟩⟩
end
/-! ## The theorems of the systems within the bound are true there -/
theorem brings_good {a τ : Ty} (h : good a = true) (k : Apparent.presupposed.at_ a τ = true) : good τ = true := good_of_ord (Nat.le_trans (Apparent.ord _ k) (ord_of_good h))
theorem brings_low {a τ : Ty} (h : low a = true) (k : Apparent.presupposed.at_ a τ = true) : low τ = true := match low_or (brings_good (low_good h) k) with
  | .inl h => h
  | .inr e => by
    subst e
    exact match a, h, k with
      | .ind, _, k => absurd k (by decide)
      | .fn1 .ind 0, _, k => absurd k (by decide)
theorem holds_stable (p : QF den) : holds p ↔ ¬¬ holds p := ⟨fun h k => k h, struct.stable p⟩
theorem sound {S : Sys den} (hS : OnPage57 S) {p : QF den} (h : QThm S p) : holds p :=
  struct.sound hS.red
    (fun hc {a k} ψ hψ => ⟨⟨fun x => holds (ψ x), fun hk => by
      subst hk
      exact fun ha =>
        have ⟨A, ok, e⟩ := hS.one hc (ord_of_good ha) ψ hψ
        fun q => firm moves (fun _ => brings_good ha) (ord_of_good ha) (Γ := [a]) ⟨ha, trivial⟩ A ok fun ⟨n, h⟩ => q ⟨n, fun u hu x y r => not_congr (not_congr (e ▸ h (mv u) ⟨u, hu, rfl⟩ (x, ()) (y, ()) ⟨r, trivial⟩))⟩⟩,
      fun x => holds_stable (ψ x)⟩)
    (fun hc {a b k} ψ hψ => ⟨⟨fun x y => holds (ψ x y), fun hk => by
      subst hk
      have w {τ : Ty} (h : (Apparent.presupposed.at_ a τ || Apparent.presupposed.at_ b τ) = true) : Apparent.presupposed.at_ a τ = true ∨ Apparent.presupposed.at_ b τ = true := match p : Apparent.presupposed.at_ a τ, h with
        | true, _ => .inl rfl
        | false, h => .inr h
      exact ⟨fun ha hb =>
        have ⟨A, ok, e⟩ := hS.two hc (ord_of_good ha) (ord_of_good hb) ψ hψ
        fun q => firm moves (fun _ h => (w h).elim (brings_good ha) (brings_good hb)) (max_le' (ord_of_good ha) (ord_of_good hb)) (Γ := [a, b]) ⟨ha, hb, trivial⟩ A ok fun ⟨n, h⟩ =>
          q ⟨n, fun u hu x x' y y' r r' => not_congr (not_congr (e ▸ h (mv u) ⟨u, hu, rfl⟩ (x, y, ()) (x', y', ()) ⟨r, r', trivial⟩))⟩,
        fun ha hb _ =>
        have ⟨A, ok, e⟩ := hS.two hc (ord_of_good (low_good ha)) (ord_of_good (low_good hb)) ψ hψ
        fun q => firm shifts (fun _ h => (w h).elim (brings_low ha) (brings_low hb)) (max_le' (ord_of_good (low_good ha)) (ord_of_good (low_good hb))) (Γ := [a, b]) ⟨ha, hb, trivial⟩ A ok fun ⟨n, h⟩ =>
          q ⟨n, fun l hl x x' y y' r r' => not_congr (not_congr (e ▸ h (sh l) ⟨l, hl, rfl⟩ (x, y, ()) (x', y', ()) ⟨r, r', trivial⟩))⟩⟩⟩,
      fun x y => holds_stable (ψ x y)⟩) h
/-! ## Identity of individuals -/
theorem w_eq : ∀ v w : W, v = w ∨ v ≠ w
  | .a j, .a k => match Nat.decEq j k with | .isTrue h => .inl (congrArg W.a h) | .isFalse h => .inr fun e => h (a_inj e)
  | .d j, .d k => match Nat.decEq j k with | .isTrue h => .inl (congrArg W.d h) | .isFalse h => .inr fun e => h (d_inj e)
  | .f j, .f k => match Nat.decEq j k with | .isTrue h => .inl (congrArg W.f h) | .isFalse h => .inr fun e => h (f_inj e)
  | .a _, .d _ => .inr nofun
  | .a _, .f _ => .inr nofun
  | .d _, .a _ => .inr nofun
  | .d _, .f _ => .inr nofun
  | .f _, .a _ => .inr nofun
  | .f _, .d _ => .inr nofun
theorem pt_stable {x y : Pt} (h : ¬¬ x = y) : x = y :=
  have a : x.1 = y.1 := match Nat.decEq x.1 y.1 with | .isTrue k => k | .isFalse k => (h fun e => k (congrArg Prod.fst e)).elim
  have b : x.2 = y.2 := (w_eq x.2 y.2).elim id fun k => (h fun e => k (congrArg Prod.snd e)).elim
  (congrArg (fun l => (l, x.2)) a).trans (congrArg (Prod.mk y.1) b)
/-- the class of x alone -/
def unit (x : Pt) : Cl := ⟨fun y : Pt => y = x, fun _ _ q => self (a := .ind) rfl x fun ⟨n, h⟩ => q ⟨n, fun u hu _ _ e =>
  not_congr (not_congr ⟨fun k => e.symm.trans ((congrArg (mv u).to k).trans (h u hu)), fun k => ((mv u).of_eq e).symm.trans ((congrArg (mv u).of k).trans ((mv u).of_eq (h u hu)))⟩)⟩⟩
theorem holds_imp {p q : QF den} : holds (imp p q) ↔ (holds p → holds q) := struct.holds_imp
theorem holds_and {p q : QF den} : holds (QF.and p q) ↔ (holds p ∧ holds q) := struct.holds_and
theorem holds_iff {p q : QF den} : holds (iff p q) ↔ (holds p ↔ holds q) := struct.holds_iff
theorem holds_ex {τ : Ty} {φ : den τ → QF den} : holds (ex φ) ↔ ¬¬ ∃ d, holds (φ d) := struct.holds_ex
/-- x = y (✱13·01) is true of individuals if x is y, and then only. -/
theorem holds_ident {x y : den .ind} : holds (ident x y) ↔ x = y :=
  ⟨fun h => (pt_stable (holds_imp.mp (h (unit x)) fun k => k rfl)).symm, fun h => h ▸ fun _ => holds_imp.mpr id⟩
end Blocks
end WithoutRed
end PM

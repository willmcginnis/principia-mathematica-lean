import PM.WithoutRed.EveryReading
import PM.WithoutRed.Classes
/-!
  ✱38 where classes and relations of individuals may stand for the arguments of predicative functions: a structure (docs/REDUCIBILITY_MAP_RELATIONS.md).

  The structure. The individuals are those of PM/WithoutRed/Limit.lean: c, a₀, a₁, a₂, … and b₀, b₁, b₂, …. To the degree n, c and the aₘ with m ≥ n correspond to one
  another, and every individual to itself. A function corresponds to itself to the degree n, if it is not predicative, or if it has the same value for arguments that
  correspond to this degree; and to nothing else. A predicative function is one that corresponds to itself from some degree on. For a function F of a class and an individual
  this degree is one for all classes: there is an n such that for every d ≥ n, F(α, c) and F(α, aₘ) agree if m ≥ d, for each class α to which c and all aₖ with k ≥ d belong, or
  none of them. In the structure of PM/WithoutRed/Exchange.lean the n may depend on α, and there F!(x̂(xRy), z) need not be a predicative function of y and z.

  What is true in it. A formula of `ClassForm`, and one with apparent variables for individuals (`Mc true`), defines a function that corresponds to itself from some degree on
  (`classForm_firm`, `mc_firm`): a class x̂φ(x, y) is the same for an individual y and for one that corresponds to it from the degree of φ on, and it corresponds to itself from there
  on. So what a system within the bound `IndividualClasses` (PM/WithoutRed/Classes.lean) proves is true here (`Uniform.sound`); and the propositions of ✱38 below are false.
-/
namespace PM
namespace WithoutRed
open QF
namespace Uniform
open Limit (Pt)
open Exchange (Corr Inv1 Inv2)

/-! ## From some degree on -/
/-- P holds from some degree on. -/
def From (P : Corr → Prop) : Prop := ¬¬ ∃ n, ∀ e : Corr, n ≤ e.deg → P e
theorem From.map {P Q : Corr → Prop} (h : From P) (k : ∀ e, P e → Q e) : From Q := fun c => h fun ⟨n, h⟩ => c ⟨n, fun e he => k e (h e he)⟩
theorem From.and {P Q : Corr → Prop} (h : From P) (k : From Q) : From fun e => P e ∧ Q e := fun c => h fun ⟨n, h⟩ => k fun ⟨m, k⟩ =>
  c ⟨n + m, fun e he => ⟨h e (Nat.le_trans (Nat.le_add_right _ _) he), k e (Nat.le_trans (Nat.le_add_left _ _) he)⟩⟩
theorem From.always {P : Corr → Prop} (h : ∀ e, P e) : From P := fun c => c ⟨0, fun e _ => h e⟩

/-! ## The structure -/
/-- The values of a type, and which correspond to which, for each degree. Of a correspondence only the degree is used. -/
def dom : Ty → Exchange.Dom
  | .ind => Exchange.dom false .first .ind
  | .fn1 a k => ⟨{ f : (dom a).T → Prop // k = 0 → Inv1 (dom a) f }, false,
      fun e f g => f = g ∧ (k = 0 → ∀ x y, (dom a).rel e x y → (¬¬ f.1 x ↔ ¬¬ f.1 y))⟩
  | .fn2 a b k => ⟨{ f : (dom a).T → (dom b).T → Prop // k = 0 → Inv2 (dom a) (dom b) f }, false,
      fun e f g => f = g ∧ (k = 0 → ∀ x x' y y', (dom a).rel e x x' → (dom b).rel e y y' → (¬¬ f.1 x y ↔ ¬¬ f.1 x' y'))⟩
def struct : PStruct where
  den τ := (dom τ).T
  ap1 {a k} f x := Subtype.val (p := fun f : (dom a).T → Prop => k = 0 → Inv1 (dom a) f) f x
  ap2 {a b k} f x y := Subtype.val (p := fun f : (dom a).T → (dom b).T → Prop => k = 0 → Inv2 (dom a) (dom b) f) f x y
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
/-- x corresponds to y. -/
abbrev Rel {τ : Ty} (e : Corr) (x y : den τ) : Prop := (dom τ).rel e x y
theorem prop1 {a : Ty} (f : den (Ty.pred1 a)) : From fun e => ∀ x y : den a, Rel e x y → (¬¬ struct.ap1 f x ↔ ¬¬ struct.ap1 f y) :=
  Subtype.property (p := fun f : (dom a).T → Prop => 0 = 0 → Inv1 (dom a) f) f rfl
theorem prop2 {a b : Ty} (f : den (Ty.pred2 a b)) :
    From fun e => ∀ (x x' : den a) (y y' : den b), Rel e x x' → Rel e y y' → (¬¬ struct.ap2 f x y ↔ ¬¬ struct.ap2 f x' y') :=
  Subtype.property (p := fun f : (dom a).T → (dom b).T → Prop => 0 = 0 → Inv2 (dom a) (dom b) f) f rfl
/-- Everything corresponds to itself from some degree on. -/
theorem self : (τ : Ty) → (x : den τ) → From fun e => Rel e x x
  | .ind, x => .always fun e => Corr.id_self e.deg x
  | .fn1 _ 0, f => (prop1 f).map fun _ h => ⟨rfl, fun _ => h⟩
  | .fn1 _ (_ + 1), _ => .always fun _ => ⟨rfl, nofun⟩
  | .fn2 _ _ 0, f => (prop2 f).map fun _ h => ⟨rfl, fun _ => h⟩
  | .fn2 _ _ (_ + 1), _ => .always fun _ => ⟨rfl, nofun⟩

/-! ## Matrices keep the property -/
/-- g, and G, have the same value for what corresponds, from some degree on. -/
def Keeps1 {a : Ty} (g : den a → QF den) : Prop := From fun e => ∀ x y : den a, Rel e x y → (holds (g x) ↔ holds (g y))
def Keeps2 {a b : Ty} (G : den a → den b → QF den) : Prop :=
  From fun e => ∀ (x x' : den a) (y y' : den b), Rel e x x' → Rel e y y' → (holds (G x y) ↔ holds (G x' y'))
section
variable {a b : Ty}
theorem or_iff {p p' q q' : QF den} (h : holds p ↔ holds p') (k : holds q ↔ holds q') : holds (.or p q) ↔ holds (.or p' q') :=
  not_congr (and_congr (not_congr h) (not_congr k))
theorem Keeps1.neg {g : den a → QF den} (h : Keeps1 g) : Keeps1 fun x => .neg (g x) := h.map fun _ h x y k => not_congr (h x y k)
theorem Keeps1.or {g g' : den a → QF den} (h : Keeps1 g) (h' : Keeps1 g') : Keeps1 fun x => .or (g x) (g' x) :=
  (h.and h').map fun _ h x y k => or_iff (h.1 x y k) (h.2 x y k)
theorem Keeps2.neg {G : den a → den b → QF den} (h : Keeps2 G) : Keeps2 fun x y => .neg (G x y) := h.map fun _ h _ _ _ _ k k' => not_congr (h _ _ _ _ k k')
theorem Keeps2.or {G G' : den a → den b → QF den} (h : Keeps2 G) (h' : Keeps2 G') : Keeps2 fun x y => .or (G x y) (G' x y) :=
  (h.and h').map fun _ h _ _ _ _ k k' => or_iff (h.1 _ _ _ _ k k') (h.2 _ _ _ _ k k')
theorem Keeps2.swap {G : den a → den b → QF den} (h : Keeps2 G) : Keeps2 fun y x => G x y := h.map fun _ h _ _ _ _ k k' => h _ _ _ _ k' k
theorem written_keeps {ψ : den a → QF den} (h : Written false ψ) : Keeps1 ψ := by
  induction h with
  | const _ => exact .always fun _ _ _ _ => Iff.rfl
  | atom _ _ => exact .always fun _ _ _ _ => Iff.rfl
  | app1 f => exact prop1 f
  | left f z => exact ((prop2 f).and (self _ z)).map fun _ h _ _ k => h.1 _ _ _ _ k h.2
  | right f z => exact ((prop2 f).and (self _ z)).map fun _ h _ _ k => h.1 _ _ _ _ h.2 k
  | both f => exact (prop2 f).map fun _ h _ _ k => h _ _ _ _ k k
  | arg1 z => exact .always fun _ _ _ h => h.1 ▸ Iff.rfl
  | arg2 z w => exact .always fun _ _ _ h => h.1 ▸ Iff.rfl
  | neg _ ih => exact ih.neg
  | or _ _ ih1 ih2 => exact ih1.or ih2
  | all hq => cases hq
theorem Keeps1.fst {g : den a → QF den} (h : Keeps1 g) : Keeps2 fun (x : den a) (_ : den b) => g x := h.map fun _ h _ _ _ _ k _ => h _ _ k
theorem on1 : Keeps2 fun (x : den (Ty.pred1 b)) (y : den b) => .app1 x y := .always fun _ _ _ y y' h k => h.1 ▸ h.2 rfl y y' k
theorem onL {c : Ty} (w : den c) : Keeps2 fun (x : den (Ty.pred2 b c)) (y : den b) => .app2 x y w := (self _ w).map fun _ k _ _ y y' h h' => h.1 ▸ h.2 rfl y y' w w h' k
theorem onR {c : Ty} (w : den c) : Keeps2 fun (x : den (Ty.pred2 c b)) (y : den b) => .app2 x w y := (self _ w).map fun _ k _ _ y y' h h' => h.1 ▸ h.2 rfl w w y y' k h'
theorem onB : Keeps2 fun (x : den (Ty.pred2 b b)) (y : den b) => .app2 x y y := .always fun _ _ _ y y' h k => h.1 ▸ h.2 rfl y y' y y' k k
theorem written2_keeps {ψ : den a → den b → QF den} (h : Written2 false ψ) : Keeps2 ψ := by
  induction h with
  | fst h => exact (written_keeps h).fst
  | snd h => exact (written_keeps h).fst.swap
  | atom _ _ _ _ => exact .always fun _ _ _ _ _ _ _ => Iff.rfl
  | app2 f => exact prop2 f
  | swap f => exact Keeps2.swap (prop2 f)
  | on1 => exact on1
  | on1' => exact on1.swap
  | onL w => exact onL w
  | onR w => exact onR w
  | onB => exact onB
  | onL' w => exact (onL w).swap
  | onR' w => exact (onR w).swap
  | onB' => exact onB.swap
  | neg _ ih => exact ih.neg
  | or _ _ ih1 ih2 => exact ih1.or ih2
  | all hq => cases hq
end

/-! ## So do formulas with places for individuals, in which classes and relations may stand for arguments -/
/-- k individuals that correspond to k others -/
def rels (e : Corr) : {k : Nat} → Vec den k → Vec den k → Prop
  | 0, _, _ => True
  | _ + 1, v, w => Rel (τ := .ind) e v.1 w.1 ∧ rels e v.2 w.2
theorem rels_get {e : Corr} : {k : Nat} → (i : Pos k) → {v w : Vec den k} → rels e v w → Rel (τ := .ind) e (i.get v) (i.get w)
  | _ + 1, none, _, _, h => h.1
  | _ + 1, some i, _, _, h => rels_get i h.2
theorem id_symm {n : Nat} : ∀ {x y : Pt}, (Corr.id n).rel x y → (Corr.id n).rel y x
  | .c, .c, h => h
  | .c, .a _, h => h
  | .a _, .c, h => h
  | .a _, .a _, h => h.elim (fun h => .inl h.symm) fun h => .inr ⟨h.2, h.1⟩
  | .b _, .b _, h => Eq.symm h
theorem rels_symm {e : Corr} : {k : Nat} → {v w : Vec den k} → rels e v w → rels e w v
  | 0, _, _, _ => trivial
  | _ + 1, _, _, h => ⟨id_symm h.1, rels_symm h.2⟩
theorem rels_view {e : Corr} {k : Nat} {X : Vec den k → den .ind} (hX : ViewV den k X) {v w : Vec den k} (h : rels e v w) : Rel e (X v) (X w) := match hX with
  | .const d => Corr.id_self e.deg d
  | .pos i => rels_get i h
/-- φ has the same value for individuals that correspond, from some degree on. -/
def Firm {k : Nat} (φ : Vec den k → QF den) : Prop := From fun e => ∀ v w, rels e v w → (holds (φ v) ↔ holds (φ w))
section
variable {k : Nat} {a b : Ty}
/-- x is what the argument A stands for, when its places are filled with v. -/
def Is : {a : Ty} → Shape den k a → Vec den k → den a → Prop
  | _, .term X _, v, x => x = X v
  | _, .cls φ, v, θ => ∀ z : den .ind, holds (.app1 θ z) ↔ holds (φ (z, v))
  | _, .rel φ, v, ρ => ∀ z w : den .ind, holds (.app2 ρ z w) ↔ holds (φ (z, w, v))
  | _, .fixed c, _, x => x = c
theorem put_iff : {a : Ty} → (A : Shape den k a) → (g : den a → QF den) → (v : Vec den k) → (holds (A.put g v) ↔ ¬¬ ∃ x, Is A v x ∧ holds (g x))
  | _, .term X _, g, v => ⟨fun h c => c ⟨X v, rfl, h⟩, fun h => struct.stable _ fun c => h fun ⟨_, (e : _ = X v), h⟩ => c (show holds (g (X v)) from e ▸ h)⟩
  | _, .cls _, _, _ => struct.holds_ex.trans (not_congr (not_congr (exists_congr fun _ => struct.holds_and.trans (and_congr (forall_congr' fun _ => struct.holds_iff) Iff.rfl))))
  | _, .rel _, _, _ => struct.holds_ex.trans (not_congr (not_congr (exists_congr fun _ => struct.holds_and.trans
      (and_congr (forall_congr' fun _ => forall_congr' fun _ => struct.holds_iff) Iff.rfl))))
  | _, .fixed d, g, _ => ⟨fun h c => c ⟨d, rfl, h⟩, fun h => struct.stable _ fun c => h fun ⟨_, (e : _ = d), h⟩ => c (show holds (g d) from e ▸ h)⟩
/-- What A stands for at v corresponds to something that it stands for at w, if w corresponds to v. -/
def Follows (A : Shape den k a) : Prop := From fun e => ∀ v w, rels e v w → ∀ x, Is A v x → ∃ y, Is A w y ∧ Rel e x y
theorem follows : {a : Ty} → (A : Shape den k a) → (∀ φ, A.Cls φ → Firm φ) → (∀ φ, A.Rel φ → Firm φ) → Follows A
  | _, .term X hX, _, _ => .always fun _ _ w h _ e => ⟨X w, rfl, e ▸ rels_view hX h⟩
  | _, .cls φ, h, _ => (h φ rfl).map fun e h v w k θ i => ⟨θ, fun z => (i z).trans (h (z, v) (z, w) ⟨Corr.id_self e.deg z, k⟩), rfl, fun _ x y l =>
      (i x).trans ((h (x, v) (y, v) ⟨l, vself e v⟩).trans (i y).symm)⟩
  | _, .rel φ, _, h => (h φ rfl).map fun e h v w k ρ i => ⟨ρ, fun x y => (i x y).trans (h (x, y, v) (x, y, w) ⟨Corr.id_self e.deg x, Corr.id_self e.deg y, k⟩), rfl,
      fun _ x x' y y' l l' => (i x y).trans ((h (x, y, v) (x', y', v) ⟨l, l', vself e v⟩).trans (i x' y').symm)⟩
  | _, .fixed c, _, _ => (self _ c).map fun _ h _ _ _ _ e => ⟨c, rfl, e ▸ h⟩
where
  vself (e : Corr) : {k : Nat} → (v : Vec den k) → rels e v v
    | 0, _ => trivial
    | _ + 1, v => ⟨Corr.id_self e.deg v.1, vself e v.2⟩
theorem firm_of {φ : Vec den k → QF den} (h : From fun e => ∀ v w, rels e v w → holds (φ v) → holds (φ w)) : Firm φ :=
  h.map fun _ h v w k => ⟨h v w k, h w v (rels_symm k)⟩
theorem firm_put {A : Shape den k a} (hA : Follows A) {g : den a → QF den} (hg : Keeps1 g) : Firm (A.put g) :=
  firm_of ((hA.and hg).map fun _ ⟨hA, hg⟩ v w k h => (put_iff A g w).mpr fun c => (put_iff A g v).mp h fun ⟨x, i, h⟩ =>
    have ⟨y, i', r⟩ := hA v w k x i
    c ⟨y, i', (hg x y r).mp h⟩)
theorem firm_put2 {A : Shape den k a} {B : Shape den k b} (hA : Follows A) (hB : Follows B) {G : den a → den b → QF den} (hG : Keeps2 G) :
    Firm fun v => A.put (fun x => B.put (G x) v) v :=
  firm_of (((hA.and hB).and hG).map fun _ ⟨⟨hA, hB⟩, hG⟩ v w k h => (put_iff A _ w).mpr fun c => (put_iff A _ v).mp h fun ⟨x, i, h⟩ => (put_iff B _ v).mp h fun ⟨z, j, h⟩ =>
    have ⟨y, i', r⟩ := hA v w k x i
    have ⟨u, j', r'⟩ := hB v w k z j
    c ⟨y, i', (put_iff B _ w).mpr fun c => c ⟨u, j', (hG x y z u r r').mp h⟩⟩)
theorem follows_pos (i : Pos k) : Follows (Shape.term (V := den) _ (.pos i)) := follows _ (fun _ h => h.elim) fun _ h => h.elim
theorem follows_fixed (c : den a) : Follows (Shape.fixed (V := den) (k := k) c) := follows _ (fun _ h => h.elim) fun _ h => h.elim
theorem Firm.neg {φ : Vec den k → QF den} (h : Firm φ) : Firm fun v => .neg (φ v) := h.map fun _ h v w hv => not_congr (h v w hv)
theorem Firm.or {φ χ : Vec den k → QF den} (h : Firm φ) (h' : Firm χ) : Firm fun v => .or (φ v) (χ v) := (h.and h').map fun _ h v w hv => or_iff (h.1 v w hv) (h.2 v w hv)
theorem Firm.all {φ : Vec den (k + 1) → QF den} (h : Firm φ) : Firm fun v => .all fun z : den .ind => φ (z, v) :=
  firm_of (h.map fun e h v w hv k z => (h (z, v) (z, w) ⟨Corr.id_self e.deg z, hv⟩).mp (k z))
end
theorem mc_firm {k : Nat} {φ : Vec den k → QF den} (h : Mc true k φ) : Firm φ := by
  induction h with
  | const p => exact .always fun _ _ _ _ => Iff.rfl
  | atom _ _ => exact .always fun _ _ _ _ => Iff.rfl
  | app1 f i => exact firm_put (follows_pos i) (prop1 f)
  | app2 f i j => exact firm_put2 (follows_pos i) (follows_pos j) (prop2 f)
  | left f i z => exact firm_put2 (follows_pos i) (follows_fixed z) (prop2 f)
  | right f z i => exact firm_put2 (follows_fixed z) (follows_pos i) (prop2 f)
  | neg _ ih => exact ih.neg
  | or _ _ ih1 ih2 => exact ih1.or ih2
  | all _ _ ih => exact ih.all
  | @cls _ φ F hF _ ih => exact firm_put (A := .cls φ) (follows _ (fun _ (h : _ = φ) => h ▸ ih) fun _ h => h.elim) (written_keeps hF)
  | @rel _ φ F hF _ ih => exact firm_put (A := .rel φ) (follows _ (fun _ h => h.elim) fun _ (h : _ = φ) => h ▸ ih) (written_keeps hF)
  | two A B hG _ _ _ _ ih1 ih2 ih3 ih4 => exact firm_put2 (follows A ih1 ih2) (follows B ih3 ih4) (written2_keeps hG)

/-! ## So do the formulas of `ClassForm`, with places for things of any types -/
section
variable {Γ : List Ty} {a b : Ty}
theorem rel_left {e : Corr} : {a : Ty} → {x y : den a} → Rel e x y → Rel e x x
  | .ind, x, _, _ => Corr.id_self e.deg x
  | .fn1 _ _, _, _, h => ⟨rfl, h.2⟩
  | .fn2 _ _ _, _, _, h => ⟨rfl, h.2⟩
theorem rel_symm {e : Corr} : {a : Ty} → {x y : den a} → Rel e x y → Rel e y x
  | .ind, _, _, h => id_symm h
  | .fn1 _ _, _, _, h => ⟨h.1.symm, h.1 ▸ h.2⟩
  | .fn2 _ _ _, _, _, h => ⟨h.1.symm, h.1 ▸ h.2⟩
theorem ind_rel (e : Corr) (z : den .ind) : Rel e z z := Corr.id_self e.deg z
def RelE (e : Corr) (v w : Env den Γ) : Prop := ∀ {a : Ty} (i : Place Γ a), Rel e (i.get v) (i.get w)
theorem relE_cons {e : Corr} {v w : Env den Γ} {x y : den a} (h : Rel e x y) (k : RelE e v w) : RelE (Γ := a :: Γ) e (x, v) (y, w) := fun
  | .z => h
  | .s i => k i
/-- φ has the same value for what corresponds, from some degree on. -/
def FirmE (φ : Env den Γ → QF den) : Prop := From fun e => ∀ v w : Env den Γ, RelE e v w → (holds (φ v) ↔ holds (φ w))
theorem firmE_of {φ : Env den Γ → QF den} (h : From fun e => ∀ v w : Env den Γ, RelE e v w → holds (φ v) → holds (φ w)) : FirmE φ :=
  h.map fun _ h v w k => ⟨h v w k, h w v fun i => rel_symm (k i)⟩
theorem spot_rel {X : Env den Γ → den a} (h : Spot den Γ a X) : From fun e => ∀ v w : Env den Γ, RelE e v w → Rel e (X v) (X w) := by
  cases h with
  | const c => exact (self _ c).map fun _ h _ _ _ => h
  | place i => exact .always fun _ _ _ h => h i
/-- x is what the argument A stands for, when its places are filled with v. -/
def IsE : {a : Ty} → Filler den Γ a → Env den Γ → den a → Prop
  | _, .spot X _, v, x => x = X v
  | _, .cls φ, v, θ => ∀ z : den .ind, holds (.app1 θ z) ↔ holds (φ (z, v))
  | _, .rel φ, v, ρ => ∀ z w : den .ind, holds (.app2 ρ z w) ↔ holds (φ (z, w, v))
theorem putE_iff : {a : Ty} → (A : Filler den Γ a) → (g : den a → QF den) → (v : Env den Γ) → (holds (A.put g v) ↔ ¬¬ ∃ x, IsE A v x ∧ holds (g x))
  | _, .spot X _, g, v => ⟨fun h c => c ⟨X v, rfl, h⟩, fun h => struct.stable _ fun c => h fun ⟨_, (e : _ = X v), h⟩ => c (show holds (g (X v)) from e ▸ h)⟩
  | _, .cls _, _, _ => struct.holds_ex.trans (not_congr (not_congr (exists_congr fun _ => struct.holds_and.trans (and_congr (forall_congr' fun _ => struct.holds_iff) Iff.rfl))))
  | _, .rel _, _, _ => struct.holds_ex.trans (not_congr (not_congr (exists_congr fun _ => struct.holds_and.trans
      (and_congr (forall_congr' fun _ => forall_congr' fun _ => struct.holds_iff) Iff.rfl))))
/-- What A stands for at v corresponds to something that it stands for at w, if w corresponds to v. -/
def FollowsE (A : Filler den Γ a) : Prop := From fun e => ∀ v w : Env den Γ, RelE e v w → ∀ x, IsE A v x → ∃ y, IsE A w y ∧ Rel e x y
theorem followsE : {a : Ty} → (A : Filler den Γ a) → (∀ φ, A.Cls φ → FirmE φ) → (∀ φ, A.Rel φ → FirmE φ) → FollowsE A
  | _, .spot X hX, _, _ => (spot_rel hX).map fun _ k v w h _ e => ⟨X w, rfl, e ▸ k v w h⟩
  | _, .cls φ, h, _ => (h φ rfl).map fun e h v w k θ i => ⟨θ, fun z => (i z).trans (h (z, v) (z, w) (relE_cons (ind_rel e z) k)), rfl, fun _ x y l =>
      (i x).trans ((h (x, v) (y, v) (relE_cons l fun i => rel_left (k i))).trans (i y).symm)⟩
  | _, .rel φ, _, h => (h φ rfl).map fun e h v w k ρ i => ⟨ρ, fun x y => (i x y).trans (h (x, y, v) (x, y, w) (relE_cons (ind_rel e x) (relE_cons (ind_rel e y) k))), rfl,
      fun _ x x' y y' l l' => (i x y).trans ((h (x, y, v) (x', y', v) (relE_cons l (relE_cons l' fun i => rel_left (k i)))).trans (i x' y').symm)⟩
theorem classForm_firm {Γ : List Ty} {φ : Env den Γ → QF den} (h : ClassForm true Γ φ) : FirmE φ := by
  induction h with
  | const _ _ => exact .always fun _ _ _ _ => Iff.rfl
  | any _ _ _ => exact .always fun _ _ _ _ => Iff.rfl
  | atom _ _ => exact .always fun _ _ _ _ => Iff.rfl
  | @app1 _ a k f x hf hx hk =>
    exact ((spot_rel hf).and (spot_rel hx)).map fun _ ⟨h, h'⟩ v w r => by
      have ⟨e, i⟩ := h v w r
      show (¬¬ struct.ap1 (f v) (x v)) ↔ ¬¬ struct.ap1 (f w) (x w)
      rw [← e]
      exact hk.elim (fun ⟨c, hc⟩ => by subst hc; exact Iff.rfl) fun hk => i hk _ _ (h' v w r)
  | @app2 _ a b k f x y hf hx hy hk =>
    exact (((spot_rel hf).and (spot_rel hx)).and (spot_rel hy)).map fun _ ⟨⟨h, h'⟩, h''⟩ v w r => by
      have ⟨e, i⟩ := h v w r
      show (¬¬ struct.ap2 (f v) (x v) (y v)) ↔ ¬¬ struct.ap2 (f w) (x w) (y w)
      rw [← e]
      exact hk.elim (fun ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ => by subst hc; subst hd; exact Iff.rfl) fun hk => i hk _ _ _ _ (h' v w r) (h'' v w r)
  | neg _ ih => exact ih.map fun _ h v w hv => not_congr (h v w hv)
  | or _ _ ih1 ih2 => exact (ih1.and ih2).map fun _ h v w hv => or_iff (h.1 v w hv) (h.2 v w hv)
  | @one _ a F A hF _ _ ih1 ih2 =>
    exact firmE_of (((followsE A ih1 ih2).and (spot_rel hF)).map fun _ ⟨hA, hF⟩ v w k h => (putE_iff A _ w).mpr fun c => (putE_iff A _ v).mp h fun ⟨x, i, h⟩ => by
      have ⟨y, i', r⟩ := hA v w k x i
      have ⟨e, j⟩ := hF v w k
      exact c ⟨y, i', show ¬¬ struct.ap1 (F w) y from e ▸ (j rfl x y r).mp h⟩)
  | @two _ a b F A B hF _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact firmE_of ((((followsE A ih1 ih2).and (followsE B ih3 ih4)).and (spot_rel hF)).map fun _ ⟨⟨hA, hB⟩, hF⟩ v w k h => (putE_iff A _ w).mpr fun c =>
      (putE_iff A _ v).mp h fun ⟨x, i, h⟩ => (putE_iff B _ v).mp h fun ⟨z, l, h⟩ => by
        have ⟨y, i', r⟩ := hA v w k x i
        have ⟨u, l', r'⟩ := hB v w k z l
        have ⟨e, j⟩ := hF v w k
        exact c ⟨y, i', (putE_iff B _ w).mpr fun c => c ⟨u, l', show ¬¬ struct.ap2 (F w) y u from e ▸ (j rfl x y z u r r').mp h⟩⟩)
end

/-! ## The theorems of the systems within the bound are true there -/
theorem sound {S : Sys den} (hS : IndividualClasses S) {p : QF den} (h : QThm S p) : holds p :=
  have nn (q : QF den) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, struct.stable q⟩
  struct.sound hS.fns.red
    (fun hc => fun {a k} ψ hψ => ⟨⟨fun x => holds (ψ x), fun hk => by
      subst hk
      have fin (k : ∃ φ, ClassForm true [a] φ ∧ ψ = fun x => φ (x, ())) : Keeps1 ψ := by
        have ⟨φ, hφ, e⟩ := k
        subst e
        exact (classForm_firm hφ).map fun _ h x y k => h (x, ()) (y, ()) fun | .z => k
      have : Keeps1 ψ := (ind_or a).elim (fun e => by
          subst e
          exact (hS.one hc ψ hψ).elim (fun k => (mc_firm k).map fun _ h x y k => h (x, ()) (y, ()) ⟨k, trivial⟩) fin) fun ha => fin (hS.fns.one hc ha ψ hψ)
      exact this.map fun _ h x y k => not_congr (not_congr (h x y k))⟩, fun x => nn (ψ x)⟩)
    (fun hc => fun {a b k} ψ hψ => ⟨⟨fun x y => holds (ψ x y), fun hk => by
      subst hk
      have fin (k : ∃ φ, ClassForm true [a, b] φ ∧ ψ = fun x y => φ (x, y, ())) : Keeps2 ψ := by
        have ⟨φ, hφ, e⟩ := k
        subst e
        exact (classForm_firm hφ).map fun _ h x x' y y' k k' => h (x, y, ()) (x', y', ()) fun | .z => k | .s .z => k'
      have w (hab : a = .ind → b = .ind → False) : Keeps2 ψ := fin (hS.fns.two hc hab ψ hψ)
      have : Keeps2 ψ := (ind_or a).elim (fun e => (ind_or b).elim (fun e' => by
          subst e; subst e'
          exact (hS.two hc ψ hψ).elim (fun k => (mc_firm k).map fun _ h x x' y y' k k' => h (x, y, ()) (x', y', ()) ⟨k, k', trivial⟩) fin) fun hb => w fun _ => hb) fun ha => w fun e => (ha e).elim
      exact this.map fun _ h x x' y y' k k' => not_congr (not_congr (h x x' y y' k k'))⟩, fun x y => nn (ψ x y)⟩) h

/-! ## Identity, and what no function gives -/
/-- `(φ) : φ!x . ⊃ . φ!y` (✱13·01) is true when x is y, and then only. -/
theorem holds_ident : {τ : Ty} → {x y : den τ} → (holds (ident x y) ↔ ¬¬ x = y)
  | .ind, x, y => Exchange.holds_ident (s := false) (r := .first) (τ := .ind) (x := x) (y := y)
  | .fn1 _ _, x, _ => ⟨fun h => struct.holds_imp.mp (h ⟨fun z => x = z, fun _ => From.always fun _ _ _ e => e.1 ▸ Iff.rfl⟩) fun c => c rfl,
    fun h => struct.stable _ fun k => h fun h => k (h ▸ fun _ => struct.holds_imp.mpr id)⟩
  | .fn2 _ _ _, x, _ => ⟨fun h => struct.holds_imp.mp (h ⟨fun z => x = z, fun _ => From.always fun _ _ _ e => e.1 ▸ Iff.rfl⟩) fun c => c rfl,
    fun h => struct.stable _ fun k => h fun h => k (h ▸ fun _ => struct.holds_imp.mpr id)⟩
instance : struct.Leibniz := ⟨holds_ident⟩
open Arg (Sym)
open PStruct (Given given_app holds_el holds_eq holds_mem holds_rel given_rel mem_of_given rel_of_given)
open Exchange (I K)
/-- What keeps its value from c to the aₙ from some degree on is not what is true of c alone. -/
theorem not_c {P : Pt → Prop} (h : From fun e => ∀ y y' : Pt, (Corr.id e.deg).rel y y' → (P y ↔ P y')) : ¬ ∀ y, P y ↔ y = .c := fun k =>
  h fun ⟨n, h⟩ => nomatch (k (.a n)).mp ((h (.id n) (Nat.le_refl n) .c (.a n) (Nat.le_refl n)).mp ((k .c).mpr rfl))
theorem holds_is (u d : Pt) : holds (symEq (V := den) (k := I) u d) ↔ u = d := Exchange.holds_is (s := false) (r := .first) u d
theorem no_c (φ : den (Ty.pred1 .ind)) {X : Sym den K} (hX : ∀ u : Pt, holds (X u) ↔ u = .c) : ¬ Given K X φ := fun h =>
  not_c (P := fun u => ¬¬ struct.ap1 φ u) (prop1 φ) fun u => (h u).symm.trans (hX u)
theorem no_c2 {R : Sym den (.rel I I)} (hR : ∀ u y : Pt, holds (R u y) ↔ u = .c) (ρ : den (Ty.pred2 .ind .ind)) : ¬ Given (.rel I I) R ρ := fun h =>
  not_c (P := fun u => ¬¬ struct.ap2 ρ u (.c : Pt)) ((prop2 ρ).map fun e h y y' k => h y y' .c .c k (Corr.id_self e.deg .c)) fun u => (h u (.c : Pt)).symm.trans (hR u .c)
/-- Nor does a function of a class and an individual give it, for one class. -/
theorem no_c_left (ρ : den (Ty.pred2 (Ty.pred1 .ind) .ind)) (χ : den (Ty.pred1 .ind)) : ¬ ∀ y : Pt, ¬¬ struct.ap2 ρ χ y ↔ y = .c :=
  not_c (((prop2 ρ).and (self _ χ)).map fun _ h y y' k => h.1 χ χ y y' h.2 k)
theorem no_rel_c {R : Sym den (.rel I I)} (hR : ∀ u y : Pt, holds (R u y) ↔ u = .c) {u y : Pt} : ¬ holds (symHolds (k := I) (l := I) u R y) :=
  fun h => holds_rel.mp h fun ⟨ρ, _, _, h, _⟩ => no_c2 hR ρ h
theorem no_mem_c {R : Sym den (.rel I I)} (hR : ∀ u y : Pt, holds (R u y) ↔ u = .c) {α : Sym den K} {u : Pt} : ¬ holds (symMem (k := I) u (symImg R α)) :=
  fun h => holds_mem.mp h fun ⟨_, _, _, _, h⟩ => struct.holds_ex.mp h fun ⟨_, h⟩ => no_rel_c hR (struct.holds_and.mp h).2
theorem no_symE {k l : Arg} {R : Sym den (.rel k l)} {Y : Sym den l} (h : ∀ θ, ¬ holds (symHolds (Arg.app k θ) R Y)) : ¬ holds (symE (symFn R Y)) :=
  fun e => struct.holds_ex.mp e fun ⟨θ, e⟩ => h θ ((struct.holds_iff.mp (e θ)).mpr (holds_eq.mpr fun c => c ⟨θ, given_app _ _, given_app _ _⟩))
theorem symE_of_desc {k : Arg} {Φ G : Sym den k → QF den} (h : holds (symDesc Φ G)) : holds (symE Φ) :=
  struct.holds_ex.mpr fun c => struct.holds_ex.mp h fun ⟨θ, h⟩ => c ⟨θ, (struct.holds_and.mp h).1⟩
/-- the universal class, and the null class -/
def all : den (Ty.pred1 .ind) := ⟨fun _ => True, fun _ => From.always fun _ _ _ _ => Iff.rfl⟩
def none : den (Ty.pred1 .ind) := ⟨fun _ => False, fun _ => From.always fun _ _ _ _ => Iff.rfl⟩
abbrev pc : Sym den I := (Pt.c : Pt)
theorem mem_all (θ : Pt) : holds (symMem (k := I) (θ : Sym den I) (Arg.app K all)) := (mem_of_given (k := I) (given_app K all) (given_app I θ)).mpr fun c => c trivial
theorem some_is_c (u : Pt) : holds (symEx (k := I) fun x => QF.and (symMem x (Arg.app K all)) (symEq (u : Sym den I) pc)) ↔ u = .c :=
  ⟨fun h => (holds_is u .c).mp (struct.stable _ fun k => struct.holds_ex.mp h fun ⟨_, h⟩ => k (struct.holds_and.mp h).2),
   fun h => struct.holds_ex.mpr fun k => k ⟨pc, struct.holds_and.mpr ⟨mem_all _, (holds_is u .c).mpr h⟩⟩⟩
/-! `β = V ♀,, y` is given by no function of β and y, if x ♀ y = y: with β = Λ it would be true of c alone. -/
abbrev img (y : Pt) : Sym den K := opImg (k := I) (l := I) (m := I) (fun _ y => y) (Arg.app K all) y
def isD (d : Pt) (hd : d ≠ .c) : den (Ty.pred2 .ind .ind) := ⟨fun u _ => (u : Pt) = d, fun _ => Exchange.inv2_eq (s := false) (r := .first) hd⟩
theorem img_a (n : Nat) : holds (img (.a n) (.a n : Pt)) := struct.holds_ex.mpr fun c => c ⟨pc, struct.holds_and.mpr ⟨mem_all _,
  (rel_of_given (ρ := isD (.a n) nofun) (given_rel fun u u' _ _ hu _ => (holds_is u (.a n)).trans ((show (u : Pt) = u' from hu) ▸ ⟨fun h c => c h, fun h => Exchange.pt_stable h⟩))
    (given_app I (.a n : Pt)) (given_app I pc)).mpr ((holds_is (.a n) (.a n)).mpr rfl)⟩⟩
theorem none_c : holds (symEq (k := K) (Arg.app K none) (img .c)) := holds_eq.mpr fun c => c ⟨none, given_app K _, fun _ =>
  ⟨fun h => (struct.holds_ex.mp h fun ⟨_, h⟩ => no_rel_c (fun u _ => holds_is u .c) (struct.holds_and.mp h).2).elim, fun h => (h id).elim⟩⟩
theorem not_none_a (n : Nat) : ¬ holds (symEq (k := K) (Arg.app K none) (img (.a n))) := fun h => holds_eq.mp h fun ⟨_, h1, h2⟩ =>
  ((h1 (.a n : Pt)).mpr ((h2 _).mp (img_a n)) : holds (Arg.app K none (.a n : Pt))) id
theorem no_left (β : Sym den K) (y : Sym den I) : ¬ holds (symHolds β (opLeft (opImg (k := I) (l := I) (m := I) fun _ y => y) (Arg.app K all)) y) := fun h =>
  holds_rel.mp h fun ⟨ρ, _, _, h, _⟩ => (holds_el K _ _).mp ((h none pc).mp none_c) fun ⟨χ, e, k⟩ => ((prop2 ρ).and (self _ χ)) fun ⟨n, i⟩ =>
    have i := i (.id n) (Nat.le_refl n)
    not_none_a n ((h none (.a n : Pt)).mpr ((holds_el K _ _).mpr fun c => c ⟨χ, e, (i.1 χ χ .c (.a n) i.2 (Nat.le_refl n)).mp k⟩))

end Uniform

/-! ## ✱38: what fails also with these formulas

  The propositions are those of PM/WithoutRed/EveryReading.lean, and so are the operations: x ♀ y = c, and for ✱38·22·23·3 x ♀ y = y. -/
section
open Arg (Sym)
open PStruct (holds_eq)
open Exchange (I K)
open Uniform (den struct pc holds_is no_c no_rel_c no_mem_c no_symE symE_of_desc some_is_c mem_all none_c)
variable (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualClasses (Sf V))
include hS
/-- ✱38·1 `u(x♀)y . ≡ . u = x ♀ y` -/
theorem not_38_1_classes : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ u x y : Sym V I, QThm (Sf V) (symGiven y) →
    QThm (Sf V) (iff (symHolds u (opLeft op x) y) (symEq u (op x y))) := fun h =>
  no_rel_c (fun u _ => holds_is u .c)
    ((struct.holds_iff.mp (Uniform.sound (hS _) (h den (fun _ _ => pc) (double_const pc) pc pc pc (symGiven_app I _)))).mpr ((holds_is _ _).mpr rfl))
/-- ✱38·101 `u(♀y)x . ≡ . u = x ♀ y` -/
theorem not_38_101_classes : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ u x : Sym V I, QThm (Sf V) (symGiven x) → ∀ y : Sym V I,
    QThm (Sf V) (iff (symHolds u (opRight op y) x) (symEq u (op x y))) := fun h =>
  no_rel_c (fun u _ => holds_is u .c)
    ((struct.holds_iff.mp (Uniform.sound (hS _) (h den (fun _ _ => pc) (double_const pc) pc pc (symGiven_app I _) pc))).mpr ((holds_is _ _).mpr rfl))
/-- ✱38·11 `x♀‘y = ♀y‘x = x ♀ y` -/
theorem not_38_11_classes : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ x : Sym V I, QThm (Sf V) (symGiven x) → ∀ y : Sym V I,
    QThm (Sf V) (symGiven y) → QThm (Sf V) (QF.and (symDesc (symFn (opLeft op x) y) fun u => symDesc (symFn (opRight op y) x) fun v => symEq u v)
      (symDesc (symFn (opRight op y) x) fun u => symEq u (op x y))) := fun h =>
  no_symE (fun _ => no_rel_c fun u _ => holds_is u .c)
    (symE_of_desc (struct.holds_and.mp (Uniform.sound (hS _) (h den (fun _ _ => pc) (double_const pc) pc (symGiven_app I _) pc (symGiven_app I _)))).1)
/-- ✱38·12 `E!x♀‘y . E!♀y‘x` -/
theorem not_38_12_classes : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ x : Sym V I, QThm (Sf V) (symGiven x) → ∀ y : Sym V I,
    QThm (Sf V) (symGiven y) → QThm (Sf V) (QF.and (symE (symFn (opLeft op x) y)) (symE (symFn (opRight op y) x))) := fun h =>
  no_symE (fun _ => no_rel_c fun u _ => holds_is u .c)
    (struct.holds_and.mp (Uniform.sound (hS _) (h den (fun _ _ => pc) (double_const pc) pc (symGiven_app I _) pc (symGiven_app I _)))).1
/-- ✱38·13 `u ∈ x♀‘‘α . ≡ . (∃y) . y ∈ α . u = x ♀ y` -/
theorem not_38_13_classes : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ (u x : Sym V I) (α : V (Ty.pred1 .ind)),
    QThm (Sf V) (iff (symMem u (symImg (opLeft op x) (Arg.app K α))) (symEx fun y => QF.and (symMem y (Arg.app K α)) (symEq u (op x y)))) := fun h =>
  no_mem_c (fun u _ => holds_is u .c)
    ((struct.holds_iff.mp (Uniform.sound (hS _) (h den (fun _ _ => pc) (double_const pc) pc pc Uniform.all))).mpr ((some_is_c .c).mpr rfl))
/-- ✱38·131 `u ∈ ♀y‘‘α . ≡ . (∃x) . x ∈ α . u = x ♀ y` -/
theorem not_38_131_classes : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ (u y : Sym V I) (α : V (Ty.pred1 .ind)),
    QThm (Sf V) (iff (symMem u (symImg (opRight op y) (Arg.app K α))) (symEx fun x => QF.and (symMem x (Arg.app K α)) (symEq u (op x y)))) := fun h =>
  no_mem_c (fun u _ => holds_is u .c)
    ((struct.holds_iff.mp (Uniform.sound (hS _) (h den (fun _ _ => pc) (double_const pc) pc pc Uniform.all))).mpr ((some_is_c .c).mpr rfl))
/-- ✱38·21 `α ♀,, y = û{(∃x) . x ∈ α . u = x ♀ y}` -/
theorem not_38_21_classes : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ (α : V (Ty.pred1 .ind)) (y : Sym V I),
    QThm (Sf V) (symEq (opImg op (Arg.app K α) y) fun u => symEx fun x => QF.and (symMem x (Arg.app K α)) (symEq u (op x y))) := fun h =>
  holds_eq.mp (Uniform.sound (hS _) (h den (fun _ _ => pc) (double_const pc) Uniform.all pc)) fun ⟨φ, _, k⟩ => no_c φ some_is_c k
/-- ✱38·24 `∃!α ♀,, y . ≡ . ∃!α` -/
theorem not_38_24_classes : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ (α : V (Ty.pred1 .ind)) (y : Sym V I),
    QThm (Sf V) (iff (symNonempty (opImg op (Arg.app K α) y)) (symNonempty (Arg.app K α))) := fun h =>
  struct.holds_ex.mp ((struct.holds_iff.mp (Uniform.sound (hS _) (h den (fun _ _ => pc) (double_const pc) Uniform.all pc))).mpr
    (struct.holds_ex.mpr fun k => k ⟨pc, mem_all _⟩)) fun ⟨_, h⟩ => no_mem_c (fun u _ => holds_is u .c) h
/-- ✱38·22 `α♀,,‘y = ♀,,y‘α = α ♀,, y` -/
theorem not_38_22_classes : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ α : V (Ty.pred1 .ind),
    QThm (Sf V) (symGiven (Arg.app K α)) → ∀ y : Sym V I, QThm (Sf V) (symGiven y) → QThm (Sf V) (QF.and
      (symDesc (symFn (opLeft (opImg op) (Arg.app K α)) y) fun β => symDesc (symFn (opRight (opImg op) y) (Arg.app K α)) fun γ => symEq β γ)
      (symDesc (symFn (opRight (opImg op) y) (Arg.app K α)) fun β => symEq β (opImg op (Arg.app K α) y))) := fun h =>
  no_symE (fun θ => Uniform.no_left (Arg.app K θ) pc)
    (symE_of_desc (struct.holds_and.mp (Uniform.sound (hS _) (h den (fun _ y => y) double_snd Uniform.all (symGiven_app K _) pc (symGiven_app I _)))).1)
/-- ✱38·23 `E!α♀,,‘y . E!♀,,y‘α` -/
theorem not_38_23_classes : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ α : V (Ty.pred1 .ind),
    QThm (Sf V) (symGiven (Arg.app K α)) → ∀ y : Sym V I, QThm (Sf V) (symGiven y) →
      QThm (Sf V) (QF.and (symE (symFn (opLeft (opImg op) (Arg.app K α)) y)) (symE (symFn (opRight (opImg op) y) (Arg.app K α)))) := fun h =>
  no_symE (fun θ => Uniform.no_left (Arg.app K θ) pc)
    (struct.holds_and.mp (Uniform.sound (hS _) (h den (fun _ y => y) double_snd Uniform.all (symGiven_app K _) pc (symGiven_app I _)))).1
/-- ✱38·3 `α♀,,‘‘β = γ̂{(∃y) . y ∈ β . γ = α ♀,, y} = γ̂{(∃y) . y ∈ β . γ = ♀y‘‘α}` -/
theorem not_38_3_classes : ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ α β : V (Ty.pred1 .ind), QThm (Sf V) (QF.and
    (symEq (symImg (opLeft (opImg op) (Arg.app K α)) (Arg.app K β)) fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (opImg op (Arg.app K α) y)))
    (symEq (k := .cls K) (fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (opImg op (Arg.app K α) y)))
      fun γ => symEx fun y => QF.and (symMem y (Arg.app K β)) (symEq γ (symImg (opRight op y) (Arg.app K α))))) := fun h =>
  holds_eq.mp (struct.holds_and.mp (Uniform.sound (hS _) (h den (fun _ y => y) double_snd Uniform.all Uniform.all))).1 fun ⟨_, h1, h2⟩ =>
    struct.holds_ex.mp ((h1 Uniform.none).mpr ((h2 Uniform.none).mp (struct.holds_ex.mpr fun c => c ⟨pc, struct.holds_and.mpr ⟨mem_all _, none_c⟩⟩))) fun ⟨_, h⟩ =>
      Uniform.no_left _ _ (struct.holds_and.mp h).2
end
end WithoutRed
end PM

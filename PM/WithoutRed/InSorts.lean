import PM.WithoutRed.OneProduct
/-!
  A structure for the systems within the bounds of the third reading in which every class of classes has a sum, and yet identity between individuals is not predicative: so `SumsGiven` does not give `Identity`
  (`sums_not_identity`), as `Identity` does not give `SumsGiven` (PM/WithoutRed/OrderSystem.lean).

  The individuals are the numbers. Every function of one individual is a predicative one, so nothing hinders a sum. A predicative function of two individuals depends only on which of finitely many classes
  each of them belongs to (`Dep`): the truth-functions of φ!x, ψ!x, …, φ!y, ψ!y, … are of this kind, and this is kept under ∼, ∨ and quantifiers over individuals. Identity is not of this kind, since of
  the infinitely many numbers two at least belong to the same of those classes (`two_alike`). Functions with an argument of another type are not restricted.
-/
namespace PM
namespace WithoutRed
open QF
namespace Sorts
/-- x and y belong to the same of these classes -/
def Alike {T : Type} (L : List (T → Prop)) (x y : T) : Prop := ∀ p, p ∈ L → (¬¬ p x ↔ ¬¬ p y)
theorem Alike.left {T : Type} {L K : List (T → Prop)} {x y : T} (h : Alike (L ++ K) x y) : Alike L x y := fun p m => h p (List.mem_append_left K m)
theorem Alike.right {T : Type} {L K : List (T → Prop)} {x y : T} (h : Alike (L ++ K) x y) : Alike K x y := fun p m => h p (List.mem_append_right L m)
set_option genInjectivity false in
structure Dom where
  T : Type
  ind : Bool
/-- f depends only on which of finitely many classes its arguments belong to -/
def Dep (A B : Dom) (f : A.T → B.T → Prop) : Prop := A.ind = true → B.ind = true →
  ¬¬ ∃ (L : List (A.T → Prop)) (K : List (B.T → Prop)), ∀ x x' y y', Alike L x x' → Alike K y y' → (¬¬ f x y ↔ ¬¬ f x' y')
def dom : Ty → Dom
  | .ind => ⟨Nat, true⟩
  | .fn1 a _ => ⟨(dom a).T → Prop, false⟩
  | .fn2 a b k => ⟨{ f : (dom a).T → (dom b).T → Prop // k = 0 → Dep (dom a) (dom b) f }, false⟩
def struct : PStruct where
  den τ := (dom τ).T
  ap1 {a _} f x := (show (dom a).T → Prop from f) x
  ap2 {a b k} f x y := Subtype.val (p := fun f : (dom a).T → (dom b).T → Prop => k = 0 → Dep (dom a) (dom b) f) f x y
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
theorem prop2 (f : den (Ty.pred2 .ind .ind)) : Dep (dom .ind) (dom .ind) (struct.ap2 f) :=
  Subtype.property (p := fun f : Nat → Nat → Prop => 0 = 0 → Dep (dom .ind) (dom .ind) f) f rfl
/-! ## Quantifiers over individuals keep the property -/
/-- `Dep` for a formula with k places -/
def Firm {k : Nat} (φ : Vec den k → QF den) : Prop :=
  ¬¬ ∃ L : List (Nat → Prop), ∀ v w : Vec den k, (∀ i : Pos k, Alike (T := Nat) L (i.get v) (i.get w)) → (holds (φ v) ↔ holds (φ w))
section
variable {k : Nat}
theorem firm_const (p : QF den) : Firm fun _ : Vec den k => p := fun c => c ⟨[], fun _ _ _ => Iff.rfl⟩
/-- a function of one individual -/
theorem firm_at (f : Nat → Prop) (i : Pos k) {φ : Vec den k → QF den} (h : ∀ v, holds (φ v) ↔ ¬¬ f (i.get v)) : Firm φ :=
  fun c => c ⟨[f], fun v w e => (h v).trans ((e i f (.head _)).trans (h w).symm)⟩
theorem firm_app2 (f : den (Ty.pred2 .ind .ind)) (i j : Pos k) : Firm fun v => .app2 f (i.get v) (j.get v) :=
  fun c => prop2 f rfl rfl fun ⟨L, K, h⟩ => c ⟨L ++ K, fun _ _ e => h _ _ _ _ (e i).left (e j).right⟩
theorem Firm.neg {φ : Vec den k → QF den} (h : Firm φ) : Firm fun v => .neg (φ v) :=
  fun c => h fun ⟨L, h⟩ => c ⟨L, fun v w e => not_congr (h v w e)⟩
theorem Firm.or {φ χ : Vec den k → QF den} (h : Firm φ) (h' : Firm χ) : Firm fun v => .or (φ v) (χ v) :=
  fun c => h fun ⟨L, h⟩ => h' fun ⟨K, h'⟩ => c ⟨L ++ K, fun v w e => not_congr (and_congr (not_congr (h v w fun i => (e i).left)) (not_congr (h' v w fun i => (e i).right)))⟩
theorem Firm.all {φ : Vec den (k + 1) → QF den} (h : Firm φ) : Firm fun v => .all fun z : den .ind => φ (z, v) :=
  fun c => h fun ⟨L, h⟩ => c ⟨L, fun v w e => forall_congr' fun z => h (z, v) (z, w) fun
    | none => fun _ _ => Iff.rfl
    | some i => e i⟩
end
theorem fi_firm {k : Nat} {φ : Vec den k → QF den} (h : Fi .second k φ) : Firm φ := by
  induction h with
  | const p => exact firm_const p
  | atom _ _ => exact fun c => c ⟨[], fun _ _ _ => Iff.rfl⟩
  | app1 f i => exact firm_at (struct.ap1 f) i fun _ => Iff.rfl
  | app2 f i j => exact firm_app2 f i j
  | left f i z _ => exact firm_at (fun x => struct.ap2 f x z) i fun _ => Iff.rfl
  | right f z i _ => exact firm_at (fun x => struct.ap2 f z x) i fun _ => Iff.rfl
  | neg _ ih => exact ih.neg
  | or _ _ ih1 ih2 => exact ih1.or ih2
  | all _ ih => exact ih.all
/-! ## The theorems of the systems within the bounds are true there -/
theorem sound {S : Sys den} (hS : IndividualsOnly .second S) {p : QF den} (h : QThm S p) : holds p :=
  have nn (q : QF den) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, struct.stable q⟩
  struct.sound hS.red (fun _ => fun ψ _ => ⟨fun x => holds (ψ x), fun x => nn (ψ x)⟩)
    (fun hc => fun {a b k} ψ hψ => ⟨⟨fun x y => holds (ψ x y), fun hk => match a, b, ψ, hψ with
      | .ind, .ind, ψ, hψ => by
        subst hk
        exact fun _ _ c => fi_firm (hS.two hc ψ hψ) fun ⟨L, h⟩ => c ⟨L, L, fun x x' y y' e e' =>
          not_congr (not_congr (h (x, y, ()) (x', y', ()) fun
            | none => e
            | some none => e'))⟩
      | .ind, .fn1 _ _, _, _ => fun _ h => nomatch h
      | .ind, .fn2 _ _ _, _, _ => fun _ h => nomatch h
      | .fn1 _ _, _, _, _ => fun h => nomatch h
      | .fn2 _ _ _, _, _, _ => fun h => nomatch h⟩, fun x y => nn (ψ x y)⟩) h
/-! ## What holds and what does not -/
theorem all_sums : holds (SumsGiven den) := fun κ => struct.holds_ex.mpr fun c => c ⟨fun u => holds (QF.ex fun θ => QF.and (.app1 κ θ) (.app1 θ u)), fun _ => struct.holds_iff.mpr ⟨struct.stable _, fun h k => k h⟩⟩
/-- a list of different numbers -/
def Apart : List Nat → Prop
  | [] => True
  | x :: s => (∀ y, y ∈ s → x ≠ y) ∧ Apart s
/-- a list of numbers divided by p -/
theorem divide (p : Nat → Prop) : (s : List Nat) → Apart s → ¬¬ ∃ a b : List Nat, a.length + b.length = s.length ∧ (∀ x, x ∈ a → p x ∧ x ∈ s) ∧ (∀ x, x ∈ b → ¬ p x ∧ x ∈ s) ∧ Apart a ∧ Apart b
  | [], _ => fun c => c ⟨[], [], rfl, nofun, nofun, trivial, trivial⟩
  | x :: s, ⟨n, d⟩ => fun c => divide p s d fun ⟨a, b, l, ha, hb, sa, sb⟩ =>
    have out : ¬ p x := fun h => c ⟨x :: a, b, (Nat.succ_add _ _).trans (congrArg Nat.succ l), fun | _, .head _ => ⟨h, .head _⟩ | y, .tail _ m => ⟨(ha y m).1, .tail _ (ha y m).2⟩, fun y m => ⟨(hb y m).1, .tail _ (hb y m).2⟩, ⟨fun y m => n y (ha y m).2, sa⟩, sb⟩
    c ⟨a, x :: b, congrArg Nat.succ l, fun y m => ⟨(ha y m).1, .tail _ (ha y m).2⟩, fun | _, .head _ => ⟨out, .head _⟩ | y, .tail _ m => ⟨(hb y m).1, .tail _ (hb y m).2⟩, sa, ⟨fun y m => n y (hb y m).2, sb⟩⟩
/-- 2ⁿ -/
def pow : List (Nat → Prop) → Nat
  | [] => 1
  | _ :: L => pow L + pow L
/-- Of more than 2ⁿ numbers two are alike in respect of n classes. -/
theorem two_alike : (L : List (Nat → Prop)) → (s : List Nat) → Apart s → pow L < s.length → ¬¬ ∃ x y, x ≠ y ∧ x ∈ s ∧ y ∈ s ∧ Alike L x y
  | [], x :: y :: _, d, _ => fun c => c ⟨x, y, d.1 y (.head _), .head _, .tail _ (.head _), nofun⟩
  | [], [_], _, h => (Nat.lt_irrefl _ h).elim
  | [], [], _, h => (Nat.not_lt_zero _ h).elim
  | p :: L, s, d, h => fun c => divide p s d fun ⟨a, b, l, ha, hb, sa, sb⟩ =>
    have go (t : List Nat) (st : ∀ x, x ∈ t → x ∈ s) (dt : Apart t) (big : pow L < t.length) (al : ∀ x y, x ∈ t → y ∈ t → (¬¬ p x ↔ ¬¬ p y)) : False :=
      two_alike L t dt big fun ⟨x, y, n, mx, my, e⟩ => c ⟨x, y, n, st x mx, st y my, fun | _, .head _ => al x y mx my | q, .tail _ m => e q m⟩
    match Nat.lt_or_ge (pow L) a.length with
    | .inl i => go a (fun x m => (ha x m).2) sa i fun x y mx my => ⟨fun _ k => k (ha y my).1, fun _ k => k (ha x mx).1⟩
    | .inr i => match Nat.lt_or_ge (pow L) b.length with
      | .inl j => go b (fun x m => (hb x m).2) sb j fun x y mx my => ⟨fun k => (k (hb x mx).1).elim, fun k => (k (hb y my).1).elim⟩
      | .inr j => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (l ▸ Nat.add_le_add i j))
/-- the numbers below n -/
def below : Nat → List Nat
  | 0 => []
  | n + 1 => n :: below n
theorem below_lt : {n x : Nat} → x ∈ below n → x < n
  | _ + 1, _, .head _ => Nat.lt_succ_self _
  | _ + 1, _, .tail _ m => Nat.lt_succ_of_lt (below_lt m)
theorem below_apart : (n : Nat) → Apart (below n)
  | 0 => trivial
  | n + 1 => ⟨fun _ m e => Nat.lt_irrefl n (Nat.lt_of_le_of_lt (Nat.le_of_eq e) (below_lt m)), below_apart n⟩
theorem below_length : (n : Nat) → (below n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (below_length n)
theorem holds_ident {x y : den .ind} : holds (ident x y) ↔ ¬¬ (x : Nat) = y :=
  ⟨fun h c => struct.holds_imp.mp (h fun z : Nat => ¬ z = y) (fun k => k c) fun k => k rfl,
   fun h _ => struct.holds_imp.mpr fun m c => h fun e => m (e ▸ c)⟩
theorem no_identity : ¬ holds (Identity den) := fun h => struct.holds_ex.mp h fun ⟨i, h⟩ => prop2 i rfl rfl fun ⟨_, K, k⟩ =>
  two_alike K (below (pow K + 1)) (below_apart _) (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (below_length _).symm) fun ⟨x, y, n, _, _, e⟩ =>
    have at_ (y : Nat) : ¬¬ struct.ap2 i x y ↔ ¬¬ x = y := (struct.holds_iff.mp (h x y)).trans holds_ident
    (at_ y).mp ((k x x x y (fun _ _ => Iff.rfl) e).mp ((at_ x).mpr fun c => c rfl)) n
end Sorts
/-- By what the third reading grants, and by p. 56 as well, it does not follow that identity between individuals is predicative if every class of classes has a sum. -/
theorem sums_not_identity {Sf : (V : Ty → Type) → Sys V} (hS : ∀ V, IndividualsOnly .second (Sf V)) : ¬ ∀ V, QThm (Sf V) (imp (SumsGiven V) (Identity V)) := fun h =>
  Sorts.no_identity (Sorts.struct.holds_imp.mp (Sorts.sound (hS _) (h _)) Sorts.all_sums)
end WithoutRed
end PM

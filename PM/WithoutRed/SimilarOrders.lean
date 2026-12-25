import PM.WithoutRed.SchroederBernsteinAnyOrder
import PM.Types.Raise
/-!
  Similarity by a correlation of any order, without the axioms of reducibility (docs/SCHROEDER_BERNSTEIN.md).

  Without ✱12·11 the variable R in "(∃R) . R ∈ 1 → 1 . α = D‘R . β = ᗡ‘R" (✱73·1) is limited to one order. If "correlates" is written out, there is one relation of similarity for each. (If the signs are taken as they are defined, R ∈ 1 → 1 requires a predicative relation with the extension of R, of whatever order R is: PM/WithoutRed/SchroederBernsteinSigns.lean.) There is no formula that says that α and β have a correlation of some order or other.
  `SimilarBy S X n α β` says it from outside: there is a function U of two variables, which may be a value of a function of order n (`Lvl`), and it is a theorem of the system S that, on the hypothesis X, U correlates α with β. So the theorems here are about what can be proved
  in S. They are schemata, one theorem of S for each choice of the functions. What stands under them are single theorems of S, for any functions P, Q, R, T: the converse of a correlation is one (`turned`), the relative product of two is one (`through_oneOne`),
  and that of ✱73·88 is one (`any_order_73_88`).

  Similarity in this sense is symmetrical, transitive, and reflexive for a class that respects identity, and the Schröder-Bernstein theorem holds for it as a rule: from proofs that there are the two correlations supposed one gets a proof that there is the third (`similar_symm`, `similar_trans`, `similar_refl`, `similar_73_88`). The order that is reached is given each time: transitivity does not raise it.
  "Correlates" is written out (`oneOne`): whatever has the relation to a given term is identical with one thing, and conversely. With the four conditions of `correlatesBy` alone this would not follow for relations that do not respect identity.
-/
namespace PM
namespace WithoutRed
open QF
local infixr:60 " ▹ " => detach
section
variable {V : Ty → Type} {S : Sys V} {a b c : Ty}
/-! ## Steps in ✱1 to ✱11 -/
/-- the relative product: x has P to something that has Q to z -/
@[reducible] def through (P : V a → V b → QF V) (Q : V b → V c → QF V) (x : V a) (z : V c) : QF V := ex fun y => QF.and (P x y) (Q y z)
section
variable (P : V a → V b → QF V) (Q : V b → V c → QF V) (E : V a → V a → QF V) (F : V b → V b → QF V) (G : V c → V c → QF V)
theorem th_left (x x' : V a) (z : V c) : QThm S (imp (.all fun y => .all fun y' => imp (Q y z) (imp (Q y' z) (F y' y))) (imp (.all fun y => .all fun y' => imp (F y' y) (imp (P x' y') (P x' y)))
    (imp (.all fun y => imp (P x y) (imp (P x' y) (E x x'))) (imp (through P Q x z) (imp (through P Q x' z) (E x x')))))) := byLogic% 20000
theorem th_right (x : V a) (z z' : V c) : QThm S (imp (.all fun y => .all fun y' => imp (P x y) (imp (P x y') (F y' y))) (imp (.all fun y => .all fun y' => imp (F y' y) (imp (Q y' z') (Q y z')))
    (imp (.all fun y => imp (Q y z) (imp (Q y z') (G z z'))) (imp (through P Q x z) (imp (through P Q x z') (G z z')))))) := byLogic% 20000
theorem th_same (x x' : V a) (z : V c) : QThm S (imp (.all fun y => imp (P x y) (P x' y)) (imp (through P Q x z) (through P Q x' z))) := byLogic% 20000
theorem th_same' (x : V a) (z z' : V c) : QThm S (imp (.all fun y => imp (Q y z) (Q y z')) (imp (through P Q x z) (through P Q x z'))) := byLogic% 20000
theorem th_dom (α : V a → QF V) (β : V b → QF V) (x : V a) : QThm S (imp (iff (α x) (ex fun y => P x y)) (imp (.all fun y => iff (β y) (ex fun x => P x y)) (imp (.all fun y => iff (β y) (ex fun z => Q y z))
    (iff (α x) (ex fun z => through P Q x z))))) := byLogic% 20000
theorem th_cdom (β : V b → QF V) (γ : V c → QF V) (z : V c) : QThm S (imp (iff (γ z) (ex fun y => Q y z)) (imp (.all fun y => iff (β y) (ex fun z => Q y z)) (imp (.all fun y => iff (β y) (ex fun x => P x y))
    (iff (γ z) (ex fun x => through P Q x z))))) := byLogic% 20000
end
/-! ## Correlations of any order -/
/-- The converse of a correlation is one. -/
theorem turned (U : V a → V b → QF V) (α : V a → QF V) (β : V b → QF V) : QThm S (imp (oneOne U α β) (oneOne (fun y x => U x y) β α)) :=
  qcomp (qcomp (qcomp (q10_11_21 fun y => q10_11_21 fun x => o_right U x y) (q10_11_21 fun y => q10_11_21 fun x => o_left U x y)) (q10_11_21 fun y => o_cdom U y)) (q10_11_21 fun x => o_dom U x)
/-- So is the relative product of two. -/
theorem through_oneOne (hS : Low false S) (P : V a → V b → QF V) (Q : V b → V c → QF V) (α : V a → QF V) (β : V b → QF V) (γ : V c → QF V) :
    QThm S (imp (QF.and (oneOne P α β) (oneOne Q β γ)) (oneOne (through P Q) α γ)) :=
  have p : QThm S (imp (QF.and (oneOne P α β) (oneOne Q β γ)) (oneOne P α β)) := QL.t3_26 _ _
  have q : QThm S (imp (QF.and (oneOne P α β) (oneOne Q β γ)) (oneOne Q β γ)) := QL.t3_27 _ _
  have sw (p q r : QF V) : QThm S (imp (imp p (imp q r)) (imp q (imp p r))) := QL.t2_04 _ _ _
  o_intro hS (through P Q)
    (fun x x' z => q10_11_21 (fun y => qsyl p (o_one hS P x x' y)) ▹ q10_11_21 (fun y => q10_11_21 fun y' => qsyl p (o_inv' hS P x' y' y)) ▹
      q10_11_21 (fun y => q10_11_21 fun y' => qsyl (qsyl q (o_one hS Q y' y z)) (sw _ _ _)) ▹ qput (th_left P Q ident ident x x' z))
    (fun x x' z => QThm.mp (qsyl (q10_11_21 fun y => QThm.mp (qsyl p (o_inv hS P x x' y)) (QL.t3_31 _ _ _)) (th_same P Q x x' z)) (QL.t3_3 _ _ _))
    (fun x z z' => q10_11_21 (fun y => qsyl q (o_one' hS Q y z z')) ▹ q10_11_21 (fun y => q10_11_21 fun y' => qsyl q (o_inv hS Q y' y z')) ▹
      q10_11_21 (fun y => q10_11_21 fun y' => qsyl (qsyl p (o_one' hS P x y' y)) (sw _ _ _)) ▹ qput (th_right P Q ident ident x z z'))
    (fun x z z' => QThm.mp (qsyl (q10_11_21 fun y => QThm.mp (qsyl q (o_inv' hS Q y z z')) (QL.t3_31 _ _ _)) (th_same' P Q x z z')) (QL.t3_3 _ _ _))
    (fun x => q10_11_21 (fun y => qsyl q (o_dom Q y)) ▹ q10_11_21 (fun y => qsyl p (o_cdom P y)) ▹ qsyl p (o_dom P x) ▹ qput (th_dom P Q α β x))
    (fun z => q10_11_21 (fun y => qsyl p (o_cdom P y)) ▹ q10_11_21 (fun y => qsyl q (o_dom Q y)) ▹ qsyl q (o_cdom Q z) ▹ qput (th_cdom P Q β γ z))
/-- Identity confined to α correlates α with itself, if α respects identity. -/
theorem restricted (hS : Low false S) (α : V a → QF V) {X : QF V} (h : ∀ x y, QThm S (imp X (imp (ident x y) (imp (α x) (α y))))) :
    QThm S (imp X (oneOne (fun x y => QF.and (α x) (ident x y)) α α)) :=
  have two (x y : V a) := QThm.mp (ident_sym hS x y) (.add (S := S) (.neg X) _)
  have tr (x y z : V a) : QThm S (imp X (imp (ident x y) (imp (ident y z) (ident x z)))) := qput (ident_tr x y z)
  have refl (x : V a) : QThm S (ident x x) := q10_11 fun _ => QL.t2_08 _
  have l1 (p q r s t u : QF V) : QThm S (imp (imp r s) (imp (imp q (imp s t)) (imp (QF.and p q) (imp (QF.and u r) t)))) := byLogic% 2000
  have l2 (e e' p p' q q' : QF V) : QThm S (imp (imp e e') (imp (imp e' (imp q q')) (imp (imp e (imp p p')) (imp e (imp (QF.and p q) (QF.and p' q')))))) := byLogic% 2000
  have l3 (p q r e t : QF V) : QThm S (imp (imp q e) (imp (imp e (imp r t)) (imp (QF.and p q) (imp (QF.and p r) t)))) := byLogic% 2000
  have l4 (p e q r : QF V) : QThm S (imp (imp q (imp e r)) (imp e (imp (QF.and p q) (QF.and p r)))) := byLogic% 2000
  have l5 (p : QF V) (q : V a → QF V) (x : V a) : QThm S (imp (q x) (iff p (ex fun y => QF.and p (q y)))) := byLogic% 2000
  have l6 (p q : V a → QF V) (y : V a) : QThm S (imp (q y) (imp (.all fun x => imp (q x) (imp (p x) (p y))) (iff (p y) (ex fun x => QF.and (p x) (q x))))) := byLogic% 2000
  o_intro hS _ (fun x x' y => tr x y x' ▹ two x' y ▹ qput (l1 _ _ _ _ _ _)) (fun x x' y => h x x' ▹ tr x' x y ▹ two x x' ▹ qput (l2 _ _ _ _ _ _))
    (fun x y y' => tr y x y' ▹ two x y ▹ qput (l3 _ _ _ _ _)) (fun x y y' => tr x y y' ▹ qput (l4 _ _ _ _))
    (fun x => qput (QThm.mp (refl x) (l5 (α x) (ident x) x))) (fun y => q10_11_21 (fun x => h x y) ▹ qput (QThm.mp (refl y) (l6 α (fun x => ident x y) y)))

/-! ## Similarity by a correlation of some order -/
/-- On the hypothesis X, some function of order n is provably a correlation of α with β. -/
def SimilarBy (S : Sys V) (X : QF V) (n : Nat) (α : V a → QF V) (β : V b → QF V) : Prop := ∃ U : V a → V b → QF V, (∀ x y, Lvl (U x y) n) ∧ QThm S (imp X (oneOne U α β))
/-- The order of `joinedOf R T`, for functions R and T of order n: it is n, if n is above the orders of the terms and of the classes of classes of them. For individuals: if n ≥ 3. -/
theorem joinedOf_order {n : Nat} {R : V a → V b → QF V} {T : V b → V a → QF V} (hR : ∀ x y, Lvl (R x y) n) (hT : ∀ y x, Lvl (T y x) n) (ha : a.ord + 2 < n) (hb : b.ord < n) (x : V a) (y : V b) :
    Lvl (joinedOf R T x y) n :=
  have ha1 : a.ord + 1 < n := Nat.lt_trans (Nat.lt_succ_self _) ha
  have ha0 : a.ord < n := Nat.lt_trans (Nat.lt_succ_self _) ha1
  have im {p q : QF V} (h : Lvl p n) (k : Lvl q n) : Lvl (imp p q) n := .or (.neg h) k
  have an {p q : QF V} (h : Lvl p n) (k : Lvl q n) : Lvl (QF.and p q) n := .neg (.or (.neg h) (.neg k))
  have e {τ : Ty} (ht : τ.ord < n) {φ : V τ → QF V} (h : ∀ x, Lvl (φ x) n) : Lvl (ex φ) n := .neg (.all ht fun x => .neg (h x))
  have m (μ : V (Ty.pred1 a)) (z) : Lvl (.app1 μ z) n := .app1 (Nat.le_of_lt ha1)
  have k (κ : V (Ty.pred1 (Ty.pred1 a))) (z) : Lvl (.app1 κ z) n := .app1 (Nat.le_of_lt ha)
  have i (κ : V (Ty.pred1 (Ty.pred1 a))) (z) : Lvl (inSum κ z) n := e (τ := Ty.pred1 a) ha1 fun μ => an (k κ μ) (m μ z)
  have c (x) : Lvl (chainOf R T x) n := .all ha fun κ => im (an (.all ha1 fun μ => .all ha1 fun ν => im (k κ μ) (im (.all ha0 fun z => im (m ν z) (m μ z)) (k κ ν)))
    (an (.all ha0 fun u => im (e hb fun y => hR u y) (im (.neg (e hb fun y => hT y u)) (i κ u))) (.all ha0 fun u => .all hb fun v => .all ha0 fun w => im (i κ u) (im (hR u v) (im (hT v w) (i κ w)))))) (i κ x)
  .or (an (c x) (hR x y)) (an (an (e hb fun y => hR x y) (.neg (c x))) (hT y x))
section
variable {X : QF V} {m n : Nat} {α : V a → QF V} {β : V b → QF V} {γ : V c → QF V}
theorem SimilarBy.mono (h : SimilarBy S X m α β) (hm : m ≤ n) : SimilarBy S X n α β := have ⟨U, o, h⟩ := h; ⟨U, fun x y => (o x y).mono hm, h⟩
theorem similar_symm (h : SimilarBy S X n α β) : SimilarBy S X n β α := have ⟨U, o, h⟩ := h; ⟨fun y x => U x y, fun y x => o x y, qsyl h (turned U α β)⟩
/-- α sm β . β sm γ . ⊃ . α sm γ (✱73·32), with the greater of the two orders. The variable brought in is for a term of β. -/
theorem similar_trans (hS : Low false S) (hb : b.ord < max m n) (h : SimilarBy S X m α β) (k : SimilarBy S X n β γ) : SimilarBy S X (max m n) α γ :=
  have ⟨P, o, h⟩ := h
  have ⟨Q, o', k⟩ := k
  ⟨through P Q, fun x z => .neg (.all hb fun y => .neg (.neg (.or (.neg ((o x y).mono (le_max_left' _ _))) (.neg ((o' y z).mono (le_max_right' _ _)))))), qsyl (qcomp h k) (through_oneOne hS P Q α β γ)⟩
theorem similar_refl (hS : Low false S) (ho : ∀ x, Lvl (α x) n) (hn : a.ord + 1 < n) (h : ∀ x y, QThm S (imp X (imp (ident x y) (imp (α x) (α y))))) : SimilarBy S X n α α :=
  ⟨fun x y => QF.and (α x) (ident x y), fun x _ => .neg (.or (.neg (ho x)) (.neg (.all (τ := Ty.pred1 a) hn fun _ => .or (.neg (.app1 (Nat.le_of_lt hn))) (.app1 (Nat.le_of_lt hn))))), restricted hS α h⟩
/-- α sm γ . β sm δ . γ ⊂ β . δ ⊂ α . ⊃ . α sm β (✱73·88), with an order n that is not below those of the given correlations, and above that of classes of classes of terms of α: for individuals, 3 at least -/
theorem similar_73_88 (hS : Low false S) {δ : V a → QF V} {γ' : V b → QF V} (ha : a.ord + 2 < n) (hb : b.ord < n) (h : SimilarBy S X n α γ') (k : SimilarBy S X n β δ)
    (i : QThm S (imp X (.all fun y => imp (γ' y) (β y)))) (j : QThm S (imp X (.all fun x => imp (δ x) (α x)))) : SimilarBy S X n α β :=
  have ⟨R, o, h⟩ := h
  have ⟨T, o', k⟩ := k
  ⟨joinedOf R T, joinedOf_order o o' ha hb, qsyl (qcomp (qcomp (qcomp h k) i) j) (any_order_73_88 hS R T δ γ')⟩
end
end
end WithoutRed
end PM

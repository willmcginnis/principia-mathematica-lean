import PM.WithoutRed.Induction.Ancestral
import PM.WithoutRed.Induction.Extensional
/-!
  Without the axiom of reducibility no order of classes is high enough for mathematical induction, for a relation between
  individuals, in the types of 1910 with variables for functions of every order.

  In 1925 Russell tried to do without ✱12·1, and argued that induction survives if R∗ is defined with classes of the fifth
  order: ✱89·33 `⊢ . R∗₍₅₊ₘ₎ = R∗₅`, and ✱89·34, where λ "is supposed to be of any order, however high" (Appendix B, p. 658).
  Gödel (1944) questioned the proof. That no fixed order is enough was proved by Myhill ("The Undefinability of the Set of Natural
  Numbers in the Ramified Principia", 1974). We have read him, Gödel, Landini (1996) and Hazen and Davoren (2000) only through
  Linsky, The Evolution of Principia Mathematica (2011), ch. 6.

  Beside Myhill's theorem, as Linsky reports it. His concerns the natural numbers. By Linsky's summary (p. 168) induction is not to be
  derived "using a principle of extensionality but not an axiom of reducibility, in the system of the first edition". Here R is any
  relation between individuals. Extensionality and ✱13·101 for functions of every order are granted too (`Ext`,
  PM/WithoutRed/Induction/Extensional.lean), and comprehension at every order. The axiom of infinity is not: in the structure below
  every chain is finite, and nothing is shown of a system with that axiom. The proof is another. The structure has the shape that
  Linsky describes (p. 149): a number that passes for a finite one in all classes up to one order, and not in those above.

  Which systems. The types and orders are those of 1910: each function takes arguments of one type, which has one order. ✱12·1 and
  ✱12·11 are taken away, and comprehension is granted in their place (PM/WithoutRed/Induction/Formulas.lean). That grant is ours,
  not PM's. There are variables for functions of every order, which PM holds it can do without (pp. 56, 173). μₘ, for m > 1, is
  one. PM's two accounts of F!(φ!ẑ, x) as a function of x are both covered (`Below g N`, g = `false` and g = `true`):
  - `orders_not_89`: F! may be any function of its order, and F!(φ!ẑ, x) is not counted as predicative in x;
  - `s55_not_89` (PM/WithoutRed/Induction/Page55.lean): F!(φ!ẑ, x) is predicative in x for F! of every order, and F! has to meet
    PM's condition on p. 55.
  According to Landini, and to Hazen and Davoren, Appendix B is written in another grammar, in which a function may take
  arguments of any order; they dispute what may be assumed there. About that system nothing is shown here.

  `not_reach`: for an order k and any higher order m, `xR∗ₖy . ⊃ . xR∗ₘy` is not a theorem, not even of one-one relations. The
  formula has no real variable. It is not a theorem of any system of the kind `Below g N`, k ≤ N < m. Such a system may have
  ✱12·1 for all functions of order N at most (`gap_12_1`), and at `x = a` (`gap_ident`). From it follow the same for
  ✱89·29, ✱89·33 and ✱89·34, with any order in place of PM's 3 and 5 (`no_order_enough`), and for induction by R∗ₖ at the
  property "xR∗ₘz" of z (`not_induction`).

  The structure is `chains g N` (PM/WithoutRed/Induction/Structure.lean). R is "next" in each chain, x₀ is the first member of each,
  and d the last, which in the chain n is n + 1. In each chain every class that contains the first member and is closed under "next"
  contains the last, so x₀R∗ₖd holds (`reached`). The function "some one number bounds x in all the chains" respects equality, so it is
  among those of order above N. It holds of x₀, is closed under R, and holds of d at no condition. So x₀R∗ₘd holds at none
  (`not_reached`).
-/
namespace PM
namespace WithoutRed
open QF

/-! ## Truth over one chain -/
namespace OneChain
variable (M : QStruct)
abbrev Tru (p : QF M.den) : Prop := p.evalS M = true
theorem tru_imp {p q : QF M.den} (h : Tru M p → Tru M q) : Tru M (imp p q) := by
  show (!(p.evalS M) || q.evalS M) = true
  cases e : p.evalS M with
  | false => rfl
  | true => exact h e
theorem tru_mp {p q : QF M.den} (h : Tru M (imp p q)) (k : Tru M p) : Tru M q := by
  have h : (!(p.evalS M) || q.evalS M) = true := h
  have k : p.evalS M = true := k
  rw [k] at h; exact h
theorem tru_and {p q : QF M.den} (h : Tru M p) (k : Tru M q) : Tru M (QF.and p q) := by
  show (!(!(p.evalS M) || !(q.evalS M))) = true
  have h : p.evalS M = true := h
  have k : q.evalS M = true := k
  rw [h, k]; rfl
theorem and_tru {p q : QF M.den} (h : Tru M (QF.and p q)) : Tru M p ∧ Tru M q := by
  have h : (!(!(p.evalS M) || !(q.evalS M))) = true := h
  show p.evalS M = true ∧ q.evalS M = true
  cases e : p.evalS M <;> cases f : q.evalS M <;> rw [e, f] at h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact ⟨rfl, rfl⟩
theorem tru_all {τ : Ty} {φ : M.den τ → QF M.den} (h : ∀ d, Tru M (φ d)) : Tru M (.all φ) := (M.hA τ _).mpr h
theorem all_tru {τ : Ty} {φ : M.den τ → QF M.den} (h : Tru M (.all φ)) (d : M.den τ) : Tru M (φ d) := (M.hA τ _).mp h d
theorem tru_orl {p q : QF M.den} (h : Tru M p) : Tru M (.or p q) := by
  show (p.evalS M || q.evalS M) = true
  have h : p.evalS M = true := h
  rw [h]; rfl
theorem tru_ex {τ : Ty} {φ : M.den τ → QF M.den} (d : M.den τ) (h : Tru M (φ d)) : Tru M (ex φ) := by
  show (!(M.A τ fun x => !((φ x).evalS M))) = true
  cases e : M.A τ (fun x => !((φ x).evalS M)) with
  | false => rfl
  | true =>
    have h : (φ d).evalS M = true := h
    have k : (!((φ d).evalS M)) = true := (M.hA τ _).mp e d
    rw [h] at k; exact nomatch k
theorem ident_refl {a : Ty} (x : M.den a) : Tru M (ident x x) := tru_all M fun _ => tru_imp M id
end OneChain
open OneChain

/-! ## The relation, the first member and the last -/
/-- "y is the next after x", as a truth table over the chain n. -/
def nextC (n : Nat) : (chainS n).den (Ty.pred2 .ind .ind) :=
  Shp.lam (Shp.chain (n + 1)) ((Shp.chain (n + 1)).pow .bool) fun x =>
    Shp.lam (Shp.chain (n + 1)) .bool fun y => Nat.beq (Shp.num (n + 1) y) (Shp.num (n + 1) x + 1)
theorem nextC_ap (n : Nat) (x y : (chainS n).den .ind) :
    (chainS n).ap2 (nextC n) x y = Nat.beq (Shp.num (n + 1) y) (Shp.num (n + 1) x + 1) :=
  (congrArg (fun f => Shp.ap (Shp.chain (n + 1)) .bool f y) (Shp.ap_lam (Shp.chain (n + 1)) _ _ x)).trans
    (Shp.ap_lam (Shp.chain (n + 1)) .bool _ y)
/-- `Nat.beq_refl` of Lean core uses `propext`, so it is proved again. -/
theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n
theorem nextC_iff (n : Nat) (x y : (chainS n).den .ind) :
    Tru (chainS n) (.app2 (nextC n) x y) ↔ Shp.num (n + 1) y = Shp.num (n + 1) x + 1 :=
  ⟨fun h => Nat.eq_of_beq_eq_true ((nextC_ap n x y).symm.trans h), fun h => (nextC_ap n x y).trans (h ▸ beq_self _)⟩
/-- "Next" is one-one. -/
theorem nextC_oneMany (n : Nat) : Tru (chainS n) (oneMany (nextC n)) :=
  tru_all _ fun x => tru_all _ fun y => tru_all _ fun z => tru_imp _ fun h =>
    have ⟨h, k⟩ := and_tru _ h
    have e : x = y := Shp.num_inj (n + 1) (Nat.succ.inj (((nextC_iff n x z).mp h).symm.trans ((nextC_iff n y z).mp k)))
    e ▸ ident_refl _ x
theorem nextC_manyOne (n : Nat) : Tru (chainS n) (manyOne (nextC n)) :=
  tru_all _ fun x => tru_all _ fun y => tru_all _ fun z => tru_imp _ fun h =>
    have ⟨h, k⟩ := and_tru _ h
    have e : y = z := Shp.num_inj (n + 1) (((nextC_iff n x y).mp h).trans ((nextC_iff n x z).mp k).symm)
    e ▸ ident_refl _ y
/-- In a chain a class that contains the first member and is closed under "next" contains every member, whatever its order. -/
theorem nextC_anc (j n : Nat) : Tru (chainS n) (anc j (nextC n) (Shp.fst (n + 1)) (Shp.last (n + 1))) :=
  tru_and _ (tru_ex _ (.inr (Shp.fst n)) (tru_orl _ ((nextC_iff n _ _).mpr (congrArg (· + 1) (Shp.num_fst n)))))
    (tru_all _ fun μ => tru_imp _ fun h =>
      have ⟨hc, h0⟩ := and_tru _ h
      have all : ∀ i (x : (chainS n).den .ind), Shp.num (n + 1) x = i → Tru (chainS n) (.app1 μ x) := fun i => by
        induction i with
        | zero => exact fun x e => (Shp.num_inj (n + 1) (e.trans (Shp.num_fst (n + 1)).symm) : x = Shp.fst (n + 1)) ▸ h0
        | succ i ih =>
          intro x e
          have ⟨y, hy⟩ := Shp.num_pred (n + 1) x e
          exact tru_mp _ (all_tru _ (all_tru _ hc y) x) (tru_and _ (ih y hy) ((nextC_iff n y x).mpr (e.trans (congrArg (· + 1) hy.symm))))
      all _ _ rfl)

/-! ## A formula in variables of order N at most, over each chain -/
variable {g : Bool} {N : Nat}
/-- The formula p has the truth value of the statement that is true at the chain n if p' n is true over that chain. -/
def Tr (p : QF (denC g N)) (p' : ∀ n, QF (chainS n).den) : Prop :=
  FV.Eqv ((chains g N).eval p) (lift fun n => (p' n).evalS (chainS n))
theorem Tr.neg {p : QF (denC g N)} {p' : ∀ n, QF (chainS n).den} (h : Tr p p') : Tr (.neg p) fun n => .neg (p' n) :=
  (FV.Eqv.neg h).trans (lift_neg _)
theorem Tr.or {p q : QF (denC g N)} {p' q' : ∀ n, QF (chainS n).den} (h : Tr p p') (k : Tr q q') : Tr (.or p q) fun n =>
    .or (p' n) (q' n) :=
  (FV.Eqv.or h k).trans (lift_or _ _)
theorem Tr.all {τ : Ty} (hτ : τ.ord ≤ N) {φ : denC g N τ → QF (denC g N)} {φ' : ∀ n, (chainS n).den τ → QF (chainS n).den}
    (h : ∀ d, Tr (φ d) fun n => φ' n (seq d n)) : Tr (.all φ) fun n => .all (φ' n) := fun s =>
  all_step hτ (b := fun n d => (φ' n d).evalS (chainS n)) (fun d => FV.Eqv.at (h d)) s (infConds.refl s)
theorem Tr.imp {p q : QF (denC g N)} {p' q' : ∀ n, QF (chainS n).den} (h : Tr p p') (k : Tr q q') : Tr (imp p q) fun n =>
    imp (p' n) (q' n) :=
  h.neg.or k
theorem Tr.and {p q : QF (denC g N)} {p' q' : ∀ n, QF (chainS n).den} (h : Tr p p') (k : Tr q q') :
    Tr (QF.and p q) fun n => QF.and (p' n) (q' n) := (h.neg.or k.neg).neg
theorem Tr.ex {τ : Ty} (hτ : τ.ord ≤ N) {φ : denC g N τ → QF (denC g N)} {φ' : ∀ n, (chainS n).den τ → QF (chainS n).den}
    (h : ∀ d, Tr (φ d) fun n => φ' n (seq d n)) : Tr (ex φ) fun n => ex (φ' n) := (Tr.all hτ fun d => (h d).neg).neg
theorem Tr.app1 {a : Ty} {j : Nat} (h : (Ty.fn1 a j).ord ≤ N) (f : denC g N (.fn1 a j)) (x : denC g N a) :
    Tr (.app1 f x) fun n => .app1 (seq f n) (seq x n) := .of_eq (ap1_low h f x)
theorem Tr.app2 {a b : Ty} {j : Nat} (h : (Ty.fn2 a b j).ord ≤ N) (f : denC g N (.fn2 a b j)) (x : denC g N a) (y : denC g N b) :
    Tr (.app2 f x y) fun n => .app2 (seq f n) (seq x n) (seq y n) := .of_eq (ap2_low h f x y)
/-- A formula true over every chain is valid. -/
theorem Tr.valid {p : QF (denC g N)} {p' : ∀ n, QF (chainS n).den} (h : Tr p p') (k : ∀ n, (p' n).evalS (chainS n) = true) :
    ((chains g N).eval p).Valid := fun s => (h s).mpr (lift_valid k s)

/-! ## The chains in the structure -/
section
variable (hN : 0 < N)
theorem ord_rel (hN : 0 < N) : (Ty.pred2 .ind .ind).ord ≤ N := hN
/-- "Next", in all the chains at once. -/
def next : denC g N (Ty.pred2 .ind .ind) := ofSeq (lowT_of (ord_rel hN)) nextC
theorem seq_next (n : Nat) : seq (next (g := g) hN) n = nextC n := seq_at _ _ n
/-- The first member of each chain, and the last. -/
def first (g : Bool) (N : Nat) : denC g N .ind := fun n => Shp.fst (n + 1)
def lastD (g : Bool) (N : Nat) : denC g N .ind := fun n => Shp.last (n + 1)
end

theorem tr_ident (hN : 0 < N) (x y : denC g N .ind) : Tr (ident x y) fun n => ident (seq x n) (seq y n) :=
  Tr.all hN fun φ => (Tr.app1 hN φ x).imp (Tr.app1 hN φ y)
theorem tr_oneMany (hN : 0 < N) (R : denC g N (Ty.pred2 .ind .ind)) : Tr (oneMany R) fun n => oneMany (seq R n) :=
  Tr.all (Nat.zero_le N) fun x => Tr.all (Nat.zero_le N) fun y => Tr.all (Nat.zero_le N) fun z =>
    ((Tr.app2 hN R x z).and (Tr.app2 hN R y z)).imp (tr_ident hN x y)
theorem tr_manyOne (hN : 0 < N) (R : denC g N (Ty.pred2 .ind .ind)) : Tr (manyOne R) fun n => manyOne (seq R n) :=
  Tr.all (Nat.zero_le N) fun x => Tr.all (Nat.zero_le N) fun y => Tr.all (Nat.zero_le N) fun z =>
    ((Tr.app2 hN R x y).and (Tr.app2 hN R x z)).imp (tr_ident hN y z)
theorem ord_mu {j : Nat} (h : j < N) : (Ty.fn1 .ind j).ord ≤ N := by
  show 0 + 1 + j ≤ N
  rw [Nat.zero_add, Nat.add_comm]; exact h
theorem ord_mu' {i : Nat} (h : N ≤ i) : N < (Ty.fn1 .ind i).ord := by
  show N < 0 + 1 + i
  rw [Nat.zero_add, Nat.add_comm]; exact Nat.lt_succ_of_le h
theorem tr_anc {j : Nat} (h : j < N) (R : denC g N (Ty.pred2 .ind .ind)) (x y : denC g N .ind) :
    Tr (anc j R x y) fun n => anc j (seq R n) (seq x n) (seq y n) :=
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le j) h
  (Tr.ex (Nat.zero_le N) fun u => (Tr.app2 hN R x u).or (Tr.app2 hN R u x)).and
    (Tr.all (ord_mu h) fun μ => ((Tr.all (Nat.zero_le N) fun z => Tr.all (Nat.zero_le N) fun w =>
      ((Tr.app1 (ord_mu h) μ z).and (Tr.app2 hN R z w)).imp (Tr.app1 (ord_mu h) μ w)).and (Tr.app1 (ord_mu h) μ x)).imp
        (Tr.app1 (ord_mu h) μ y))

/-- "Next" is one-one in the structure. -/
theorem next_oneOne (hN : 0 < N) : ((chains g N).eval (QF.and (oneMany (next hN)) (manyOne (next hN)))).Valid :=
  ((tr_oneMany hN _).and (tr_manyOne hN _)).valid fun n => tru_and _
    ((seq_next hN n).symm ▸ nextC_oneMany n) ((seq_next hN n).symm ▸ nextC_manyOne n)
/-- For an order N at most, the last members are reached from the first. -/
theorem reached {j : Nat} (h : j < N) (hN : 0 < N) : ((chains g N).eval (anc j (next hN) (first g N) (lastD g N))).Valid :=
  (tr_anc h _ _ _).valid fun n => (seq_next hN n).symm ▸ nextC_anc j n

/-! ## The function that shows the gap -/
/-- "Some one number bounds x in the chains." -/
def bounded (x : denC g N .ind) : FV infConds :=
  (FV.all fun m : Nat => (lift fun n => Nat.ble (Shp.num (n + 1) (x n)) m).neg).neg
/-- It respects equality: if x and x' are the same at almost all chains, a number that bounds the one there bounds the other. -/
theorem bounded_resp : Resp1 (vals g N .ind) bounded := by
  have h {x x' : denC g N .ind} {s : InfSet} (h : EqS x x' s) (k : (bounded x).val s) : (bounded x').val s := fun t ht hw =>
    k t ht fun m q hq hz => hw m q hq (lift_mono (fun n e => (Shp.eq_of_beq (shC n .ind) (and_right e) : x n = x' n) ▸ and_left e)
      ((lift_and _ _ q).mp ⟨hz, h.mono (infConds.trans ht hq)⟩))
  exact fun x x' s e t ht => ⟨h (EqS.mono (τ := .ind) e ht), h (EqS.mono (τ := .ind) e ht).symm⟩
/-- For an order above N it is a function of the structure. -/
def bnd {i : Nat} (h : N ≤ i) : denC g N (.fn1 .ind i) := high1 (highT_of (ord_mu' h)) ⟨bounded, bounded_resp⟩
theorem ap_bnd {i : Nat} (h : N ≤ i) (x : denC g N .ind) : (chains g N).ap1 (bnd h) x = bounded x := ap_high1 _ _ x
theorem bounded_first : (bounded (first g N)).Valid := fun _ t _ k =>
  k 0 t (infConds.refl t) (lift_true fun n _ => (Shp.num_fst (n + 1)).symm ▸ rfl)
theorem bounded_step {z w : denC g N .ind} {s : InfSet} (h : (bounded z).val s)
    (k : (lift fun n => Nat.beq (Shp.num (n + 1) (w n)) (Shp.num (n + 1) (z n) + 1)).val s) : (bounded w).val s := fun t ht hw =>
  h t ht fun m q hq hz => hw (m + 1) q hq (lift_mono (fun n e => by
      have e1 := Nat.eq_of_beq_eq_true (and_right e)
      have e2 := Nat.le_of_ble_eq_true (and_left e)
      exact Nat.ble_eq_true_of_le (e1 ▸ Nat.succ_le_succ e2))
    ((lift_and _ _ q).mp ⟨hz, (lift _).mono (infConds.trans ht hq) k⟩))
theorem bounded_last {s : InfSet} (h : (bounded (lastD g N)).val s) : False :=
  h s (infConds.refl s) fun m t _ k => k (above t m) (fun _ h => h.1) fun n hn =>
    match e : Nat.ble (Shp.num (n + 1) (Shp.last (n + 1))) m with
    | false => e
    | true => (Nat.not_succ_le_self n (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Shp.num_last (n + 1)).symm)
        (Nat.le_of_ble_eq_true e)) hn.2)).elim
/-- For an order above N, the last members are not reached from the first, at any condition. -/
theorem not_reached {i : Nat} (h : N ≤ i) (hN : 0 < N) {s : InfSet}
    (k : ((chains g N).eval (anc i (next hN) (first g N) (lastD g N))).val s) :
    False := by
  have ap (x : denC g N .ind) (t : InfSet) : ((chains g N).eval (.app1 (bnd h) x)).val t ↔ (bounded x).val t :=
    (FV.Eqv.of_eq (ap_bnd h x)) t
  refine bounded_last ((ap _ s).mp (FV.imp_elim (((chains g N).and_elim k).2 (bnd h)) (infConds.refl s)
    ((chains g N).and_intro (fun z w => FV.imp_intro fun t _ e => ?_) ((ap _ s).mpr (bounded_first s)))))
  have ⟨e1, e2⟩ := (chains g N).and_elim e
  exact (ap w t).mpr (bounded_step ((ap z t).mp e1) (lift_mono (fun n e => (seq_next hN n ▸ nextC_ap n (z n) (w n)) ▸ e)
    ((Tr.app2 hN (next hN) z w t).mp e2)))

/-! ## No order is enough -/
section statements
variable {V : Ty → Type}
/-- `R ∈ 1 → Cls . R ∈ Cls → 1 . ⊃ : xR∗ₖy . ⊃ . xR∗ₘy`, for all R, x and y, with k = j + 1 and m = i + 1: what is reached
    by classes of order k is reached by those of order m, for a one-one relation. -/
abbrev reach (j i : Nat) : QF V := .all (τ := Ty.pred2 .ind .ind) fun R => .all fun x => .all fun y =>
  imp (QF.and (oneMany R) (manyOne R)) (imp (anc j R x y) (anc i R x y))
/-- The same under the hypothesis of ✱89·29, `R ∈ (1 → Cls) ∪ (Cls → 1)`. -/
abbrev reach' (j i : Nat) : QF V := .all (τ := Ty.pred2 .ind .ind) fun R => .all fun x => .all fun y =>
  imp (.or (oneMany R) (manyOne R)) (imp (anc j R x y) (anc i R x y))
/-- Induction by R∗ₖ at the property "reached from x by classes of order m", λz . = . xR∗ₘz:
    `xR∗ₖy : λz . zRw . ⊃_{z,w} . λw : λx : ⊃ . λy`, for all one-one R and all x and y; k = j + 1, m = i + 1. -/
abbrev inductionAt (j i : Nat) : QF V := .all (τ := Ty.pred2 .ind .ind) fun R => .all fun x => .all fun y =>
  imp (QF.and (oneMany R) (manyOne R)) (imp (anc j R x y) (Here R (fun z => anc i R x z) x y))
end statements

theorem not_valid_reach {j i : Nat} (hj : j < N) (hi : N ≤ i) : ¬ ((chains g N).eval (reach j i)).Valid := fun h =>
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have h1 := FV.valid_mp (next_oneOne hN) fun s => h s (next hN) (first g N) (lastD g N)
  not_reached hi hN (FV.valid_mp (reached hj hN) h1 every)
/-- If `reach j i` follows from p with comprehension by orders for functions of one argument, then p does not follow from the
    theorems of a system of the kind `Below g N` with ✱13·101 for functions of every order and extensionality. -/
theorem refute_reach {j i : Nat} (hj : j < N) (hi : N ≤ i) {S : Sys (denC g N)} (hS : Below g N S) {p : QF (denC g N)}
    (h : QThm sysOne (imp p (reach j i))) (hp : From S Ext p) : False :=
  not_valid_reach hj hi (FV.valid_mp (from_sound hS hp) (chains_sound (below_one g N) h))
/-- What does not follow with the propositions added is not a theorem without them. -/
theorem not_thm {Sf : (V : Ty → Type) → Sys V} {p : ∀ V : Ty → Type, QF V} (h : ¬ ∀ V, From (Sf V) Ext (p V)) : ¬ ∀ V, QThm (Sf V) (p V) :=
  fun k => h fun V => .thm (k V)

section
variable {j i : Nat} (hj : j < N) (hi : N ≤ i) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, Below g N (Sf V))
include hj hi hS
/-- For orders k ≤ N < m, `xR∗ₖy . ⊃ . xR∗ₘy` is not a theorem of these systems, for relations between individuals, not even of
    one-one relations, and not with ✱13·101 for functions of every order and extensionality added; k = j + 1 and m = i + 1. The
    systems have neither ✱12·1 nor ✱12·11 as an axiom. Given k and m, any N from k up to m − 1 will do. -/
theorem not_reach : ¬ ∀ V, From (Sf V) Ext (reach j i) := fun h => not_valid_reach hj hi (from_sound (hS _) (h _))
/-- Nor is it a theorem of them under PM's own hypothesis, `R ∈ (1 → Cls) ∪ (Cls → 1)`. -/
theorem not_reach' : ¬ ∀ V, From (Sf V) Ext (reach' j i) := fun h => refute_reach hj hi (hS _)
  (q10_11_27 fun R => q10_11_27 fun _ => q10_11_27 fun _ =>
    QThm.mp (qsyl (QL.t3_26 (oneMany R) (manyOne R)) (QL.t2_2 _ _)) (QL.t2_06 _ _ _)) (h _)
/-- Induction by R∗ₖ is not a theorem of these systems at the property "reached from x by classes of order m". That this property is
    closed under R, and that it holds of x if x belongs to the field, are theorems (`anc_step`, `anc_refl`). -/
theorem not_induction : ¬ ∀ V, From (Sf V) Ext (inductionAt j i) := fun h => refute_reach hj hi (hS _)
  (q10_11_27 fun R => q10_11_27 fun x => q10_11_27 fun y =>
    have h1 : QThm sysOne (imp (imp (anc j R x y) (Here R (fun z => anc i R x z) x y)) (imp (anc j R x y) (anc i R x y))) :=
      curryE (mpE (mpE (QL.t3_26 _ _) (QL.t3_27 _ _))
        (qcomp (underE _ (q11_11 fun z w => anc_step i R x z w)) (sndE (anc_refl j i R x y))))
    QThm.mp h1 (QL.t2_05 _ _ _)) (h _)
/-- That some function of order k has the values of "reached from x by classes of order m" is not a theorem of these systems. -/
theorem not_repAt : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (x : V .ind), RepAt (Sf V) j fun z => anc i R x z := fun h =>
  not_induction hj hi Sf hS fun V => .thm (q10_11 fun R => q10_11 fun x => q10_11 fun y => underE _ (anc_rep j R x y _ (h V R x)))
/-- ✱89·34 is not a theorem of these systems, for λ of an order i + 1 above N. PM's proposition is `p89_34 4 i`. Its induction runs
    from x down to y, so the proof uses it at ∼μ. -/
theorem not_89_34 : ¬ ∀ V, From (Sf V) Ext (p89_34 j i) := fun h => refute_reach hj hi (hS _)
  (q10_11_21 fun R => q10_11_21 fun x => q10_11_21 fun y => curryE (fstE (curryE
    (qcomp (sndE (QL.t3_26 _ _)) (q10_11_21 fun μ => mpE (fstE
      (qsyl (down_rep R x y (fun z => .neg (.app1 μ z))
          (.compr1 rfl _ (Wr.neg (.app1 (.con μ) (.plc .z) (Nat.le_refl _))))) (down_here j R (fun z => .app1 μ z) x y)))
      (QL.t3_27 _ _)))))) (h _)
end

/-! ## ✱89·29 and ✱89·33 -/
section
variable {j m : Nat} (hj : j < N) (hm : N ≤ j + m) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, Below g N (Sf V))
include hj hm hS
/-- ✱89·33, `R∗₍ₖ₊ₘ₎ = R∗ₖ`, is not a theorem of these systems, for k ≤ N < k + m, k = j + 1. PM's proposition has 5 for
    k. The equation is read here as an equivalence for all terms. -/
theorem not_89_33' : ¬ ∀ V, From (Sf V) Ext (p89_33' j m) := fun h => refute_reach hj hm (hS _)
  (q10_11_27 fun R => q10_11_21 fun x => q10_11_21 fun y =>
    qsyl (q11_1 (fun x y => iff (anc (j + m) R x y) (anc j R x y)) x y) (qsyl (QL.t3_27 _ _) (QL.t2_02 _ _))) (h _)
/-- ✱89·29, `R ∈ (1 → Cls) ∪ (Cls → 1) . ⊃ . R∗₍ₖ₊ₘ₎ = R∗ₖ`, is not a theorem of them either. PM's proposition has 3 for k. The
    equation is read in the same way. -/
theorem not_89_29' : ¬ ∀ V, From (Sf V) Ext (p89_29' j m) := fun h => refute_reach hj hm (hS _)
  (q10_11_27 fun R => q10_11_21 fun x => q10_11_21 fun y => curryE
    (qsyl (mpE (fstE (idE _)) (sndE (qsyl (QL.t3_26 _ _) (QL.t2_2 _ _))))
      (qsyl (q11_1 (fun x y => iff (anc (j + m) R x y) (anc j R x y)) x y) (QL.t3_27 _ _)))) (h _)
/-- ✱89·33 with the equation of ✱21·01 and ✱13·01; PM's proposition is `p89_33 4 m`. With those definitions and without
    ✱12·11 an equation x̂ŷψ(x, y) = x̂ŷψ(x, y) need not be a theorem either (docs/REDUCIBILITY_MAP.md, ✱21·2).
    `not_89_33'` does not turn on that. -/
theorem not_89_33 : ¬ ∀ V, From (Sf V) Ext (p89_33 j m) := fun h => refute_reach hj hm (hS _)
  (q10_11_27 fun R => q10_11_21 fun x => q10_11_21 fun y =>
    qsyl (relEq_same orders_one (anc (j + m) R) (anc j R))
      (qsyl (q11_1 (fun x y => iff (anc (j + m) R x y) (anc j R x y)) x y) (qsyl (QL.t3_27 _ _) (QL.t2_02 _ _)))) (h _)
/-- ✱89·29 with the same equation; PM's proposition is `p89_29 2 m`. -/
theorem not_89_29 : ¬ ∀ V, From (Sf V) Ext (p89_29 j m) := fun h => refute_reach hj hm (hS _)
  (q10_11_27 fun R => q10_11_21 fun x => q10_11_21 fun y => curryE
    (qsyl (mpE (fstE (idE _)) (sndE (qsyl (QL.t3_26 _ _) (QL.t2_2 _ _))))
      (qsyl (relEq_same orders_one (anc (j + m) R) (anc j R))
        (qsyl (q11_1 (fun x y => iff (anc (j + m) R x y) (anc j R x y)) x y) (QL.t3_27 _ _))))) (h _)
end

/-! ## One system for all orders -/
/-- The main theorem. In a system that is of the kind `Below g N` for every N, with ✱13·101 for functions of every order and
    extensionality added, PM's ✱89·29, ✱89·33 and ✱89·34 are not theorems, for relations between individuals, whatever number
    stands for 3 and for 5, and whatever m > 0 is. PM's are `p89_29 2 m`, `p89_33 4 m` and `p89_34 4 (4 + m)`. -/
theorem no_order_enough {g : Bool} (Sf : (V : Ty → Type) → Sys V) (hS : ∀ N V, Below g N (Sf V)) (j m : Nat) (hm : 0 < m) :
    (¬ ∀ V, From (Sf V) Ext (p89_29 j m)) ∧ (¬ ∀ V, From (Sf V) Ext (p89_33 j m)) ∧ ¬ ∀ V, From (Sf V) Ext (p89_34 j (j + m)) :=
  have h : j + 1 ≤ j + m := Nat.add_le_add_left hm j
  ⟨not_89_29 (Nat.lt_succ_self j) h Sf (hS _), not_89_33 (Nat.lt_succ_self j) h Sf (hS _), not_89_34 (Nat.lt_succ_self j) h Sf (hS _)⟩
/-- So in the system with comprehension at every order for the formulas written out, and without ✱12·1 and ✱12·11; also with apparent
    variables of the type's own order admitted (`sysOwn`). -/
theorem orders_not_89 (j m : Nat) (hm : 0 < m) :
    (¬ ∀ V, From (sysOrders (V := V)) Ext (p89_29 j m)) ∧ (¬ ∀ V, From (sysOrders (V := V)) Ext (p89_33 j m)) ∧
      ¬ ∀ V, From (sysOrders (V := V)) Ext (p89_34 j (j + m)) := no_order_enough _ (fun N _ => below_sys N) j m hm
theorem own_not_89 (j m : Nat) (hm : 0 < m) :
    (¬ ∀ V, From (sysOwn (V := V)) Ext (p89_29 j m)) ∧ (¬ ∀ V, From (sysOwn (V := V)) Ext (p89_33 j m)) ∧
      ¬ ∀ V, From (sysOwn (V := V)) Ext (p89_34 j (j + m)) := no_order_enough _ (fun N _ => below_own N) j m hm

/-! ## How much of ✱12·1 the systems may have -/
section
variable {V : Ty → Type} {a b : Ty}
/-- In `sysGap N`, which is of the kind `Below false N`, ✱12·1 holds for every function of order N at most, and at every
    formula written out for an argument of order N or higher. -/
theorem gap_12_1 {j : Nat} (h : (Ty.fn1 a j).ord ≤ N) (φ : V (.fn1 a j)) : Rep1 (sysGap N) fun x => .app1 φ x :=
  .compr1 rfl _ ⟨⟨false, N, N + 1, .app1 (.con φ) (.plc .z) h⟩, fun _ => .app1 (.con φ) (.plc .z) h⟩
theorem gap_12_11 {j : Nat} (h : (Ty.fn2 a b j).ord ≤ N) (φ : V (.fn2 a b j)) : Rep2 (sysGap N) fun x y => .app2 φ x y :=
  .compr2 rfl _ ⟨⟨false, N, N + 1, .app2 (.con φ) (.plc .z) (.plc (.s .z)) h⟩, fun _ => .app2 (.con φ) (.plc .z) (.plc (.s .z)) h⟩
theorem gap_12_1_above (h : N ≤ a.ord) (ψ : V a → QF V) (hψ : Out1 ψ) : Rep1 (sysGap N) ψ :=
  .compr1 rfl _ ⟨hψ, fun k => (Nat.not_succ_le_self _ (Nat.le_trans k h)).elim⟩
/-- At `x = a`, where ✱12·1 fails in the structure of PM/WithoutRed/Periodic.lean, it is a theorem of `sysGap N`. So induction
    may fail where ✱12·1 holds at `x = a`. -/
theorem gap_ident (hN : 0 < N) (c : V .ind) : Rep1 (sysGap N) fun x => ident x c :=
  have h : Wide false N (N + 1) (Γ := [.ind]) fun v => ident (V := V) v.1 c :=
    .all (Nat.lt_succ_of_le hN) (.or (.neg (.app1 (.plc .z) (.plc (.s .z)) hN)) (.app1 (.plc .z) (.con c) hN))
  .compr1 rfl _ ⟨⟨_, _, _, h⟩, fun _ => h⟩
end
end WithoutRed
end PM

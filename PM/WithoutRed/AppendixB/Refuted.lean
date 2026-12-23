import PM.WithoutRed.Induction.Refuted
import PM.WithoutRed.AppendixB.Inductive
import PM.WithoutRed.AppendixB.Structure
/-!
  Induction in the grammar of Appendix B without the axiom of reducibility and without extensionality in Landini's form: no order of
  classes is enough.

  The system is `Full` (PM/WithoutRed/AppendixB/Grammar.lean): a function may take arguments of every order; comprehension by orders,
  with apparent variables of the function's own order too; ✱13·101 for individuals and formulas of every order; and `ExtLow`, by which
  functions that have the same values for the arguments of some order may replace each other where no variable is of higher order. In it
  - `xR∗ₖy . ⊃ . xR∗ₘy` for k < m is not a theorem, not even of one-one relations (`not_reach`);
  - ✱89·29, ✱89·33 and ✱89·34 are not theorems, whatever orders stand for 3 and 5 (`not_89_29`, `not_89_33`, `not_89_34`);
  - induction by R∗ₖ is not a theorem for a class of higher order (`not_ind`);
  - no single formula written out has what is asked of R∗ (`no_formula`);
  - ✱89·17, that a part of an inductive class is inductive, is not a theorem for a part of high enough order (`not_89_17`), though ✱89·12 is
    one (`p89_12`);
  - ✱12·1, `ExtLandini`, the implication (A) of p. xl and ✱13·101 for functions of functions are not theorems either (`not_red`,
    `not_extLandini`, `not_inferA`, `not_idnFunctions`).
  Linsky (2011, p. 168) leaves it open "whether some other plausible extensional system of ramified type theory" has induction, and
  refers to Hazen (2004) "for the negative conjecture". Whether `Full` is Hazen's system without class abstracts we cannot say, as we know
  that system from Linsky's quotations only (pp. 159, 160). Of his own system Hazen wrote that "it is clear (by the argument from the Second
  Incompleteness Theorem) that full PA is not interpretable" in it (message to the FOM list, 2007). That is about the natural numbers and
  the axiom of infinity. Here the axiom of infinity is not granted, and nothing is shown of the natural numbers, which are classes of
  classes.

  The structure is that of PM/WithoutRed/AppendixB/Structure.lean, and the relation, the members x₀ and d and the function "some one number
  bounds x in all the chains" are those of PM/WithoutRed/Induction/Refuted.lean. Every class of an order N at most that holds of the
  first members and is closed under "next" holds of the last, chain by chain. The function "bounded" is a class of every order above N.
-/
namespace PM
namespace AppendixB
open WithoutRed

/-! ## Truth over one chain -/
/-- The variables of every order take the tables of their type. -/
abbrev Tabs (n : Nat) : Vars := fun a _ => Tab n a
def evC (n : Nat) : BF (Tabs n) → Bool
  | .app1 f x => at1 f x
  | .app2 f x y => at2 f x y
  | .neg p => !(evC n p)
  | .or p q => evC n p || evC n q
  | .all φ => allT fun x => evC n (φ x)
abbrev Tru {n : Nat} (p : BF (Tabs n)) : Prop := evC n p = true
section
variable {n : Nat} {p q : BF (Tabs n)}
theorem tru_imp (h : Tru p → Tru q) : Tru (imp p q) := by
  show (!(evC n p) || evC n q) = true
  cases e : evC n p with
  | false => rfl
  | true => exact h e
theorem tru_mp (h : Tru (imp p q)) (k : Tru p) : Tru q := by
  have h : (!(evC n p) || evC n q) = true := h
  have k : evC n p = true := k
  rw [k] at h; exact h
theorem tru_and (h : Tru p) (k : Tru q) : Tru (and p q) := by
  show (!(!(evC n p) || !(evC n q))) = true
  have h : evC n p = true := h
  have k : evC n q = true := k
  rw [h, k]; rfl
theorem and_tru (h : Tru (and p q)) : Tru p ∧ Tru q := by
  have h : (!(!(evC n p) || !(evC n q))) = true := h
  show evC n p = true ∧ evC n q = true
  cases e : evC n p <;> cases f : evC n q <;> rw [e, f] at h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact ⟨rfl, rfl⟩
theorem tru_all {a : STy} {o : Ord a} {φ : Tab n a → BF (Tabs n)} (h : ∀ d, Tru (φ d)) : Tru (.all (o := o) φ) := allT_iff.mpr h
theorem all_tru {a : STy} {o : Ord a} {φ : Tab n a → BF (Tabs n)} (h : Tru (.all (o := o) φ)) (d : Tab n a) : Tru (φ d) :=
  (allT_iff (g := fun x => evC n (φ x))).mp h d
theorem tru_orl (h : Tru p) : Tru (.or p q) := by
  show (evC n p || evC n q) = true
  have h : evC n p = true := h
  rw [h]; rfl
theorem tru_orr (h : Tru q) : Tru (.or p q) := by
  show (evC n p || evC n q) = true
  have h : evC n q = true := h
  rw [h]; cases evC n p <;> rfl
theorem or_tru (h : Tru (.or p q)) : Tru p ∨ Tru q := by
  have h : (evC n p || evC n q) = true := h
  show evC n p = true ∨ evC n q = true
  cases e : evC n p with
  | true => exact .inl rfl
  | false => rw [e] at h; exact .inr h
theorem tru_neg (h : ¬ Tru p) : Tru (.neg p) := by
  show (!(evC n p)) = true
  cases e : evC n p with
  | false => rfl
  | true => exact (h e).elim
theorem neg_tru (h : Tru (.neg p)) : ¬ Tru p := fun k => by
  have h : (!(evC n p)) = true := h
  have k : evC n p = true := k
  rw [k] at h; exact nomatch h
theorem tru_ex {a : STy} {o : Ord a} {φ : Tab n a → BF (Tabs n)} (d : Tab n a) (h : Tru (φ d)) : Tru (ex (o := o) φ) :=
  tru_neg fun k => neg_tru (all_tru k d) h
theorem ident_refl' (x : Tab n .ind) : Tru (ident x x) := tru_all fun _ => tru_imp id
theorem eq_of_ident {x y : Tab n .ind} (h : Tru (ident x y)) : x = y :=
  eq_of_beqT ((at_tab1 (fun z => beqT x z) y).symm.trans (tru_mp (all_tru h (tab1 fun z => beqT x z))
    ((at_tab1 (fun z => beqT x z) x).trans (beqT_refl x))))
end

/-! ## Formulas in variables of order N at most, over each chain -/
variable {N : Nat}
/-- p has the truth value of the statement that holds at the chain n if p' n is true over it. -/
def Tr (p : BF (Val N)) (p' : ∀ n, BF (Tabs n)) : Prop := FV.Eqv (eval p) (lift fun n => evC n (p' n))
namespace Tr
variable {p q : BF (Val N)} {p' q' : ∀ n, BF (Tabs n)}
theorem neg (h : Tr p p') : Tr (.neg p) fun n => .neg (p' n) := (FV.Eqv.neg h).trans (lift_neg _)
theorem or (h : Tr p p') (k : Tr q q') : Tr (.or p q) fun n => .or (p' n) (q' n) := (FV.Eqv.or h k).trans (lift_or _ _)
theorem imp (h : Tr p p') (k : Tr q q') : Tr (imp p q) fun n => imp (p' n) (q' n) := h.neg.or k
theorem and (h : Tr p p') (k : Tr q q') : Tr (and p q) fun n => and (p' n) (q' n) := (h.neg.or k.neg).neg
theorem iff (h : Tr p p') (k : Tr q q') : Tr (iff p q) fun n => iff (p' n) (q' n) := (h.imp k).and (k.imp h)
theorem all {a : STy} {o : Ord a} (ho : lev o ≤ N) {φ : Val N a o → BF (Val N)} {φ' : ∀ n, Tab n a → BF (Tabs n)}
    (h : ∀ x s, Low a x.d s → Tr (φ x) fun n => φ' n (s n)) : Tr (.all φ) fun n => .all (o := o) (φ' n) :=
  all_step ho (b := fun n z => evC n (φ' n z)) h
theorem ex {a : STy} {o : Ord a} (ho : lev o ≤ N) {φ : Val N a o → BF (Val N)} {φ' : ∀ n, Tab n a → BF (Tabs n)}
    (h : ∀ x s, Low a x.d s → Tr (φ x) fun n => φ' n (s n)) : Tr (ex φ) fun n => ex (o := o) (φ' n) := (all ho fun x s hx => (h x s hx).neg).neg
theorem app1 {a : STy} {k l : Nat} {o : Ord a} {f : Val N (.fn1 a) k} {x : Val N a o} {s : Seq (.fn1 a)} {t : Seq a}
    (hf : Low (.fn1 a) f.d s) (hx : Low a x.d t) : Tr (.app1 f x) fun n => .app1 (k := l) (o := o) (s n) (t n) := hf _ _ hx
theorem app2 {a b : STy} {k l : Nat} {o : Ord a} {u : Ord b} {f : Val N (.fn2 a b) k} {x : Val N a o} {y : Val N b u}
    {s : Seq (.fn2 a b)} {t : Seq a} {w : Seq b} (hf : Low (.fn2 a b) f.d s) (hx : Low a x.d t) (hy : Low b y.d w) :
    Tr (.app2 f x y) fun n => .app2 (k := l) (o := o) (u := u) (s n) (t n) (w n) := hf _ _ _ _ hx hy
/-- A formula true over every chain is valid. -/
theorem valid (h : Tr p p') (k : ∀ n, Tru (p' n)) : (eval p).Valid := fun c => (h c).mpr (lift_valid k c)
end Tr

/-! ## What is reached by the low orders -/
/-- "Next" over one chain, as a relation of the first order, and a member of the chain. -/
abbrev nxt (n : Nat) : Tabs n (.fn2 .ind .ind) 0 := nextC n
theorem nxt_iff {n : Nat} (x y : Tabs n .ind ()) : Tru (n := n) (.app2 (nxt n) x y) ↔ Shp.num (n + 1) y = Shp.num (n + 1) x + 1 :=
  ⟨fun h => Nat.eq_of_beq_eq_true ((nextC_ap n x y).symm.trans h), fun h => (nextC_ap n x y).trans (h ▸ beq_self _)⟩
theorem nxt_oneMany (n : Nat) : Tru (oneMany (nxt n)) := tru_all fun x => tru_all fun y => tru_all fun z => tru_imp fun h =>
  have ⟨h, k⟩ := and_tru h
  have e : x = y := Shp.num_inj (n + 1) (Nat.succ.inj (((nxt_iff x z).mp h).symm.trans ((nxt_iff y z).mp k)))
  e ▸ ident_refl' x
theorem nxt_manyOne (n : Nat) : Tru (manyOne (nxt n)) := tru_all fun x => tru_all fun y => tru_all fun z => tru_imp fun h =>
  have ⟨h, k⟩ := and_tru h
  have e : y = z := Shp.num_inj (n + 1) (((nxt_iff x y).mp h).trans ((nxt_iff x z).mp k).symm)
  e ▸ ident_refl' y
/-- In a chain a class that contains the first member and is closed under "next" contains every member. -/
theorem nxt_anc (k n : Nat) : Tru (anc k (nxt n) (Shp.fst (n + 1) : Tab n .ind) (Shp.last (n + 1) : Tab n .ind)) :=
  tru_and (tru_ex (.inr (Shp.fst n)) (tru_orl ((nxt_iff _ _).mpr (congrArg (· + 1) (Shp.num_fst n)))))
    (tru_all fun μ : Tab n (.fn1 .ind) => tru_imp fun h =>
      have ⟨hc, h1⟩ := and_tru h
      have all : ∀ i (x : Tab n .ind), Shp.num (n + 1) x = i → Tru (n := n) (.app1 (k := k) (o := ()) μ x) := fun i => by
        induction i with
        | zero => exact fun x e => (Shp.num_inj (n + 1) (e.trans (Shp.num_fst (n + 1)).symm) : x = Shp.fst (n + 1)) ▸ h1
        | succ i ih =>
          intro x e
          have ⟨y, hy⟩ := Shp.num_pred (n + 1) x e
          exact tru_mp (all_tru (all_tru hc y) x) (tru_and (ih y hy) ((nxt_iff y x).mpr (e.trans (congrArg (· + 1) hy.symm))))
      all _ _ rfl)

theorem tr_ident (hN : 1 ≤ N) {x y : Val N .ind ()} {s t : Seq .ind} (hx : Low .ind x.d s) (hy : Low .ind y.d t) :
    Tr (ident x y) fun n => ident (V := Tabs n) (s n) (t n) := Tr.all (a := .fn1 .ind) hN fun _ _ hφ => (Tr.app1 hφ hx).imp (Tr.app1 hφ hy)
section
variable {R : Val N (.fn2 .ind .ind) 0} (hR : Low (.fn2 .ind .ind) R.d nextC)
include hR
theorem tr_oneMany (hN : 1 ≤ N) : Tr (oneMany R) fun n => oneMany (nxt n) :=
  Tr.all (a := .ind) (Nat.zero_le N) fun _ _ hx => Tr.all (a := .ind) (Nat.zero_le N) fun _ _ hy => Tr.all (a := .ind) (Nat.zero_le N)
    fun _ _ hz => ((Tr.app2 hR hx hz).and (Tr.app2 hR hy hz)).imp (tr_ident hN hx hy)
theorem tr_manyOne (hN : 1 ≤ N) : Tr (manyOne R) fun n => manyOne (nxt n) :=
  Tr.all (a := .ind) (Nat.zero_le N) fun _ _ hx => Tr.all (a := .ind) (Nat.zero_le N) fun _ _ hy => Tr.all (a := .ind) (Nat.zero_le N)
    fun _ _ hz => ((Tr.app2 hR hx hy).and (Tr.app2 hR hx hz)).imp (tr_ident hN hy hz)
theorem tr_anc {k : Nat} (hk : k + 1 ≤ N) {x y : Val N .ind ()} {s t : Seq .ind} (hx : Low .ind x.d s) (hy : Low .ind y.d t) :
    Tr (anc k R x y) fun n => anc k (nxt n) (s n) (t n) :=
  (Tr.ex (a := .ind) (Nat.zero_le N) fun _ _ hu => (Tr.app2 hR hx hu).or (Tr.app2 hR hu hx)).and
    (Tr.all (a := .fn1 .ind) hk fun _ _ hμ => ((Tr.all (a := .ind) (Nat.zero_le N) fun _ _ hz => Tr.all (a := .ind) (Nat.zero_le N)
      fun _ _ hw => ((Tr.app1 hμ hz).and (Tr.app2 hR hz hw)).imp (Tr.app1 hμ hw)).and (Tr.app1 hμ hx)).imp (Tr.app1 hμ hy))
/-- "Next" is one-one in the structure. -/
theorem next_oneOne (hN : 1 ≤ N) : (eval (and (oneMany R) (manyOne R))).Valid :=
  ((tr_oneMany hR hN).and (tr_manyOne hR hN)).valid fun n => tru_and (nxt_oneMany n) (nxt_manyOne n)
/-- By the classes of an order N at most the last members are reached from the first. -/
theorem reached {k : Nat} (hk : k + 1 ≤ N) : (eval (anc k R (indV (first false 0)) (indV (lastD false 0)))).Valid :=
  (tr_anc hR hk (x := indV (first false 0)) (y := indV (lastD false 0)) (fun _ => rfl) (fun _ => rfl)).valid fun n => nxt_anc k n

/-! ## The function that shows the gap -/
/-- Induction from the first members to the last fails for a property that at the condition c has the values of "bounded". -/
theorem here_false {ψ : Val N .ind () → BF (Val N)} {c : InfSet} (hψ : ∀ z, FV.EqAt c (eval (ψ z)) (bounded (g := false) (N := 0) z.d))
    (k : (eval (Here R ψ (indV (first false 0)) (indV (lastD false 0)))).val c) : False := by
  refine bounded_last (g := false) (N := 0) ((hψ _ c (infConds.refl c)).mp (FV.imp_elim k (infConds.refl c)
    (and_val.mpr ⟨fun z w => FV.imp_intro fun t ht e => ?_, (hψ _ c (infConds.refl c)).mpr (bounded_first c)⟩)))
  have ⟨e1, e2⟩ := and_val.mp e
  exact (hψ w t ht).mpr (bounded_step (g := false) (N := 0) ((hψ z t ht).mp e1) (lift_mono (fun n e => (nextC_ap n (z.d n) (w.d n)) ▸ e)
    ((hR z.d z.d w.d w.d (fun _ => rfl) (fun _ => rfl) t).mp e2)))
end
/-- "Bounded", for a variable of any order above N. -/
def bnd {i : Nat} (h : N ≤ i) : Val N (.fn1 .ind) i :=
  high (a := .fn1 .ind) i (Nat.lt_succ_of_le h) ⟨bounded (g := false) (N := 0), bounded_resp⟩

/-! ## No order is enough -/
/-- `R ∈ 1 → Cls . R ∈ Cls → 1 . ⊃ : xR∗ₖy . ⊃ . xR∗ₘy` for all R, x, y, with classes of the orders k + 1 and i + 1. -/
abbrev reach {V : Vars} (k i : Nat) : BF V := .all fun R : V (.fn2 .ind .ind) 0 => .all fun x : V .ind () => .all fun y : V .ind () =>
  imp (and (oneMany R) (manyOne R)) (imp (anc k R x y) (anc i R x y))
theorem next_ex : ∃ R : Val N (.fn2 .ind .ind) 0, Low (.fn2 .ind .ind) R.d nextC :=
  have ⟨d, h⟩ := low_surj (a := .fn2 .ind .ind) nextC
  ⟨low (a := .fn2 .ind .ind) 0 d nextC h, h⟩
theorem not_valid_reach {k i : Nat} (hk : k + 1 ≤ N) (hi : N ≤ i) : ¬ (eval (N := N) (reach k i)).Valid := fun h =>
  have ⟨_, hR⟩ := next_ex (N := N)
  have h1 := FV.valid_mp (next_oneOne hR (Nat.le_trans (Nat.le_add_left 1 k) hk)) fun c => h c _ (indV (first false 0)) (indV (lastD false 0))
  here_false hR (c := every) (fun _ => .refl _) ((and_val.mp (FV.valid_mp (reached hR hk) h1 every)).2 (bnd hi))

/-- For orders k < m, `xR∗ₖy . ⊃ . xR∗ₘy` is not a theorem of the system `Full`, not even for one-one relations. -/
theorem not_reach {k i : Nat} (h : k < i) : ¬ ∀ V : Vars, BThm (V := V) Full (reach k i) := fun H =>
  not_valid_reach (N := k + 1) (Nat.le_refl _) h (sound (H _))
/-- A form of `not_reach` for what gives `reach` in every system that has comprehension by orders. -/
theorem not_of {k i : Nat} (h : k < i) {p : (V : Vars) → BF V} (hp : ∀ V, BThm (Add (Compr 1) (p V)) (reach k i)) :
    ¬ ∀ V, BThm Full (p V) := fun H => not_reach h fun V => (hp V).cut fun e => match e with
    | .inl e => .ax (.compr e)
    | .inr e => e ▸ H V

/-- ✱89·33, `R∗₍ₖ₊ₘ₎ = R∗ₖ`, is not a theorem of `Full` for any order k + 1 in place of Russell's 5, and m > 0; the equation is read as an
    equivalence for all terms. -/
theorem not_89_33 (k : Nat) {m : Nat} (hm : 0 < m) : ¬ ∀ V : Vars, BThm (V := V) Full (p89_33 k m) :=
  not_of (Nat.lt_add_of_pos_right hm) fun _ => .gen fun R => .gen fun x => .gen fun y => impI (impI
    (iffR (all2E (φ := fun x y => iff (anc (k + m) R x y) (anc k R x y)) (allE (wk (wk hyp)) R) x y) hyp))
/-- ✱89·29, the same for one-many and many-one relations, is not a theorem of `Full` for any order k + 1 in place of Russell's 3. -/
theorem not_89_29 (k : Nat) {m : Nat} (hm : 0 < m) : ¬ ∀ V : Vars, BThm (V := V) Full (p89_29 k m) :=
  not_of (Nat.lt_add_of_pos_right hm) fun _ => .gen fun R => .gen fun x => .gen fun y => impI (impI
    (iffR (all2E (φ := fun x y => iff (anc (k + m) R x y) (anc k R x y)) (.mp (orL (andL (wk hyp))) (allE (wk (wk hyp)) R)) x y) hyp))
/-- ✱89·34 is not a theorem of `Full` for λ of any order i + 1 above that of R∗, which is k + 1 for Russell's 5. -/
theorem not_89_34 {k i : Nat} (h : k < i) : ¬ ∀ V : Vars, BThm (V := V) Full (p89_34 k i) :=
  not_of h fun V => .gen fun R => .gen fun x => .gen fun y => impI (impI (andI (andL hyp) (.gen fun μ => impI
    (.mp (p := .neg (.neg (.app1 μ y))) (exE (wk (wk (wk (.ax (.inl (.one i (Γ := [.fn1 .ind]) (fun v => .neg (ap1 v.2.1 v.1)) (⟨i, μ⟩, ())
        () [] ((Wr.app1 (.s .z) .z).neg.mono (Nat.zero_le _)) ⟨Nat.le_refl _, trivial⟩)))))) fun ν =>
      have e (z : V .ind ()) : BThm (Add (Add (Add (Add (Add (Compr 1) _) _) _) _) _) (iff (.neg (.app1 μ z)) (.app1 ν z)) :=
        allE (φ := fun z => iff (.neg (.app1 μ z)) (.app1 ν z)) hyp z
      negI (absurd' (andR (wk (wk hyp))) (iffR (wk (e x)) (.mp (andI (wk (wk (wk hyp))) (andI (iffL (wk (e y)) hyp)
          (.gen fun z => .gen fun w => impI (iffL (wk (wk (e z))) (negI (absurd'
            (closedE (ψ := fun z => .app1 μ z) (andL (wk (wk (wk (wk hyp))))) hyp (andR (wk hyp)))
            (iffR (wk (wk (wk (e w)))) (andL (wk hyp)))))))))
        (allE (φ := fun y' => Down k R (fun z => .app1 ν z) x y')
          (allE (φ := fun x => .all fun y' : V .ind () => Down k R (fun z => .app1 ν z) x y')
          (allE (φ := fun ν => .all fun x : V .ind () => .all fun y' : V .ind () => Down k R (fun z => .app1 ν z) x y')
            (allE (φ := fun R => .all fun ν : V (.fn1 .ind) i => .all fun x : V .ind () => .all fun y' : V .ind () =>
              Down k R (fun z => .app1 ν z) x y') (wk (wk (wk (wk (wk hyp))))) R) ν) x) y)))))
    (tau (F.imp (.neg (.neg (.var "p"))) (.var "p")) rfl (.app1 μ y) (.app1 μ y) (.app1 μ y) (.app1 μ y))))))

/-- ✱12·1 for the functions of individuals of the order i + 1, i > 0, is not a theorem of `Full`. -/
theorem not_red {i : Nat} (h : 0 < i) : ¬ ∀ V : Vars, BThm (V := V) Full
    (.all fun χ : V (.fn1 .ind) i => ex fun ψ : V (.fn1 .ind) 0 => .all fun x : V .ind () => iff (.app1 χ x) (.app1 ψ x)) :=
  not_of h fun V => .gen fun _ => .gen fun _ => .gen fun _ => impI (impI (andI (andL hyp) (.gen fun μ =>
    anc_rep (k := 0) (ψ := fun z => .app1 μ z) hyp (allE (φ := fun χ : V (.fn1 .ind) i => ex fun ψ : V (.fn1 .ind) 0 =>
      .all fun x : V .ind () => iff (.app1 χ x) (.app1 ψ x)) (wk (wk hyp)) μ))))
/-- So the implication (A) of p. xl (`InferA`) is not a theorem of `Full`, nor is extensionality in Landini's form. -/
theorem not_inferA : ¬ ∀ (V : Vars) (p : BF V), InferA p → BThm Full p := fun H =>
  not_89_34 (k := 0) (i := 1) Nat.one_pos fun V => p89_34_of_inferA (fun h => .ax (.compr h.zero)) (H V _) 0 1
theorem not_extLandini : ¬ ∀ (V : Vars) (p : BF V), ExtLandini p → BThm Full p := fun H =>
  not_inferA fun V _ => inferA_of_ext (fun h => .ax (.compr h.zero)) (H V _)
/-- ✱13·101 for functions of functions is not a theorem of `Full`; for individuals it is granted, and for functions of individuals it is a
    theorem (`idn_functions`). -/
theorem not_idnFunctions : ¬ ∀ (V : Vars) (p : BF V), IdnFunctions p → BThm Full p := fun H =>
  not_inferA fun V _ => inferA_of_extFirst (fun h => .ax (.compr h.zero)) (extFirst_of_idnFunctions (fun h => .ax (.ext h)) (H V _))
/-- Induction by R∗ₖ is a theorem for real variables μ of the order of its classes (`anc_same`), and is not a theorem of `Full` when one of
    higher order is put for μ. So in this system a class of higher order may not be substituted in every asserted proposition. The Introduction
    allows the substitution in one that "is deduced by logic from a universally-true stroke-function of elementary propositions" (p. xl);
    here the deduction takes μ itself for the bound class in xR∗ₖy, and p. xli says that such a step "depends upon the possibility of α = β". -/
theorem not_ind {k i : Nat} (h : k < i) : ¬ ∀ (V : Vars) (R : V (.fn2 .ind .ind) 0) (x y : V .ind ()) (μ : V (.fn1 .ind) i),
    BThm Full (imp (anc k R x y) (Here R (fun z => .app1 μ z) x y)) := fun H =>
  not_reach h fun V => .gen fun R => .gen fun x => .gen fun y => impI (impI (andI (andL hyp) (.gen fun μ =>
    .mp hyp (wk (wk (H V R x y μ))))))

/-! ## A part of an inductive class -/
/-- ✱89·17 (1925, p. 654), `γ ∈ Cls induct₃ . α ⊂ γ . ⊃ . α ∈ Cls induct₃`, for all γ of the order g + 1 and α of the order i + 1, with
    j + 1 for Russell's 3. ✱89·16, from which he draws it, is `α ∼∈ Cls induct₃ . γ ∈ Cls induct₃ . ⊃ . ∃! α − γ`. -/
abbrev p89_17 {V : Vars} (j p q g i : Nat) : BF V := .all fun γ : V (.fn1 .ind) g => .all fun α : V (.fn1 .ind) i =>
  imp (and (Induct j p q γ) (.all fun x : V .ind () => imp (.app1 α x) (.app1 γ x))) (Induct j p q α)
theorem num_le : (n : Nat) → (x : (Shp.chain n).T) → Shp.num n x ≤ n
  | 0, _ => Nat.le_refl 0
  | _ + 1, .inl _ => Nat.zero_le _
  | n + 1, .inr x => Nat.succ_le_succ (num_le n x)
theorem num_ex : (n i : Nat) → i ≤ n → ∃ x : (Shp.chain n).T, Shp.num n x = i
  | n, 0, _ => ⟨Shp.fst n, Shp.num_fst n⟩
  | n + 1, i + 1, h => have ⟨x, e⟩ := num_ex n i (Nat.le_of_succ_le_succ h); ⟨.inr x, congrArg (· + 1) e⟩
/-- The class of all individuals, and the class of the first i members, over one chain. -/
def allC (n : Nat) : Tab n (.fn1 .ind) := tab1 fun _ => true
def firstC (n i : Nat) : Tab n (.fn1 .ind) := tab1 fun x => Nat.ble (Shp.num (n + 1) x + 1) i
/-- Over one chain the class of all individuals is inductive, as they can be added to the null class one by one. -/
theorem allC_induct (j p q n : Nat) : Tru (Induct (V := Tabs n) j p q (n := 0) (allC n)) := tru_all fun μ => tru_imp fun h => by
  have ⟨h0, h1⟩ := and_tru h
  have hS (i : Nat) (x : Tab n .ind) : at1 (firstC n i) x = Nat.ble (Shp.num (n + 1) x + 1) i := at_tab1 _ x
  have all : ∀ i, i ≤ n + 2 → at1 (a := .fn1 .ind) μ (firstC n i) = true := fun i => by
    induction i with
    | zero => exact fun _ => tru_mp (all_tru h0 (firstC n 0)) (tru_all fun x => tru_neg fun k =>
        Nat.not_succ_le_zero _ (Nat.le_of_ble_eq_true ((hS 0 x).symm.trans k)))
    | succ i ih =>
      intro hi
      have ⟨y, hy⟩ := num_ex (n + 1) i (Nat.le_of_succ_le_succ hi)
      refine tru_mp (tru_mp (all_tru (all_tru (all_tru h1 (firstC n i)) y) (firstC n (i + 1))) (tru_all fun x => tru_and (tru_imp fun k => ?_)
        (tru_imp fun k => ?_))) (ih (Nat.le_of_succ_le hi))
      · have k := Nat.le_of_ble_eq_true ((hS (i + 1) x).symm.trans k)
        cases Nat.lt_or_ge (Shp.num (n + 1) x) i with
        | inl l => exact tru_orl ((hS i x).trans (Nat.ble_eq_true_of_le l))
        | inr l =>
          have e : x = y := Shp.num_inj (n + 1) ((Nat.le_antisymm (Nat.le_of_succ_le_succ k) l).trans hy.symm)
          exact tru_orr (e ▸ ident_refl' x)
      · refine (hS (i + 1) x).trans (Nat.ble_eq_true_of_le ?_)
        exact match or_tru k with
          | .inl l => Nat.le_succ_of_le (Nat.le_of_ble_eq_true ((hS i x).symm.trans l))
          | .inr l => Nat.succ_le_succ (Nat.le_of_eq ((congrArg (Shp.num (n + 1)) (eq_of_ident l)).trans hy))
  have e : firstC n (n + 2) = allC n := Shp.ext (shp n .ind) .bool _ _ fun x =>
    (hS (n + 2) x).trans ((Nat.ble_eq_true_of_le (Nat.succ_le_succ (num_le (n + 1) x))).trans (at_tab1 (fun _ => true) x).symm)
  exact e ▸ all (n + 2) (Nat.le_refl _)
theorem tr_induct {j p q g : Nat} (hj : j + 1 ≤ N) (hp : p + 1 ≤ N) (hq : q + 1 ≤ N) {γ : Val N (.fn1 .ind) g} {s : Seq (.fn1 .ind)}
    (hγ : Low (.fn1 .ind) γ.d s) : Tr (Induct j p q γ) fun n => Induct (V := Tabs n) j p q (n := 0) (s n) :=
  have h0 := Nat.zero_le N
  have h1 : 1 ≤ N := Nat.le_trans (Nat.le_add_left 1 j) hj
  Tr.all (a := .fn1 (.fn1 .ind)) hj fun _ _ hμ => ((Tr.all (a := .fn1 .ind) hq fun _ _ hζ =>
      (Tr.all (a := .ind) h0 fun _ _ hx => (Tr.app1 hζ hx).neg).imp (Tr.app1 hμ hζ)).and
    (Tr.all (a := .fn1 .ind) hp fun _ _ hη => Tr.all (a := .ind) h0 fun _ _ hy => Tr.all (a := .fn1 .ind) hq fun _ _ hζ =>
      (Tr.all (a := .ind) h0 fun _ _ hx => (Tr.app1 hζ hx).iff ((Tr.app1 hη hx).or (tr_ident h1 hx hy))).imp
        ((Tr.app1 hμ hη).imp (Tr.app1 hμ hζ)))).imp (Tr.app1 (l := j) hμ hγ)
/-- ✱89·17 is not a theorem of `Full`, with the order 3 or a higher one for "inductive", if α is of higher order than that and than the
    classes η and η ∪ ι‘y; γ may be of any order. In the structure all individuals together are an inductive class, and the class of those that are bounded
    in all the chains has not the members of a class of the second order, as ✱89·12 would require. -/
theorem not_89_17 {j p q g i : Nat} (hj : 2 ≤ j) (h1 : j < i) (hp : p < i) (hq : q < i) :
    ¬ ∀ V : Vars, BThm (V := V) Full (p89_17 j p q g i) := fun H =>
  have ⟨d, hd⟩ := low_surj (a := .fn1 .ind) allC
  have ⟨_, hR⟩ := next_ex (N := i)
  let γ : Val i (.fn1 .ind) g := low (a := .fn1 .ind) g d allC hd
  let α : Val i (.fn1 .ind) i := bnd (Nat.le_refl i)
  have hγ : (eval (Induct j p q γ)).Valid := (tr_induct h1 hp hq (γ := γ) hd).valid fun n => allC_induct j p q n
  have hs : (eval (.all fun x : Val i .ind () => imp (.app1 α x) (.app1 γ x))).Valid := fun _ x => FV.imp_intro fun t _ _ =>
    (hd x.d x.d (fun _ => rfl) t).mpr (lift_valid (fun n => at_tab1 (fun _ => true) (x.d n)) t)
  have hα : (eval (Induct j p q α)).Valid := FV.valid_mp (fun c => and_val.mpr ⟨hγ c, hs c⟩) (fun c => sound (H _) c γ α)
  have h2 := FV.valid_mp hα (sound (impI (p89_12 (A := Add Full (Induct j p q α)) (fun h => .inl (.compr h.zero)) hj p q α hyp)))
  h2 every every (infConds.refl _) fun μ t _ k =>
    here_false hR (c := t) (ψ := fun z => .app1 μ z) (fun z => (iff_val.mp (k z)).symm)
      ((and_val.mp (reached hR (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ 1) hj) h1) t)).2 μ)

/-! ## No formula -/
section
variable {V : Vars}
/-- What is asked of a formula T(y, x, R) in place of xR∗y, for one-one R: x is reached from itself if it is in the field, and what comes
    next after a term reached is reached. -/
abbrev Steps (T : Env V [.ind, .ind, .fn2 .ind .ind] → BF V) : BF V := .all fun R : V (.fn2 .ind .ind) 0 => .all fun x : V .ind () =>
  imp (and (oneMany R) (manyOne R)) (and (imp (fld R x) (T (⟨(), x⟩, ⟨(), x⟩, ⟨0, R⟩, ())))
    (Closed R fun z => T (⟨(), z⟩, ⟨(), x⟩, ⟨0, R⟩, ())))
/-- And that induction holds for the properties of the order i + 1. -/
abbrev IndFor (i : Nat) (T : Env V [.ind, .ind, .fn2 .ind .ind] → BF V) : BF V := .all fun R : V (.fn2 .ind .ind) 0 => .all fun x : V .ind () =>
  .all fun y : V .ind () => imp (and (oneMany R) (manyOne R)) (imp (T (⟨(), y⟩, ⟨(), x⟩, ⟨0, R⟩, ()))
    (.all fun μ : V (.fn1 .ind) i => Here R (fun z => .app1 μ z) x y))
end
/-- No formula T with just these three free variables, written out in variables of any orders, has both as theorems of `Full`, if i is not less
    than the orders of its apparent variables (all of them less than M, and M ≤ i + 1), and i > 0. -/
theorem no_formula (T : (V : Vars) → Env V [.ind, .ind, .fn2 .ind .ind] → BF V) {M i : Nat} (hT : ∀ V, Wr M (T V)) (hi : 0 < i) (hM : M ≤ i + 1)
    (h1 : ∀ V, BThm Full (Steps (T V))) (h2 : ∀ V, BThm Full (IndFor i (T V))) : False :=
  match i, hi with
  | k + 1, _ => not_reach (Nat.lt_succ_self k) fun V => .gen fun R => .gen fun x => .gen fun y => impI (impI (andI (andL hyp)
      (have hs := .mp (wk hyp) (wk (wk (all2E (φ := fun R x => imp (and (oneMany R) (manyOne R)) (and (imp (fld R x)
          (T V (⟨(), x⟩, ⟨(), x⟩, ⟨0, R⟩, ()))) (Closed R fun z => T V (⟨(), z⟩, ⟨(), x⟩, ⟨0, R⟩, ())))) (h1 V) R x)))
       have hy : BThm (Add (Add Full _) _) (T V (⟨(), y⟩, ⟨(), x⟩, ⟨0, R⟩, ())) := .mp (andI (andR hs) (.mp (andL hyp) (andL hs)))
          (anc_rep (ψ := fun z => T V (⟨(), z⟩, ⟨(), x⟩, ⟨0, R⟩, ())) hyp (wk (wk (.ax (.compr (.one k (T V) (⟨(), x⟩, ⟨0, R⟩, ()) () []
            ((hT V).mono hM) ⟨Nat.zero_le _, Nat.succ_le_succ (Nat.zero_le _), trivial⟩))))))
       .mp hy (.mp (wk hyp) (wk (wk (allE (φ := fun y => imp (and (oneMany R) (manyOne R)) (imp (T V (⟨(), y⟩, ⟨(), x⟩, ⟨0, R⟩, ()))
          (.all fun μ : V (.fn1 .ind) (k + 1) => Here R (fun z => .app1 μ z) x y))) (all2E (φ := fun R x => .all fun y : V .ind () =>
            imp (and (oneMany R) (manyOne R)) (imp (T V (⟨(), y⟩, ⟨(), x⟩, ⟨0, R⟩, ()))
          (.all fun μ : V (.fn1 .ind) (k + 1) => Here R (fun z => .app1 μ z) x y))) (h2 V) R x) y)))))))
end AppendixB
end PM

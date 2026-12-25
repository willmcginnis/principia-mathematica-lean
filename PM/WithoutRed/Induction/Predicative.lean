import PM.WithoutRed.Induction.Refuted
/-!
  Reaching by the properties of the two forms of p. 56 alone, and the function that shows the gap in that case.

  PM holds that it can do without apparent variables for functions that are not predicative (pp. 56, 173): "if φ!û is a predicative
  function of a sufficiently high order, any assigned non-predicative function of x will be of one of the two forms
  (φ) . F!(φ!û, x), (∃φ) . F!(φ!û, x), where F is a predicative function of φ!û and x" (p. 56). That is PM's assertion and is not proved
  here. `ancP` is xR∗ₖy with "every (∃φ) . F!(φ!û, z) and every (φ) . F!(φ!û, z)", φ! of order i, in place of "every function of z of
  order i + 1" (`exP`, `allP`). Here φ! is an individual, φ!ẑ, f!(φ̂!ẑ), … (`PT`), one type for each order; so for k = 1 it is an
  individual.

  In the structure of PM/WithoutRed/Induction/Structure.lean let φ! be of an order i not below N. Then "φ is the code of a number, and
  that number bounds z" is a value of F!(φ!û, z) (`codeBound`), and (∃φ) . F!(φ!û, z) says that some number bounds z
  (`ex_codeBound`). The numbers are coded in each type: the number m by the member m of each chain, and by "equal to the code of m" one
  type higher (`code`). With φ assigned the function is a sequence in z (`codeBound_seq`): if φ is the code of a number m it says "z is at
  most m", and if φ is no code it is false. So a condition as on p. 55, that F!(φ!û, z) be predicative in z when φ is assigned, does not
  exclude it.
-/
namespace PM
namespace WithoutRed
open QF

section
variable {V : Ty → Type}
/-- Individuals, φ!ẑ, f!(φ̂!ẑ), …: the i-th of these predicative types. It is of order i. -/
abbrev PT (i : Nat) : Ty := tower .ind i
theorem pt_ord (i : Nat) : (PT i).ord = i := (tower_ord .ind i).trans (Nat.zero_add i)
/-- `(∃φ) . F!(φ!û, z)`, φ! of order i: a function of z of order i + 1. -/
abbrev exP (i : Nat) (F : V (Ty.pred2 (PT i) .ind)) (z : V .ind) : QF V := ex (τ := PT i) fun φ => .app2 F φ z
/-- `(φ) . F!(φ!û, z)`, φ! of order i. -/
abbrev allP (i : Nat) (F : V (Ty.pred2 (PT i) .ind)) (z : V .ind) : QF V := .all (τ := PT i) fun φ => .app2 F φ z
/-- xR∗ₖy, k = i + 1, with predicative apparent variables only: x belongs to the field of R, and y has every property of the forms `exP i`
    and `allP i` that x has and that is closed under R. -/
abbrev ancP (i : Nat) (R : V (Ty.pred2 .ind .ind)) (x y : V .ind) : QF V :=
  QF.and (fld R x) (.all (τ := Ty.pred2 (PT i) .ind) fun F => QF.and (Here R (exP i F) x y) (Here R (allP i F) x y))
end

variable {g : Bool} {N : Nat}
/-! ## Numbers coded in every predicative type -/
/-- The member m of the chain n, or its last member if there is no member m. -/
def nth : (n : Nat) → Nat → (Shp.chain n).T
  | 0, _ => ()
  | _ + 1, 0 => .inl ()
  | n + 1, m + 1 => .inr (nth n m)
theorem num_nth : (n m : Nat) → m ≤ n → Shp.num n (nth n m) = m
  | 0, 0, _ => rfl
  | 0, _ + 1, h => (Nat.not_succ_le_zero _ h).elim
  | _ + 1, 0, _ => rfl
  | n + 1, m + 1, h => congrArg (· + 1) (num_nth n m (Nat.le_of_succ_le_succ h))
/-- The code of the number m. -/
def code : (i : Nat) → Nat → denC g N (PT i)
  | 0, m => fun n => nth (n + 1) m
  | i + 1, m => (eqFn 0 (code i m)).1
/-- The codes of two numbers are equal at no condition. -/
theorem code_ne : (i : Nat) → {m m' : Nat} → {s : InfSet} → m ≠ m' → EqS (code (g := g) (N := N) i m) (code i m') s → False
  | 0, m, m', s, ne, h => h (above s (m + m')) (fun _ h => h.1) fun n hn =>
      match e : Shp.beq (shC n .ind) (nth (n + 1) m) (nth (n + 1) m') with
      | false => e
      | true => (ne ((num_nth (n + 1) m (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) hn.2))).symm.trans
          ((congrArg (Shp.num (n + 1)) (Shp.eq_of_beq (shC n .ind) e)).trans
            (num_nth (n + 1) m' (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) hn.2)))))).elim
  | i + 1, m, m', s, ne, h =>
      code_ne i (Ne.symm ne) (((eqFn 0 (code i m')).2 (code i m) s).mp
        ((eqS1.mp h (code i m) s (infConds.refl s)).mp (((eqFn 0 (code i m)).2 (code i m) s).mpr (EqS.refl _ s))))

/-! ## The function -/
/-- "φ is the code of some number, and that number bounds z." -/
def codeBound (i : Nat) (φ : denC g N (PT i)) (z : denC g N .ind) : FV infConds :=
  (FV.all fun m : Nat => (((vals g N (PT i)).eq φ (code i m)).and (atMost z m)).neg).neg
theorem codeBound_resp (i : Nat) : Resp2 (vals g N (PT i)) (vals g N .ind) (codeBound i) := by
  have h {φ φ' : denC g N (PT i)} {z z' : denC g N .ind} {s : InfSet} (e : EqS φ φ' s) (e' : EqS z z' s)
      (k : (codeBound i φ z).val s) : (codeBound i φ' z').val s := fun t ht hw => k t ht fun m q hq ⟨h1, h2⟩ =>
    have l := infConds.trans ht hq
    hw m q hq ⟨EqS.trans (EqS.mono e l).symm h1, atMost_eq (EqS.mono (τ := .ind) e' l) h2⟩
  exact fun φ φ' z z' s e e' t ht => ⟨h (EqS.mono e ht) (EqS.mono (τ := .ind) e' ht),
    h (EqS.mono e ht).symm (EqS.mono (τ := .ind) e' ht).symm⟩
/-- With φ assigned it is a sequence in z. -/
theorem codeBound_seq (i : Nat) (φ : denC g N (PT i)) : SeqLike (vals g N .ind) (codeBound i φ) := fun s k =>
  have no : ∀ m (t : InfSet), infConds.Ext t s → ¬ EqS φ (code i m) t := fun m t ht e =>
    k t ht ⟨fun n w => Nat.ble (Shp.num (n + 1) w) m, fun z _ hr =>
      ⟨fun h => FV.reg _ fun q hq hn => h q hq fun m' p hp ⟨h1, h2⟩ =>
          have l := infConds.trans hr (infConds.trans hq hp)
          match Nat.decEq m m' with
          | isTrue em => hn p hp (em ▸ h2)
          | isFalse ne => code_ne i ne (EqS.trans (EqS.mono e l).symm h1),
       fun h q hq hw => hw m q (infConds.refl q) ⟨EqS.mono e (infConds.trans hr hq), (atMost z m).mono hq h⟩⟩⟩
  k s (infConds.refl s) ⟨fun _ _ => false, fun _ t ht =>
    ⟨fun h => (h t (infConds.refl t) fun m q hq hh => no m q (infConds.trans ht hq) hh.1).elim, fun h => ((lift_bot t).mpr h).elim⟩⟩
theorem high_P {i : Nat} (h : N ≤ i) : lowT N (Ty.pred2 (PT i) .ind) = false :=
  highT_of (Nat.lt_succ_of_le (Nat.le_trans h (Nat.le_trans (Nat.le_of_eq (pt_ord i).symm) (le_max_left' _ _))))
/-- For φ! of an order not below N it is a predicative function of φ! and an individual. -/
def codeBoundF {i : Nat} (h : N ≤ i) : denC g N (Ty.pred2 (PT i) .ind) := high2 (high_P h) ⟨codeBound i, codeBound_resp i,
  fun _ _ l => (Nat.not_succ_le_self i (Nat.le_trans (Nat.le_trans (Nat.succ_le_succ (Nat.le_of_eq (pt_ord i).symm)) l) h)).elim,
  fun _ _ _ => codeBound_seq i⟩
/-- `(∃φ) . F!(φ!û, z)` then says that some number bounds z. -/
theorem ex_codeBound {i : Nat} (h : N ≤ i) (z : denC g N .ind) (s : InfSet) :
    ((chains g N).eval (exP i (codeBoundF h) z)).val s ↔ (bounded z).val s :=
  have ap (φ : denC g N (PT i)) : FV.Eqv ((chains g N).ap2 (codeBoundF h) φ z) (codeBound i φ z) := .of_eq (ap_high2 _ _ φ z)
  ⟨fun k t ht hw => k t ht fun φ q hq hF => (ap φ q).mp hF q (infConds.refl q) fun m r hr hh => hw m r (infConds.trans hq hr) hh.2,
   fun k t ht hall => k t ht fun m q hq hz => hall (code i m) q hq ((ap (code i m) q).mpr
      fun r hr hw => hw m r (infConds.refl r) ⟨EqS.refl _ r, (atMost z m).mono hr hz⟩)⟩
/-- So induction from the first members to the last fails for a property of the form `(∃φ) . F!(φ!û, z)`. -/
theorem not_hereP {i : Nat} (h : N ≤ i) (hN : 0 < N) {s : InfSet}
    (k : ∀ F, ((chains g N).eval (Here (a := .ind) (next hN) (exP i F) (first g N) (lastD g N))).val s) : False :=
  here_false (ex_codeBound h) hN (k (codeBoundF h))
end WithoutRed
end PM

import PM.WithoutRed.AppendixB.Support
import PM.WithoutRed.AppendixB.Refuted
/-!
  What ✱13·101 at every type brings with it besides induction, in the grammar of PM/WithoutRed/AppendixB/Grammar.lean: in the larger system
  φα is derivable for the α of every order exactly when one equation is, within bounds on the orders in φ.

  A variable has one order there, as in the Introduction of 1925: "It is impossible to obtain one variable which embraces among its values
  all possible functions of individuals" (p. xxxiv). But let the given terms of φ be of the order q + 1 at most, and its apparent variables
  of lower order than that. The equation

      α̂(φα ⊃ φα) = α̂(φα),   with functions of the order q + 1 in "=",

  is `every q φ`. In the larger system it is derivable from given assumptions if and only if φβ is, from the same, for the β of every order
  (`sysAll_every`). β may be a function of any type, and the equation is of the order q + 2. For φ of the first order "=" is that of ✱13·01
  and the equation is of the second order; for given terms of higher order the functions in "=" are of higher order too.

  So the classes `x̂{(α) . φ(α, x)}`, α ranging over the functions of every order, are to be had in the larger system, for φ without
  apparent functions: they are of the second order if the given terms of φ are of the first (`pi11`). Logicians call this
  Π¹₁-comprehension. The page just quoted goes on: "however φ may be defined, (φ) . f!(φẑ, x) and (∃φ) . f!(φẑ, x) can never be values for
  φx". It speaks of φ as an apparent variable. No variable takes the functions of every order here either; but the equation says what such
  a variable would say, and some function of the second order has the values. For one f! Appendix B claims a thing of this kind: that what
  R∗₅ reaches, R∗ₘ reaches for every m (✱89·33, p. 658).

  One such class is p‘κ, κ being the hereditary classes, of every order, to which x belongs. It is hereditary, x belongs to it, and it is
  part of every hereditary class to which x belongs (`least`, `sysAll_least`): so `p‘κ ∈ κ` holds without the restriction with which p. xl
  has it, "in a sense". A class of the order k + 1 that is the least for the hereditary classes of the order i + 1 gives induction for
  these by R∗ₖ₊₁ (`ind_of_least`). So for k < i the smaller system has none, in whatever way it might be given (`not_least`).
-/
namespace PM
namespace AppendixB
variable {V : Vars} {E : Prop} {A : BF V → Prop}

/-! ## One formula for the functions of every order -/
section
variable {a : STy} {Γ : List STy} {φ : TEnv V (.fn1 a :: Γ) → BF V}
/-- α̂(φα ⊃ φα) = α̂(φα), with functions of the order q + 1 in "=". -/
abbrev every (q : Nat) (φ : TEnv V (.fn1 a :: Γ) → BF V) (v : TEnv V Γ) : BF V := idn q (kp (fun u => imp (φ u) (φ u)) v) (kp φ v)
theorem wr_every {q M : Nat} (h : q + 1 < M) (hφ : Wr M φ) : Wr M fun v : TEnv V Γ => every q φ v := wr_signs h (hφ.imp hφ) hφ
theorem every_elim (hC : ∀ {p}, Compr 0 p → BThm E A p) {q n : Nat} (h : BThm E A (p13_101 a q n)) (hφ : Wr (q + 1) φ) {v : Env V Γ}
    (hv : v.le (q + 1)) (hS : BThm E A (every q φ v.tm)) (β : V (.fn1 a) n) : BThm E A (φ (.var n β, v.tm)) :=
  signs_elim hC h (hφ.imp hφ) hφ hv hv hS (rfl1 _)
theorem every_intro (hE : E) (q : Nat) {M : Nat} (hφ : Wr M φ) {v : TEnv V Γ} (h : ∀ n (α : V (.fn1 a) n), BThm E A (φ (.var n α, v))) :
    BThm E A (every q φ v) := signs_intro hE q (hφ.imp hφ) hφ fun n α => iffOf (rfl1 _) (h n α)
/-- In the larger system, and in any that has its formulas: `every q φ` holds if and only if φβ holds for the β of every order. The apparent
    variables of φ are of the order q at most, and its given variables of the order q + 1 at most. -/
theorem sysAll_every {q : Nat} (hφ : Wr (q + 1) φ) {v : Env V Γ} (hv : v.le (q + 1)) {A : BF V → Prop} (hA : ∀ {p}, sysAll p → A p) :
    BThm True A (every q φ v.tm) ↔ ∀ n (β : V (.fn1 a) n), BThm True A (φ (.var n β, v.tm)) :=
  ⟨fun h n => every_elim (fun h => .ax (hA (.compr h))) (p13_101_of_leib (fun h => .ax (hA (.leib trivial h))) n) hφ hv h,
   every_intro trivial q hφ⟩
end
/-- `x̂{(α) . φ(α, x)}`, α ranging over the functions of the type `.fn1 a` of every order, is a class σ of the order q + 2, if the apparent
    variables of φ are of the order q at most and its given variables of the order q + 1 at most. If a is the type of individuals, σ is
    itself in the range of α. -/
theorem pi11 {a : STy} {Γ : List STy} {φ : TEnv V (.fn1 a :: .ind :: Γ) → BF V} {q : Nat} (hφ : Wr (q + 1) φ) {v : Env V Γ}
    (hv : v.le (q + 1)) {A : BF V → Prop} (hA : ∀ {p}, sysAll p → A p) :
    BThm True A (ex (a := .fn1 .ind) (q + 1) fun σ => allI fun x => iff (.app1 (.var (q + 1) σ) x) (every q φ (x, v.tm))) ∧
    ∀ x, BThm True A (every q φ (.var () x, v.tm)) ↔ ∀ n (α : V (.fn1 a) n), BThm True A (φ (.var n α, .var () x, v.tm)) :=
  have hw : Wr (q + 2) fun u : TEnv V (.ind :: Γ) => every q φ u := wr_every (Nat.lt_succ_self _) (hφ.mono (Nat.le_succ _))
  ⟨exS (fun h => .ax (hA (.compr h))) (k := q + 1) (φ := fun u : TEnv V (.ind :: Γ) => every q φ u) v
    (ψ := fun w : TEnv V (.fn1 .ind :: Γ) => allI fun x => iff (.app1 w.1 x) (every q φ (x, w.2))) v.tm hw
    (Env.le_mono (Nat.le_succ _) hv) (M := q + 2) (.all (a := .ind) () (Nat.succ_pos _) ((Wr.app1 .v1 .v0).iff
      (hw.ren (Δ := .ind :: .fn1 .ind :: Γ) (ρ := fun v => (v.1, v.2.2)) (.cons .z (((Good.self Γ).wk _).wk _)))))
    (genT fun x => .conv1 (φ := fun u : TEnv V (.ind :: Γ) => every q φ u) hw v.tm x),
   fun x => sysAll_every hφ (v := ((⟨(), x⟩, v) : Env V (.ind :: Γ))) ⟨Nat.zero_le _, hv⟩ hA⟩

/-! ## The least hereditary class -/
/-- χ is hereditary and x belongs to it. -/
abbrev herOf (R : Tm V (.fn2 .ind .ind)) (x : Tm V .ind) (χ : Tm V (.fn1 .ind)) : BF V :=
  and (Closed R fun z => .app1 χ z) (.app1 χ x)
/-- "Some class σ of the order k + 1 is hereditary, x belongs to it, and it is part of every hereditary class of the order i + 1 to which x
    belongs", for all R of the first order and all x. -/
abbrev least (k i : Nat) : BF V := .all (a := .fn2 .ind .ind) 0 fun R => allI fun x => ex (a := .fn1 .ind) k fun σ =>
  and (herOf (.var 0 R) x (.var k σ)) (.all (a := .fn1 .ind) i fun χ => imp (herOf (.var 0 R) x (.var i χ))
    (allI fun z => imp (.app1 (.var k σ) z) (.app1 (.var i χ) z)))
/-- In the larger system there is one of the second order, for the hereditary classes of every order. It is the class S of
    PM/WithoutRed/AppendixB/Identity.lean. -/
theorem sysAll_least (i : Nat) : Provable sysAll fun _ => least 1 i := fun V _ => .gen fun R => .gen fun x =>
  have hC {A : BF V → Prop} (hA : ∀ {p}, sysAll p → A p) {p : BF V} (h : Compr 0 p) : BThm True A p := .ax (hA (.compr h))
  have hL {A : BF V → Prop} (hA : ∀ {p}, sysAll p → A p) (n : Nat) : BThm True A (p13_101 .ind 0 n) :=
    p13_101_of_leib (fun h => .ax (hA (.leib trivial h))) n
  have hK : Wr (V := V) (0 + 1) inKap := wr_inKap Nat.one_pos
  have hv : Env.le (V := V) (0 + 1) (Γ := [.fn2 .ind .ind, .ind]) (⟨0, R⟩, ⟨(), x⟩, ()) := ⟨Nat.le_refl 1, Nat.zero_le 1, trivial⟩
  have hw : Wr (V := V) (1 + 1 + 0) fun v : TEnv V [.ind, .fn2 .ind .ind, .ind] => isS 0 inKap v.2 v.1 := wr_isS hK
  have e (z : Tm V .ind) {A : BF V → Prop} := BThm.conv1 (E := True) (A := A) hw (.var 0 R, .var () x, ()) z
  exS (hC id) (k := 1) (φ := fun v : TEnv V [.ind, .fn2 .ind .ind, .ind] => isS 0 inKap v.2 v.1) (⟨0, R⟩, ⟨(), x⟩, ())
    (ψ := fun w : TEnv V [.fn1 .ind, .fn2 .ind .ind, .ind] => and (herOf w.2.1 w.2.2.1 w.1)
      (.all (a := .fn1 .ind) i fun χ => imp (herOf w.2.1 w.2.2.1 (.var i χ)) (allI fun z => imp (.app1 w.1 z) (.app1 (.var i χ) z))))
    (.var 0 R, .var () x, ()) hw ⟨Nat.le_succ 1, Nat.zero_le 2, trivial⟩ (M := i + 2)
    ((((Wr.all (a := .ind) () (Nat.succ_pos _) (.all (a := .ind) () (Nat.succ_pos _) (((Wr.app1 .v2 .v1).and (.app2 .v3 .v1 .v0)).imp
      (.app1 .v2 .v0)))).and (.app1 .v0 .v2))).and (.all (a := .fn1 .ind) i (Nat.lt_succ_self _)
        (((Wr.all (a := .ind) () (Nat.succ_pos _) (.all (a := .ind) () (Nat.succ_pos _) (((Wr.app1 .v2 .v1).and
          (.app2 (.plc (.s (.s (.s (.s .z))))) .v1 .v0)).imp (.app1 .v2 .v0)))).and (.app1 .v0 .v3)).imp
            (.all (a := .ind) () (Nat.succ_pos _) ((Wr.app1 .v2 .v0).imp (.app1 .v1 .v0))))))
    (andI (andI
      (.gen fun z => .gen fun w => impI (iffR (e (.var () w)) (S_of_mem trivial 0 hK fun n α =>
        closedE (ψ := fun z => .app1 (.var n α) z) (andL hyp) (mem_of_S (hC fun h => .inl (.inl h)) (hL (fun h => .inl (.inl h)) n) hK hv
          (Nat.zero_le _) (iffL (e (.var () z)) (andL (wk hyp))) hyp) (andR (wk hyp)))))
      (iffR (e (.var () x)) (S_of_mem trivial 0 hK fun _ _ => andR hyp)))
      (.gen fun χ => impI (.gen fun z => impI (mem_of_S (hC fun h => .inl (.inl h)) (hL (fun h => .inl (.inl h)) i) hK hv (Nat.zero_le _)
        (iffL (e (.var () z)) hyp) (β := χ) (wk hyp)))))
/-- A class of the order k + 1 that is the least for the hereditary classes of the order i + 1 gives induction for them by R∗ with classes
    of the order k + 1. -/
theorem ind_of_least {k i : Nat} (h : BThm E A (least k i)) : BThm E A (p90_112 0 k i) :=
  .gen fun R => .gen fun x => .gen fun y => impI (.gen fun χ => impI (exE (wk (wk (allE (φ := fun _ => _) (allE (φ := fun _ => _) h R) x)))
    fun σ =>
      have h1 := allE (φ := fun χ => imp (herOf (.var 0 R) (.var () x) (.var i χ))
        (allI fun z => imp (.app1 (.var k σ) z) (.app1 (.var i χ) z))) (andR hyp) χ
      have h2 := allT (φ := fun z => imp (.app1 (.var k σ) z) (.app1 (.var i χ) z)) (.mp (wk hyp) h1) (.var () y)
      .mp (.mp (andL hyp) (anc_same (wk (wk hyp)) σ)) h2))
/-- So in `wideInd`, and in the smaller system, it is not a theorem for k < i that there is such a class. -/
theorem not_least {k i : Nat} (h : k < i) : ¬ Provable wideInd fun _ => least k i := fun H => not_ind 0 h fun V hV => ind_of_least (H V hV)
end AppendixB
end PM

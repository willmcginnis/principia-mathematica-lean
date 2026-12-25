import PM.WithoutRed.AppendixB.AllOrders
/-!
  The sum s‘λ of a class λ of classes, in the grammar of PM/WithoutRed/AppendixB/Grammar.lean: which systems have it, and of what order.

  The Introduction of 1925 on Dedekindian relations: the proofs depend on ✱211·64, `λ ⊂ D‘P_∈ . ⊃ . s‘λ ∈ D‘P_∈` (p. xliv). "if α is of the
  order of members of λ, (α) . fα may not imply f(s‘λ), because s‘λ is a class of higher order than the members of λ"; and "we cannot infer
  s‘λ ∈ D‘P_∈ except when s‘λ or s‘P̆_∈“λ is, for some special reason, of the same order as the members of λ" (p. xlv). On what would help:
  "The axiom required may be more restricted than the axiom of reducibility, but, if so, it remains to be discovered." This file is about
  the sums and their orders. Whether ✱211·64 can be had in one of the systems is not shown.

  A sum of the members of λ is a class σ that contains every member of λ and is part of every class that contains them all. Two questions
  have to be kept apart.

  1. Members of one order, i + 1, and σ of the order k + 1 (`SumOne l k i`). If that is a higher order than theirs, and no lower than that
     of λ, every system here has such a σ (`sum_low`). If it is a lower order than theirs, the smaller system has none, for λ of the first
     order (`not_sum`), not even when induction for all orders is added (`withInd_not_sum`). Such sums would give induction
     (`ind_of_sum`), and induction does not give them.
  2. Members of every order (`SumAll l k i`). The formula still speaks of members and of classes β of the order i + 1. σ has to contain
     those members, and to be part of every such β which contains them and for which α̂(α ∈ λ . ⊃ . α ⊂ β) is the class of all classes. In
     the larger system this equation says that β contains every member of λ, of whatever order. In the smaller it need not say so much; but
     it is true for a β that does contain them all (`every_true`), and the structure that refutes `SumAll` there has such a β. `SumAll` asks
     less than `SumOne` (`sumAll_of_sum`). Then
     - the larger system has a σ for λ of any order, and σ is of the next order above that of λ, whatever the order of the members
       (`sum_exists`, `sum_ub`, `sum_least`; `sysAll_sumAll`). For λ of the first order it is of the second;
     - the smaller system has none of lower order than the members, for λ of the first order, not even with induction added
       (`withInd_not_sumAll`);
     - no one order is enough for all λ in the larger system either: a σ of lower order than λ is not to be had (`sysAll_not_sumAll`).
  So in the larger system the classes of the second order are closed under the sums of the classes λ of the first order, and there is no
  order of classes that is closed under the sums of the λ of every order.
-/
namespace PM
namespace AppendixB
variable {V : Vars} {E : Prop} {A : BF V → Prop}

/-! ## Members of every order, in the larger system -/
/-- `α ∈ λ . ⊃ . z ∼∈ α`, for (α, z, λ). -/
abbrev outside (v : TEnv V [.fn1 .ind, .ind, .fn1 (.fn1 .ind)]) : BF V := imp (.app1 v.2.2.1 v.1) (.neg (.app1 v.1 v.2.1))
theorem wr_outside {M : Nat} : Wr (V := V) M outside := (Wr.app1 .v2 .v0).imp (Wr.app1 .v0 .v1).neg
/-- `z ∈ s‘λ`, for λ of the order l + 1: it is not the case that z is outside every member of λ, of whatever order (`every`). -/
abbrev inSum (l : Nat) (lam : Tm V (.fn1 (.fn1 .ind))) (z : Tm V .ind) : BF V := .neg (every l outside (z, lam, ()))
theorem wr_inSum {l : Nat} : Wr (V := V) (l + 2) fun v : TEnv V [.ind, .fn1 (.fn1 .ind)] => inSum l v.2.1 v.1 :=
  (wr_every (Nat.lt_succ_self _) wr_outside).neg
section
variable (hA : ∀ {p}, sysAll p → A p) {l : Nat} (lam : V (.fn1 (.fn1 .ind)) l)
include hA
/-- s‘λ is a class of the order l + 2, if λ is of the order l + 1. -/
theorem sum_exists : BThm True A
    (ex (a := .fn1 .ind) (l + 1) fun σ => allI fun z => iff (.app1 (.var (l + 1) σ) z) (inSum l (.var l lam) z)) :=
  exS (fun h => .ax (hA (.compr h))) (k := l + 1) (φ := fun v : TEnv V [.ind, .fn1 (.fn1 .ind)] => inSum l v.2.1 v.1) (⟨l, lam⟩, ())
    (ψ := fun w : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind)] => allI fun z => iff (.app1 w.1 z) (inSum l w.2.1 z)) (.var l lam, ()) wr_inSum
    ⟨Nat.le_succ (l + 1), trivial⟩ (M := l + 2) (.all (a := .ind) () (Nat.succ_pos _) ((Wr.app1 .v1 .v0).iff
      ((wr_inSum (V := V)).ren (Δ := [.ind, .fn1 .ind, .fn1 (.fn1 .ind)]) (ρ := fun v => (v.1, v.2.2.1, ()))
          (.cons .z (.cons (.s (.s .z)) .nil)))))
    (genT fun z => .conv1 (φ := fun v : TEnv V [.ind, .fn1 (.fn1 .ind)] => inSum l v.2.1 v.1) wr_inSum (.var l lam, ()) z)
/-- It contains every member of λ, of whatever order, -/
theorem sum_ub (n : Nat) (α : V (.fn1 .ind) n) :
    BThm True A (imp (.app1 (.var l lam) (.var n α)) (allI fun z => imp (.app1 (.var n α) z) (inSum l (.var l lam) z))) :=
  impI (.gen fun z => impI (negI (absurd' (wk hyp) (.mp (wk (wk hyp)) ((sysAll_every wr_outside
    (v := ((⟨(), z⟩, ⟨l, lam⟩, ()) : Env V [.ind, .fn1 (.fn1 .ind)])) ⟨Nat.zero_le _, Nat.le_refl _, trivial⟩
      (fun h => .inl (.inl (.inl (hA h))))).mp hyp n α)))))
/-- and whatever holds of the members of all these holds of its members. -/
theorem sum_least {ψ : Tm V .ind → BF V} (h : ∀ n (α : V (.fn1 .ind) n), BThm True A (imp (.app1 (.var l lam) (.var n α))
    (allI fun z => imp (.app1 (.var n α) z) (ψ z)))) : BThm True A (allI fun z => imp (inSum l (.var l lam) z) (ψ z)) :=
  .gen fun z => impI (negneg (negI (absurd' ((sysAll_every wr_outside (v := ((⟨(), z⟩, ⟨l, lam⟩, ()) : Env V [.ind, .fn1 (.fn1 .ind)]))
    ⟨Nat.zero_le _, Nat.le_refl _, trivial⟩ (fun h => .inl (.inl (hA h)))).mpr fun n α => impI (negI (absurd'
      (.mp hyp (allT (φ := fun z => imp (.app1 (.var n α) z) (ψ z)) (.mp (wk hyp) (wk (wk (wk (wk (h n α)))))) (.var () z)))
        (wk (wk hyp))))) (wk hyp))))
end

/-! ## The formulas -/
/-- `α ∈ λ . ⊃ . α ⊂ β`, for (α, β, λ). -/
abbrev inside (v : TEnv V [.fn1 .ind, .fn1 .ind, .fn1 (.fn1 .ind)]) : BF V :=
  imp (.app1 v.2.2.1 v.1) (allI fun z => imp (.app1 v.1 z) (.app1 v.2.1 z))
theorem wr_inside {M : Nat} (h : 0 < M) : Wr (V := V) M inside :=
  (Wr.app1 .v2 .v0).imp (.all (a := .ind) () h ((Wr.app1 .v1 .v0).imp (.app1 .v2 .v0)))
/-- "β contains every member of λ of the order i + 1." -/
abbrev Ub (i : Nat) (lam : Tm V (.fn1 (.fn1 .ind))) (β : Tm V (.fn1 .ind)) : BF V :=
  .all (a := .fn1 .ind) i fun α => inside (.var i α, β, lam, ())
/-- "Every λ of the order l + 1 has a σ of the order k + 1 that contains its members of the order i + 1, and is part of every β of the order
    i + 1 that contains these." -/
abbrev SumOne (l k i : Nat) : BF V := .all (a := .fn1 (.fn1 .ind)) l fun lam => ex (a := .fn1 .ind) k fun σ =>
  and (Ub i (.var l lam) (.var k σ)) (.all (a := .fn1 .ind) i fun β => imp (Ub i (.var l lam) (.var i β)) (Sub (.var k σ) (.var i β)))
/-- The same, with σ part of every such β for which α̂(α ∈ λ . ⊃ . α ⊂ β) is the class of all classes. The functions in "=" are of the order
    l + i + 1, which is no lower than that of λ or of β. In the larger system β then contains all members of λ, of whatever order; in the
    others the equation may say less. -/
abbrev SumAll (l k i : Nat) : BF V := .all (a := .fn1 (.fn1 .ind)) l fun lam => ex (a := .fn1 .ind) k fun σ =>
  and (Ub i (.var l lam) (.var k σ)) (.all (a := .fn1 .ind) i fun β => imp
    (and (Ub i (.var l lam) (.var i β)) (every (l + i) inside (.var i β, .var l lam, ()))) (Sub (.var k σ) (.var i β)))
theorem wr_ub {M i : Nat} (h : i + 1 < M) {Γ : List STy} (l : Plc Γ (.fn1 (.fn1 .ind))) (β : Plc Γ (.fn1 .ind)) :
    Wr (V := V) M fun v => Ub i (l.get v) (β.get v) :=
  .all (a := .fn1 .ind) i h ((Wr.app1 (.plc (.s l)) .v0).imp (.all (a := .ind) () (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
    ((Wr.app1 .v1 .v0).imp (.app1 (.plc (.s (.s β))) .v0))))
/-- The second asks less than the first. -/
theorem sumAll_of_sum {l k i : Nat} (h : BThm E A (SumOne l k i)) : BThm E A (SumAll l k i) := .gen fun lam => exE (allE h lam) fun σ =>
  exI σ (andI (andL hyp) (.gen fun β => impI (.mp (andL hyp) (wk (allE (φ := fun β => imp (Ub i (.var l lam) (.var i β))
    (Sub (.var k σ) (.var i β))) (andR hyp) β)))))
/-- For λ and members of lower order than σ the first is a theorem of every system, by σ = ẑ{(∃α) . α ∈ λ . z ∈ α}. With `Compr 1` the
    members may be of the order of σ. -/
theorem sum_low {s l k i : Nat} (hC : ∀ {p}, Compr s p → BThm E A p) (hl : l ≤ k) (h : i < k + s) : BThm E A (SumOne l k i) :=
  .gen fun lam =>
  have hφ : Wr (V := V) (k + 1 + s) fun v : TEnv V [.ind, .fn1 (.fn1 .ind)] =>
      ex (a := .fn1 .ind) i fun α => and (.app1 v.2.1 (.var i α)) (.app1 (.var i α) v.1) :=
    .ex (a := .fn1 .ind) i (Nat.succ_add k s ▸ Nat.succ_lt_succ h) ((Wr.app1 .v2 .v0).and (.app1 .v0 .v1))
  have e (z : Tm V .ind) {A : BF V → Prop} := BThm.conv1 (E := E) (A := A) hφ (.var l lam, ()) z
  exS hC (φ := fun v : TEnv V [.ind, .fn1 (.fn1 .ind)] => ex (a := .fn1 .ind) i fun α => and (.app1 v.2.1 (.var i α))
      (.app1 (.var i α) v.1))
    (⟨l, lam⟩, ()) (ψ := fun w : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind)] => and (Ub i w.2.1 w.1)
      (.all (a := .fn1 .ind) i fun β => imp (Ub i w.2.1 (.var i β)) (Sub w.1 (.var i β)))) (.var l lam, ()) hφ
    ⟨Nat.succ_le_succ hl, trivial⟩ (M := i + 2) ((wr_ub (Nat.lt_succ_self _) (.s .z) .z).and (.all (a := .fn1 .ind) i (Nat.lt_succ_self _)
      ((wr_ub (Nat.lt_succ_self _) (.s (.s .z)) .z).imp (.all (a := .ind) () (Nat.succ_pos _) ((Wr.app1 .v2 .v0).imp (.app1 .v1 .v0))))))
    (andI (.gen fun α => impI (genT fun z => impI (iffR (e z) (exI α (andI (wk hyp) hyp)))))
      (.gen fun β => impI (genT fun z => impI (exE (iffL (e z) hyp) fun α => .mp (andR hyp) (allT (φ := fun z =>
        imp (.app1 (.var i α) z) (.app1 (.var i β) z))
            (.mp (andL hyp) (wk (wk (allE (φ := fun α => inside (.var i α, .var i β, .var l lam, ()))
          hyp α)))) z)))))
/-- For λ of the order l + 1 a σ of the next order is enough in the larger system for the members of every order. -/
theorem sysAll_sumAll (l i : Nat) : Provable sysAll fun _ => SumAll l (l + 1) i := fun V _ => .gen fun lam =>
  exE (sum_exists id lam) fun σ =>
    have e {A : BF V → Prop} (z : V .ind ()) := allT (φ := fun z => iff (.app1 (.var (l + 1) σ) z) (inSum l (.var l lam) z))
      (hyp (E := True) (A := A)) (.var () z)
    exI σ (andI
      (.gen fun α => impI (.gen fun z => impI (iffR (wk (wk (e z))) (.mp hyp (allT (φ := fun z => imp (.app1 (.var i α) z)
        (inSum l (.var l lam) z)) (.mp (wk hyp) (wk (wk (sum_ub .inl lam i α)))) (.var () z))))))
      (.gen fun β => impI (.gen fun z => impI (.mp (iffL (wk (wk (e z))) hyp) (allT (φ := fun z => imp (inSum l (.var l lam) z)
        (.app1 (.var i β) z)) (wk (sum_least (fun h => .inl (.inl h)) lam ((sysAll_every (wr_inside (Nat.succ_pos _))
          (v := ((⟨i, β⟩, ⟨l, lam⟩, ()) : Env V [.fn1 .ind, .fn1 (.fn1 .ind)])) ⟨Nat.succ_le_succ (Nat.le_add_left i l),
            Nat.succ_le_succ (Nat.le_add_right l i), trivial⟩ (fun h => .inl (.inl h))).mp (andR hyp)))) (.var () z))))))

/-! ## Sums of the members of one order would give induction -/
/-- If no member of λ of the order i + 1 contains w, then σ does not: it is part of the class of the u that are not w. -/
theorem sum_notin (hC : ∀ {p}, Compr 0 p → BThm E A p) (hI : ∀ {p}, LeibAt .ind 0 p → BThm E A p) {k i : Nat} (hi : 1 ≤ i)
    {lam : Tm V (.fn1 (.fn1 .ind))} {σ : V (.fn1 .ind) k}
    (hL : BThm E A (.all (a := .fn1 .ind) i fun β => imp (Ub i lam (.var i β)) (Sub (.var k σ) (.var i β)))) (w : V .ind ())
    (h : ∀ α : V (.fn1 .ind) i, BThm E (Add A (.app1 lam (.var i α))) (.neg (.app1 (.var i α) (.var () w)))) :
    BThm E A (.neg (.app1 (.var k σ) (.var () w))) :=
  have hφ : Wr (V := V) (i + 1 + 0) fun v : TEnv V [.ind, .ind] => .neg (ident v.1 v.2.1) :=
    (wr_ident (Nat.succ_lt_succ hi) (x := .z) (y := .s .z)).neg
  have e (t : Tm V .ind) {A : BF V → Prop} := BThm.conv1 (E := E) (A := A) hφ (.var () w, ()) t
  have b := putS hC (k := i) (φ := fun v : TEnv V [.ind, .ind] => .neg (ident v.1 v.2.1)) (⟨(), w⟩, ())
    (ψ := fun u : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind), .fn1 .ind] => imp (Ub i u.2.1 u.1) (Sub u.2.2.1 u.1))
    (lam, .var k σ, ()) hφ ⟨Nat.zero_le _, trivial⟩ (M := i + 2)
    ((wr_ub (Nat.lt_succ_self _) (.s .z) .z).imp (.all (a := .ind) () (Nat.succ_pos _) ((Wr.app1 .v3 .v0).imp (.app1 .v1 .v0)))) hL
  have ub : BThm E A (Ub i lam (.abs1 fun o u => .neg (ident (.var o u) (.var () w)))) :=
    .gen fun α => impI (.gen fun u => impI (iffR (e (.var () u)) (negI (absurd' (iffL (id_cls (fun h => wk (wk (wk (hI h)))) (.var i α) hyp)
      (wk hyp)) (wk (wk (h α)))))))
  negI (absurd' (ident_rfl (.var () w)) (iffL (e (.var () w)) (.mp hyp (allT (φ := fun z => imp (.app1 (.var k σ) z)
    (.app1 (.abs1 fun o u => .neg (ident (.var o u) (.var () w))) z)) (wk (.mp ub b)) (.var () w)))))
/-- "The complement of α is hereditary and contains x", for (α, R, x). -/
abbrev coKap (v : TEnv V [.fn1 .ind, .fn2 .ind .ind, .ind]) : BF V :=
  and (Closed v.2.1 fun z => .neg (.app1 v.1 z)) (.neg (.app1 v.1 v.2.2.1))
theorem wr_coKap {M : Nat} (h : 0 < M) : Wr (V := V) M coKap :=
  (Wr.all (a := .ind) () h (.all (a := .ind) () h (((Wr.app1 (.plc (.s (.s .z))) .v1).neg.and (.app2 (.plc (.s (.s (.s .z)))) .v1 .v0)).imp
    (Wr.app1 (.plc (.s (.s .z))) .v0).neg))).and (Wr.app1 .v0 .v2).neg
/-- If every λ of the first order has a sum of its members of the order i + 1 that is of the order k + 1, then ✱90·112 holds for the
    properties of the order i + 1 with classes of the order k + 1 for R∗. λ is α̂(-α is hereditary and contains x), and σ its sum. Then -σ
    is hereditary and contains x, so if xR∗y, y ∈ -σ; and if χ is hereditary and holds of x, then -χ ∈ λ, so χy. -/
theorem ind_of_sum (hC : ∀ {p}, Compr 0 p → BThm E A p) (hI : ∀ {p}, LeibAt .ind 0 p → BThm E A p) {k i : Nat} (hi : 1 ≤ i)
    (h : BThm E A (SumOne 0 k i)) : BThm E A (p90_112 0 k i) :=
  .gen fun R => .gen fun x => .gen fun y => impI (.gen fun χ => impI (
    have hs := putS hC (k := 0) (φ := coKap) (⟨0, R⟩, ⟨(), x⟩, ()) (ψ := fun w : TEnv V [.fn1 (.fn1 .ind)] => ex (a := .fn1 .ind) k fun σ =>
        and (Ub i w.1 (.var k σ)) (.all (a := .fn1 .ind) i fun β => imp (Ub i w.1 (.var i β)) (Sub (.var k σ) (.var i β)))) ()
      (wr_coKap Nat.one_pos) ⟨Nat.le_refl 1, Nat.zero_le 1, trivial⟩ (M := k + i + 2)
      (have hi : i + 1 < k + i + 2 := Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_left i k))
       .ex (a := .fn1 .ind) k (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_right k i)))
           ((wr_ub hi (.s .z) .z).and (.all (a := .fn1 .ind) i hi
        ((wr_ub hi (.s (.s .z)) .z).imp (.all (a := .ind) () (Nat.succ_pos _) ((Wr.app1 .v2 .v0).imp (.app1 .v1 .v0))))))) h
    have el (t : Tm V (.fn1 .ind)) {A : BF V → Prop} := BThm.conv1 (E := E) (A := A) (wr_coKap (V := V) Nat.one_pos)
        (.var 0 R, .var () x, ()) t
    exE (wk (wk hs)) fun σ => negneg (negI (
      -- if ∼χy, then y ∈ -χ, and -χ is a member of λ: y ∈ σ
      have hn : Wr (V := V) (i + 1 + 0) fun v : TEnv V [.ind, .fn1 .ind] => .neg (.app1 v.2.1 v.1) := (Wr.app1 .v1 .v0).neg
      have ea (t : Tm V .ind) {A : BF V → Prop} := BThm.conv1 (E := E) (A := A) hn (.var i χ, ()) t
      have u := putS (fun h => wk (wk (wk (wk (hC h))))) (k := i) (φ := fun v : TEnv V [.ind, .fn1 .ind] => .neg (.app1 v.2.1 v.1))
          (⟨i, χ⟩, ())
        (ψ := fun w : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind), .fn1 .ind] => inside (w.1, w.2.2.1, w.2.1, ()))
        (.abs1 fun o α => coKap (.var o α, .var 0 R, .var () x, ()), .var k σ, ()) hn ⟨Nat.le_refl _, trivial⟩ (M := 1)
        ((Wr.app1 .v1 .v0).imp (.all (a := .ind) () Nat.one_pos ((Wr.app1 .v1 .v0).imp (.app1 .v3 .v0)))) (andL (wk hyp))
      have hm := iffR (el (.abs1 fun o z => .neg (.app1 (.var i χ) (.var o z)))) (andI
        (.gen fun z => .gen fun w => impI (negI (absurd' (closedE (ψ := fun z => .app1 (.var i χ) z) (andL (wk (wk (wk (wk hyp)))))
          (negneg (negI (absurd' (iffR (ea (.var () z)) hyp) (andL (wk (wk hyp)))))) (andR (wk hyp))) (iffL (ea (.var () w)) hyp))))
        (negI (absurd' (andR (wk (wk (wk hyp)))) (iffL (ea (.var () x)) hyp))))
      have hy := BThm.mp (iffR (ea (.var () y)) hyp)
          (allT (φ := fun z => imp (.app1 (.abs1 fun o z => .neg (.app1 (.var i χ) (.var o z))) z)
        (.app1 (.var k σ) z)) (.mp hm u) (.var () y))
      -- -σ is hereditary and contains x, so y ∈ -σ
      have hq := here_put (fun h => wk (wk (wk (wk (hC h))))) (andR (wk (wk (wk hyp)))) (φ := fun v : TEnv V [.ind, .fn1 .ind] =>
        .neg (.app1 v.2.1 v.1)) (⟨k, σ⟩, ()) (Wr.app1 .v1 .v0).neg ⟨Nat.le_refl _, trivial⟩
      have hx := sum_notin (fun h => wk (wk (wk (wk (hC h))))) (fun h => wk (wk (wk (wk (hI h))))) hi (andR (wk hyp)) x
        fun α => andR (iffL (el (.var i α)) hyp)
      have hc : BThm E _ (Closed (.var 0 R) fun z => .neg (.app1 (.var k σ) z)) := .gen fun z => .gen fun w => impI (sum_notin
        (fun h => wk (wk (wk (wk (wk (hC h)))))) (fun h => wk (wk (wk (wk (wk (hI h)))))) hi (andR (wk (wk hyp))) w fun α =>
          closedE (ψ := fun z => .neg (.app1 (.var i α) z)) (andL (iffL (el (.var i α)) hyp)) (negI (absurd' (.mp hyp (allT (φ := fun z =>
            imp (.app1 (.var i α) z) (.app1 (.var k σ) z)) (.mp (wk hyp) (allE (φ := fun α => inside (.var i α, .var k σ,
              .abs1 fun o α => coKap (.var o α, .var 0 R, .var () x, ()), ())) (andL (wk (wk (wk (wk hyp))))) α)) (.var () z)))
                (andL (wk (wk hyp))))) (andR (wk hyp)))
      absurd' hy (.mp (andI hc hx) hq)))))

/-! ## Structures without sums -/
open WithoutRed
/-- `every q φ` is true in a structure if φα is, for the values α of the variables of every order. -/
theorem every_true {P : Conds} {J : Inds P} {F : Frame J} {a : STy} {Γ : List STy} {φ : TEnv (Val F) (.fn1 a :: Γ) → BF (Val F)} (q : Nat)
    {M : Nat} (hφ : Wr M φ) {v : TEnv (Val F) Γ} (h : ∀ n (α : Val F (.fn1 a) n), (eval (φ (.var n α, v))).Valid) :
    (eval (every q φ v)).Valid :=
  sound_of (E := True) (A := fun p => (eval p).Valid) id (every_intro trivial q hφ fun n α => .ax (h n α))
theorem su_eqv {d e : D natI (.fn1 .ind)} (h : EqD d e ()) : Su _ d → Su _ e := fun ⟨m, k⟩ =>
  ⟨m, fun p q hp hq => ((ac_eq h.symm).trans (k p q hp hq)).trans h⟩
/-- "Is the class of the even numbers" is a value of low order in the structure `tF N`: no class that is alike to itself is that class. -/
theorem rl_isEvens : Rl (.fn1 (.fn1 .ind)) (eqTo evens) (eqTo evens) := ⟨0, fun p q _ _ _ _ r _ _ =>
  ⟨fun h => (not_su_evens (su_eqv (EqD.symm h) (su_ac p q (su_of_rl r)))).elim,
   fun h => (not_su_evens (su_eqv (EqD.symm h) (su_of_rl ((laws _).symm r)))).elim⟩⟩
section
variable {k i : Nat}
/-- The members of a λ of the first order have no sum of an order k + 1 below theirs, i + 1, in what `wideInd` has together with induction
    for all orders: let λ have the class of the even numbers for its one member. -/
theorem withInd_not_sumAll (h : k < i) : ¬ Provable withInd fun _ => SumAll 0 k i :=
  not_provable (F := tF (k + 1)) tF_closed withInd_true fun H =>
    let lam : Val (tF (k + 1)) (.fn1 (.fn1 .ind)) 0 := ⟨eqTo evens, fun _ => rl_isEvens⟩
    have hin (n : Nat) (α : Val (tF (k + 1)) (.fn1 .ind) n) : (eval (inside (.var n α, .var i (hiV h evens), .var 0 lam, ()))).Valid :=
      fun _ => FV.imp_intro fun t _ (hα : EqD evens α.1 t) z => FV.imp_intro fun t' ht' hz => (hα.symm.app1 (EqD.refl z.1 t) t' ht').mp hz
    H () lam () trivial fun σ _ _ hσ =>
      have u (x : Val (tF (k + 1)) .ind ()) (hx : (fun1 evens x.1).val ()) : (fun1 σ.1 x.1).val () :=
        FV.imp_elim (FV.imp_elim ((and_val.mp hσ).1 (hiV h evens)) (unitConds.refl ()) (EqD.refl evens ()) x) (unitConds.refl ()) hx
      have l (x : Val (tF (k + 1)) .ind ()) (hx : (fun1 σ.1 x.1).val ()) : (fun1 evens x.1).val () :=
        FV.imp_elim (FV.imp_elim ((and_val.mp hσ).2 (hiV h evens)) (unitConds.refl ())
          (and_val.mpr ⟨fun α => hin i α (), every_true (0 + i) (wr_inside Nat.one_pos) hin ()⟩) x) (unitConds.refl ()) hx
      not_su_evens (su_eqv (eqD1.mpr fun x _ _ => ⟨l ⟨x, fun _ => EqD.refl x ()⟩, u ⟨x, fun _ => EqD.refl x ()⟩⟩)
        (su_of_rl (σ.2 (Nat.le_refl _))))
/-- So induction does not give the sums of the members of one order either, -/
theorem withInd_not_sum (h : k < i) : ¬ Provable withInd fun _ => SumOne 0 k i := fun H =>
  withInd_not_sumAll h fun V hV => sumAll_of_sum (H V hV)
/-- and the smaller system has none, nor has `wideInd`. -/
theorem not_sum (h : k < i) : ¬ Provable wideInd fun _ => SumOne 0 k i := fun H => withInd_not_sum h H.with
end
/-- "Is the unit class of an even number", and the class of all numbers but q. -/
def evU : D natI (.fn1 (.fn1 .ind)) :=
  ⟨fun α => FV.pv (∃ q : Nat, even q = true ∧ EqD (a := .fn1 .ind) (eqTo (J := natI) (a := .ind) q) α ()), fun _ _ _ (h : EqD _ _ _) _ _ =>
    ⟨fun l n => l fun ⟨q, e, k⟩ => n ⟨q, e, k.trans h⟩, fun l n => l fun ⟨q, e, k⟩ => n ⟨q, e, k.trans (EqD.symm h)⟩⟩⟩
def allBut (q : Nat) : D natI (.fn1 .ind) :=
  ⟨fun x => ((eqTo (J := natI) (a := .ind) q).1 x).neg, fun _ _ c h => ((eqTo (J := natI) (a := .ind) q).2 _ _ c h).neg⟩
theorem su_allBut (q : Nat) : Su _ (allBut q) := have ⟨m, h⟩ := su_eqTo .ind q (su_ind q)
  ⟨m, fun p r hp hr => eqD1.mpr fun x => (eqD1.mp (h p r hp hr) x).neg⟩
/-- In the larger system too the sum of the members of a λ, of whatever order these are, is not to be had of lower order than λ, whatever
    apparent variables are allowed in comprehension. Let λ have for its members the unit classes of the even numbers. A σ of low order that
    contains the even numbers contains some odd number q as well, and all numbers but q are a class of the first order that contains the
    members of λ. -/
theorem sysAll_not_sumAll (s : Nat) {l k : Nat} (h : k < l) (i : Nat) : ¬ Provable (Sys s fun _ => True) fun _ => SumAll l k i :=
  not_provable (F := sF (k + 1)) (sF_closed 1) sys_support fun H =>
    let lam : Val (sF (k + 1)) (.fn1 (.fn1 .ind)) l := hiV h evU
    H () lam () trivial fun σ _ _ hσ => by
      have ⟨m, hm⟩ := σ.2 (Nat.le_refl _)
      have ⟨p, q, hp, hq, ep, eq⟩ := parity m
      let x (j : Nat) : Val (sF (k + 1)) .ind () := ⟨(j : Nat), fun _ => su_ind _⟩
      let u : Val (sF (k + 1)) (.fn1 .ind) i := ⟨eqTo (J := natI) (a := .ind) p, fun _ => su_eqTo .ind p (su_ind p)⟩
      let β : Val (sF (k + 1)) (.fn1 .ind) i := ⟨allBut q, fun _ => su_allBut q⟩
      have h1 : (fun1 σ.1 p).val () := FV.imp_elim (FV.imp_elim ((and_val.mp hσ).1 u) (unitConds.refl ())
        (fun n => n ⟨p, ep, EqD.refl _ _⟩) (x p)) (unitConds.refl ()) fun n => n rfl
      have h2 : (fun1 σ.1 q).val () := sw_1 p q ▸ (eqD1.mp (hm p q hp hq) p () trivial).mpr h1
      have hin (n : Nat) (α : Val (sF (k + 1)) (.fn1 .ind) n) : (eval (inside (.var n α, .var i β, .var l lam, ()))).Valid :=
        fun _ => FV.imp_intro fun _ _ hα z => FV.imp_intro fun _ _ hz _ _ hr => hα fun ⟨j, ej, kj⟩ => hr fun er =>
          (eqD1.mp kj z.1 () trivial).mpr hz fun e => nomatch eq.symm.trans ((congrArg even (er.trans e.symm)).trans ej)
      exact FV.imp_elim (FV.imp_elim ((and_val.mp hσ).2 β) (unitConds.refl ())
        (and_val.mpr ⟨fun α => hin i α (), every_true (l + i) (wr_inside Nat.one_pos) hin ()⟩) (x q)) (unitConds.refl ()) h2 () trivial
          fun n => n rfl
end AppendixB
end PM

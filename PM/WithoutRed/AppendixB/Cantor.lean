import PM.WithoutRed.AppendixB.AllOrders
/-!
  Cantor's proof that `2ⁿ > n`, in the grammar of PM/WithoutRed/AppendixB/Grammar.lean: for the classes of one order, and for those of every
  order.

  The Introduction of 1925 writes the proof out on p. xlii. The classes φ!ẑ, parts of α = x̂(A!x), are correlated with members x of α by
  `f!(φ!ẑ, x)`, where `f!(φ!ẑ, x) . f!(ψ!ẑ, x) . ⊃ . φ!y ≡_y ψ!y`, and
      ξ = x̂{(φ) : A!x : f!(φ!ẑ, x) . ⊃ . ∼φ!x}.
  It says (p. xliii): "If we enlarge the initial range of φ, we shall enlarge the range of values involved in the definition of ξ. There is
  therefore no way of escaping from the result that ξ is of higher order than the sub-classes of α contemplated in the definition of Cl‘α.
  Consequently the proof of 2ⁿ > n collapses when the axiom of reducibility is not assumed." And, of a definite type of classes: "whatever
  type we choose, there may be a correlator of higher type by which α and β can be correlated. Thus we can never prove ∼(α sm β), except in
  such special cases as when either α or β is finite."

  A correlator there is a one-one relation: each class has one x, and each x that is A one class (pp. xlii, xliii). `corr` asks for less:
  that every class of the order considered goes with some individual, and no individual with two classes that have different members. This
  suffices for Cantor's argument. It is not similarity: that a class has only one individual, and that every individual occurs, is not said.

  - Classes of one order. That no f of higher order than the classes of individuals of the order m + 1 is such an assignment is not a
    theorem of the larger system (`sysAll_not_noCorr`), nor of the smaller system with induction added (`withInd_not_noCorr`). In the
    structures of PM/WithoutRed/AppendixB/Support.lean the classes of low order are those that are finite or have a finite complement, and a
    number can stand for each of them. The f of the proof may give one class two numbers.
  - The classes of every order at once. Here the range of φ is another than in the passage quoted, and the larger system has the diagonal
    proof (`cantor`). For A! and f! there is a ξ of the second order, a part of α, in whose definition φ ranges over the classes of every
    order, ξ among them. If f! correlates ξ with a member x of α, then not every class that f! correlates with x, of whatever order, has the
    members of ξ. So no f! gives every class of every order that is part of α some member of α, without giving one member to two such
    classes that differ; and likewise no f of any higher order. The clauses with "every order" are equations here (`every`,
    PM/WithoutRed/AppendixB/AllOrders.lean). In the other two systems the question is open.
-/
namespace PM
namespace AppendixB
variable {V : Vars} {E : Prop} {A : BF V → Prop}

/-! ## The classes of every order -/
/-- `Ax : f(φẑ, x) . ⊃ . ∼φx`, for (φ, x, A, f). -/
abbrev xi (v : TEnv V [.fn1 .ind, .ind, .fn1 .ind, .fn2 (.fn1 .ind) .ind]) : BF V :=
  and (.app1 v.2.2.1 v.2.1) (imp (.app2 v.2.2.2.1 v.1 v.2.1) (.neg (.app1 v.1 v.2.1)))
theorem wr_xi {M : Nat} : Wr (V := V) M xi := (Wr.app1 .v2 .v1).and ((Wr.app2 .v3 .v0 .v1).imp (Wr.app1 .v0 .v1).neg)
/-- `f(ψẑ, x) . ⊃ . ψy ≡_y ξy`, for (ψ, ξ, x, f). -/
abbrev same (v : TEnv V [.fn1 .ind, .fn1 .ind, .ind, .fn2 (.fn1 .ind) .ind]) : BF V :=
  imp (.app2 v.2.2.2.1 v.1 v.2.2.1) (allI fun y => iff (.app1 v.1 y) (.app1 v.2.1 y))
theorem wr_same {M : Nat} (h : 0 < M) : Wr (V := V) M same :=
  (Wr.app2 .v3 .v0 .v2).imp (.all (a := .ind) () h ((Wr.app1 .v1 .v0).iff (.app1 .v2 .v0)))
/-- For every A and f of the order k + 1 some ξ of the order k + 2 is a part of x̂(Ax); and if f correlates ξ with an x that is A, it is not
    the case that every class, of whatever order, that f correlates with x has the members of ξ. For k = 0, A and f are A! and f!. -/
abbrev Cantor (k : Nat) : BF V := .all (a := .fn1 .ind) k fun K => .all (a := .fn2 (.fn1 .ind) .ind) k fun f =>
  ex (a := .fn1 .ind) (k + 1) fun ξ => allI fun x => and (imp (.app1 (.var (k + 1) ξ) x) (.app1 (.var k K) x))
    (imp (and (.app1 (.var k K) x) (.app2 (.var k f) (.var (k + 1) ξ) x)) (.neg (every (k + 1) same (.var (k + 1) ξ, x, .var k f, ()))))
theorem cantor_of (hA : ∀ {p}, sysAll p → A p) (k : Nat) : BThm True A (Cantor (V := V) k) := .gen fun K => .gen fun f =>
  have hw : Wr (V := V) (k + 1 + 1 + 0) fun v : TEnv V [.ind, .fn1 .ind, .fn2 (.fn1 .ind) .ind] => every k xi v :=
    wr_every (Nat.lt_succ_self _) wr_xi
  have hξ : BThm True A (ex (a := .fn1 .ind) (k + 1) fun ξ => allI fun z =>
      iff (.app1 (.var (k + 1) ξ) z) (every k xi (z, .var k K, .var k f, ()))) :=
    exS (fun h => .ax (hA (.compr h))) (k := k + 1) (φ := fun v : TEnv V [.ind, .fn1 .ind, .fn2 (.fn1 .ind) .ind] => every k xi v)
      (⟨k, K⟩, ⟨k, f⟩, ()) (ψ := fun w : TEnv V [.fn1 .ind, .fn1 .ind, .fn2 (.fn1 .ind) .ind] => allI fun z =>
        iff (.app1 w.1 z) (every k xi (z, w.2.1, w.2.2.1, ()))) (.var k K, .var k f, ()) hw
      ⟨Nat.le_succ (k + 1), Nat.le_succ (k + 1), trivial⟩ (M := k + 2)
      (.all (a := .ind) () (Nat.succ_pos _) ((Wr.app1 .v1 .v0).iff (hw.ren
        (Δ := [.ind, .fn1 .ind, .fn1 .ind, .fn2 (.fn1 .ind) .ind]) (ρ := fun v => (v.1, v.2.2.1, v.2.2.2.1, ()))
          (.cons .z (.cons (.s (.s .z)) (.cons (.s (.s (.s .z))) .nil))))))
      (genT fun z => .conv1 (φ := fun v : TEnv V [.ind, .fn1 .ind, .fn2 (.fn1 .ind) .ind] => every k xi v) hw (.var k K, .var k f, ()) z)
  exE hξ fun ξ => exI ξ (.gen fun x =>
    have hv : Env.le (V := V) (k + 1) (Γ := [.ind, .fn1 .ind, .fn2 (.fn1 .ind) .ind]) (⟨(), x⟩, ⟨k, K⟩, ⟨k, f⟩, ()) :=
      ⟨Nat.zero_le _, Nat.le_refl _, Nat.le_refl _, trivial⟩
    have hv2 : Env.le (V := V) (k + 2) (Γ := [.fn1 .ind, .ind, .fn2 (.fn1 .ind) .ind]) (⟨k + 1, ξ⟩, ⟨(), x⟩, ⟨k, f⟩, ()) :=
      ⟨Nat.le_refl _, Nat.zero_le _, Nat.le_succ _, trivial⟩
    have e := allT (φ := fun z => iff (.app1 (.var (k + 1) ξ) z) (every k xi (z, .var k K, .var k f, ()))) (hyp (E := True) (A := A))
        (.var () x)
    andI
      (impI (andL ((sysAll_every wr_xi hv (fun h => .inl (.inl (hA h)))).mp (iffL (wk e) hyp) (k + 1) ξ)))
      (impI (negI (
        -- x is not a member of ξ, since f correlates ξ with x
        have a := negI (absurd' hyp (.mp (wk (andR (wk hyp))) (andR ((sysAll_every wr_xi hv (fun h => .inl (.inl (.inl (.inl (hA h)))))).mp
          (iffL (wk (wk (wk e))) hyp) (k + 1) ξ))))
        -- and so no φ that f correlates with x contains x, if all these have the members of ξ: x is a member of ξ
        have b := (sysAll_every wr_xi hv (fun h => .inl (.inl (.inl (hA h))))).mpr fun n α => andI (andL (wk hyp)) (impI (negI (absurd'
          (iffL (allT (φ := fun y => iff (.app1 (.var n α) y) (.app1 (.var (k + 1) ξ) y)) (.mp (wk hyp) (wk (wk ((sysAll_every
            (wr_same (Nat.succ_pos _)) hv2 (fun h => .inl (.inl (.inl (hA h))))).mp hyp n α)))) (.var () x)) hyp) (wk (wk a)))))
        absurd' (iffR (wk (wk e)) b) a))))
/-- This is a theorem of the larger system, for A and f of any one order. -/
theorem cantor (k : Nat) : Provable sysAll fun _ => Cantor k := fun _ _ => cantor_of id k

/-! ## The classes of one order -/
/-- "Some f of the order n + 1 correlates with each class of individuals of the order m + 1 some individual, and with no individual two such
    classes that have different members." It would follow if these classes were similar to a class of individuals by a relation of the order
    n + 1. It says less: a class may have several individuals, and an individual none. -/
abbrev corr (m n : Nat) : BF V := ex (a := .fn2 (.fn1 .ind) .ind) n fun f =>
  and (.all (a := .fn1 .ind) m fun φ => exInd fun x => .app2 (.var n f) (.var m φ) x)
    (.all (a := .fn1 .ind) m fun φ => .all (a := .fn1 .ind) m fun ψ => allI fun x =>
      imp (and (.app2 (.var n f) (.var m φ) x) (.app2 (.var n f) (.var m ψ) x))
          (allI fun y => iff (.app1 (.var m φ) y) (.app1 (.var m ψ) y)))
open WithoutRed
/-- The half of n, and whether n is odd. -/
def half : Nat → Nat × Bool
  | 0 => (0, false)
  | n + 1 => cond (half n).2 ((half n).1 + 1, false) ((half n).1, true)
/-- 2q + 1 if b is true, else 2q. -/
def dbl (b : Bool) : Nat → Nat
  | 0 => cond b 1 0
  | q + 1 => dbl b q + 2
theorem half_dbl (b : Bool) : ∀ q, half (dbl b q) = (q, b)
  | 0 => by cases b <;> rfl
  | q + 1 => by
    have h1 : half (dbl b q + 1) = cond b (q + 1, false) (q, true) := by
      show cond (half (dbl b q)).2 ((half (dbl b q)).1 + 1, false) ((half (dbl b q)).1, true) = _
      rw [half_dbl b q]
    show cond (half (dbl b q + 1)).2 ((half (dbl b q + 1)).1 + 1, false) ((half (dbl b q + 1)).1, true) = _
    rw [h1]
    cases b <;> rfl
/-- The digit of q at the place z, in the scale of two. -/
def digit : Nat → Nat → Bool
  | 0, q => (half q).2
  | z + 1, q => digit z (half q).1
theorem digit_zero : ∀ z, digit z 0 = false
  | 0 => rfl
  | z + 1 => digit_zero z
/-- Any m digits, and 0 at the places from m upwards. -/
theorem digits : ∀ (m : Nat) (g : Nat → Prop), ¬ ¬ ∃ q, (∀ z, z < m → (digit z q = true ↔ g z)) ∧ ∀ z, m ≤ z → digit z q = false
  | 0, _ => fun n => n ⟨0, fun _ h => (Nat.not_lt_zero _ h).elim, fun z _ => digit_zero z⟩
  | m + 1, g => fun n => digits m (fun z => g (z + 1)) fun ⟨q, h1, h2⟩ =>
    have st (b : Bool) (hb : b = true ↔ g 0) : False := n ⟨dbl b q, fun
      | 0, _ => by show (half (dbl b q)).2 = true ↔ g 0; rw [half_dbl]; exact hb
      | z + 1, hz => by show digit z (half (dbl b q)).1 = true ↔ g (z + 1); rw [half_dbl]; exact h1 z (Nat.lt_of_succ_lt_succ hz), fun
      | 0, hz => (Nat.not_succ_le_zero _ hz).elim
      | z + 1, hz => by show digit z (half (dbl b q)).1 = false; rw [half_dbl]; exact h2 z (Nat.le_of_succ_le_succ hz)⟩
    (fun k : ¬ g 0 => st false ⟨fun h => (nomatch h), fun h => (k h).elim⟩) fun h => st true ⟨fun _ => h, fun _ => rfl⟩
/-- The class that the number x stands for: if x is 2q, the places at which q has the digit 1; if 2q + 1, the others. -/
def dec (x : Nat) : D natI (.fn1 .ind) := ⟨fun z => FV.pv (cond (half x).2 (!(digit z (half x).1)) (digit z (half x).1) = true),
  fun _ _ _ h _ _ => ⟨fun k n => h fun e => k fun k => n (e ▸ k), fun k n => h fun e => k fun k => n (e ▸ k)⟩⟩
/-- Some number stands for each class of bounded support. -/
theorem su_dec {φ : D natI (.fn1 .ind)} : Su _ φ → ¬ ¬ ∃ x, EqD φ (dec x) () := fun ⟨m, h⟩ n =>
  have st {p : FV unitConds} (k : ¬ ¬ p.val ()) : p.val () := p.reg fun _ _ l => k fun hp => l () trivial hp
  -- from m upwards all belong to φ, or none
  have tl (z : Nat) (hz : m ≤ z) : (fun1 φ z).val () ↔ (fun1 φ m).val () := by
    have k : (φ.1 (sw m z m)).val () ↔ (φ.1 m).val () := eqD1.mp (h m z (Nat.le_refl m) hz) m () trivial
    rw [sw_1] at k
    exact k
  have go (b : Bool) (hb : (fun1 φ m).val () ↔ b = true) : False :=
    digits m (fun z => cond b (¬ (fun1 φ z).val ()) ((fun1 φ z).val ())) fun ⟨q, h1, h2⟩ => n ⟨dbl b q, eqD1.mpr fun z _ _ => by
      show (fun1 φ z).val () ↔ ¬ ¬ (cond (half (dbl b q)).2 (!(digit z (half (dbl b q)).1)) (digit z (half (dbl b q)).1) = true)
      rw [half_dbl]
      have z1 := h1 z
      have z2 := h2 z
      have z3 := tl z
      cases b with
      | false =>
        cases Nat.lt_or_ge z m with
        | inl l => exact ⟨fun k n => n ((z1 l).mpr k), fun k => st fun n => k fun e => n ((z1 l).mp e)⟩
        | inr l => exact ⟨fun k => (nomatch hb.mp ((z3 l).mp k)), fun k => (k fun e => nomatch (z2 l).symm.trans e).elim⟩
      | true =>
        cases Nat.lt_or_ge z m with
        | inl l =>
          exact ⟨fun k n => n (match e : digit z q with
              | false => rfl
              | true => ((z1 l).mp e k).elim),
            fun k => st fun n => k fun e => nomatch e.symm.trans (congrArg (!·) ((z1 l).mpr n))⟩
        | inr l => exact ⟨fun _ n => n (congrArg (!·) (z2 l)), fun _ => (z3 l).mpr (hb.mpr rfl)⟩⟩
  (fun k : ¬ (fun1 φ m).val () => go false ⟨fun h => (k h).elim, fun h => nomatch h⟩) fun h => go true ⟨fun _ => rfl, fun _ => h⟩
/-- "x stands for α." -/
def corF : D natI (.fn2 (.fn1 .ind) .ind) :=
    ⟨fun α x => (dom natI (.fn1 .ind)).eq α (dec x), fun _ _ _ _ _ (h : EqD _ _ _) (h' : EqD _ _ _) _ ht =>
  have k {x y : Nat} (h : EqD (J := natI) (a := .ind) x y ()) : EqD (dec x) (dec y) () :=
    ((dom natI (.fn1 .ind)).eq (dec x) (dec y)).reg fun _ _ l => h fun e => l () trivial (e ▸ EqD.refl (dec x) ())
  ⟨fun l => ((h.mono ht).symm.trans l).trans (k h'), fun l => ((h.mono ht).trans l).trans (k h').symm⟩⟩
theorem corr_true {F : Frame natI} {m n : Nat} (hm : m + 1 ≤ F.N) (hn : F.N ≤ n) (hS : ∀ d, F.Lo (.fn1 .ind) d → Su _ d) :
    (eval (F := F) (corr m n)).Valid := fun _ => by
  let f : Val F (.fn2 (.fn1 .ind) .ind) n := ⟨corF, fun h => (Nat.not_succ_le_self _ (Nat.le_trans h hn)).elim⟩
  refine some_intro (f := fun f : Val F (.fn2 (.fn1 .ind) .ind) n => eval (and
    (.all (a := .fn1 .ind) m fun φ => exInd fun x => .app2 (.var n f) (.var m φ) x)
    (.all (a := .fn1 .ind) m fun φ => .all (a := .fn1 .ind) m fun ψ => allI fun x =>
      imp (and (.app2 (.var n f) (.var m φ) x) (.app2 (.var n f) (.var m ψ) x)) (allI fun y =>
        iff (.app1 (.var m φ) y) (.app1 (.var m ψ) y))))) f (and_val.mpr ⟨fun φ t _ k => ?_, fun φ ψ x => FV.imp_intro fun t _ h y => ?_⟩)
  · exact su_dec (hS _ (φ.2 hm)) fun ⟨x, hx⟩ => k ⟨(x : Nat), fun _ => F.ind _⟩ () trivial hx
  · have ⟨h1, h2⟩ := and_val.mp h
    have h1 : EqD φ.1 (dec x.1) t := h1
    have h2 : EqD ψ.1 (dec x.1) t := h2
    exact iff_val.mpr (eqD1.mp (h1.trans h2.symm) y.1)
section
variable {m n : Nat}
/-- That there is no such f is not a theorem of the larger system for f of higher order than the classes, whatever apparent variables are
    allowed in comprehension. (That these classes are not similar to a class of individuals says less, and is not treated.) -/
theorem sysAll_not_noCorr (s : Nat) (h : m < n) : ¬ Provable (Sys s fun _ => True) fun _ => .neg (corr m n) :=
  not_provable (F := sF (m + 1)) (sF_closed 1) sys_support fun H => H () () trivial (corr_true (Nat.le_refl _) h (fun _ k => k) ())
/-- Nor of `wideInd` with induction for all orders added; so it is not one of the smaller system. -/
theorem withInd_not_noCorr (h : m < n) : ¬ Provable withInd fun _ => .neg (corr m n) :=
  not_provable (F := tF (m + 1)) tF_closed withInd_true fun H => H () () trivial (corr_true (Nat.le_refl _) h (fun _ k => su_of_rl k) ())
end
end AppendixB
end PM

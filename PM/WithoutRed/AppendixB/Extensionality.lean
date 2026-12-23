import PM.WithoutRed.AppendixB.Deduction
/-!
  Extensionality in Landini's form gives the axiom of reducibility, in the grammar of PM/WithoutRed/AppendixB/Grammar.lean.

  The theorem is ascribed to Hazen and Davoren (2000), and Linsky gives their argument (2011, p. 167), in a form near to Landini's own of
  2007. Let P hold of φ! if some predicative ψ! has the values of φ!, and let Q hold of φ! if φ! has its own values. P and Q agree for all
  predicative φ!, so by the principle they agree for a function χ of any order; Q holds of χ, so P does, and that is ✱12·1.

  `red1_of_landini`, `red2_of_landini`: ✱12·1 and ✱12·11, for a function χ given by a variable or a sign, of any order, at arguments of any
  one simple type and order. "Predicative" is of the first order here, since in this grammar the order of a function does not depend on the
  orders of its arguments. The proof is the one Linsky prints. It uses signs for P and Q, that one function takes arguments of two orders,
  φ! and χ, and the principle once, in the case "holds of χ". It uses neither comprehension nor `ext1`.

  `leib_of_landini`: with comprehension the principle also gives ✱13·101 at every type. So the larger system, `sysAll`, has nothing that
  does not follow from Landini's principle and Russell's comprehension. It has less: ✱12·1 is not a theorem of it
  (PM/WithoutRed/AppendixB/Support.lean).

  `red_of_uncounted`: if λx . G(χ, x) counted as a function of the first order for every G of the first order, whatever the order of the
  given χ, ✱12·1 would follow at once. So a system of this grammar without the axiom has to count the orders of the given variables that
  stand as arguments, and `Compr` does.

  `red_of_member`: ✱12·1 would follow too if "β ∈ P", as a function of P, counted as of the first order for every given β.
-/
namespace PM
namespace AppendixB
variable {V : Vars} {E : Prop} {A : BF V → Prop}

/-- "Some predicative function has the values of φ, for the arguments of order o": ✱12·1 for φ, and ✱12·11. -/
abbrev Pred1 {a : STy} (o : Ord a) (φ : Tm V (.fn1 a)) : BF V :=
  ex (a := .fn1 a) 0 fun ψ => .all o fun x => iff (.app1 φ (.var o x)) (.app1 (.var 0 ψ) (.var o x))
abbrev Pred2 {a b : STy} (o : Ord a) (u : Ord b) (φ : Tm V (.fn2 a b)) : BF V :=
  ex (a := .fn2 a b) 0 fun ψ => .all o fun x => .all u fun y => iff (.app2 φ (.var o x) (.var u y)) (.app2 (.var 0 ψ) (.var o x) (.var u y))
theorem wr_pred1 {a : STy} (o : Ord a) {M : Nat} (h : lev o + 1 < M) : Wr M fun v : TEnv V [.fn1 a] => Pred1 o v.1 :=
  .ex (a := .fn1 a) 0 (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le _)) h)
    (.all o (Nat.lt_of_succ_lt h) ((Wr.app1 .v2 .v0).iff (.app1 .v1 .v0)))
theorem wr_pred2 {a b : STy} (o : Ord a) (u : Ord b) {M : Nat} (h : lev o + lev u + 1 < M) :
    Wr M fun v : TEnv V [.fn2 a b] => Pred2 o u v.1 :=
  have h1 := Nat.lt_of_succ_lt h
  .ex (a := .fn2 a b) 0 (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le _)) h)
    (.all o (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1) (.all u (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h1)
      ((Wr.app2 .v3 .v1 .v0).iff (.app2 .v2 .v1 .v0))))

/-- ✱12·1 for χ, a variable or a sign of any order, at arguments of any one type and order: with extensionality in Landini's form some
    predicative function has its values. -/
theorem red1_of_landini (hE : ∀ {p}, ExtLandini p → BThm E A p) {a : STy} (o : Ord a) (χ : Tm V (.fn1 a)) : BThm E A (Pred1 o χ) :=
  have hP : Wr (lev o + 2) fun v : TEnv V [.fn1 a] => Pred1 o v.1 := wr_pred1 o (Nat.lt_succ_self _)
  have hQ : Wr (lev o + 2) fun v : TEnv V [.fn1 a] => .all o fun x => iff (.app1 v.1 (.var o x)) (.app1 v.1 (.var o x)) :=
    .all o (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) ((Wr.app1 .v1 .v0).iff (.app1 .v1 .v0))
  have q (φ : Tm V (.fn1 a)) := iffR (.conv1 (E := E) (A := A) hQ () φ) (.gen fun x => iffRfl (.app1 φ (.var o x)))
  iffL (.conv1 hP () χ) (.mp (q χ) (.mp (.gen fun φ : V (.fn1 a) 0 => iffOf (q (.var 0 φ))
      (iffR (.conv1 hP () (.var 0 φ)) (exI φ (.gen fun x => iffRfl (.app1 (.var 0 φ) (.var o x))))))
    (hE (.one (a := .fn1 a) 0 _ _ (ψ := fun v : TEnv V [.fn1 (.fn1 a), .fn1 a] => .app1 v.1 v.2.1) (χ, ()) (M := 0) (.app1 .v0 .v1)))))
/-- ✱12·11 likewise, for a function of two arguments. -/
theorem red2_of_landini (hE : ∀ {p}, ExtLandini p → BThm E A p) {a b : STy} (o : Ord a) (u : Ord b) (χ : Tm V (.fn2 a b)) :
    BThm E A (Pred2 o u χ) :=
  have hP : Wr (lev o + lev u + 2) fun v : TEnv V [.fn2 a b] => Pred2 o u v.1 := wr_pred2 o u (Nat.lt_succ_self _)
  have hQ : Wr (lev o + lev u + 2) fun v : TEnv V [.fn2 a b] => .all o fun x => .all u fun y =>
      iff (.app2 v.1 (.var o x) (.var u y)) (.app2 v.1 (.var o x) (.var u y)) :=
    .all o (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)))
      (.all u (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))) ((Wr.app2 .v2 .v1 .v0).iff (.app2 .v2 .v1 .v0)))
  have q (φ : Tm V (.fn2 a b)) := iffR (.conv1 (E := E) (A := A) hQ () φ)
    (.gen fun x => .gen fun y => iffRfl (.app2 φ (.var o x) (.var u y)))
  iffL (.conv1 hP () χ) (.mp (q χ) (.mp (.gen fun φ : V (.fn2 a b) 0 => iffOf (q (.var 0 φ))
      (iffR (.conv1 hP () (.var 0 φ)) (exI φ (.gen fun x => .gen fun y => iffRfl (.app2 (.var 0 φ) (.var o x) (.var u y))))))
    (hE (.one (a := .fn2 a b) 0 _ _ (ψ := fun v : TEnv V [.fn1 (.fn2 a b), .fn2 a b] => .app1 v.1 v.2.1) (χ, ()) (M := 0)
      (.app1 .v0 .v1)))))

/-- A term for an individual is a variable. -/
theorem ind_var (t : Tm V .ind) : ∃ x, t = .var () x := match t with
  | .var _ x => ⟨x, rfl⟩
/-- An order for each type, the first for functions. -/
@[reducible] def low1 : (a : STy) → Ord a
  | .ind => ()
  | .fn1 _ => 0
  | .fn2 _ _ => 0
theorem lev_low1 : (a : STy) → lev (low1 a) ≤ 1
  | .ind => Nat.zero_le 1
  | .fn1 _ => Nat.le_refl 1
  | .fn2 _ _ => Nat.le_refl 1
/-- What is identical by ✱13·01, with functions of any one order, agrees in every formula of the first order, and in its denial. -/
theorem idn_iff (hC : ∀ {p}, Compr 0 p → BThm E A p) {a : STy} {k : Nat} {s t : Tm V a} (h : BThm E A (idn k s t)) {Γ : List STy}
    {φ : TEnv V (a :: Γ) → BF V} (hφ : Wr 1 φ) (v : Env V Γ) (hv : v.le 1) : BThm E A (iff (φ (s, v.tm)) (φ (t, v.tm))) :=
  have e {φ : TEnv V (a :: Γ) → BF V} (hφ : Wr 1 φ) : BThm E A (imp (φ (s, v.tm)) (φ (t, v.tm))) :=
    have k1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    impI (iffL (wk (.conv1 hφ v.tm t)) (.mp (iffR (wk (.conv1 hφ v.tm s)) hyp) (wk (putS hC (k := k) v (φ := φ)
      (ψ := fun w : TEnv V [.fn1 a, a, a] => imp (.app1 w.1 w.2.1) (.app1 w.1 w.2.2.1)) (s, t, ()) (hφ.mono k1) (Env.le_mono k1 hv)
      (M := 0) ((Wr.app1 .v0 .v1).imp (.app1 .v0 .v2)) h))))
  andI (e hφ) (transp (e hφ.neg))
/-- ✱13·101 at every type follows from comprehension and Landini's principle. -/
theorem leib_of_landini (hC : ∀ {p}, Compr 0 p → BThm E A p) (hE : ∀ {p}, ExtLandini p → BThm E A p) {a : STy} {k : Nat} {p : BF V}
    (h : LeibAt a k p) : BThm E A p := by
  cases h with
  | @mk Γ Δ M s t v ψ w hs ht hv hψ =>
    refine impI ?_
    have hC' : ∀ {q}, Compr 0 q → BThm E (Add A (idn k (s v.tm) (t v.tm))) q := fun h => wk (hC h)
    have hE' : ∀ {q}, ExtLandini q → BThm E (Add A (idn k (s v.tm) (t v.tm))) q := fun h => wk (hE h)
    cases a with
    | ind =>
      -- some predicative function χ has the values of ψ
      have ⟨x, hx⟩ := ind_var (s v.tm)
      have ⟨y, hy⟩ := ind_var (t v.tm)
      rw [hx, hy] at hC' hE' ⊢
      have c (r : Tm V .ind) := BThm.conv1 (E := E) (A := Add A (idn (a := .ind) k (.var () x) (.var () y))) hψ w r
      refine exE (red1_of_landini hE' (a := .ind) () (.abs1 fun o x => ψ (.var o x, w))) fun χ => ?_
      have i := idn_iff hC' (hyp (A := A)) (φ := fun u : TEnv V [.ind, .fn1 .ind] => .app1 u.2.1 u.1) (.app1 .v1 .v0) (⟨0, χ⟩, ())
        ⟨Nat.le_refl 1, trivial⟩
      have e (z : V .ind ()) := allE (φ := fun z => iff (.app1 (.abs1 fun o x => ψ (.var o x, w)) (.var () z))
        (.app1 (.var 0 χ) (.var () z)))
        (hyp (E := E) (A := Add A (idn (a := .ind) k (.var () x) (.var () y)))) z
      exact impI (iffL (wk (wk (c _))) (iffR (wk (e y)) (iffL (wk (wk i)) (iffL (wk (e x)) (iffR (wk (wk (c _))) hyp)))))
    | fn1 b =>
      exact .mp (.gen fun y => idn_iff hC' hyp (φ := fun u : TEnv V [.fn1 b, b] => .app1 u.1 u.2.1) (.app1 .v0 .v1) (⟨low1 b, y⟩, ())
        ⟨lev_low1 b, trivial⟩) (hE' (.one (low1 b) (s v.tm) (t v.tm) w hψ))
    | fn2 b c =>
      exact .mp (.gen fun y => .gen fun z => idn_iff hC' hyp (φ := fun u : TEnv V [.fn2 b c, b, c] => .app2 u.1 u.2.1 u.2.2.1)
        (.app2 .v0 .v1 .v2) (⟨low1 b, y⟩, ⟨low1 c, z⟩, ()) ⟨lev_low1 b, lev_low1 c, trivial⟩)
          (hE' (.two (low1 b) (low1 c) (s v.tm) (t v.tm) w hψ))

/-- A function χ of any order is λx . G(χ, x) for a G of the first order, `G(φ, x) . ≡ . φx`. So if G(χ, x) always has a predicative
    equivalent as a function of x, ✱12·1 is a theorem of every system that has `Compr 0`. -/
theorem red_of_uncounted (hC : ∀ {p}, Compr 0 p → BThm E A p) {a : STy} (o : Ord a) {n : Nat} (χ : V (.fn1 a) n)
    (h : ∀ G : V (.fn2 (.fn1 a) a) 0, BThm E A (ex (a := .fn1 a) 0 fun ψ => .all o fun x =>
      iff (.app2 (.var 0 G) (.var n χ) (.var o x)) (.app1 (.var 0 ψ) (.var o x)))) : BThm E A (Pred1 o (.var n χ)) :=
  have hG : Wr (0 + 1 + 0) fun v : TEnv V [.fn1 a, a] => .app1 v.1 v.2.1 := .app1 .v0 .v1
  exE (.mp (.gen h) (hC (.two (a := .fn1 a) (b := a) 0 (φ := fun v => .app1 v.1 v.2.1) () (ψ := fun v : TEnv V [.fn2 (.fn1 a) a, .fn1 a] =>
      ex (a := .fn1 a) 0 fun ψ => .all o fun x => iff (.app2 v.1 v.2.1 (.var o x)) (.app1 (.var 0 ψ) (.var o x))) (.var n χ, ())
        (M := lev o + 2) hG trivial
    (.ex (a := .fn1 a) 0 (Nat.succ_lt_succ (Nat.succ_pos _)) (.all o (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _))
      ((Wr.app2 .v2 .v3 .v0).iff (.app1 .v1 .v0))))))) fun ψ =>
    exI ψ (.gen fun x => iffTrans (iffSymm (.conv2 hG () (.var n χ) (.var o x))) (allE hyp x))
/-- "β ∈ P" as a function of P, for a given β. If a function F of the first order has its values for all P of the first order, then β has
    the members of the first-order class `ẑ(F(α̂(z ∈ α)))`, and that is ✱12·1 for β. So if "β ∈ P" always counted as of the first order,
    whatever the order of β, ✱13·101 would hold at it by ✱13·01, but ✱12·1 would be a theorem as well. -/
theorem red_of_member (hC : ∀ {p}, Compr 0 p → BThm E A p) {a : STy} (o : Ord a) (ho : lev o ≤ 1) {n : Nat} (β : V (.fn1 a) n)
    (h : BThm E A (ex (a := .fn1 (.fn1 (.fn1 a))) 0 fun F => .all (a := .fn1 (.fn1 a)) 0 fun P =>
      iff (.app1 (.var 0 F) (.var 0 P)) (.app1 (.var 0 P) (.var n β)))) : BThm E A (Pred1 o (.var n β)) :=
  have h1 : Wr (V := V) (0 + 1 + 0) fun v : TEnv V [.fn1 a, a] => .app1 v.1 v.2.1 := .app1 .v0 .v1
  have h2 : Wr (V := V) (0 + 1 + 0) fun v : TEnv V [a, .fn1 (.fn1 (.fn1 a))] => .app1 v.2.1 (.abs1 fun u α => .app1 (.var u α) v.1) :=
    .app1 .v1 (.abs1 (φ := fun v : TEnv V [.fn1 a, a, .fn1 (.fn1 (.fn1 a))] => .app1 v.1 v.2.1) (.app1 .v0 .v1))
  exE h fun F => exS (fun h => wk (hC h)) (k := 0) (φ := fun v : TEnv V [a, .fn1 (.fn1 (.fn1 a))] =>
      .app1 v.2.1 (.abs1 fun u α => .app1 (.var u α) v.1)) (⟨0, F⟩, ())
    (ψ := fun w : TEnv V [.fn1 a, .fn1 a] => .all o fun x => iff (.app1 w.2.1 (.var o x)) (.app1 w.1 (.var o x))) (.var n β, ())
    h2 ⟨Nat.le_refl 1, trivial⟩ (M := lev o + 1) (.all o (Nat.lt_succ_self _) ((Wr.app1 .v2 .v0).iff (.app1 .v1 .v0)))
    (.gen fun x =>
      -- `F(α̂(x ∈ α)) . ≡ . β ∈ α̂(x ∈ α)`
      have e := putS (fun h => wk (hC h)) (k := 0) (φ := fun v : TEnv V [.fn1 a, a] => .app1 v.1 v.2.1) (⟨o, x⟩, ())
        (ψ := fun w : TEnv V [.fn1 (.fn1 a), .fn1 (.fn1 (.fn1 a)), .fn1 a] => iff (.app1 w.2.1 w.1) (.app1 w.1 w.2.2.1))
        (.var 0 F, .var n β, ()) h1 ⟨ho, trivial⟩ (M := 0) ((Wr.app1 .v1 .v0).iff (.app1 .v0 .v2)) hyp
      iffTrans (iffSymm (.conv1 h1 (.var o x, ()) (.var n β))) (iffTrans (iffSymm e) (iffSymm (.conv1 h2 (.var 0 F, ()) (.var o x)))))
end AppendixB
end PM

import PM.WithoutRed.AppendixB.Inductive
/-!
  With ✱13·101 at every type induction holds for the properties of every order, in the grammar of PM/WithoutRed/AppendixB/Grammar.lean.

  The argument, in Russell's notation. Let κ = α̂(R̆“α ⊂ α . x ∈ α), as on p. xl of the Introduction to the second edition: the hereditary
  classes to which x belongs. Let R be of the first order, and put

      S = ẑ{κ = α̂(α ∈ κ . z ∈ α)},   "=" being that of ✱13·01.

  - (a) If z ∈ S, then z belongs to every member of κ, of whatever order: identical classes of classes have the same members (`mem_of_S`).
    This is the one use of ✱13·101, and it is for functions of classes.
  - (b) If z belongs to every member of κ, of whatever order, the two classes of classes have the same members among the classes of every
    order. So by extensionality they are identical, and z ∈ S (`S_of_mem`).
  - (c) So x ∈ S, and S is hereditary.
  - (d) S is of the second order: its apparent variables are individuals and the function of the first order in "=" (`wr_isS`).
  - (e) If xR∗₂y, then y ∈ S by (c) and (d), and by (a) y belongs to every hereditary class to which x belongs, of whatever order.

  So S is p‘κ, taken over the members of κ of all orders at once, and it is a class of the second order. In the types of 1910
  (PM/Quant.lean) a class of classes has members of one order only. There the equation says no more than that z belongs to the members of κ
  of that order, and S is of higher order than they are, so that nothing is gained. PM/WithoutRed/Induction/ has ✱13·101 at every type in
  those types, and induction fails.

  That S is of the second order depends on how the order of an equation is counted. Here it is counted from its apparent variables, when
  it is written out by ✱13·01, and the function in "=" is of the first order, like the two classes of classes that are compared. Landini
  (1996, p. 605) has functions of the next order above these in "=". Then S is of the third order, and the argument gives induction by R∗₃
  (`sysUp_ind`).

  The argument serves for any condition K on functions α in place of `α ∈ κ`, if there is a bound on orders: when K, its given terms and z
  are of the order of the functions in "=" at most, S is of the next order (`mem_of_S`, `S_of_mem`, `wr_isS`). So it serves for the
  inductive classes of ✱89, one type up: "ρ is inductive of the fourth order" gives "of every order", if η in the definition is of the
  second order (`induct_all`), and with it ✱89·17, that a part of an inductive class is inductive, is a theorem (`p89_17_of`).

  What follows from what, by the comprehension and the extensionality of both systems. There are three propositions for each order n + 1:
  - `red 0 n`, ✱12·1 for the functions of one individual of that order, that is, for classes of individuals;
  - `infA 0 n`, `(α) . fα . ⊃ . fβ`, where α and f are of the first order and β is of that order. The implication (A) of the Introduction is
    `(φ) . g!(φ!ẑ, x) . ⊃ . g!(φ₂ẑ, x)` (p. xxxvii), and "It must not, however, be assumed that (A) is always true" (p. xxxviii). `infA 0 1`
    says it of every f of the first order, f being a variable. For the g! that is described there it is a theorem of both systems
    (PM/WithoutRed/AppendixB/ImplicationA.lean). On p. xl (A) has R⃖∗‘a for β. `infA m n` has α of the order m + 1;
  - `p13_101 .ind 0 n`, ✱13·101 for functions of classes, both of the first order: `P = Q . ⊃ : Pβ . ⊃ . Qβ`, β being of that order.

  Landini's principle gives the first (`red_of_landini`), the first gives the second (`infA_of_red`), the second the third
  (`p13_101_of_infA`), and the third for all n gives induction for all orders (`ind_of_p13_101`). With the second for all n already R∗₁ is
  enough (`ind_of_infA`). Finitely many n are not enough: the first for the orders up to some N does not give induction for properties of
  higher order than N by an R∗ of lower order than the property (`redTo_not_ind`, in Refuted.lean). From the second back to the first there
  is a proof if apparent variables of the function's own order are allowed (`red_of_infA`). From the third back to the second there is one
  with extensionality as the formula of p. xxxix, for functions of classes of the first order (`ext39 0`, `A_of_both`). With classes of the
  order d + 1 in that formula the third gives `infA d n`, where α is of the order d + 1. The smaller system may have the formula for every
  d, and the larger for none, since `infA d n` is no theorem of it for n > d. `ExtAt 1`, which the larger may have, gives with ✱13·101 the
  implication for α of the second order (`infA_of_ext`). PM/WithoutRed/AppendixB/Support.lean shows that the third does not give the
  second, nor induction the third, without such additions.

  ✱89·104 of Appendix B is `κ = α̂(x ∈ α . R̆“α ⊂ α) . ⊃ : x(R|R∗)z . ⊃ . z ∈ p‘R̆“‘κ` (p. 651).
  - If κ is no more than a name for the sign on the right, it is a theorem of both systems (`sign_89_104`).
  - As a proposition about every class of classes κ of the first order, with "=" by ✱13·01, it passes from the identity of two classes of
    classes to their members. It follows from `p13_101 .ind 0 n`, for R∗ with classes of the order n + 1 (`p89_104_of`). Conversely
    `p13_101 .ind 0 n` follows from it, if apparent variables of the function's own order are allowed (`p13_101_of_89_104`). So it is a
    theorem of the larger system (`sysAll_89_104`), and for n > 0 not of the smaller (`not_89_104`, in Support.lean).
-/
namespace PM
namespace AppendixB
variable {V : Vars} {E : Prop} {A : BF V → Prop}

/-! ## Three propositions -/
/-- "Every class of the order n + 1 has the members of some class of the order m + 1": for m = 0, ✱12·1 for functions of individuals. -/
abbrev red (m n : Nat) : BF V := .all (a := .fn1 .ind) n fun χ => ex (a := .fn1 .ind) m fun ψ =>
  allI fun x => iff (.app1 (.var n χ) x) (.app1 (.var m ψ) x)
/-- `(α) . fα . ⊃ . fβ`, for every f of the first order, α of the order m + 1 and β of the order n + 1. The Introduction (1925) has this
    under the name (A) for functions g! of a certain form, α of the first order and β of the second (p. xxxvii), and for β = R⃖∗‘a: "if we
    have a hypothesis (α) . fα, where α is a first-order class, we cannot assume (α) . fα . ⊃ . f(R⃖∗‘a)" (p. xl). -/
abbrev infA (m n : Nat) : BF V := .all (a := .fn1 (.fn1 .ind)) 0 fun f => .all (a := .fn1 .ind) n fun β =>
  imp (.all (a := .fn1 .ind) m fun α => .app1 (.var 0 f) (.var m α)) (.app1 (.var 0 f) (.var n β))
/-- ✱13·101 for functions P, Q of functions of a: `P = Q . ⊃ : Pβ . ⊃ . Qβ`, for P and Q of the order r + 1, with functions of the order
    q + 1 in "=", and β of the order n + 1. -/
abbrev p13_101q (a : STy) (r q n : Nat) : BF V :=
  .all (a := .fn1 (.fn1 a)) r fun P => .all (a := .fn1 (.fn1 a)) r fun Q => .all (a := .fn1 a) n fun β =>
    imp (idn (a := .fn1 (.fn1 a)) q (.var r P) (.var r Q)) (imp (.app1 (.var r P) (.var n β)) (.app1 (.var r Q) (.var n β)))
/-- The same with functions of the order of P and Q in "=". For r = 0 the equation is that of ✱13·01. For a = `.ind` P and Q are functions
    of classes. -/
abbrev p13_101 (a : STy) (r n : Nat) : BF V := p13_101q a r r n

theorem red_of_landini (hE : ∀ {p}, ExtLandini p → BThm E A p) (n : Nat) : BThm E A (red 0 n) :=
  .gen fun χ => red1_of_landini hE (a := .ind) () (.var n χ)
theorem infA_of_red (hE : E) {m n : Nat} (h : BThm E A (red m n)) : BThm E A (infA m n) :=
  .gen fun f => .gen fun β => impI (exE (wk (allE h β)) fun ψ => .mp (allE (φ := fun α => .app1 (.var 0 f) (.var m α)) (wk hyp) ψ)
    (.mp (.gen fun x => iffSymm (allE (φ := fun x => iff (.app1 (.var n β) (.var () x)) (.app1 (.var m ψ) (.var () x))) hyp x))
      (ext_ind hE (.var m ψ) (.var n β) (ψ := fun v : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind)] => .app1 v.2.1 v.1) (M := 0) (.app1 .v1 .v0)
        (.var 0 f, ()))))

/-- `infA` for a sign f of the first order. -/
theorem infA_put (hC : ∀ {p}, Compr 0 p → BThm E A p) {m n : Nat} (h : BThm E A (infA m n)) {Γ : List STy}
    {φ : TEnv V (.fn1 .ind :: Γ) → BF V}
    (v : Env V Γ) (hφ : Wr 1 φ) (hv : v.le 1) (k : ∀ α, BThm E A (φ (.var m α, v.tm))) (β : V (.fn1 .ind) n) : BThm E A
      (φ (.var n β, v.tm)) :=
  iffL (.conv1 hφ v.tm _) (.mp (.gen fun α => iffR (.conv1 hφ v.tm (.var m α)) (k α)) (allE (φ := fun _ => _) (putS hC (k := 0) v
    (ψ := fun w : TEnv V [.fn1 (.fn1 .ind)] => .all (a := .fn1 .ind) n fun β => imp (.all (a := .fn1 .ind) m fun α => .app1 w.1 (.var m α))
      (.app1 w.1 (.var n β))) () hφ hv (M := m + n + 2)
    (.all (a := .fn1 .ind) n (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_left n m))) ((Wr.all (a := .fn1 .ind) m
      (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_right m n))) (.app1 .v2 .v0)).imp (.app1 .v1 .v0))) h) β))
/-- With `infA`, for α of the order m + 1, induction by R∗ₘ₊₁ holds for relations of the first order. "If φ is hereditary and holds of x, it
    holds of y" is of the first order as a function of φ. If xR∗ₘy, every φ of the order m has it, and so every χ has it. -/
theorem ind_of_infA (hC : ∀ {p}, Compr 0 p → BThm E A p) {m k i : Nat} (hk : m ≤ k) (h : BThm E A (infA m i)) : BThm E A (p90_112 0 k i) :=
  .gen fun R => .gen fun x => .gen fun y => impI (.gen fun χ => infA_put (fun h => wk (hC h)) (wk h)
    (φ := fun v : TEnv V [.fn1 .ind, .fn2 .ind .ind, .ind, .ind] => Here v.2.1 (fun z => .app1 v.1 z) v.2.2.1 v.2.2.2.1)
    (⟨0, R⟩, ⟨(), x⟩, ⟨(), y⟩, ()) (wr_here Nat.one_pos .z (.s .z) (.s (.s .z)) (.s (.s (.s .z))))
    ⟨Nat.le_refl 1, Nat.zero_le _, Nat.zero_le _, trivial⟩ (fun φ => anc_same (anc_mono (fun h => wk (hC h)) hk hyp) φ) χ)
/-- `infA` gives ✱12·1 back for functions of individuals if apparent variables of the function's own order are allowed (`Compr 1`): then
    "some predicative function has the values of φ" is itself of the first order as a function of φ. -/
theorem red_of_infA (hC : ∀ {p}, Compr 1 p → BThm E A p) {n : Nat} (h : BThm E A (infA 0 n)) : BThm E A (red 0 n) :=
  have hw : Wr (V := V) (0 + 1 + 1) fun v : TEnv V [.fn1 .ind] => Pred1 (a := .ind) () v.1 := wr_pred1 (a := .ind) () (Nat.lt_succ_self 1)
  .gen fun χ => iffL (.conv1 hw () _) (.mp
    (.gen fun φ : V (.fn1 .ind) 0 => iffR (.conv1 hw () (.var 0 φ)) (exI φ (.gen fun x => iffRfl (.app1 (.var 0 φ) (.var () x)))))
    (allE (φ := fun _ => _) (putS hC (k := 0) (φ := fun v : TEnv V [.fn1 .ind] => Pred1 (a := .ind) () v.1) ()
      (ψ := fun w : TEnv V [.fn1 (.fn1 .ind)] => .all (a := .fn1 .ind) n fun β => imp
        (.all (a := .fn1 .ind) 0 fun α => .app1 w.1 (.var 0 α))
        (.app1 w.1 (.var n β))) () hw trivial (M := n + 2) (.all (a := .fn1 .ind) n (Nat.lt_succ_self _)
          ((Wr.all (a := .fn1 .ind) 0 (Nat.succ_lt_succ (Nat.succ_pos n)) (.app1 .v2 .v0)).imp (.app1 .v1 .v0))) h) χ))
/-- `infA` gives ✱13·101 for functions of classes: identical P and Q have the same members of the first order, so by `infA` the
    same of every order. -/
theorem p13_101_of_infA (hC : ∀ {p}, Compr 0 p → BThm E A p) {n : Nat} (h : BThm E A (infA 0 n)) : BThm E A (p13_101 .ind 0 n) :=
  .gen fun P => .gen fun Q => .gen fun β => impI (infA_put (fun h => wk (hC h)) (wk h)
    (φ := fun v : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind), .fn1 (.fn1 .ind)] => imp (.app1 v.2.1 v.1) (.app1 v.2.2.1 v.1)) (⟨0, P⟩, ⟨0, Q⟩, ())
    ((Wr.app1 .v1 .v0).imp (.app1 .v2 .v0)) ⟨Nat.le_refl 1, Nat.le_refl 1, trivial⟩
    (fun α => andL (idn_iff (fun h => wk (hC h)) hyp (φ := fun u : TEnv V [.fn1 (.fn1 .ind), .fn1 .ind] => .app1 u.1 u.2.1)
      (.app1 .v0 .v1) (⟨0, α⟩, ()) ⟨Nat.le_refl 1, trivial⟩)) β)
/-- ✱13·101 as the larger system has it gives these cases. -/
theorem p13_101_of_leib {a : STy} {r : Nat} (hL : ∀ {p}, LeibAt (.fn1 (.fn1 a)) r p → BThm E A p) (n : Nat) : BThm E A (p13_101 a r n) :=
  .gen fun P => .gen fun Q => .gen fun β => hL (.mk (Γ := [.fn1 (.fn1 a), .fn1 (.fn1 a)]) (s := fun v => v.1) (t := fun v => v.2.1)
    (⟨r, P⟩, ⟨r, Q⟩, ()) (ψ := fun w : TEnv V [.fn1 (.fn1 a), .fn1 a] => .app1 w.1 w.2.1) (.var n β, ()) .v0 .v1
    ⟨Nat.le_refl _, Nat.le_refl _, trivial⟩ (M := 0) (.app1 .v0 .v1))
/-- It is a theorem of both systems if β is not of higher order than P and Q, and so are the other two if β is not of higher order than
    α. -/
theorem p13_101_low (hC : ∀ {p}, Compr 0 p → BThm E A p) (a : STy) {r n : Nat} (h : n ≤ r) : BThm E A (p13_101 a r n) :=
  .gen fun P => .gen fun Q => .gen fun β => impI (
    have hφ : Wr (V := V) (r + 1 + 0) fun v : TEnv V [.fn1 (.fn1 a), .fn1 a] => .app1 v.1 v.2.1 := .app1 .v0 .v1
    have e (P : Tm V (.fn1 (.fn1 a))) {A : BF V → Prop} := BThm.conv1 (E := E) (A := A) hφ (.var n β, ()) P
    impI (iffL (e (.var r Q)) (.mp (iffR (e (.var r P)) hyp)
      (wk (putS (fun h => wk (hC h)) (k := r) (φ := fun v : TEnv V [.fn1 (.fn1 a), .fn1 a] =>
        .app1 v.1 v.2.1) (⟨n, β⟩, ()) (ψ := fun w : TEnv V [.fn1 (.fn1 (.fn1 a)), .fn1 (.fn1 a), .fn1 (.fn1 a)] => imp (.app1 w.1 w.2.1)
          (.app1 w.1 w.2.2.1))
      (.var r P, .var r Q, ()) hφ ⟨Nat.succ_le_succ h, trivial⟩ (M := 0) ((Wr.app1 .v0 .v1).imp (.app1 .v0 .v2)) hyp)))))
theorem red_low (hC : ∀ {p}, Compr 0 p → BThm E A p) {m n : Nat} (h : n ≤ m) : BThm E A (red m n) :=
  .gen fun χ => exS hC (k := m) (φ := fun v : TEnv V [.ind, .fn1 .ind] => .app1 v.2.1 v.1) (⟨n, χ⟩, ())
    (ψ := fun w : TEnv V [.fn1 .ind, .fn1 .ind] => allI fun x => iff (.app1 w.2.1 x) (.app1 w.1 x)) (.var n χ, ()) (.app1 .v1 .v0)
    ⟨Nat.succ_le_succ h, trivial⟩ (M := 1) (.all (a := .ind) () Nat.one_pos ((Wr.app1 .v2 .v0).iff (.app1 .v1 .v0)))
    (genT fun x => iffSymm (.conv1 (φ := fun v : TEnv V [.ind, .fn1 .ind] => .app1 v.2.1 v.1) (M := 0) (.app1 .v1 .v0) (.var n χ, ()) x))

/-! ## Two signs for classes of classes -/
section
variable {a : STy} {Γ Δ : List STy} {K : TEnv V (.fn1 a :: Γ) → BF V} {L : TEnv V (.fn1 a :: Δ) → BF V}
/-- α̂(Kα), for a condition K on functions α of a, with given terms w. -/
abbrev kp (K : TEnv V (.fn1 a :: Γ) → BF V) (w : TEnv V Γ) : Tm V (.fn1 (.fn1 a)) := .abs1 fun o α => K (.var o α, w)
/-- If `α̂(Kα) = α̂(Lα)`, then Kβ gives Lβ, for β of whatever order: ✱13·101. The two signs are of the order r + 1 at most. -/
theorem signs_elim (hC : ∀ {p}, Compr 0 p → BThm E A p) {r q n : Nat} (h : BThm E A (p13_101q a r q n)) (hK : Wr (r + 1) K)
    (hL : Wr (r + 1) L) {v : Env V Γ} {w : Env V Δ} (hv : v.le (r + 1)) (hw : w.le (r + 1))
    (e : BThm E A (idn q (kp K v.tm) (kp L w.tm))) {β : V (.fn1 a) n} (hβ : BThm E A (K (.var n β, v.tm))) :
    BThm E A (L (.var n β, w.tm)) :=
  have h1 : r + 1 < r + q + n + 2 := Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right r q) (Nat.le_add_right _ n)))
  have h2 : n + 1 < r + q + n + 2 := Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_left n _))
  have h3 : q + 1 < r + q + n + 2 := Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left q r) (Nat.le_add_right _ n)))
  have a1 := putS hC (k := r) (φ := K) v
    (ψ := fun u : TEnv V [.fn1 (.fn1 a)] => .all (a := .fn1 (.fn1 a)) r fun Q => .all (a := .fn1 a) n fun β =>
      imp (idn (a := .fn1 (.fn1 a)) q u.1 (.var r Q)) (imp (.app1 u.1 (.var n β)) (.app1 (.var r Q) (.var n β)))) () hK hv
    (M := r + q + n + 2) (.all (a := .fn1 (.fn1 a)) r h1 (.all (a := .fn1 a) n h2 ((Wr.all (a := .fn1 (.fn1 (.fn1 a))) q h3
      ((Wr.app1 .v0 .v3).imp (.app1 .v0 .v2))).imp ((Wr.app1 .v2 .v0).imp (.app1 .v1 .v0))))) h
  have b1 := putS hC (k := r) (φ := L) w
    (ψ := fun u : TEnv V [.fn1 (.fn1 a), .fn1 (.fn1 a)] => .all (a := .fn1 a) n fun β =>
      imp (idn q u.2.1 u.1) (imp (.app1 u.2.1 (.var n β)) (.app1 u.1 (.var n β)))) (kp K v.tm, ()) hL hw
    (M := r + q + n + 2) (.all (a := .fn1 a) n h2 ((Wr.all (a := .fn1 (.fn1 (.fn1 a))) q h3
      ((Wr.app1 .v0 .v3).imp (.app1 .v0 .v2))).imp ((Wr.app1 .v2 .v0).imp (.app1 .v1 .v0)))) a1
  iffL (.conv1 hL w.tm _) (.mp (iffR (.conv1 hK v.tm _) hβ) (.mp e (allE (φ := fun _ => _) b1 β)))
/-- If Kα and Lα are equivalent for the α of every order, then `α̂(Kα) = α̂(Lα)`: extensionality. -/
theorem signs_intro (hE : E) (q : Nat) {M M' : Nat} (hK : Wr M K) (hL : Wr M' L) {v : TEnv V Γ} {w : TEnv V Δ}
    (h : ∀ n (α : V (.fn1 a) n), BThm E A (iff (K (.var n α, v)) (L (.var n α, w)))) : BThm E A (idn q (kp K v) (kp L w)) :=
  .gen fun H => extE hE (kp K v) (kp L w) (ψ := fun u : TEnv V [.fn1 (.fn1 a), .fn1 (.fn1 (.fn1 a))] => .app1 u.2.1 u.1) (M := 0)
    (.app1 .v1 .v0) (.var q H, ()) fun n => .gen fun α => iffTrans (.conv1 hK v (.var n α)) (iffTrans (h n α)
      (iffSymm (.conv1 hL w (.var n α))))
/-- The equation, with functions of the order q + 1 in "=", has no apparent variables but these and those of K and L. -/
theorem wr_signs {q M : Nat} (h : q + 1 < M) {L : TEnv V (.fn1 a :: Γ) → BF V} (hK : Wr M K) (hL : Wr M L) :
    Wr M fun v : TEnv V Γ => idn q (kp K v) (kp L v) :=
  .all (a := .fn1 (.fn1 (.fn1 a))) q h ((Wr.app1 .v0
      (.abs1 (φ := fun v : TEnv V (.fn1 a :: .fn1 (.fn1 (.fn1 a)) :: Γ) => K (v.1, v.2.2))
          (hK.ren (.cons .z (((Good.self Γ).wk _).wk _))))).imp
    (.app1 .v0 (.abs1 (φ := fun v : TEnv V (.fn1 a :: .fn1 (.fn1 (.fn1 a)) :: Γ) => L (v.1, v.2.2))
      (hL.ren (.cons .z (((Good.self Γ).wk _).wk _))))))
end

/-! ## The equation κ = α̂(α ∈ κ . z ∈ α) -/
section
variable {a : STy} {Γ : List STy} {K : TEnv V (.fn1 a :: Γ) → BF V}
/-- α̂(Kα . z ∈ α). -/
abbrev kpAt (K : TEnv V (.fn1 a :: Γ) → BF V) (w : TEnv V Γ) (z : Tm V a) : Tm V (.fn1 (.fn1 a)) :=
  .abs1 fun o α => and (K (.var o α, w)) (.app1 (.var o α) z)
/-- κ = α̂(Kα . z ∈ α), with functions of the order q + 1 in "=". -/
abbrev isS (q : Nat) (K : TEnv V (.fn1 a :: Γ) → BF V) (w : TEnv V Γ) (z : Tm V a) : BF V := idn q (kp K w) (kpAt K w z)
theorem wr_kpAt {M : Nat} (hK : Wr M K) : Wr M fun v : TEnv V (.fn1 a :: a :: Γ) => and (K (v.1, v.2.2)) (.app1 v.1 v.2.1) :=
  (hK.ren (.cons .z (((Good.self Γ).wk _).wk _))).and (.app1 .v0 .v1)
/-- (d) If the apparent variables of K are of the order q at most, those of the equation are of the order q + 1 at most. -/
theorem wr_isS {q : Nat} (hK : Wr (q + 1) K) : Wr (q + 2) fun v : TEnv V (a :: Γ) => isS q K v.2 v.1 :=
  have hK := hK.mono (Nat.le_succ _)
  wr_signs (K := fun v : TEnv V (.fn1 a :: a :: Γ) => K (v.1, v.2.2)) (Nat.lt_succ_self _)
    (hK.ren (.cons .z (((Good.self Γ).wk _).wk _))) (wr_kpAt hK)
/-- (a) If κ = α̂(Kα . z ∈ α), then z belongs to every β with Kβ, of whatever order: ✱13·101, for the signs κ and α̂(Kα . z ∈ α). K and its
    given terms, z among them, are of the order r + 1 at most. -/
theorem mem_of_S (hC : ∀ {p}, Compr 0 p → BThm E A p) {r q n : Nat} (h : BThm E A (p13_101q a r q n)) (hK : Wr (r + 1) K) {v : Env V Γ}
    (hv : v.le (r + 1)) {o : Ord a} {z : V a o} (hz : lev o ≤ r + 1) (hS : BThm E A (isS q K v.tm (.var o z))) {β : V (.fn1 a) n}
    (hβ : BThm E A (K (.var n β, v.tm))) : BThm E A (.app1 (.var n β) (.var o z)) :=
  andR (signs_elim hC h hK (wr_kpAt hK) (w := ((⟨o, z⟩, v) : Env V (a :: Γ))) hv ⟨hz, hv⟩ hS hβ)
/-- (b) If z belongs to every α with Kα, of whatever order, then κ = α̂(Kα . z ∈ α), by extensionality. -/
theorem S_of_mem (hE : E) (q : Nat) {M : Nat} (hK : Wr M K) {w : TEnv V Γ} {z : Tm V a}
    (h : ∀ n (α : V (.fn1 a) n), BThm E (Add A (K (.var n α, w))) (.app1 (.var n α) z)) : BThm E A (isS q K w z) :=
  signs_intro hE q hK (wr_kpAt hK) (w := (z, w)) fun n α => iffI (andI hyp (h n α)) (andL hyp)
end

/-! ## Induction from ✱13·101 -/
/-- `R̆“α ⊂ α . x ∈ α`. So κ is `kp inKap (R, x, ())`. -/
abbrev inKap (v : TEnv V [.fn1 .ind, .fn2 .ind .ind, .ind]) : BF V := and (Closed v.2.1 fun z => .app1 v.1 z) (.app1 v.1 v.2.2.1)
theorem wr_inKap {M : Nat} (h : 0 < M) : Wr (V := V) M inKap :=
  (Wr.all (a := .ind) () h (.all (a := .ind) () h (((Wr.app1 (.plc (.s (.s .z))) .v1).and (.app2 (.plc (.s (.s (.s .z)))) .v1 .v0)).imp
    (.app1 (.plc (.s (.s .z))) .v0)))).and (.app1 .v0 .v2)
/-- With ✱13·101 for functions of classes induction holds for the properties of every order: for relations R of the order r + 1, with
    functions of the order q + 1, r ≤ q, in "=", and with classes of an order above q + 1 for R∗. (With `Compr 1` the order q + 1 is enough,
    s being 1.) -/
theorem ind_of_p13_101 (hE : E) {s : Nat} (hC : ∀ {p}, Compr s p → BThm E A p) {r q k : Nat}
    (h : ∀ n, BThm E A (p13_101q .ind r q n)) (hrq : r ≤ q) (hr : q ≤ k) (hs : q < k + s) (i : Nat) : BThm E A (p90_112 r k i) :=
  .gen fun R => .gen fun x => .gen fun _ => impI (.gen fun χ => impI (
    have hC0 {p : BF V} (h : Compr 0 p) := hC (h.mono (Nat.zero_le s))
    have hK {m : Nat} : Wr (V := V) (m + 1) inKap := wr_inKap (Nat.succ_pos m)
    have hv : Env.le (V := V) (r + 1) (Γ := [.fn2 .ind .ind, .ind]) (⟨r, R⟩, ⟨(), x⟩, ()) := ⟨Nat.le_refl _, Nat.zero_le _, trivial⟩
    -- (c) S is hereditary, and x ∈ S
    have hc {A : BF V → Prop} (h : ∀ n, BThm E A (p13_101q .ind r q n)) (hC0 : ∀ {p}, Compr 0 p → BThm E A p) :
        BThm E A (Closed (.var r R) fun z => isS q inKap (.var r R, .var () x, ()) z) :=
      .gen fun _ => .gen fun _ => impI (S_of_mem hE q (hK (m := 0)) fun n α => closedE (ψ := fun z => .app1 (.var n α) z) (andL hyp)
        (mem_of_S (fun h => wk (wk (hC0 h))) (wk (wk (h n))) hK hv (Nat.zero_le _) (andL (wk hyp)) hyp) (andR (wk hyp)))
    have hx {A : BF V → Prop} : BThm E A (isS q inKap (.var r R, .var () x, ()) (.var () x)) :=
      S_of_mem hE q (hK (m := 0)) fun _ _ => andR hyp
    -- (e)
    have hS := here_put (fun h => wk (wk (hC h))) (andR (wk hyp)) (φ := fun v : TEnv V [.ind, .fn2 .ind .ind, .ind] => isS q inKap v.2 v.1)
      (⟨r, R⟩, ⟨(), x⟩, ()) ((wr_isS hK).mono (Nat.succ_add k s ▸ Nat.succ_le_succ hs))
      (Env.le_mono (Nat.succ_le_succ (Nat.le_trans hrq hr)) hv)
    mem_of_S (fun h => wk (wk (hC0 h))) (wk (wk (h i))) hK hv (Nat.zero_le _)
      (.mp (andI (hc (fun n => wk (wk (h n))) fun h => wk (wk (hC0 h))) hx) hS) (β := χ) hyp))

/-! ## The same for inductive classes -/
section
variable {p j : Nat}
theorem wr_induct {M : Nat} (h1 : 1 < M) (hp : p + 1 < M) (hj : j + 1 < M) {Γ : List STy} (ρ : Plc Γ (.fn1 .ind)) :
    Wr (V := V) M fun v => Induct j p (ρ.get v) := .all (a := .fn1 (.fn1 .ind)) j hj ((wr_her h1 hp .z).imp (.app1 .v0 (.plc (.s ρ))))
/-- "Λ ∈ μ : η ∈ μ . ⊃_{η,y} . η ∪ ι‘y ∈ μ", as a condition on μ. -/
abbrev inMu (p : Nat) (v : TEnv V [.fn1 (.fn1 .ind)]) : BF V := Her p v.1
/-- Classes with the same members may replace each other. -/
theorem ext_cls (hE : E) {ρ σ : Tm V (.fn1 .ind)} (e : ∀ x, BThm E A (iff (.app1 ρ x) (.app1 σ x))) {Γ : List STy} {M : Nat}
    {ψ : TEnv V (.fn1 .ind :: Γ) → BF V} (hψ : Wr M ψ) (v : TEnv V Γ) (h : BThm E A (ψ (ρ, v))) : BThm E A (ψ (σ, v)) :=
  .mp h (.mp (genT e) (ext_ind hE ρ σ hψ v))
theorem induct_congr (hE : E) {ρ σ : Tm V (.fn1 .ind)} (e : ∀ x, BThm E A (iff (.app1 ρ x) (.app1 σ x))) (h : BThm E A (Induct j p ρ)) :
    BThm E A (Induct j p σ) :=
  ext_cls hE e (ψ := fun v : TEnv V [.fn1 .ind] => Induct j p v.1) (M := p + j + 2) (wr_induct (Nat.succ_lt_succ (Nat.succ_pos _))
    (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_right _ _))) (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_left _ _))) .z) () h
theorem herE {μ : Tm V (.fn1 (.fn1 .ind))} (h : BThm E A (Her p μ)) {η : V (.fn1 .ind) p} (k : BThm E A (.app1 μ (.var p η)))
    (y : V .ind ()) :
    BThm E A (.app1 μ (adj (.var p η) (.var () y))) :=
  .mp k (allE (φ := fun y => imp (.app1 μ (.var p η)) (.app1 μ (adj (.var p η) (.var () y)))) (allE (φ := fun η => allI fun y =>
    imp (.app1 μ (.var p η)) (.app1 μ (adj (.var p η) y))) (andR h) η) y)
/-- "ρ is inductive of the order j + 1" gives "of every order", if j + 1 is above the order of η by 2 at least. S is now the class of the ρ
    with `κ = μ̂(μ ∈ κ . ρ ∈ μ)`, κ being the class of the μ to which Λ belongs, and with every η every η ∪ ι‘y. ρ may be of any order,
    since by ✱89·12 it has the members of a class of the second order. -/
theorem induct_all (hE : E) (hC : ∀ {p}, Compr 0 p → BThm E A p) (h : ∀ n, BThm E A (p13_101 (.fn1 .ind) (p + 1) n)) (hj : p + 2 ≤ j)
    {ρ : Tm V (.fn1 .ind)} (hρ : BThm E A (Induct j p ρ)) (i : Nat) : BThm E A (Induct i p ρ) :=
  have h1 : 1 < p + 2 := Nat.succ_lt_succ (Nat.succ_pos p)
  have hK : Wr (V := V) (p + 1 + 1) (inMu p) := wr_her h1 (Nat.lt_succ_self _) .z
  have hw := wr_isS hK
  have e (η : Tm V (.fn1 .ind)) {A : BF V → Prop} := BThm.conv1 (E := E) (A := A) hw () η
  have hs := putS hC (k := j) (φ := fun v : TEnv V [.fn1 .ind] => isS (p + 1) (inMu p) v.2 v.1) ()
    (ψ := fun w : TEnv V [.fn1 (.fn1 .ind), .fn1 .ind] => imp (Her p w.1) (.app1 w.1 w.2.1)) (ρ, ()) (hw.mono (Nat.succ_le_succ hj)) trivial
    (M := p + 2) ((wr_her h1 (Nat.lt_succ_self _) .z).imp (.app1 .v0 .v1)) hρ
  have hb : BThm E A (Her p (.abs1 fun o ρ => isS (p + 1) (inMu p) () (.var o ρ))) :=
    andI (iffR (e nul) (S_of_mem hE _ hK fun _ _ => andL hyp)) (.gen fun η => .gen fun y => impI (iffR (e (adj (.var p η) (.var () y)))
      (S_of_mem hE _ hK fun n _ => herE hyp (mem_of_S (fun h => wk (wk (hC h))) (wk (wk (h n))) hK (v := ()) trivial (Nat.le_succ _)
        (iffL (e (.var p η)) (wk hyp)) hyp) y)))
  have hS := iffL (e ρ) (.mp hb hs)
  .gen fun μ => impI (exE (wk (p89_12 hC (Nat.le_trans (Nat.le_add_left 2 p) hj) p ρ hρ)) fun ν =>
    have m (x : Tm V .ind) := allT (φ := fun x => iff (.app1 ρ x) (.app1 (.var 1 ν) x)) (hyp (E := E) (A := Add A (Her p (.var i μ)))) x
    ext_cls hE (fun x => iffSymm (m x)) (ψ := fun v : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind)] => .app1 v.2.1 v.1) (M := 0)
      (.app1 .v1 .v0) (.var i μ, ()) (mem_of_S (fun h => wk (wk (hC h)))
        (wk (wk (h i))) hK (v := ()) trivial (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le p)))
        (ext_cls hE m hw () (wk (wk hS))) (wk hyp)))
/-- If η is inductive, so is η ∪ ι‘y, for η of any order (as in ✱89·14), if the order of η in the definition is the second at least. -/
theorem induct_adj (hE : E) (hC : ∀ {p}, Compr 0 p → BThm E A p) (hp : 1 ≤ p) (hj : 2 ≤ j) {η : Tm V (.fn1 .ind)}
    (h : BThm E A (Induct j p η))
    (y : V .ind ()) : BThm E A (Induct j p (adj η (.var () y))) :=
  .gen fun μ => impI (exE (wk (p89_12 hC hj p η h)) fun ν =>
    have hφ : Wr (V := V) (p + 1 + 0) fun v : TEnv V [.ind, .fn1 .ind] => .app1 v.2.1 v.1 := .app1 .v1 .v0
    have m (x : Tm V .ind) := iffTrans
      (allT (φ := fun x => iff (.app1 η x) (.app1 (.var 1 ν) x)) (hyp (E := E) (A := Add A (Her p (.var j μ)))) x)
      (iffSymm (.conv1 hφ (.var 1 ν, ()) x))
    have hs := putS (fun h => wk (wk (hC h))) (k := p) (φ := fun v : TEnv V [.ind, .fn1 .ind] => .app1 v.2.1 v.1) (⟨1, ν⟩, ())
      (ψ := fun w : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind)] => allI fun y => imp (.app1 w.2.1 w.1) (.app1 w.2.1 (adj w.1 y))) (.var j μ, ()) hφ
      ⟨Nat.succ_le_succ hp, trivial⟩ (M := 2)
        (.all (a := .ind) () (Nat.succ_pos 1) ((Wr.app1 .v2 .v1).imp (.app1 .v2 (wr_adj (Nat.lt_succ_self 1) (.s .z) .z))))
      (andR (wk hyp))
    ext_cls hE (fun x => iffSymm (m x)) (ψ := fun v : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind), .ind] => .app1 v.2.1 (adj v.1 v.2.2.1)) (M := 2)
      (.app1 .v1 (wr_adj (Nat.lt_succ_self 1) .z (.s (.s .z)))) (.var j μ, .var () y, ())
      (.mp (ext_cls hE m (ψ := fun v : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind)] => .app1 v.2.1 v.1) (M := 0) (.app1 .v1 .v0) (.var j μ, ())
        (.mp (wk hyp) (wk (wk (allE h μ))))) (allE (φ := fun _ => _) hs y)))
/-- α ⊂ ρ, and "every part of ρ of the order i + 1 is inductive". -/
abbrev Sub (α ρ : Tm V (.fn1 .ind)) : BF V := allI fun x => imp (.app1 α x) (.app1 ρ x)
abbrev Parts (j p i : Nat) (ρ : Tm V (.fn1 .ind)) : BF V := .all (a := .fn1 .ind) i fun α => imp (Sub (.var i α) ρ) (Induct j p (.var i α))
theorem wr_parts {j p i M : Nat} (h : i + j + p + 2 < M) {Γ : List STy} :
    Wr (V := V) M fun v : TEnv V (.fn1 .ind :: Γ) => Parts j p i v.1 :=
  have hM {n : Nat} (k : n ≤ i + j + p) : n + 2 < M := Nat.lt_of_le_of_lt (Nat.add_le_add_right k 2) h
  .all (a := .fn1 .ind) i (Nat.lt_of_succ_lt (hM (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
    ((Wr.all (a := .ind) () (Nat.lt_of_le_of_lt (Nat.zero_le _) h) ((Wr.app1 .v1 .v0).imp (.app1 .v2 .v0))).imp (wr_induct
      (Nat.lt_of_succ_lt (hM (Nat.zero_le _))) (Nat.lt_of_succ_lt (hM (Nat.le_add_left _ _)))
      (Nat.lt_of_succ_lt (hM (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))) .z))
/-- For a sign α of that order. -/
theorem parts_put (hC : ∀ {p}, Compr 0 p → BThm E A p) {i : Nat} {ρ : Tm V (.fn1 .ind)} (h : BThm E A (Parts j p i ρ)) {Γ : List STy}
    {φ : TEnv V (.ind :: Γ) → BF V} (v : Env V Γ) (hφ : Wr (i + 1 + 0) φ) (hv : v.le (i + 1))
    (k : ∀ x, BThm E (Add A (φ (x, v.tm))) (.app1 ρ x)) : BThm E A (Induct j p (.abs1 fun o x => φ (.var o x, v.tm))) :=
  .mp (genT fun x => impI (.mp (iffL (.conv1 hφ v.tm x) hyp) (wk (impI (k x))))) (putS hC (k := i) v
    (ψ := fun w : TEnv V [.fn1 .ind, .fn1 .ind] => imp (Sub w.1 w.2.1) (Induct j p w.1)) (ρ, ()) hφ hv (M := p + j + 2)
    ((Wr.all (a := .ind) () (Nat.succ_pos _) ((Wr.app1 .v1 .v0).imp (.app1 .v2 .v0))).imp (wr_induct (Nat.succ_lt_succ (Nat.succ_pos _))
      (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_right _ _))) (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_left _ _))) .z)) h)
/-- What is identical with y belongs to the classes of y, by ✱13·101 for individuals. -/
theorem id_cls (hI : ∀ {p}, LeibAt .ind 0 p → BThm E A p) (α : Tm V (.fn1 .ind)) {x y : V .ind ()}
    (h : BThm E A (ident (.var () x) (.var () y))) :
    BThm E A (iff (.app1 α (.var () x)) (.app1 α (.var () y))) :=
  have e {ψ : TEnv V [.ind, .fn1 .ind] → BF V} (hψ : Wr 0 ψ) := BThm.mp h
    (hI (.mk (Γ := [.ind, .ind]) (s := fun v => v.1) (t := fun v => v.2.1)
    (⟨(), x⟩, ⟨(), y⟩, ()) (α, ()) .v0 .v1 ⟨Nat.zero_le _, Nat.zero_le _, trivial⟩ hψ))
  andI (e (ψ := fun w => .app1 w.2.1 w.1) (.app1 .v1 .v0)) (transp (e (ψ := fun w => .neg (.app1 w.2.1 w.1)) (Wr.app1 .v1 .v0).neg))
theorem em (q : BF V) : BThm E A (.or q (.neg q)) := tau (.or (.var "p") (.neg (.var "p"))) rfl q q q q
/-- If every part of η is inductive, so is every part α of η ∪ ι‘y: take y away from α, if it is in it, and add it again. -/
theorem parts_adj (hE : E) (hC : ∀ {p}, Compr 0 p → BThm E A p) (hI : ∀ {p}, LeibAt .ind 0 p → BThm E A p) (hp : 1 ≤ p) (hj : 2 ≤ j)
    {i : Nat} {η : Tm V (.fn1 .ind)} (h : BThm E A (Parts j p (i + 1) η)) (y : V .ind ()) :
    BThm E A (Parts j p (i + 1) (adj η (.var () y))) :=
  .gen fun α => impI (
    have hφ : Wr (V := V) (i + 1 + 1 + 0) fun v : TEnv V [.ind, .fn1 .ind, .ind] => and (.app1 v.2.1 v.1) (.neg (ident v.1 v.2.2.1)) :=
      (Wr.app1 .v1 .v0).and (wr_ident (Nat.succ_lt_succ (Nat.succ_pos i)) (x := .z) (y := .s (.s .z))).neg
    have a (x : Tm V .ind) {A : BF V → Prop} := BThm.conv1 (E := E) (A := A) hφ (.var (i + 1) α, .var () y, ()) x
    have hs (x : Tm V .ind) := allT (φ := fun x => imp (.app1 (.var (i + 1) α) x) (.app1 (adj η (.var () y)) x))
      (hyp (E := E) (A := A) (e := Sub (.var (i + 1) α) (adj η (.var () y)))) x
    have h1 := parts_put (fun h => wk (hC h)) (wk h)
      (φ := fun v : TEnv V [.ind, .fn1 .ind, .ind] => and (.app1 v.2.1 v.1) (.neg (ident v.1 v.2.2.1)))
      (⟨i + 1, α⟩, ⟨(), y⟩, ()) hφ ⟨Nat.le_refl _, Nat.zero_le _, trivial⟩
      fun x => orE (iffL (adj_iff η (.var () y) x) (.mp (andL hyp) (wk (hs x)))) hyp (absurd' hyp (wk (andR hyp)))
    orE (em (.app1 (.var (i + 1) α) (.var () y)))
      (induct_congr hE (fun x => match x with | .var _ x => iffTrans (adj_iff _ (.var () y) (.var () x)) (iffI
          (orE hyp (andL (iffL (a (.var () x)) hyp)) (iffR (id_cls (fun h => wk (wk (wk (wk (hI h))))) (.var (i + 1) α) hyp) (wk (wk hyp))))
          (orE (em (ident (.var () x) (.var () y))) (orR hyp) (orL (iffR (a (.var () x)) (andI (wk hyp) hyp))))))
        (induct_adj hE (fun h => wk (wk (hC h))) hp hj (wk h1) y))
      (induct_congr hE (fun x => match x with | .var _ x => iffTrans (a (.var () x)) (iffI (andL hyp) (andI hyp (negI (absurd'
        (iffL (id_cls (fun h => wk (wk (wk (wk (hI h))))) (.var (i + 1) α) hyp) (wk hyp)) (wk (wk hyp))))))) (wk h1)))
/-- ✱89·17: a part α, of any order, of an inductive class γ is inductive. "Every part of ρ is inductive" is a property of ρ of some order,
    and induction for inductive classes holds for properties of every order. -/
theorem p89_17_of (hE : E) (hC : ∀ {p}, Compr 0 p → BThm E A p) (hI : ∀ {p}, LeibAt .ind 0 p → BThm E A p)
    (h : ∀ n, BThm E A (p13_101 (.fn1 .ind) (p + 1) n)) (hp : 1 ≤ p) (hj : p + 2 ≤ j) (g i : Nat) : BThm E A (p89_17 j p g i) :=
  have hj2 : 2 ≤ j := Nat.le_trans (Nat.le_add_left 2 p) hj
  let l := i + 1 + j + p + 2
  have hw : Wr (V := V) (l + 1 + 0) fun v : TEnv V [.fn1 .ind] => Parts j p (i + 1) v.1 := wr_parts (Nat.lt_succ_self _)
  have e (ρ : Tm V (.fn1 .ind)) {A : BF V → Prop} := BThm.conv1 (E := E) (A := A) hw () ρ
  have hb : BThm E A (Her p (.abs1 fun o ρ => Parts j p (i + 1) (.var o ρ))) := andI
    (iffR (e nul) (.gen fun _ => impI
      (induct_congr hE (fun x => iffI (absurd' (p := ident x x) (.gen fun _ => impI hyp) (iffL (nul_iff x) hyp))
      (.mp hyp (wk (allT hyp x)))) (.gen fun _ => impI (andL hyp)))))
    (.gen fun η => .gen fun y => impI (iffR (e (adj (.var p η) (.var () y)))
      (parts_adj hE (fun h => wk (hC h)) (fun h => wk (hI h)) hp hj2 (iffL (e (.var p η)) hyp) y)))
  .gen fun γ => .gen fun α => impI (
    have hC {q : BF V} (h : Compr 0 q) := wk (e := and (Induct j p (.var g γ)) (Sub (.var i α) (.var g γ))) (hC h)
    have hs := putS hC (k := l) (φ := fun v : TEnv V [.fn1 .ind] => Parts j p (i + 1) v.1) ()
      (ψ := fun w : TEnv V [.fn1 (.fn1 .ind), .fn1 .ind] =>
      imp (Her p w.1) (.app1 w.1 w.2.1)) (.var g γ, ()) hw trivial (M := p + 2)
        ((wr_her (Nat.succ_lt_succ (Nat.succ_pos p)) (Nat.lt_succ_self _) .z).imp
        (.app1 .v0 .v1)) (induct_all hE hC (fun n => wk (h n)) hj (andL hyp) l)
    have hγ := iffL (e (.var g γ)) (.mp (wk hb) hs)
    -- α is of the order i + 2 also, as x̂(αx)
    have hφ : Wr (V := V) (i + 1 + 1 + 0) fun v : TEnv V [.ind, .fn1 .ind] => .app1 v.2.1 v.1 := .app1 .v1 .v0
    induct_congr hE (fun x => .conv1 hφ (.var i α, ()) x)
      (parts_put hC hγ (φ := fun v : TEnv V [.ind, .fn1 .ind] => .app1 v.2.1 v.1) (⟨i, α⟩, ()) hφ
      ⟨Nat.le_succ _, trivial⟩ fun x => .mp hyp (wk (allT (andR hyp) x))))
end

/-! ## The larger system -/
section
variable {k : Nat}
theorem sysAll_leib {a : STy} {r : Nat} (n : Nat) : BThm True (sysAll (V := V)) (p13_101 a r n) := p13_101_of_leib
    (fun h => .ax (.leib trivial h)) n
/-- ✱90·112 is a theorem of the larger system: for all relations R of the order r + 1, with classes of any higher order k + 1 for R∗, and
    for the properties of every order. -/
theorem sysAll_ind {r : Nat} (h : r < k) (i : Nat) : Provable sysAll fun _ => p90_112 r k i := fun _ _ =>
  ind_of_p13_101 (s := 0) trivial (fun h => .ax (.compr h)) sysAll_leib (Nat.le_refl r) (Nat.le_of_lt h) h i
/-- With apparent variables of the function's own order in comprehension, classes of the order of R are enough. -/
theorem wideAll_ind {r : Nat} (h : r ≤ k) (i : Nat) : Provable wideAll fun _ => p90_112 r k i := fun _ _ =>
  ind_of_p13_101 (s := 1) trivial (fun h => .ax (.sys (.compr h))) (p13_101_of_leib fun h => .ax (.sys (.leib trivial h))) (Nat.le_refl r) h
    (Nat.lt_succ_of_le h) i
/-- The same grant with another count of "=". In Landini (1996, p. 605) `P = Q`, for P and Q of the orders a and b, says that the same
    functions of the order max(a, b) + 1 hold of both. `LeibUp a k` is ✱13·101 for an "=" of this kind, with functions of the order k + 1
    in it: s and t are of the order k at most. -/
inductive LeibUp (a : STy) (k : Nat) : BF V → Prop where
  | mk {Γ Δ : List STy} {M : Nat} {s t : TEnv V Γ → Tm V a} (v : Env V Γ) {ψ : TEnv V (a :: Δ) → BF V} (w : TEnv V Δ) :
      Wr k s → Wr k t → v.le k → Wr M ψ → LeibUp a k (imp (idn k (s v.tm) (t v.tm)) (imp (ψ (s v.tm, w)) (ψ (t v.tm, w))))
/-- Russell's comprehension, and that grant at every type. What it has, the larger system has (`sysUp_sysAll`). -/
inductive sysUp : BF V → Prop where
  | compr {p : BF V} : Compr 0 p → sysUp p
  | leib {a : STy} {k : Nat} {p : BF V} : LeibUp a k p → sysUp p
theorem LeibUp.at {a : STy} {k : Nat} {p : BF V} (h : LeibUp a k p) : LeibAt a k p := by
  cases h with
  | mk v w hs ht hv hψ => exact .mk v w (hs.mono (Nat.le_succ _)) (ht.mono (Nat.le_succ _)) (Env.le_mono (Nat.le_succ _) hv) hψ
theorem sysUp_sysAll {p : BF V} : sysUp p → sysAll p
  | .compr h => .compr h
  | .leib h => .leib trivial h.at
/-- The equation for S is then of an order one higher, and the argument gives induction by R∗ of an order one higher: for R of the first
    order, by R∗₃ and by R∗ of any higher order. -/
theorem sysUp_ind {r : Nat} (h : r + 1 < k) (i : Nat) : Provable sysUp fun _ => p90_112 r k i := fun V _ =>
  ind_of_p13_101 (s := 0) trivial (fun h => .ax (.compr h)) (q := r + 1) (fun n => .gen fun P => .gen fun Q => .gen fun β =>
    .ax (.leib (.mk (Γ := [.fn1 (.fn1 .ind), .fn1 (.fn1 .ind)]) (s := fun v => v.1) (t := fun v => v.2.1) (⟨r, P⟩, ⟨r, Q⟩, ())
      (ψ := fun w : TEnv V [.fn1 (.fn1 .ind), .fn1 .ind] => .app1 w.1 w.2.1) (.var n β, ()) .v0 .v1 ⟨Nat.le_refl _, Nat.le_refl _, trivial⟩
      (M := 0) (.app1 .v0 .v1)))) (Nat.le_succ r) (Nat.le_of_lt h) h i
/-- So are ✱89·34 for λ "of any order, however high", ✱89·33 and ✱89·29, for relations R of the first order, with any order from the second
    upwards for Russell's 5 and 3. -/
theorem sysAll_89_34 (h : 0 < k) (i : Nat) : Provable sysAll fun _ => p89_34 k i := fun V hV => p89_34_of (fun h => .ax (.compr h))
    (sysAll_ind h i V hV)
theorem sysAll_89_33 (h : 0 < k) (m : Nat) : Provable sysAll fun _ => p89_33 k m := fun V hV => p89_33_of (fun h => .ax (.compr h))
    (sysAll_ind h _ V hV)
theorem sysAll_89_29 (h : 0 < k) (m : Nat) : Provable sysAll fun _ => p89_29 k m := fun V hV => p89_29_of (sysAll_89_33 h m V hV)
/-- And ✱89·17, for all orders of γ and α, with any order from the fourth upwards for Russell's 3, if η in the definition of "inductive" is
    of the second order: more generally, if η is of the order p + 1, p > 0, with p + 3 or any higher order. -/
theorem sysAll_89_17 {j p : Nat} (hp : 0 < p) (hj : p + 2 ≤ j) (g i : Nat) : Provable sysAll fun _ => p89_17 j p g i := fun _ _ =>
  p89_17_of trivial (fun h => .ax (.compr h)) (fun h => .ax (.leib trivial h)) sysAll_leib hp hj g i
end

/-! ## Extensionality as one formula -/
/-- `φx ≡ₓ ψx . ⊃ . f(φẑ) ≡ f(ψẑ)` (1925, p. xxxix) for functions of classes, P and Q for φ and ψ, F for f, all of the first order, with
    classes α of the order d + 1 for x. -/
abbrev ext39 (d : Nat) : BF V := .all (a := .fn1 (.fn1 .ind)) 0 fun P => .all (a := .fn1 (.fn1 .ind)) 0 fun Q =>
  .all (a := .fn1 (.fn1 (.fn1 .ind))) 0 fun F =>
    imp (.all (a := .fn1 .ind) d fun α => iff (.app1 (.var 0 P) (.var d α)) (.app1 (.var 0 Q) (.var d α)))
      (imp (.app1 (.var 0 F) (.var 0 P)) (.app1 (.var 0 F) (.var 0 Q)))
/-- With ✱13·101 for functions of classes it gives more than the rule of extensionality does: `(α) . fα . ⊃ . fβ`, for α of the order d + 1.
    f and the class of all classes agree there, so they are identical, so they have the same members. For d = 0 this is `infA 0 n`. The rule
    of extensionality is not used. -/
theorem A_of_both (hC : ∀ {p}, Compr 0 p → BThm E A p) {d : Nat} (hX : BThm E A (ext39 d)) {n : Nat} (h : BThm E A (p13_101 .ind 0 n)) :
    BThm E A (infA d n) :=
  have hU {M : Nat} (hM : 0 < M) {Γ : List STy} : Wr (V := V) M fun v : TEnv V (.fn1 .ind :: Γ) => allI fun x => imp (.app1 v.1 x)
      (.app1 v.1 x) := .all (a := .ind) () hM ((Wr.app1 .v1 .v0).imp (.app1 .v1 .v0))
  have u (α : Tm V (.fn1 .ind)) {A : BF V → Prop} := iffR (.conv1 (E := E) (A := A) (hU (Γ := []) Nat.one_pos) () α)
    (genT fun x => rfl1 (.app1 α x))
  have a := putS hC (k := 0) (φ := fun v : TEnv V [.fn1 .ind] => allI fun x => imp (.app1 v.1 x) (.app1 v.1 x)) ()
    (ψ := fun w : TEnv V [.fn1 (.fn1 .ind)] => .all (a := .fn1 (.fn1 .ind)) 0 fun Q => .all (a := .fn1 .ind) n fun β =>
      imp (idn (a := .fn1 (.fn1 .ind)) 0 w.1 (.var 0 Q)) (imp (.app1 w.1 (.var n β)) (.app1 (.var 0 Q) (.var n β)))) () (hU Nat.one_pos)
        trivial (M := n + 2)
    (.all (a := .fn1 (.fn1 .ind)) 0 (Nat.succ_lt_succ (Nat.succ_pos n)) (.all (a := .fn1 .ind) n (Nat.lt_succ_self _)
      ((Wr.all (a := .fn1 (.fn1 (.fn1 .ind))) 0 (Nat.succ_lt_succ (Nat.succ_pos n)) ((Wr.app1 .v0 .v3).imp (.app1 .v0 .v2))).imp
        ((Wr.app1 .v2 .v0).imp (.app1 .v1 .v0))))) h
  have b := putS hC (k := 0) (φ := fun v : TEnv V [.fn1 .ind] => allI fun x => imp (.app1 v.1 x) (.app1 v.1 x)) ()
    (ψ := fun w : TEnv V [.fn1 (.fn1 .ind)] => .all (a := .fn1 (.fn1 .ind)) 0 fun Q => .all (a := .fn1 (.fn1 (.fn1 .ind))) 0 fun F =>
      imp (.all (a := .fn1 .ind) d fun α => iff (.app1 w.1 (.var d α)) (.app1 (.var 0 Q) (.var d α)))
        (imp (.app1 (.var 0 F) w.1) (.app1 (.var 0 F) (.var 0 Q)))) () (hU Nat.one_pos) trivial (M := d + 2)
    (.all (a := .fn1 (.fn1 .ind)) 0 (Nat.succ_lt_succ (Nat.succ_pos d)) (.all (a := .fn1 (.fn1 (.fn1 .ind))) 0
      (Nat.succ_lt_succ (Nat.succ_pos d)) ((Wr.all (a := .fn1 .ind) d (Nat.lt_succ_self _) ((Wr.app1 .v3 .v0).iff (.app1 .v2 .v0))).imp
        ((Wr.app1 .v0 .v2).imp (.app1 .v0 .v1))))) hX
  .gen fun f => .gen fun β => impI (.mp (u (.var n β)) (.mp (.gen fun H => .mp
      (.gen fun α => iffOf (u (.var d α)) (allE (φ := fun α => .app1 (.var 0 f) (.var d α)) hyp α))
      (wk (allE (φ := fun _ => _) (allE (φ := fun _ => _) b f) H)))
    (wk (allE (φ := fun _ => _) (allE (φ := fun _ => _) a f) β))))
/-- `ExtAt d` is such a formula, with more in place of F, and so is `ExtAt d'` for an order of α that is no lower. -/
theorem ext39_of_ext {d d' : Nat} (hd : d' ≤ d) (hX : ∀ {p}, ExtAt d' p → BThm E A p) : BThm E A (ext39 d) :=
  .gen fun P => .gen fun Q => .gen fun F =>
    hX (.one (a := .fn1 .ind) 1 d (Γ := [.fn1 (.fn1 .ind), .fn1 (.fn1 .ind)]) (P := fun v => v.1) (Q := fun v => v.2.1)
      (⟨0, P⟩, ⟨0, Q⟩, ()) (ψ := fun w : TEnv V [.fn1 (.fn1 .ind), .fn1 (.fn1 (.fn1 .ind))] => .app1 w.2.1 w.1) (⟨0, F⟩, ())
      (Nat.le_refl 1) (show 1 + d' ≤ d + 1 from Nat.add_comm 1 d' ▸ Nat.succ_le_succ hd) .v0 .v1 ⟨Nat.le_refl 1, Nat.le_refl 1, trivial⟩
      (.app1 .v1 .v0) ⟨Nat.le_refl 1, trivial⟩)
theorem infA_of_ext {d n : Nat} (hC : ∀ {p}, Compr 0 p → BThm E A p) (hX : ∀ {p}, ExtAt d p → BThm E A p)
    (h : BThm E A (p13_101 .ind 0 n)) : BThm E A (infA d n) := A_of_both hC (ext39_of_ext (Nat.le_refl d) hX) h
/-- So with the formula `ExtAt 1` the rule of extensionality is not used at all: with it, Russell's comprehension and ✱13·101 at every type,
    induction holds for the properties of every order, for relations R of the first order, with classes of any order from the second
    upwards for R∗. -/
theorem ind_of_formula {k : Nat} (h : 0 < k) (i : Nat) : BThm False (fun p : BF V => sysAll p ∨ ExtAt 1 p) (p90_112 0 k i) :=
  ind_of_infA (m := 1) (fun h => .ax (.inl (.compr h))) h (infA_of_ext (fun h => .ax (.inl (.compr h))) (fun h => .ax (.inr h))
    (p13_101_of_leib (fun h => .ax (.inl (.leib trivial h))) i))

/-! ## ✱89·104, and ✱13·101 for classes of classes -/
/-- `x(R|R∗)z . ⊃ . z ∈ p‘R̆“‘κ`, for terms R, κ, x and z, with "z ∈ R̆“α for every member α of κ" for `z ∈ p‘R̆“‘κ`. The classes of R∗
    and these α are of the order k + 1. -/
abbrev in104 (k : Nat) (R : Tm V (.fn2 .ind .ind)) (κ : Tm V (.fn1 (.fn1 .ind))) (x z : Tm V .ind) : BF V :=
  imp (exInd fun y => and (.app2 R x y) (anc k R y z))
    (.all (a := .fn1 .ind) k fun α => imp (.app1 κ (.var k α)) (exInd fun u => and (.app1 (.var k α) u) (.app2 R u z)))
/-- ✱89·104 (p. 651): `κ = α̂(x ∈ α . R̆“α ⊂ α) . ⊃ : x(R|R∗)z . ⊃ . z ∈ p‘R̆“‘κ`, for R and κ of the first order, with "=" by ✱13·01. -/
abbrev at104 (k : Nat) (R : Tm V (.fn2 .ind .ind)) (κ : Tm V (.fn1 (.fn1 .ind))) (x z : Tm V .ind) : BF V :=
  imp (idn 0 κ (kap R x)) (in104 k R κ x z)
abbrev p89_104 (k : Nat) : BF V := .all (a := .fn2 .ind .ind) 0 fun R => .all (a := .fn1 (.fn1 .ind)) 0 fun κ => allI fun x => allI fun z =>
  at104 k (.var 0 R) (.var 0 κ) x z
theorem wr_104 {k M : Nat} (h : k + 1 < M) {Γ : List STy} (R : Plc Γ (.fn2 .ind .ind)) (κ : Plc Γ (.fn1 (.fn1 .ind))) (x z : Plc Γ .ind) :
    Wr (V := V) M fun v => at104 k (R.get v) (κ.get v) (x.get v) (z.get v) :=
  have h0 : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have h1 : 1 < M := Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le k)) h
  (Wr.all (a := .fn1 (.fn1 (.fn1 .ind))) 0 h1 ((Wr.app1 .v0 (.plc (.s κ))).imp (.app1 .v0 (wr_kap h0 (.s R) (.s x))))).imp
    ((Wr.ex (a := .ind) () h0 ((Wr.app2 (.plc (.s R)) (.plc (.s x)) .v0).and
      ((Wr.ex (a := .ind) () h0 ((Wr.app2 (.plc (.s (.s R))) .v1 .v0).or (.app2 (.plc (.s (.s R))) .v0 .v1))).and
        (.all (a := .fn1 .ind) k h (wr_here h0 .z (.s (.s R)) (.s .z) (.s (.s z))))))).imp
    (.all (a := .fn1 .ind) k h ((Wr.app1 (.plc (.s κ)) .v0).imp (.ex (a := .ind) () h0 ((Wr.app1 .v1 .v0).and
      (.app2 (.plc (.s (.s R))) .v0 (.plc (.s (.s z)))))))))
/-- With the sign α̂(x ∈ α . R̆“α ⊂ α) itself in place of κ this is a theorem of both systems. ✱13·101 is not used. -/
theorem sign_89_104 (hC : ∀ {p}, Compr 0 p → BThm E A p) (k : Nat) (R : V (.fn2 .ind .ind) 0) (x z : V .ind ()) :
    BThm E A (in104 k (.var 0 R) (kap (.var 0 R) (.var () x)) (.var () x) (.var () z)) :=
  impI (.gen fun α => impI (
    -- α is hereditary and contains x
    have hα := iffL (kap_iff (.var 0 R) (.var () x) (.var k α)) hyp
    exE (wk hyp) fun _ =>
      -- R̆“α is hereditary and contains y
      have hφ : Wr (V := V) (k + 1 + 0) fun v : TEnv V [.ind, .fn1 .ind, .fn2 .ind .ind] =>
          exInd fun u => and (.app1 v.2.1 u) (.app2 v.2.2.1 u v.1) :=
        .ex (a := .ind) () (Nat.succ_pos k) ((Wr.app1 .v2 .v0).and (.app2 .v3 .v0 .v1))
      .mp (andI (closedI fun w _ => exE (andL hyp) fun _ =>
          have ⟨t, ht⟩ : ∃ t, w = .var () t := ind_var w
          exI t (ht ▸ andI (closedE (ψ := fun z => .app1 (.var k α) z) (andL (wk (wk (wk hα)))) (andL hyp) (andR hyp)) (andR (wk hyp))))
        (exI x (andI (andR (wk hα)) (andL hyp))))
      (here_put (fun h => wk (wk (wk (hC h)))) (andR (andR hyp)) (φ := fun v : TEnv V [.ind, .fn1 .ind, .fn2 .ind .ind] =>
        exInd fun u => and (.app1 v.2.1 u) (.app2 v.2.2.1 u v.1)) (⟨k, α⟩, ⟨0, R⟩, ()) hφ
        ⟨Nat.le_refl _, Nat.succ_le_succ (Nat.zero_le k), trivial⟩)))
/-- With κ there is one step more, from the identity of two classes of classes to their members, and that is ✱13·101 for functions of
    classes. -/
theorem p89_104_of (hC : ∀ {p}, Compr 0 p → BThm E A p) {k : Nat} (h : BThm E A (p13_101 .ind 0 k)) : BThm E A (p89_104 k) :=
  .gen fun R => .gen fun κ => .gen fun x => .gen fun z =>
    have e := putS hC (k := 0) (φ := inKap) (⟨0, R⟩, ⟨(), x⟩, ())
      (ψ := fun w : TEnv V [.fn1 (.fn1 .ind), .fn1 (.fn1 .ind)] => .all (a := .fn1 .ind) k fun α =>
        imp (idn (a := .fn1 (.fn1 .ind)) 0 w.2.1 w.1) (imp (.app1 w.2.1 (.var k α)) (.app1 w.1 (.var k α)))) (.var 0 κ, ())
      (wr_inKap Nat.one_pos) ⟨Nat.le_refl 1, Nat.zero_le 1, trivial⟩ (M := k + 2)
      (.all (a := .fn1 .ind) k (Nat.lt_succ_self _) ((Wr.all (a := .fn1 (.fn1 (.fn1 .ind))) 0 (Nat.succ_lt_succ (Nat.succ_pos k))
        ((Wr.app1 .v0 .v3).imp (.app1 .v0 .v2))).imp ((Wr.app1 .v2 .v0).imp (.app1 .v1 .v0))))
      (allE (φ := fun P => .all (a := .fn1 (.fn1 .ind)) 0 fun Q => .all (a := .fn1 .ind) k fun α =>
        imp (idn (a := .fn1 (.fn1 .ind)) 0 (.var 0 P) (.var 0 Q)) (imp (.app1 (.var 0 P) (.var k α)) (.app1 (.var 0 Q) (.var k α)))) h κ)
    impI (impI (.gen fun α => impI (.mp (.mp hyp (.mp (wk (wk hyp)) (wk (wk (wk (allE (φ := fun α =>
        imp (idn (a := .fn1 (.fn1 .ind)) 0 (.var 0 κ) (kap (.var 0 R) (.var () x))) (imp (.app1 (.var 0 κ) (.var k α))
          (.app1 (kap (.var 0 R) (.var () x)) (.var k α)))) e α))))))
      (allE (φ := fun α => imp (.app1 (kap (.var 0 R) (.var () x)) (.var k α)) (exInd fun u =>
        and (.app1 (.var k α) u) (.app2 (.var 0 R) u (.var () z)))) (.mp (wk hyp) (wk (wk (wk (sign_89_104 hC k R x z))))) α))))
/-- So it is a theorem of both systems if the classes of R∗ are of the first order, -/
theorem p89_104_low (hC : ∀ {p}, Compr 0 p → BThm E A p) : BThm E A (p89_104 0) := p89_104_of hC (p13_101_low hC .ind (Nat.le_refl 0))
/-- and a theorem of the larger system for classes of any one order. -/
theorem sysAll_89_104 (k : Nat) : Provable sysAll fun _ => p89_104 k := fun _ _ => p89_104_of (fun h => .ax (.compr h)) (sysAll_leib k)
/-- What is identical by ✱13·01 agrees in every formula of the first order, also with first-order apparent variables if `Compr 1` holds. -/
theorem idn_put {s : Nat} (hC : ∀ {p}, Compr s p → BThm E A p) {a : STy} {x y : Tm V a} (h : BThm E A (idn 0 x y)) {Γ : List STy}
    {φ : TEnv V (a :: Γ) → BF V} (hφ : Wr (0 + 1 + s) φ) (v : Env V Γ) (hv : v.le (0 + 1)) : BThm E A (imp (φ (x, v.tm)) (φ (y, v.tm))) :=
  impI (iffL (wk (.conv1 hφ v.tm y)) (.mp (iffR (wk (.conv1 hφ v.tm x)) hyp) (wk (putS hC (k := 0) v (φ := φ)
    (ψ := fun w : TEnv V [.fn1 a, a, a] => imp (.app1 w.1 w.2.1) (.app1 w.1 w.2.2.1)) (x, y, ()) hφ hv
    (M := 0) ((Wr.app1 .v0 .v1).imp (.app1 .v0 .v2)) h))))
/-- The relation of a to itself alone, and α̂(a ∈ α . R̆“α ⊂ α : ∨ : α ∈ P . ∼(α ∈ Q)) for this relation R. -/
abbrev loop (a : Tm V .ind) : Tm V (.fn2 .ind .ind) := .abs2 fun o x u y => and (ident (.var o x) a) (ident (.var u y) a)
abbrev mixed (P Q : Tm V (.fn1 (.fn1 .ind))) (a : Tm V .ind) : Tm V (.fn1 (.fn1 .ind)) := .abs1 fun o α =>
  .or (.app1 (kap (loop a) a) (.var o α)) (and (.app1 P (.var o α)) (.neg (.app1 Q (.var o α))))
section
variable {Γ : List STy}
theorem wr_loop (a : Plc Γ .ind) : Wr (V := V) 2 fun v => loop (a.get v) :=
  .abs2 (φ := fun v : TEnv V (.ind :: .ind :: Γ) => and (ident v.1 (a.get v.2.2)) (ident v.2.1 (a.get v.2.2)))
    ((wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .s (.s a))).and (wr_ident (Nat.lt_succ_self 1) (x := .s .z) (y := .s (.s a))))
theorem wr_mixed (P Q : Plc Γ (.fn1 (.fn1 .ind))) (a : Plc Γ .ind) : Wr (V := V) 2 fun v : TEnv V (.fn1 .ind :: Γ) =>
    .or (.app1 (kap (loop (a.get v.2)) (a.get v.2)) v.1) (and (.app1 (P.get v.2) v.1) (.neg (.app1 (Q.get v.2) v.1))) :=
  have h : 0 < 2 := Nat.succ_pos 1
  (Wr.app1 (.abs1 (φ := fun v : TEnv V (.fn1 .ind :: .fn1 .ind :: Γ) =>
      and (Closed (loop (a.get v.2.2)) fun z => .app1 v.1 z) (.app1 v.1 (a.get v.2.2)))
    ((Wr.all (a := .ind) () h (.all (a := .ind) () h (((Wr.app1 (.plc (.s (.s .z))) .v1).and
      (.app2 (wr_loop (.s (.s (.s (.s a))))) .v1 .v0)).imp (.app1 (.plc (.s (.s .z))) .v0)))).and (.app1 .v0 (.plc (.s (.s a)))))) .v0).or
        ((Wr.app1 (.plc (.s P)) .v0).and (Wr.app1 (.plc (.s Q)) .v0).neg)
end
theorem ident_rfl (x : Tm V .ind) : BThm E A (ident x x) := .gen fun _ => impI hyp
/-- If P = Q, β ∈ P and ∼(β ∈ Q), then by ✱89·104 every individual a belongs to β. Let R be the relation of a to itself alone. Then
    κ = α̂(a ∈ α . R̆“α ⊂ α : ∨ : α ∈ P . ∼(α ∈ Q)) is identical with α̂(a ∈ α . R̆“α ⊂ α), since P = Q. And β ∈ κ, so a ∈ R̆“β. -/
theorem mem_of_89_104 (hE : E) (hC : ∀ {p}, Compr 1 p → BThm E A p) (hI : ∀ {p}, LeibAt .ind 0 p → BThm E A p) {k : Nat}
    (h : BThm E A (p89_104 k)) {P Q : V (.fn1 (.fn1 .ind)) 0} {β : V (.fn1 .ind) k} (hPQ : BThm E A (idn 0 (.var 0 P) (.var 0 Q)))
    (hP : BThm E A (.app1 (.var 0 P) (.var k β))) (hQ : BThm E A (.neg (.app1 (.var 0 Q) (.var k β)))) (a : V .ind ()) :
    BThm E A (.app1 (.var k β) (.var () a)) :=
  have hR : Wr (V := V) (0 + 1 + 1) fun v : TEnv V [.ind, .ind, .ind] => and (ident v.1 v.2.2.1) (ident v.2.1 v.2.2.1) :=
    (wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .s (.s .z))).and (wr_ident (Nat.lt_succ_self 1) (x := .s .z) (y := .s (.s .z)))
  have hψ : Wr (V := V) (k + 2) fun w : TEnv V [.fn1 (.fn1 .ind), .fn2 .ind .ind] =>
      allI fun x => allI fun z => at104 k w.2.1 w.1 x z :=
    .all (a := .ind) () (Nat.succ_pos _) (.all (a := .ind) () (Nat.succ_pos _)
      (wr_104 (Nat.lt_succ_self _) (.s (.s (.s .z))) (.s (.s .z)) (.s .z) .z))
  have h1 := allT (φ := fun z => at104 k (loop (.var () a)) (mixed (.var 0 P) (.var 0 Q) (.var () a)) (.var () a) z)
    (allT (φ := fun x => allI fun z => at104 k (loop (.var () a)) (mixed (.var 0 P) (.var 0 Q) (.var () a)) x z)
      (putS hC (k := 0) (φ := fun v : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind), .fn1 (.fn1 .ind), .ind] =>
          .or (.app1 (kap (loop v.2.2.2.1) v.2.2.2.1) v.1) (and (.app1 v.2.1 v.1) (.neg (.app1 v.2.2.1 v.1))))
        (⟨0, P⟩, ⟨0, Q⟩, ⟨(), a⟩, ()) (ψ := fun w : TEnv V [.fn1 (.fn1 .ind), .fn2 .ind .ind] => allI fun x => allI fun z =>
          at104 k w.2.1 w.1 x z) (loop (.var () a), ()) (wr_mixed .z (.s .z) (.s (.s .z)))
        ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.zero_le 1, trivial⟩ hψ
        (.mp h (hC (.two (a := .ind) (b := .ind) 0 (φ := fun v : TEnv V [.ind, .ind, .ind] => and (ident v.1 v.2.2.1)
            (ident v.2.1 v.2.2.1)) (⟨(), a⟩, ()) (ψ := fun w : TEnv V [.fn2 .ind .ind] => .all (a := .fn1 (.fn1 .ind)) 0 fun κ =>
              allI fun x => allI fun z => at104 k w.1 (.var 0 κ) x z) () hR ⟨Nat.zero_le 1, trivial⟩
          (.all (a := .fn1 (.fn1 .ind)) 0 (Nat.succ_lt_succ (Nat.succ_pos k)) hψ)))))
      (.var () a)) (.var () a)
  have hK : BThm E A (idn 0 (mixed (.var 0 P) (.var 0 Q) (.var () a)) (kap (loop (.var () a)) (.var () a))) := .gen fun F => impI (.mp
    (.mp hyp (wk (idn_put hC hPQ (φ := fun v : TEnv V [.fn1 (.fn1 .ind), .fn1 (.fn1 (.fn1 .ind)), .fn1 (.fn1 .ind), .ind] =>
        .app1 v.2.1 (mixed v.1 v.2.2.1 v.2.2.2.1)) (.app1 .v1 (.abs1 (wr_mixed .z (.s (.s .z)) (.s (.s (.s .z))))))
      (⟨0, F⟩, ⟨0, Q⟩, ⟨(), a⟩, ()) ⟨Nat.le_refl 1, Nat.le_refl 1, Nat.zero_le 1, trivial⟩)))
    (extE hE (mixed (.var 0 Q) (.var 0 Q) (.var () a)) (kap (loop (.var () a)) (.var () a))
      (ψ := fun v : TEnv V [.fn1 (.fn1 .ind), .fn1 (.fn1 (.fn1 .ind))] => .app1 v.2.1 v.1) (M := 0) (.app1 .v1 .v0) (.var 0 F, ())
      fun n => .gen fun α => iffTrans (.conv1 (wr_mixed (Γ := [.fn1 (.fn1 .ind), .fn1 (.fn1 .ind), .ind]) .z (.s .z) (.s (.s .z)))
        (.var 0 Q, .var 0 Q, .var () a, ()) (.var n α)) (iffI (orE hyp hyp (absurd' (andL hyp) (andR hyp))) (orL hyp))))
  have ra : BThm E A (.app2 (loop (.var () a)) (.var () a) (.var () a)) :=
    iffR (.conv2 hR (.var () a, ()) (.var () a) (.var () a)) (andI (ident_rfl _) (ident_rfl _))
  have hb : BThm E A (.app1 (mixed (.var 0 P) (.var 0 Q) (.var () a)) (.var k β)) :=
    iffR (.conv1 (wr_mixed (Γ := [.fn1 (.fn1 .ind), .fn1 (.fn1 .ind), .ind]) .z (.s .z) (.s (.s .z))) (.var 0 P, .var 0 Q, .var () a, ())
      (.var k β)) (orR (andI hP hQ))
  exE (.mp hb (allE (φ := fun α => imp (.app1 (mixed (.var 0 P) (.var 0 Q) (.var () a)) (.var k α)) (exInd fun u =>
      and (.app1 (.var k α) u) (.app2 (loop (.var () a)) u (.var () a))))
        (.mp (exI a (andI ra (anc_self (exI a (orL ra))))) (.mp hK h1)) β)) fun u =>
    iffL (id_cls (fun h => wk (hI h)) (.var k β) (andL (iffL (.conv2 hR (.var () a, ()) (.var () u) (.var () a)) (andR hyp)))) (andL hyp)
/-- So ✱89·104 gives ✱13·101 for functions of classes back, at the classes of the order it is stated for, if apparent variables of the
    function's own order are allowed in comprehension: a class to which every individual belongs has the members of `x̂(x = x)`, and there
    P and Q agree. -/
theorem p13_101_of_89_104 (hE : E) (hC : ∀ {p}, Compr 1 p → BThm E A p) (hI : ∀ {p}, LeibAt .ind 0 p → BThm E A p) {k : Nat}
    (h : BThm E A (p89_104 k)) : BThm E A (p13_101 .ind 0 k) :=
  have hU : Wr (V := V) 2 fun v : TEnv V [.ind] => ident v.1 v.1 := wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .z)
  have hψ : Wr (V := V) 0 fun v : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind)] => .app1 v.2.1 v.1 := .app1 .v1 .v0
  .gen fun P => .gen fun Q => .gen fun β => impI (impI (negneg (negI (
    have e (x : V .ind ()) := iffOf (mem_of_89_104 hE (fun h => wk (wk (wk (hC h)))) (fun h => wk (wk (wk (hI h)))) (wk (wk (wk h)))
      (wk (wk hyp)) (wk hyp) (hyp (E := E) (A := Add (Add A (idn (a := .fn1 (.fn1 .ind)) 0 (.var 0 P) (.var 0 Q)))
        (.app1 (.var 0 P) (.var k β))) (e := .neg (.app1 (.var 0 Q) (.var k β)))) x)
      (iffR (.conv1 hU () (.var () x)) (ident_rfl (.var () x)))
    have pU := BThm.mp (wk hyp) (.mp (.gen e) (ext_ind hE (.var k β) (.abs1 fun o x => ident (.var o x) (.var o x)) hψ (.var 0 P, ())))
    have qU := BThm.mp pU (idn_put (fun h => wk (wk (wk (hC h)))) (wk (wk hyp)) (φ := fun v : TEnv V [.fn1 (.fn1 .ind)] =>
        .app1 v.1 (.abs1 fun o x => ident (.var o x) (.var o x)))
      (.app1 .v0 (.abs1 (φ := fun v : TEnv V [.ind, .fn1 (.fn1 .ind)] => ident v.1 v.1)
        (wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .z))))
      () trivial)
    absurd' (.mp qU (.mp (.gen fun x => iffSymm (e x)) (ext_ind hE (.abs1 fun o x => ident (.var o x) (.var o x)) (.var k β) hψ
      (.var 0 Q, ())))) hyp))))
end AppendixB
end PM

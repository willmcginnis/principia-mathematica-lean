import PM.WithoutRed.AppendixB.Inductive
/-!
  With ✱13·101 at every type induction holds for the properties of every order, in the grammar of PM/WithoutRed/AppendixB/Grammar.lean.

  The argument, in Russell's notation. Let κ = α̂(R̆“α ⊂ α . x ∈ α), as on p. xl of the Introduction to the second edition: the hereditary
  classes to which x belongs. Let R be of the first order, and put

      S = ẑ{κ = α̂(α ∈ κ . z ∈ α)},   "=" being that of ✱13·01.

  (a) If z ∈ S, then z belongs to every member of κ, of whatever order: identical classes of classes have the same members (`mem_of_idn`).
      This is the one use of ✱13·101, and it is for functions of classes.
  (b) If z belongs to every member of κ, of whatever order, the two classes of classes have the same members among the classes of every order.
      So by extensionality they are identical, and z ∈ S (`idn_of_mem`).
  (c) So x ∈ S, and S is hereditary.
  (d) S is of the second order: its apparent variables are individuals and the predicative function in "=".
  (e) If xR∗₂y, then y ∈ S by (c) and (d), and by (a) y belongs to every hereditary class to which x belongs, of whatever order.

  So S is p‘κ, taken over the members of κ of all orders at once, and it is a class of the second order. In the types of 1910 (PM/Quant.lean) a
  class of classes has members of one order only. There the equation says no more than that z belongs to the members of κ of that order,
  and S is of higher order than they are, so that nothing is gained; PM/WithoutRed/Induction/ has ✱13·101 at every type, and induction fails.
  For a relation of the order n the classes of R∗ are to be of the order n + 1 (`ind_of_p13_101`).

  What follows from what, by the comprehension and the extensionality of both systems. The propositions are, for each order n + 1 of β and χ,
  - `red 0 n`, ✱12·1 for functions χ of individuals;
  - `infA 0 n`, `(α) . fα . ⊃ . fβ`, α being of the first order, f too, and β of the order n + 1. It is the implication (A) of p. xl, which has
    R∗‘a for β; the page says that one cannot assume it of a hypothesis. `infA m n` has α of the order m + 1;
  - `p13_101 0 n`, ✱13·101 for functions of classes, both of the first order: `P = Q . ⊃ : Pβ . ⊃ . Qβ`.
  Landini's principle gives the first (`red_of_landini`), the first gives the second (`infA_of_red`), the second the third
  (`p13_101_of_infA`), and the third for all n gives induction for all orders (`ind_of_p13_101`). With (A) already R∗₁ is enough
  (`ind_of_infA`). Back from the second to the first there is a proof if apparent variables of the function's own order are allowed
  (`red_of_infA`). Back from the third to the second the formula `ExtAt 0` leads (`infA_of_ext`), which the first system may have, but the
  second may not. `ExtAt 1`, which the second may have, gives with ✱13·101 the same for α of the second order.
-/
namespace PM
namespace AppendixB
variable {V : Vars} {E : Prop} {A : BF V → Prop}

/-! ## Three propositions -/
/-- "Every class of the order n + 1 has the members of some class of the order m + 1." For m = 0 this is ✱12·1 for functions of individuals. -/
abbrev red (m n : Nat) : BF V := .all (a := .fn1 .ind) n fun χ => ex (a := .fn1 .ind) m fun ψ =>
  allI fun x => iff (.app1 (.var n χ) x) (.app1 (.var m ψ) x)
/-- `(α) . fα . ⊃ . fβ`, for f of the first order, α of the order m + 1 and β of the order n + 1. For m = 0 this is the implication (A) of the
    Introduction (1925, p. xl): "if we have a hypothesis (α) . fα, where α is a first-order class, we cannot assume (α) . fα . ⊃ . f(R∗‘a)". -/
abbrev infA (m n : Nat) : BF V := .all (a := .fn1 (.fn1 .ind)) 0 fun f => .all (a := .fn1 .ind) n fun β =>
  imp (.all (a := .fn1 .ind) m fun α => .app1 (.var 0 f) (.var m α)) (.app1 (.var 0 f) (.var n β))
/-- ✱13·101 for functions P, Q of classes: `P = Q . ⊃ : Pβ . ⊃ . Qβ`, for P and Q of the order r + 1, with functions of that order in "=", and β
    of the order n + 1. For r = 0 the equation is that of ✱13·01. -/
abbrev p13_101 (r n : Nat) : BF V := .all (a := .fn1 (.fn1 .ind)) r fun P => .all (a := .fn1 (.fn1 .ind)) r fun Q => .all (a := .fn1 .ind) n fun β =>
  imp (idn (a := .fn1 (.fn1 .ind)) r (.var r P) (.var r Q)) (imp (.app1 (.var r P) (.var n β)) (.app1 (.var r Q) (.var n β)))

theorem red_of_landini (hE : ∀ {p}, ExtLandini p → BThm E A p) (n : Nat) : BThm E A (red 0 n) :=
  .gen fun χ => red1_of_landini hE (a := .ind) () (.var n χ)
theorem infA_of_red (hE : E) {m n : Nat} (h : BThm E A (red m n)) : BThm E A (infA m n) :=
  .gen fun f => .gen fun β => impI (exE (wk (allE h β)) fun ψ => .mp (allE (φ := fun α => .app1 (.var 0 f) (.var m α)) (wk hyp) ψ)
    (.mp (.gen fun x => iffSymm (allE (φ := fun x => iff (.app1 (.var n β) (.var () x)) (.app1 (.var m ψ) (.var () x))) hyp x))
      (ext_ind hE (.var m ψ) (.var n β) (ψ := fun v : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind)] => .app1 v.2.1 v.1) (M := 0) (.app1 .v1 .v0) (.var 0 f, ()))))

/-- `infA` for a sign f of the first order. -/
theorem infA_put (hC : ∀ {p}, Compr 0 p → BThm E A p) {m n : Nat} (h : BThm E A (infA m n)) {Γ : List STy} {φ : TEnv V (.fn1 .ind :: Γ) → BF V}
    (v : Env V Γ) (hφ : Wr 1 φ) (hv : v.le 1) (k : ∀ α, BThm E A (φ (.var m α, v.tm))) (β : V (.fn1 .ind) n) : BThm E A (φ (.var n β, v.tm)) :=
  iffL (.conv1 hφ v.tm _) (.mp (.gen fun α => iffR (.conv1 hφ v.tm (.var m α)) (k α)) (allE (φ := fun _ => _) (putS hC (k := 0) v
    (ψ := fun w : TEnv V [.fn1 (.fn1 .ind)] => .all (a := .fn1 .ind) n fun β => imp (.all (a := .fn1 .ind) m fun α => .app1 w.1 (.var m α))
      (.app1 w.1 (.var n β))) () hφ hv (M := m + n + 2)
    (.all (a := .fn1 .ind) n (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_left n m))) ((Wr.all (a := .fn1 .ind) m
      (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_right m n))) (.app1 .v2 .v0)).imp (.app1 .v1 .v0))) h) β))
/-- With (A), and with α of the order m + 1, induction by R∗ₘ holds for relations of the first order. "If φ is hereditary and holds of x, it
    holds of y" is of the first order as a function of φ. If xR∗ₘy, every φ of the order m has it, and so every χ has it. -/
theorem ind_of_infA (hC : ∀ {p}, Compr 0 p → BThm E A p) {m k i : Nat} (hk : m ≤ k) (h : BThm E A (infA m i)) : BThm E A (p90_112 0 k i) :=
  .gen fun R => .gen fun x => .gen fun y => impI (.gen fun χ => infA_put (fun h => wk (hC h)) (wk h)
    (φ := fun v : TEnv V [.fn1 .ind, .fn2 .ind .ind, .ind, .ind] => Here v.2.1 (fun z => .app1 v.1 z) v.2.2.1 v.2.2.2.1)
    (⟨0, R⟩, ⟨(), x⟩, ⟨(), y⟩, ()) (wr_here Nat.one_pos .z (.s .z) (.s (.s .z)) (.s (.s (.s .z))))
    ⟨Nat.le_refl 1, Nat.zero_le _, Nat.zero_le _, trivial⟩ (fun φ => anc_same (anc_mono (fun h => wk (hC h)) hk hyp) φ) χ)
/-- (A) gives ✱12·1 back for functions of individuals if apparent variables of the function's own order are allowed (`Compr 1`): then "some
    predicative function has the values of φ" is itself of the first order as a function of φ. -/
theorem red_of_infA (hC : ∀ {p}, Compr 1 p → BThm E A p) {n : Nat} (h : BThm E A (infA 0 n)) : BThm E A (red 0 n) :=
  have hw : Wr (V := V) (0 + 1 + 1) fun v : TEnv V [.fn1 .ind] => Pred1 (a := .ind) () v.1 := wr_pred1 (a := .ind) () (Nat.lt_succ_self 1)
  .gen fun χ => iffL (.conv1 hw () _) (.mp
    (.gen fun φ : V (.fn1 .ind) 0 => iffR (.conv1 hw () (.var 0 φ)) (exI φ (.gen fun x => iffRfl (.app1 (.var 0 φ) (.var () x)))))
    (allE (φ := fun _ => _) (putS hC (k := 0) (φ := fun v : TEnv V [.fn1 .ind] => Pred1 (a := .ind) () v.1) ()
      (ψ := fun w : TEnv V [.fn1 (.fn1 .ind)] => .all (a := .fn1 .ind) n fun β => imp (.all (a := .fn1 .ind) 0 fun α => .app1 w.1 (.var 0 α))
        (.app1 w.1 (.var n β))) () hw trivial (M := n + 2) (.all (a := .fn1 .ind) n (Nat.lt_succ_self _)
          ((Wr.all (a := .fn1 .ind) 0 (Nat.succ_lt_succ (Nat.succ_pos n)) (.app1 .v2 .v0)).imp (.app1 .v1 .v0))) h) χ))
/-- (A) gives ✱13·101 for functions of classes: identical P and Q have the same members of the first order, so by (A) the same of every
    order. -/
theorem p13_101_of_infA (hC : ∀ {p}, Compr 0 p → BThm E A p) {n : Nat} (h : BThm E A (infA 0 n)) : BThm E A (p13_101 0 n) :=
  .gen fun P => .gen fun Q => .gen fun β => impI (infA_put (fun h => wk (hC h)) (wk h)
    (φ := fun v : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind), .fn1 (.fn1 .ind)] => imp (.app1 v.2.1 v.1) (.app1 v.2.2.1 v.1)) (⟨0, P⟩, ⟨0, Q⟩, ())
    ((Wr.app1 .v1 .v0).imp (.app1 .v2 .v0)) ⟨Nat.le_refl 1, Nat.le_refl 1, trivial⟩
    (fun α => andL (idn_iff (fun h => wk (hC h)) hyp (φ := fun u : TEnv V [.fn1 (.fn1 .ind), .fn1 .ind] => .app1 u.1 u.2.1) (.app1 .v0 .v1) (⟨0, α⟩, ())
      ⟨Nat.le_refl 1, trivial⟩)) β)
/-- ✱13·101 as the second system has it gives these cases. -/
theorem p13_101_of_leib {r : Nat} (hL : ∀ {p}, LeibAt (.fn1 (.fn1 .ind)) r p → BThm E A p) (n : Nat) : BThm E A (p13_101 r n) :=
  .gen fun P => .gen fun Q => .gen fun β => hL (.mk (Γ := [.fn1 (.fn1 .ind), .fn1 (.fn1 .ind)]) (s := fun v => v.1) (t := fun v => v.2.1)
    (⟨r, P⟩, ⟨r, Q⟩, ()) (ψ := fun w : TEnv V [.fn1 (.fn1 .ind), .fn1 .ind] => .app1 w.1 w.2.1) (.var n β, ()) .v0 .v1
    ⟨Nat.le_refl _, Nat.le_refl _, trivial⟩ (M := 0) (.app1 .v0 .v1))

/-! ## Induction from ✱13·101 -/
/-- α̂(α ∈ κ . z ∈ α). -/
abbrev kapAt (R : Tm V (.fn2 .ind .ind)) (x z : Tm V .ind) : Tm V (.fn1 (.fn1 .ind)) :=
  .abs1 fun o α => and (.app1 (kap R x) (.var o α)) (.app1 (.var o α) z)
/-- S = ẑ{κ = α̂(α ∈ κ . z ∈ α)}, with functions of the order r + 1 in "=". -/
abbrev bigS (r : Nat) (R : Tm V (.fn2 .ind .ind)) (x : Tm V .ind) : Tm V (.fn1 .ind) := .abs1 fun o z => idn r (kap R x) (kapAt R x (.var o z))
section
variable {r : Nat} {R : V (.fn2 .ind .ind) r} {x z : V .ind ()}
theorem wr_kapAt {M : Nat} (h : 0 < M) : Wr (V := V) M fun v : TEnv V [.fn1 .ind, .fn2 .ind .ind, .ind, .ind] =>
    and (.app1 (kap v.2.1 v.2.2.1) v.1) (.app1 v.1 v.2.2.2.1) := (Wr.app1 (wr_kap h (.s .z) (.s (.s .z))) .v0).and (.app1 .v0 .v3)
theorem kapAt_iff (R : Tm V (.fn2 .ind .ind)) (x z : Tm V .ind) (α : Tm V (.fn1 .ind)) :
    BThm E A (iff (.app1 (kapAt R x z) α) (and (.app1 (kap R x) α) (.app1 α z))) := .conv1 (wr_kapAt Nat.one_pos) (R, x, z, ()) α
/-- (a) If κ = α̂(α ∈ κ . z ∈ α), then z belongs to every member of κ, of whatever order: ✱13·101, for the signs κ and α̂(α ∈ κ . z ∈ α). -/
theorem mem_of_idn (hC : ∀ {p}, Compr 0 p → BThm E A p) {n : Nat} (h : BThm E A (p13_101 r n)) (β : V (.fn1 .ind) n)
    (hS : BThm E A (idn r (kap (.var r R) (.var () x)) (kapAt (.var r R) (.var () x) (.var () z))))
    (hβ : BThm E A (.app1 (kap (.var r R) (.var () x)) (.var n β))) : BThm E A (.app1 (.var n β) (.var () z)) :=
  have h1 : r + 1 < r + n + 2 := Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_right r n))
  have h2 : n + 1 < r + n + 2 := Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_left n r))
  have a := putS hC (k := r) (φ := fun v : TEnv V [.fn1 .ind, .fn2 .ind .ind, .ind] => and (Closed v.2.1 fun z => .app1 v.1 z) (.app1 v.1 v.2.2.1))
    (⟨r, R⟩, ⟨(), x⟩, ()) (ψ := fun w : TEnv V [.fn1 (.fn1 .ind)] => .all (a := .fn1 (.fn1 .ind)) r fun Q => .all (a := .fn1 .ind) n fun β =>
      imp (idn (a := .fn1 (.fn1 .ind)) r w.1 (.var r Q)) (imp (.app1 w.1 (.var n β)) (.app1 (.var r Q) (.var n β)))) ()
    ((Wr.all (a := .ind) () (Nat.succ_pos r) (.all (a := .ind) () (Nat.succ_pos r) (((Wr.app1 (.plc (.s (.s .z))) .v1).and
      (.app2 (.plc (.s (.s (.s .z)))) .v1 .v0)).imp (.app1 (.plc (.s (.s .z))) .v0)))).and (.app1 .v0 .v2)) ⟨Nat.le_refl _, Nat.zero_le _, trivial⟩
    (M := r + n + 2) (.all (a := .fn1 (.fn1 .ind)) r h1 (.all (a := .fn1 .ind) n h2 ((Wr.all (a := .fn1 (.fn1 (.fn1 .ind))) r h1
      ((Wr.app1 .v0 .v3).imp (.app1 .v0 .v2))).imp ((Wr.app1 .v2 .v0).imp (.app1 .v1 .v0))))) h
  have b := putS hC (k := r) (φ := fun v : TEnv V [.fn1 .ind, .fn2 .ind .ind, .ind, .ind] => and (.app1 (kap v.2.1 v.2.2.1) v.1) (.app1 v.1 v.2.2.2.1))
    (⟨r, R⟩, ⟨(), x⟩, ⟨(), z⟩, ()) (ψ := fun w : TEnv V [.fn1 (.fn1 .ind), .fn1 (.fn1 .ind)] => .all (a := .fn1 .ind) n fun β =>
      imp (idn r w.2.1 w.1) (imp (.app1 w.2.1 (.var n β)) (.app1 w.1 (.var n β)))) (kap (.var r R) (.var () x), ()) (wr_kapAt (Nat.succ_pos r))
    ⟨Nat.le_refl _, Nat.zero_le _, Nat.zero_le _, trivial⟩ (M := r + n + 2) (.all (a := .fn1 .ind) n h2 ((Wr.all (a := .fn1 (.fn1 (.fn1 .ind))) r h1
      ((Wr.app1 .v0 .v3).imp (.app1 .v0 .v2))).imp ((Wr.app1 .v2 .v0).imp (.app1 .v1 .v0)))) a
  andR (iffL (kapAt_iff _ _ _ _) (.mp hβ (.mp hS (allE (φ := fun _ => _) b β))))
/-- (b) If z belongs to every member of κ, of whatever order, then κ = α̂(α ∈ κ . z ∈ α), by extensionality. -/
theorem idn_of_mem (hE : E) (k : Nat) {R : Tm V (.fn2 .ind .ind)} {x z : Tm V .ind}
    (h : ∀ n (α : V (.fn1 .ind) n), BThm E (Add A (.app1 (kap R x) (.var n α))) (.app1 (.var n α) z)) :
    BThm E A (idn k (kap R x) (kapAt R x z)) :=
  .gen fun H => extE hE (kap R x) (kapAt R x z) (ψ := fun v : TEnv V [.fn1 (.fn1 .ind), .fn1 (.fn1 (.fn1 .ind))] => .app1 v.2.1 v.1) (M := 0)
    (.app1 .v1 .v0) (.var k H, ()) fun n => .gen fun α => iffTrans (iffI (andI hyp (h n α)) (andL hyp)) (iffSymm (kapAt_iff R x z (.var n α)))
end
/-- With ✱13·101 for functions of classes induction holds for the properties of every order: for relations R of the order r + 1, with classes of
    a higher order for R∗. (With `Compr 1` the order of R is enough, s being 1.) -/
theorem ind_of_p13_101 (hE : E) {s : Nat} (hC : ∀ {p}, Compr s p → BThm E A p) {r k : Nat} (h : ∀ n, BThm E A (p13_101 r n)) (hr : r ≤ k)
    (hs : r < k + s) (i : Nat) : BThm E A (p90_112 r k i) :=
  .gen fun R => .gen fun x => .gen fun _ => impI (.gen fun χ => impI (
    have hC0 {p : BF V} (h : Compr 0 p) := hC (h.mono (Nat.zero_le s))
    have h1 : r + 1 < k + 1 + s := Nat.succ_add k s ▸ Nat.succ_lt_succ hs
    have h0 : 0 < k + 1 + s := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
    -- (d) S is of the order k + 1
    have hw : Wr (V := V) (k + 1 + s) fun v : TEnv V [.ind, .fn2 .ind .ind, .ind] => idn r (kap v.2.1 v.2.2.1) (kapAt v.2.1 v.2.2.1 v.1) :=
      .all (a := .fn1 (.fn1 (.fn1 .ind))) r h1 ((Wr.app1 .v0 (wr_kap h0 (.s (.s .z)) (.s (.s (.s .z))))).imp (.app1 .v0
        (.abs1 (φ := fun v : TEnv V [.fn1 .ind, .fn1 (.fn1 (.fn1 .ind)), .ind, .fn2 .ind .ind, .ind] =>
            and (.app1 (kap v.2.2.2.1 v.2.2.2.2.1) v.1) (.app1 v.1 v.2.2.1))
          ((Wr.app1 (wr_kap h0 (.s (.s (.s .z))) (.s (.s (.s (.s .z))))) .v0).and (.app1 .v0 .v2)))))
    -- (c) S is hereditary, and x ∈ S
    have hc {A : BF V → Prop} (h : ∀ n, BThm E A (p13_101 r n)) (hC0 : ∀ {p}, Compr 0 p → BThm E A p) :
        BThm E A (Closed (.var r R) fun z => idn r (kap (.var r R) (.var () x)) (kapAt (.var r R) (.var () x) z)) :=
      .gen fun _ => .gen fun _ => impI (idn_of_mem hE r fun n α => closedE (ψ := fun z => .app1 (.var n α) z)
        (andL (iffL (kap_iff _ _ _) hyp)) (mem_of_idn (fun h => wk (wk (hC0 h))) (wk (wk (h n))) α (andL (wk hyp)) hyp) (andR (wk hyp)))
    have hx {A : BF V → Prop} : BThm E A (idn r (kap (.var r R) (.var () x)) (kapAt (.var r R) (.var () x) (.var () x))) :=
      idn_of_mem hE r fun _ _ => andR (iffL (kap_iff _ _ _) hyp)
    -- (e)
    have hS := here_put (fun h => wk (wk (hC h))) (andR (wk hyp)) (φ := fun v : TEnv V [.ind, .fn2 .ind .ind, .ind] =>
      idn r (kap v.2.1 v.2.2.1) (kapAt v.2.1 v.2.2.1 v.1)) (⟨r, R⟩, ⟨(), x⟩, ()) hw ⟨Nat.succ_le_succ hr, Nat.zero_le _, trivial⟩
    mem_of_idn (fun h => wk (wk (hC0 h))) (wk (wk (h i))) χ
      (.mp (andI (hc (fun n => wk (wk (h n))) fun h => wk (wk (hC0 h))) hx) hS) (iffR (kap_iff _ _ _) hyp)))

/-! ## The second system -/
section
variable {k : Nat}
/-- ✱90·112 is a theorem of the second system: for all relations R of the order r + 1, with classes of any higher order k + 1 for R∗, and for the
    properties of every order. -/
theorem sysAll_ind {r : Nat} (h : r < k) (i : Nat) : Provable sysAll fun _ => p90_112 r k i := fun _ _ =>
  ind_of_p13_101 (s := 0) trivial (fun h => .ax (.compr h)) (p13_101_of_leib fun h => .ax (.leib trivial h)) (Nat.le_of_lt h) h i
/-- So are ✱89·34 for λ "of any order, however high", ✱89·33 and ✱89·29, for relations R of the first order, with any order from the second
    upwards for Russell's 5 and 3. -/
theorem sysAll_89_34 (h : 0 < k) (i : Nat) : Provable sysAll fun _ => p89_34 k i := fun V hV => p89_34_of (fun h => .ax (.compr h)) (sysAll_ind h i V hV)
theorem sysAll_89_33 (h : 0 < k) (m : Nat) : Provable sysAll fun _ => p89_33 k m := fun V hV => p89_33_of (fun h => .ax (.compr h)) (sysAll_ind h _ V hV)
theorem sysAll_89_29 (h : 0 < k) (m : Nat) : Provable sysAll fun _ => p89_29 k m := fun V hV => p89_29_of (sysAll_89_33 h m V hV)
end

/-! ## Extensionality as one formula -/
/-- For functions of classes one might ask for a formula in place of the rule: `ExtAt d` compares P and Q, when they are of the first order, at
    the arguments of the order d + 1 alone. With ✱13·101 that gives more than the rule does: `(α) . fα . ⊃ . fβ` for α of the order d + 1.
    f and the class of all classes agree there, so they are identical, so they have the same members. For d = 0 this is (A). -/
theorem infA_of_ext {d n : Nat} (hC : ∀ {p}, Compr 0 p → BThm E A p) (hX : ∀ {p}, ExtAt d p → BThm E A p) (h : BThm E A (p13_101 0 n)) :
    BThm E A (infA d n) :=
  have hU {M : Nat} (hM : 0 < M) {Γ : List STy} : Wr (V := V) M fun v : TEnv V (.fn1 .ind :: Γ) => allI fun x => imp (.app1 v.1 x) (.app1 v.1 x) :=
    .all (a := .ind) () hM ((Wr.app1 .v1 .v0).imp (.app1 .v1 .v0))
  have u (α : Tm V (.fn1 .ind)) {A : BF V → Prop} := iffR (.conv1 (E := E) (A := A) (hU (Γ := []) Nat.one_pos) () α) (genT fun x => rfl1 (.app1 α x))
  have a := putS hC (k := 0) (φ := fun v : TEnv V [.fn1 .ind] => allI fun x => imp (.app1 v.1 x) (.app1 v.1 x)) ()
    (ψ := fun w : TEnv V [.fn1 (.fn1 .ind)] => .all (a := .fn1 (.fn1 .ind)) 0 fun Q => .all (a := .fn1 .ind) n fun β =>
      imp (idn (a := .fn1 (.fn1 .ind)) 0 w.1 (.var 0 Q)) (imp (.app1 w.1 (.var n β)) (.app1 (.var 0 Q) (.var n β)))) () (hU Nat.one_pos) trivial (M := n + 2)
    (.all (a := .fn1 (.fn1 .ind)) 0 (Nat.succ_lt_succ (Nat.succ_pos n)) (.all (a := .fn1 .ind) n (Nat.lt_succ_self _)
      ((Wr.all (a := .fn1 (.fn1 (.fn1 .ind))) 0 (Nat.succ_lt_succ (Nat.succ_pos n)) ((Wr.app1 .v0 .v3).imp (.app1 .v0 .v2))).imp
        ((Wr.app1 .v2 .v0).imp (.app1 .v1 .v0))))) h
  .gen fun f => .gen fun β => impI (.mp (u (.var n β)) (.mp (.gen fun H => .mp
      (.gen fun α => iffOf (u (.var d α)) (allE (φ := fun α => .app1 (.var 0 f) (.var d α)) hyp α))
      (wk (hX (.one (a := .fn1 .ind) 1 d (Γ := [.fn1 (.fn1 .ind)]) (P := fun _ => .abs1 fun o α => allI fun x => imp (.app1 (.var o α) x) (.app1 (.var o α) x))
        (Q := fun v => v.1) (⟨0, f⟩, ()) (ψ := fun w : TEnv V [.fn1 (.fn1 .ind), .fn1 (.fn1 (.fn1 .ind))] => .app1 w.2.1 w.1) (⟨0, H⟩, ()) (Nat.le_refl 1)
        (Nat.le_of_eq (Nat.add_comm 1 d)) (.abs1 (φ := fun v => allI fun x => imp (.app1 v.1 x) (.app1 v.1 x)) (hU (Nat.succ_pos 1))) .v0
        ⟨Nat.le_refl 1, trivial⟩ (.app1 .v1 .v0) ⟨Nat.le_refl 1, trivial⟩))))
    (wk (allE (φ := fun _ => _) (allE (φ := fun _ => _) a f) β))))
end AppendixB
end PM

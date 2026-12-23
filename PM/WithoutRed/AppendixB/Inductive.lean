import PM.WithoutRed.AppendixB.Extensionality
/-!
  R∗ and the inductive classes of Appendix B, in the grammar of PM/WithoutRed/AppendixB/Grammar.lean, and what is a theorem of both systems.

  - `anc_step`, `anc_same`, `anc_mono`: xR∗ₘy (✱89·01) gives induction for the properties of its own order, and a higher order reaches no
    more.
  - `p90_112`, "if xR∗ₘy, then y has every hereditary property that x has" (✱90·112), with one order for the classes of R∗ and another for
    the property. For relations of the first order ✱89·34 and ✱89·33 are equivalent to it (`p89_34_of`, `of_p89_34`, `p89_33_of`,
    `of_p89_33`), and ✱89·29 follows from it.
  - `p89_12`: ✱89·12, "ρ ∈ Cls induct₃ . ⊃ . (∃μ₂) . ρ = μ₂" (1925, p. 653), "=" being "has the same members". ρ is a class of any order, as
    the grammar allows, and for 3 any higher order may stand. The proof is Russell's of the manuscript that Linsky prints (p. 162): the null
    class is of the second order, and so is η ∪ ι‘y if η is; hence "(∃μ₂) . ρ = μ₂" is an inductive property, and it is of the third order.
    Extensionality is not used. Hazen names the general form of ✱89·12 as an example of what this grammar proves and the older one does not
    (message to the FOM list, 2004). `p89_12_idn` has ✱13·01 for "=".
  - `sys90`: the third system, the smaller one with ✱90·112 for a primitive proposition, for R∗ₘ with m from 2 up and R of order m at most.
  - `leib_functions`: ✱13·101 holds for functions of individuals and for relations between individuals.
  - `p_kappa_mem`: `p‘κ ∈ κ`, the example of p. xl.

  k in a name stands for the order k + 1, as in PM/WithoutRed/Induction/.
-/
namespace PM
namespace AppendixB
variable {V : Vars} {E : Prop} {A : BF V → Prop}

/-! ## R∗ with classes of one order -/
@[reducible] def allI (φ : Tm V .ind → BF V) : BF V := .all (a := .ind) () fun x => φ (.var () x)
@[reducible] def exInd (φ : Tm V .ind → BF V) : BF V := ex (a := .ind) () fun x => φ (.var () x)
/-- ψ passes from z to w whenever zRw. -/
abbrev Closed (R : Tm V (.fn2 .ind .ind)) (ψ : Tm V .ind → BF V) : BF V := allI fun z => allI fun w => imp (and (ψ z) (.app2 R z w)) (ψ w)
/-- Induction from x to y for the property ψ: if ψ passes from z to w whenever zRw, and holds of x, it holds of y. -/
abbrev Here (R : Tm V (.fn2 .ind .ind)) (ψ : Tm V .ind → BF V) (x y : Tm V .ind) : BF V := imp (and (Closed R ψ) (ψ x)) (ψ y)
/-- The same for all classes of the order k + 1. -/
abbrev AllHere (k : Nat) (R : Tm V (.fn2 .ind .ind)) (x y : Tm V .ind) : BF V :=
  .all (a := .fn1 .ind) k fun μ => Here R (fun z => .app1 (.var k μ) z) x y
/-- x ∈ C‘R, written out (✱33·132). -/
abbrev fld (R : Tm V (.fn2 .ind .ind)) (x : Tm V .ind) : BF V := exInd fun u => .or (.app2 R x u) (.app2 R u x)
/-- xR∗ₘy with classes of the order m = k + 1 (✱89·01, 1925, p. 650). -/
abbrev anc (k : Nat) (R : Tm V (.fn2 .ind .ind)) (x y : Tm V .ind) : BF V := and (fld R x) (AllHere k R x y)
/-- x = y for individuals (✱13·01). -/
abbrev ident (x y : Tm V .ind) : BF V := idn 0 x y
/-- R ∈ 1 → Cls and R ∈ Cls → 1 (✱71·17, ✱71·171). -/
abbrev oneMany (R : Tm V (.fn2 .ind .ind)) : BF V := allI fun x => allI fun y => allI fun z =>
  imp (and (.app2 R x z) (.app2 R y z)) (ident x y)
abbrev manyOne (R : Tm V (.fn2 .ind .ind)) : BF V := allI fun x => allI fun y => allI fun z =>
  imp (and (.app2 R x y) (.app2 R x z)) (ident y z)
/-- ✱90·112, `xR∗ₘy : φz . zRw . ⊃_{z,w} . φw : φx : ⊃ . φy`, for all relations R of the order r + 1, with classes of the order k + 1 for R∗
    and φ of the order i + 1. -/
abbrev p90_112 (r k i : Nat) : BF V := .all (a := .fn2 .ind .ind) r fun R => allI fun x => allI fun y =>
  imp (anc k (.var r R) x y) (AllHere i (.var r R) x y)
/-- The same for one-one relations of the first order. -/
abbrev oneOne (k i : Nat) : BF V := .all (a := .fn2 .ind .ind) 0 fun R => imp (and (oneMany (.var 0 R)) (manyOne (.var 0 R)))
  (allI fun x => allI fun y => imp (anc k (.var 0 R) x y) (AllHere i (.var 0 R) x y))
/-- ✱89·34 (1925, p. 658), `yR∗₅x . x ∈ λ . R“λ ⊂ λ . ⊃ . y ∈ λ`, for all R of the first order and all λ of the order i + 1, with k + 1 for
    Russell's 5. The induction runs from x down to y. -/
abbrev p89_34 (k i : Nat) : BF V := .all (a := .fn2 .ind .ind) 0 fun R => .all (a := .fn1 .ind) i fun μ => allI fun y => allI fun x =>
  imp (and (anc k (.var 0 R) y x) (and (.app1 (.var i μ) x) (allI fun z => allI fun w =>
    imp (and (.app1 (.var i μ) w) (.app2 (.var 0 R) z w)) (.app1 (.var i μ) z)))) (.app1 (.var i μ) y)
/-- ✱89·29 and ✱89·33 (pp. 657, 658), for all R of the first order, with k + 1 for Russell's 3 and 5, and "reaches the same terms" for the
    equation of relations. -/
abbrev p89_29 (k m : Nat) : BF V := .all (a := .fn2 .ind .ind) 0 fun R => imp (.or (oneMany (.var 0 R)) (manyOne (.var 0 R)))
  (allI fun x => allI fun y => iff (anc (k + m) (.var 0 R) x y) (anc k (.var 0 R) x y))
abbrev p89_33 (k m : Nat) : BF V := .all (a := .fn2 .ind .ind) 0 fun R =>
  allI fun x => allI fun y => iff (anc (k + m) (.var 0 R) x y) (anc k (.var 0 R) x y)

section
variable {M : Nat} {Γ : List STy}
/-- "If φ is hereditary and holds of x, it holds of y", with places for its four terms. Its apparent variables are individuals. -/
theorem wr_here (h : 0 < M) (φ : Plc Γ (.fn1 .ind)) (R : Plc Γ (.fn2 .ind .ind)) (x y : Plc Γ .ind) :
    Wr (V := V) M fun v => Here (R.get v) (fun z => .app1 (φ.get v) z) (x.get v) (y.get v) :=
  ((Wr.all (a := .ind) () h (.all (a := .ind) () h (((Wr.app1 (.plc (.s (.s φ))) .v1).and (.app2 (.plc (.s (.s R))) .v1 .v0)).imp
    (.app1 (.plc (.s (.s φ))) .v0)))).and (.app1 (.plc φ) (.plc x))).imp (.app1 (.plc φ) (.plc y))
end
section
variable {R : Tm V (.fn2 .ind .ind)} {x y z : Tm V .ind}
theorem allT {φ : Tm V .ind → BF V} (h : BThm E A (allI φ)) (t : Tm V .ind) : BThm E A (φ t) := match t with
  | .var _ x => allE (φ := fun x => φ (.var () x)) h x
theorem genT {φ : Tm V .ind → BF V} (h : ∀ t, BThm E A (φ t)) : BThm E A (allI φ) := .gen fun x => h (.var () x)
theorem closedE {ψ : Tm V .ind → BF V} (h : BThm E A (Closed R ψ)) (k : BThm E A (ψ y)) (l : BThm E A (.app2 R y z)) : BThm E A (ψ z) :=
  .mp (andI k l) (allT (φ := fun w => imp (and (ψ y) (.app2 R y w)) (ψ w))
    (allT (φ := fun z => allI fun w => imp (and (ψ z) (.app2 R z w)) (ψ w)) h y) z)
theorem closedI {ψ : Tm V .ind → BF V} (h : ∀ z w, BThm E (Add A (and (ψ z) (.app2 R z w))) (ψ w)) : BThm E A (Closed R ψ) :=
  genT fun z => genT fun w => impI (h z w)
theorem anc_same {k : Nat} (h : BThm E A (anc k R x y)) (μ : V (.fn1 .ind) k) : BThm E A (Here R (fun z => .app1 (.var k μ) z) x y) :=
  allE (φ := fun μ => Here R (fun z => .app1 (.var k μ) z) x y) (andR h) μ
/-- One step more, and x is reached from itself. -/
theorem anc_step {k : Nat} (h : BThm E A (anc k R x y)) (hz : BThm E A (.app2 R y z)) : BThm E A (anc k R x z) :=
  andI (andL h) (.gen fun μ => impI (closedE (ψ := fun z => .app1 (.var k μ) z) (andL hyp) (.mp hyp (anc_same (wk h) μ)) (wk hz)))
theorem anc_self {k : Nat} (h : BThm E A (fld R x)) : BThm E A (anc k R x x) := andI h (.gen fun _ => impI (andR hyp))
theorem here_congr {ψ χ : Tm V .ind → BF V} (e : ∀ z, BThm E A (iff (ψ z) (χ z))) (k : BThm E A (Here R χ x y)) : BThm E A (Here R ψ x y) :=
  impI (iffR (wk (e y)) (.mp (andI (closedI fun z w =>
    iffL (wk (wk (e w))) (closedE (andL (wk hyp)) (iffR (wk (wk (e z))) (andL hyp)) (andR hyp))) (iffL (wk (e x)) (andR hyp))) (wk k)))
/-- What holds of all classes of the order k + 1 holds of a property of that order. -/
theorem here_put {s k : Nat} (hC : ∀ {p}, Compr s p → BThm E A p) (h : BThm E A (AllHere k R x y)) {Γ : List STy}
    {φ : TEnv V (.ind :: Γ) → BF V} (v : Env V Γ) (hφ : Wr (k + 1 + s) φ) (hv : v.le (k + 1)) : BThm E A
      (Here R (fun z => φ (z, v.tm)) x y) :=
  here_congr (fun z => iffSymm (.conv1 hφ v.tm z)) (putS hC (k := k) v
    (ψ := fun w : TEnv V [.fn1 .ind, .fn2 .ind .ind, .ind, .ind] => Here w.2.1 (fun z => .app1 w.1 z) w.2.2.1 w.2.2.2.1) (R, x, y, ()) hφ hv
    (M := 1) (wr_here Nat.one_pos .z (.s .z) (.s (.s .z)) (.s (.s (.s .z)))) h)
/-- R∗ₘ ⪽ R∗ₙ if m > n, the remark under ✱89·01: "every class of a lower order is equal to some class of any given higher order"
    (p. 650). -/
theorem allHere_mono (hC : ∀ {p}, Compr 0 p → BThm E A p) {i k : Nat} (h : i ≤ k) (hx : BThm E A (AllHere k R x y)) :
    BThm E A (AllHere i R x y) :=
  .gen fun μ => here_put hC hx (φ := fun v : TEnv V [.ind, .fn1 .ind] => .app1 v.2.1 v.1) (⟨i, μ⟩, ()) (.app1 .v1 .v0)
    ⟨Nat.succ_le_succ h, trivial⟩
theorem anc_mono (hC : ∀ {p}, Compr 0 p → BThm E A p) {i k : Nat} (h : i ≤ k) (hx : BThm E A (anc k R x y)) : BThm E A (anc i R x y) :=
  andI (andL hx) (allHere_mono hC h (andR hx))
/-- What is reached from x by all classes of the order i + 1: `ẑ(xR∗z)`, if x is in the field of R. -/
abbrev reachS (i : Nat) (R : Tm V (.fn2 .ind .ind)) (x : Tm V .ind) : Tm V (.fn1 .ind) := .abs1 fun o z => AllHere i R x (.var o z)
theorem wr_reach {i : Nat} : Wr (V := V) (i + 2) fun v : TEnv V [.ind, .fn2 .ind .ind, .ind] => AllHere i v.2.1 v.2.2.1 v.1 :=
  .all (a := .fn1 .ind) i (Nat.lt_succ_self _) (wr_here (Nat.succ_pos _) .z (.s (.s .z)) (.s (.s (.s .z))) (.s .z))
/-- It is hereditary, and x belongs to it. So induction for this one class gives induction for all those classes. -/
theorem allHere_of_reachS {i : Nat} : BThm E A (imp (Here R (fun z => .app1 (reachS i R x) z) x y) (AllHere i R x y)) :=
  have e (z : Tm V .ind) {A : BF V → Prop} := BThm.conv1 (E := E) (A := A) wr_reach (R, x, ()) z
  impI (iffL (e y) (.mp (andI (closedI fun z w => iffR (e w) (.gen fun μ => impI (closedE (ψ := fun z => .app1 (.var i μ) z) (andL hyp)
      (.mp hyp (wk (allE (φ := fun μ => Here R (fun z => .app1 (.var i μ) z) x z) (iffL (e z) (andL hyp)) μ))) (andR (wk hyp)))))
    (iffR (e x) (.gen fun _ => impI (andR hyp)))) hyp))
end

/-! ## ✱90·112 and the propositions of Appendix B -/
theorem p90_112E {r k i : Nat} (h : BThm E A (p90_112 r k i)) (R : V (.fn2 .ind .ind) r) {x y : Tm V .ind}
    (hx : BThm E A (anc k (.var r R) x y)) :
    BThm E A (AllHere i (.var r R) x y) :=
  .mp hx (allT (φ := fun y => imp (anc k (.var r R) x y) (AllHere i (.var r R) x y))
    (allT (φ := fun x => allI fun y => imp (anc k (.var r R) x y) (AllHere i (.var r R) x y)) (allE h R) x) y)
/-- For φ of no higher order than the classes of R∗ it is a theorem of both systems. -/
theorem p90_112_low (hC : ∀ {p}, Compr 0 p → BThm E A p) (r : Nat) {k i : Nat} (h : i ≤ k) : BThm E A (p90_112 r k i) :=
  .gen fun _ => genT fun _ => genT fun _ => impI (allHere_mono (fun h => wk (hC h)) h (andR hyp))
/-- ✱89·34 follows from ✱90·112, which is used for the complement of λ. -/
theorem p89_34_of (hC : ∀ {p}, Compr 0 p → BThm E A p) {k i : Nat} (h : BThm E A (p90_112 0 k i)) : BThm E A (p89_34 k i) :=
  .gen fun R => .gen fun μ => genT fun y => genT fun x => impI (negneg
    (have hc := andR (andR (hyp (E := E) (A := A) (e := and (anc k (.var 0 R) y x) (and (.app1 (.var i μ) x) (allI fun z => allI fun w =>
        imp (and (.app1 (.var i μ) w) (.app2 (.var 0 R) z w)) (.app1 (.var i μ) z))))))
     have b := here_put (fun h => wk (hC h)) (p90_112E (wk h) R (andL hyp))
       (φ := fun v : TEnv V [.ind, .fn1 .ind] => .neg (.app1 v.2.1 v.1))
        (⟨i, μ⟩, ()) (Wr.app1 .v1 .v0).neg ⟨Nat.le_refl _, trivial⟩
     negI (absurd' (andL (andR (wk hyp))) (.mp (andI (closedI fun z w => negI (absurd'
        (.mp (andI hyp (andR (wk hyp))) (allT (φ := fun w => imp (and (.app1 (.var i μ) w) (.app2 (.var 0 R) z w)) (.app1 (.var i μ) z))
          (allT (φ := fun z => allI fun w => imp (and (.app1 (.var i μ) w) (.app2 (.var 0 R) z w)) (.app1 (.var i μ) z))
            (wk (wk (wk hc))) z) w))
        (andL (wk hyp)))) hyp) (wk b)))))
/-- And conversely. -/
theorem of_p89_34 (hC : ∀ {p}, Compr 0 p → BThm E A p) {k i : Nat} (h : BThm E A (p89_34 k i)) : BThm E A (p90_112 0 k i) :=
  .gen fun R => genT fun x => genT fun y => impI (.gen fun μ => impI (negneg (negI
    -- ✱89·34 for the complement of μ
    (have hφ : Wr (V := V) (i + 1 + 0) fun v : TEnv V [.ind, .fn1 .ind] => .neg (.app1 v.2.1 v.1) := (Wr.app1 .v1 .v0).neg
     have hp := putS hC (k := i) (φ := fun v : TEnv V [.ind, .fn1 .ind] => .neg (.app1 v.2.1 v.1)) (⟨i, μ⟩, ())
        (ψ := fun w : TEnv V [.fn1 .ind, .fn2 .ind .ind] => allI fun y => allI fun x => imp (and (anc k w.2.1 y x) (and (.app1 w.1 x)
          (allI fun z => allI fun w' => imp (and (.app1 w.1 w') (.app2 w.2.1 z w')) (.app1 w.1 z)))) (.app1 w.1 y)) (.var 0 R, ()) hφ
        ⟨Nat.le_refl _, trivial⟩ (M := k + 2)
        (.all (a := .ind) () (Nat.succ_pos _) (.all (a := .ind) () (Nat.succ_pos _) (((
          (Wr.ex (a := .ind) () (Nat.succ_pos _)
            ((Wr.app2 (.plc (.s (.s (.s (.s .z))))) .v2 .v0).or (.app2 (.plc (.s (.s (.s (.s .z))))) .v0 .v2))).and
            (.all (a := .fn1 .ind) k (Nat.lt_succ_self _) (wr_here (Nat.succ_pos _) .z (.s (.s (.s (.s .z)))) (.s (.s .z)) (.s .z)))).and
          ((Wr.app1 .v2 .v0).and (.all (a := .ind) () (Nat.succ_pos _) (.all (a := .ind) () (Nat.succ_pos _)
            (((Wr.app1 (.plc (.s (.s (.s (.s .z))))) .v0).and (.app2 (.plc (.s (.s (.s (.s (.s .z)))))) .v1 .v0)).imp
              (.app1 (.plc (.s (.s (.s (.s .z))))) .v1)))))).imp (.app1 .v2 .v1))))
        (allE h R)
     have e (t : Tm V .ind) {A : BF V → Prop} := BThm.conv1 (E := E) (A := A) hφ (Env.tm (V := V) (Γ := [.fn1 .ind]) (⟨i, μ⟩, ())) t
     absurd' (andR (wk hyp)) (iffL (e x) (.mp (andI (wk (wk hyp)) (andI (iffR (e y) hyp) (genT fun z => genT fun w => impI (iffR (e z) (negI
        (absurd' (closedE (ψ := fun z => .app1 (.var i μ) z) (andL (wk (wk (wk hyp)))) hyp (andR (wk hyp)))
          (iffL (e w) (andL (wk hyp)))))))))
      (wk (wk (wk (allT (φ := fun _ => _) (allT (φ := fun _ => _) hp x) y))))))))))
/-- ✱89·33 likewise. -/
theorem p89_33_of (hC : ∀ {p}, Compr 0 p → BThm E A p) {k m : Nat} (h : BThm E A (p90_112 0 k (k + m))) : BThm E A (p89_33 k m) :=
  .gen fun R => genT fun _ => genT fun _ => iffI (anc_mono (fun h => wk (hC h)) (Nat.le_add_right k m) hyp)
    (andI (andL hyp) (p90_112E (wk h) R hyp))
theorem of_p89_33 {k m : Nat} (h : BThm E A (p89_33 k m)) : BThm E A (p90_112 0 k (k + m)) :=
  .gen fun R => genT fun x => genT fun y => impI
    (andR (iffR (wk (allT (φ := fun y => iff (anc (k + m) (.var 0 R) x y) (anc k (.var 0 R) x y))
    (allT (φ := fun x => allI fun y => iff (anc (k + m) (.var 0 R) x y) (anc k (.var 0 R) x y)) (allE h R) x) y)) hyp))
/-- ✱89·29 follows from ✱89·33, and gives ✱90·112 for one-one relations. -/
theorem p89_29_of {k m : Nat} (h : BThm E A (p89_33 k m)) : BThm E A (p89_29 k m) := .gen fun R => impI (wk (allE h R))
theorem of_p89_29 {k m : Nat} (h : BThm E A (p89_29 k m)) : BThm E A (oneOne k (k + m)) :=
  .gen fun R => impI (genT fun x => genT fun y => impI
    (andR (iffR (wk (allT (φ := fun y => iff (anc (k + m) (.var 0 R) x y) (anc k (.var 0 R) x y))
    (allT (φ := fun x => allI fun y => iff (anc (k + m) (.var 0 R) x y) (anc k (.var 0 R) x y))
      (.mp (orL (andL hyp)) (wk (allE h R))) x) y)) hyp)))
theorem oneOne_of {k i : Nat} (h : BThm E A (p90_112 0 k i)) : BThm E A (oneOne k i) := .gen fun R => impI (wk (allE h R))

/-! ## The third system -/
/-- What the smaller system has, and ✱90·112 for the properties of every order: for R∗ with classes of any order from the second up, and
    for the relations R that are not of higher order than these classes. That is more than Appendix B claims at its chosen orders, and it
    is granted where Appendix B offers a proof. For R∗ with classes of the first order it is not granted. There, says the Introduction of
    1925, "if φ₂ is any second-order property, we cannot deduce" it (p. xliii); and in this system it is not a theorem (`sys90_not_ind`,
    PM/WithoutRed/AppendixB/Refuted.lean). -/
inductive sys90 {V : Vars} : BF V → Prop where
  | sys {p : BF V} : sysInd p → sys90 p
  | ind {r k : Nat} (hk : 0 < k) (h : r ≤ k) (i : Nat) : sys90 (p90_112 r k i)
section
variable {k : Nat}
/-- It has ✱89·34, ✱89·33 and ✱89·29, for R of the first order, with any orders from the second up for Russell's 5 and 3. -/
theorem sys90_89_34 (hk : 0 < k) (i : Nat) : Provable sys90 fun _ => p89_34 k i := fun _ _ =>
  p89_34_of (fun h => .ax (.sys (.compr h))) (.ax (.ind hk (Nat.zero_le k) i))
theorem sys90_89_33 (hk : 0 < k) (m : Nat) : Provable sys90 fun _ => p89_33 k m := fun _ _ =>
  p89_33_of (fun h => .ax (.sys (.compr h))) (.ax (.ind hk (Nat.zero_le k) _))
theorem sys90_89_29 (hk : 0 < k) (m : Nat) : Provable sys90 fun _ => p89_29 k m := fun V hV => p89_29_of (sys90_89_33 hk m V hV)
end

/-! ## Inductive classes -/
/-- Λ, as `x̂(x ≠ x)`, and η ∪ ι‘y. If η is of the second order, so are both. -/
abbrev nul : Tm V (.fn1 .ind) := .abs1 fun o x => .neg (ident (.var o x) (.var o x))
abbrev adj (η : Tm V (.fn1 .ind)) (y : Tm V .ind) : Tm V (.fn1 .ind) := .abs1 fun o x => .or (.app1 η (.var o x)) (ident (.var o x) y)
/-- "Λ ∈ μ : η ∈ μ . ⊃_{η,y} . η ∪ ι‘y ∈ μ", for η of the order p + 1. -/
abbrev Her (p : Nat) (μ : Tm V (.fn1 (.fn1 .ind))) : BF V :=
  and (.app1 μ nul) (.all (a := .fn1 .ind) p fun η => allI fun y => imp (.app1 μ (.var p η)) (.app1 μ (adj (.var p η) y)))
/-- ρ ∈ Cls inductₘ, m = j + 1 (1925, p. 653): ρ belongs to every μ of order m to which Λ belongs, and with every η every η ∪ ι‘y. ρ may be
    of any order. The text does not give the order of η; here it is p + 1. -/
abbrev Induct (j p : Nat) (ρ : Tm V (.fn1 .ind)) : BF V := .all (a := .fn1 (.fn1 .ind)) j fun μ => imp (Her p (.var j μ))
    (.app1 (.var j μ) ρ)
/-- "Some class of the second order has the members of ρ": `(∃μ₂) . ρ = μ₂`. -/
abbrev Second (ρ : Tm V (.fn1 .ind)) : BF V := ex (a := .fn1 .ind) 1 fun μ => allI fun x => iff (.app1 ρ x) (.app1 (.var 1 μ) x)
/-- ✱89·17 (1925, p. 654), `γ ∈ Cls induct₃ . α ⊂ γ . ⊃ . α ∈ Cls induct₃`, for all γ of the order g + 1 and all α of the order i + 1, with
    j + 1 for Russell's 3. ✱89·16, from which he draws it, is `α ∼∈ Cls induct₃ . γ ∈ Cls induct₃ . ⊃ . ∃! α − γ`. -/
abbrev p89_17 (j p g i : Nat) : BF V := .all (a := .fn1 .ind) g fun γ => .all (a := .fn1 .ind) i fun α =>
  imp (and (Induct j p (.var g γ)) (allI fun x => imp (.app1 (.var i α) x) (.app1 (.var g γ) x))) (Induct j p (.var i α))

section
variable {M : Nat} {Γ : List STy}
theorem wr_ident (h : 1 < M) {x y : Plc Γ .ind} : Wr (V := V) M fun v => ident (x.get v) (y.get v) :=
  .all (a := .fn1 .ind) 0 h ((Wr.app1 .v0 (.plc (.s x))).imp (.app1 .v0 (.plc (.s y))))
theorem wr_nul (h : 1 < M) : Wr (V := V) M fun _ : TEnv V Γ => nul := .abs1 (φ := fun v => .neg (ident v.1 v.1))
    (wr_ident h (x := .z) (y := .z)).neg
theorem wr_adj (h : 1 < M) (η : Plc Γ (.fn1 .ind)) (y : Plc Γ .ind) : Wr (V := V) M fun v => adj (η.get v) (y.get v) :=
  .abs1 (φ := fun v => .or (.app1 (η.get v.2) v.1) (ident v.1 (y.get v.2)))
    ((Wr.app1 (.plc (.s η)) .v0).or (wr_ident h (x := .z) (y := .s y)))
theorem wr_her {p : Nat} (h : 1 < M) (hp : p + 1 < M) (μ : Plc Γ (.fn1 (.fn1 .ind))) : Wr (V := V) M fun v => Her p (μ.get v) :=
  (Wr.app1 (.plc μ) (wr_nul h)).and (.all (a := .fn1 .ind) p hp (.all (a := .ind) () (Nat.lt_of_succ_lt h)
    ((Wr.app1 (.plc (.s (.s μ))) .v1).imp (.app1 (.plc (.s (.s μ))) (wr_adj h (.s .z) .z)))))
theorem wr_second (h : 2 < M) : Wr (V := V) M fun v : TEnv V (.fn1 .ind :: Γ) => Second v.1 :=
  .ex (a := .fn1 .ind) 1 h (.all (a := .ind) () (Nat.lt_of_le_of_lt (Nat.zero_le _) h) ((Wr.app1 .v2 .v0).iff (.app1 .v1 .v0)))
end
theorem nul_iff (x : Tm V .ind) : BThm E A (iff (.app1 nul x) (.neg (ident x x))) :=
  .conv1 (φ := fun v : TEnv V [.ind] => .neg (ident v.1 v.1)) (wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .z)).neg () x
theorem adj_iff (η : Tm V (.fn1 .ind)) (y x : Tm V .ind) : BThm E A (iff (.app1 (adj η y) x) (.or (.app1 η x) (ident x y))) :=
  .conv1 (φ := fun v : TEnv V [.ind, .fn1 .ind, .ind] => .or (.app1 v.2.1 v.1) (ident v.1 v.2.2.1))
    ((Wr.app1 .v1 .v0).or (wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .s (.s .z)))) (η, y, ()) x
/-- A sign of the second order is a class of the second order. -/
theorem second_of (hC : ∀ {p}, Compr 0 p → BThm E A p) {ρ : Tm V (.fn1 .ind)} {Γ : List STy} {φ : TEnv V (.ind :: Γ) → BF V} (v : Env V Γ)
    (hφ : Wr 2 φ) (hv : v.le 2) (h : ∀ x, BThm E A (iff (.app1 ρ x) (φ (x, v.tm)))) : BThm E A (Second ρ) :=
  exS hC (k := 1) v (ψ := fun w : TEnv V [.fn1 .ind, .fn1 .ind] => allI fun x => iff (.app1 w.2.1 x) (.app1 w.1 x)) (ρ, ()) hφ hv
    (M := 1) (.all (a := .ind) () Nat.one_pos ((Wr.app1 .v2 .v0).iff (.app1 .v1 .v0)))
      (genT fun x => iffTrans (h x) (iffSymm (.conv1 hφ v.tm x)))
theorem second_adj (hC : ∀ {p}, Compr 0 p → BThm E A p) {η : Tm V (.fn1 .ind)} {y : V .ind ()} (k : BThm E A (Second η)) :
    BThm E A (Second (adj η (.var () y))) :=
  exE k fun μ => second_of (fun h => wk (hC h)) (φ := fun v : TEnv V [.ind, .fn1 .ind, .ind] => .or (.app1 v.2.1 v.1) (ident v.1 v.2.2.1))
    (⟨1, μ⟩, ⟨(), y⟩, ()) ((Wr.app1 .v1 .v0).or (wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .s (.s .z))))
      ⟨Nat.le_refl 2, Nat.zero_le _, trivial⟩
    fun x => iffTrans (adj_iff η (.var () y) x) (have e := allT (φ := fun x => iff (.app1 η x) (.app1 (.var 1 μ) x)) hyp x
      iffI (orE hyp (orL (iffL (wk (wk e)) hyp)) (orR hyp)) (orE hyp (orL (iffR (wk (wk e)) hyp)) (orR hyp)))
/-- ✱89·12: a class ρ of any order that is inductive of the order j + 1, 3 at least, has the members of a class of the second order. It
    follows from comprehension alone, whatever the order of η. No extensionality is used. -/
theorem p89_12 (hC : ∀ {p}, Compr 0 p → BThm E A p) {j : Nat} (hj : 2 ≤ j) (p : Nat) (ρ : Tm V (.fn1 .ind)) (h : BThm E A (Induct j p ρ)) :
    BThm E A (Second ρ) :=
  -- `Second` is a property of the order j + 1
  have hw : Wr (V := V) (j + 1 + 0) fun v : TEnv V [.fn1 .ind] => Second v.1 := wr_second (Nat.lt_succ_of_le hj)
  have hσ : BThm E A (imp (Her p (.abs1 fun o x => Second (.var o x))) (.app1 (.abs1 fun o x => Second (.var o x)) ρ)) :=
    putS hC (k := j) (φ := fun v : TEnv V [.fn1 .ind] => Second v.1) () (ψ := fun w : TEnv V [.fn1 (.fn1 .ind), .fn1 .ind] =>
      imp (Her p w.1) (.app1 w.1 w.2.1)) (ρ, ()) hw trivial (M := p + 2 + 1)
      ((wr_her (Nat.lt_succ_of_le (Nat.le_add_left 1 (p + 1))) (Nat.le_succ _) .z).imp (.app1 .v0 .v1)) h
  have e (η : Tm V (.fn1 .ind)) {A : BF V → Prop} := BThm.conv1 (E := E) (A := A) hw () η
  have hb : BThm E A (Her p (.abs1 fun o x => Second (.var o x))) :=
    andI (iffR (e nul) (second_of hC (φ := fun v : TEnv V [.ind] => .neg (ident v.1 v.1)) ()
        (wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .z)).neg trivial nul_iff))
      (.gen fun η => .gen fun y => impI (iffR (e (adj (.var p η) (.var () y))) (second_adj (fun h => wk (hC h)) (iffL (e (.var p η)) hyp))))
  iffL (e ρ) (.mp hb hσ)
/-- With extensionality, "=" may be that of ✱13·01: some class of the second order is identical with ρ. -/
theorem p89_12_idn (hE : E) (hC : ∀ {p}, Compr 0 p → BThm E A p) {j : Nat} (hj : 2 ≤ j) (p : Nat) (ρ : Tm V (.fn1 .ind))
    (h : BThm E A (Induct j p ρ)) : BThm E A (ex (a := .fn1 .ind) 1 fun μ => idn 0 ρ (.var 1 μ)) :=
  exE (p89_12 hC hj p ρ h) fun μ => exI μ (.gen fun H => .mp hyp (ext_ind hE ρ (.var 1 μ)
    (ψ := fun v : TEnv V [.fn1 .ind, .fn1 (.fn1 .ind)] => .app1 v.2.1 v.1) (M := 0) (.app1 .v1 .v0) (.var 0 H, ())))

/-! ## ✱13·101 for functions of individuals -/
/-- ✱13·101 for functions of individuals, and for relations between individuals. A theorem of every system that has comprehension and
    extensionality: "φ holds of x" is of the first order as a function of φ, so identical functions have the same values. -/
theorem leib_functions (hE : E) (hC : ∀ {p}, Compr 0 p → BThm E A p) {a : STy} (ha : a = .fn1 .ind ∨ a = .fn2 .ind .ind)
    {k : Nat} {p : BF V} (h : LeibAt a k p) : BThm E A p := by
  cases h with
  | @mk Γ Δ M s t v ψ w hs ht hv hψ =>
    cases ha with
    | inl ha =>
      subst ha
      exact impI (.mp (.gen fun y => idn_iff (fun h => wk (hC h)) hyp (φ := fun u : TEnv V [.fn1 .ind, .ind] => .app1 u.1 u.2.1)
        (.app1 .v0 .v1) (⟨(), y⟩, ()) ⟨Nat.zero_le _, trivial⟩) (ext_ind hE (s v.tm) (t v.tm) hψ w))
    | inr ha =>
      subst ha
      exact impI (.mp (.gen fun y => .gen fun z => idn_iff (fun h => wk (hC h)) hyp
        (φ := fun u : TEnv V [.fn2 .ind .ind, .ind, .ind] => .app2 u.1 u.2.1 u.2.2.1) (.app2 .v0 .v1 .v2) (⟨(), y⟩, ⟨(), z⟩, ())
        ⟨Nat.zero_le _, Nat.zero_le _, trivial⟩) (ext_ind2 hE (s v.tm) (t v.tm) hψ w))

/-! ## κ and p‘κ -/
/-- κ = α̂(R̆“α ⊂ α . x ∈ α) (1925, p. xl). For R of the first order it is a class of classes of the first order. -/
abbrev kap (R : Tm V (.fn2 .ind .ind)) (x : Tm V .ind) : Tm V (.fn1 (.fn1 .ind)) :=
  .abs1 fun o α => and (Closed R fun z => .app1 (.var o α) z) (.app1 (.var o α) x)
/-- p‘κ, the members of κ being taken of the order k + 1. -/
abbrev pkap (k : Nat) (κ : Tm V (.fn1 (.fn1 .ind))) : Tm V (.fn1 .ind) :=
  .abs1 fun o y => .all (a := .fn1 .ind) k fun α => imp (.app1 κ (.var k α)) (.app1 (.var k α) (.var o y))
theorem wr_kap {M : Nat} (h : 0 < M) {Γ : List STy} (R : Plc Γ (.fn2 .ind .ind)) (x : Plc Γ .ind) :
    Wr (V := V) M fun v => kap (R.get v) (x.get v) :=
  .abs1 (φ := fun v => and (Closed (R.get v.2) fun z => .app1 v.1 z) (.app1 v.1 (x.get v.2)))
    ((Wr.all (a := .ind) () h (.all (a := .ind) () h (((Wr.app1 (.plc (.s (.s .z))) .v1).and (.app2 (.plc (.s (.s (.s R)))) .v1 .v0)).imp
      (.app1 (.plc (.s (.s .z))) .v0)))).and (.app1 .v0 (.plc (.s x))))
theorem kap_iff (R : Tm V (.fn2 .ind .ind)) (x : Tm V .ind) (α : Tm V (.fn1 .ind)) :
    BThm E A (iff (.app1 (kap R x) α) (and (Closed R fun z => .app1 α z) (.app1 α x))) :=
  .conv1 (φ := fun v : TEnv V [.fn1 .ind, .fn2 .ind .ind, .ind] => and (Closed v.2.1 fun z => .app1 v.1 z) (.app1 v.1 v.2.2.1)) (M := 1)
    ((Wr.all (a := .ind) () Nat.one_pos
      (.all (a := .ind) () Nat.one_pos (((Wr.app1 (.plc (.s (.s .z))) .v1).and (.app2 (.plc (.s (.s (.s .z)))) .v1 .v0)).imp
      (.app1 (.plc (.s (.s .z))) .v0)))).and (.app1 .v0 .v2)) (R, x, ()) α
/-- `p‘κ ∈ κ`, the example from which Gödel took the grammar (Linsky, p. 159). p‘κ is of the order next above that of the members of κ over
    which it is taken. That it is a κ is a formula of this grammar, and it follows from ✱1, ✱10 and the law of signs. -/
theorem p_kappa_mem (k : Nat) (R : Tm V (.fn2 .ind .ind)) (x : Tm V .ind) : BThm E A (.app1 (kap R x) (pkap k (kap R x))) :=
  have hp : Wr (V := V) (k + 2) fun v : TEnv V [.ind, .fn1 (.fn1 .ind)] =>
      .all (a := .fn1 .ind) k fun α => imp (.app1 v.2.1 (.var k α)) (.app1 (.var k α) v.1) :=
    .all (a := .fn1 .ind) k (Nat.lt_succ_self _) ((Wr.app1 .v2 .v0).imp (.app1 .v0 .v1))
  have e (y : Tm V .ind) {A : BF V → Prop} := BThm.conv1 (E := E) (A := A) hp (kap R x, ()) y
  iffR (kap_iff R x _) (andI
    (closedI fun z w => iffR (e w) (.gen fun α => impI
      (closedE (ψ := fun z => .app1 (.var k α) z) (andL (iffL (kap_iff R x (.var k α)) hyp))
      (.mp hyp (allE (φ := fun α => imp (.app1 (kap R x) (.var k α)) (.app1 (.var k α) z)) (iffL (e z) (andL (wk hyp))) α))
        (andR (wk hyp)))))
    (iffR (e x) (.gen fun α => impI (andR (iffL (kap_iff R x (.var k α)) hyp)))))
end AppendixB
end PM

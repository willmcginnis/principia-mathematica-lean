import PM.WithoutRed.Induction.Predicative
/-!
  No formula has both of two things that PM proves of R∗, if the second is asked for the properties of every order.

  The two are these. If x belongs to the field of R, then xR∗x; and if xR∗z and zRw, then xR∗w (half of ✱90·12, and ✱90·16). And if xR∗y,
  then y has every property that x has and that is closed under R (✱90·112). The main theorem, `no_definition`, says of the systems of the
  kind `Below g N` that no formula T(R, x, y) that can be written out has both. It asks less of T than PM proves of R∗, and is the
  stronger for it: both are asked for one-one relations between individuals only, and the first only for x in the field (`Steps`,
  `Induct`). Let T be written out in variables of order N at most. If the first is a theorem for T, then the second is not, for the
  properties of any one order above N, and not even for those of the form `(∃φ) . F!(φ!û, z)` with φ! predicative (`InductP`).

  R∗ₖ is such a formula, with N = k (`anc_written`, `anc_steps`). So is R∗ₖ with the two forms of p. 56 alone for its properties
  (`ancP_written`, `ancP_steps`), and so in that case too what is reached by the properties of order k need not be reached by those of a
  higher order (`not_reachP`).

  `NoOrderEnough Sf` says all this of a system together with PM's ✱89·29, ✱89·33 and ✱89·34, and `no_order_enough` proves it of every
  system that is of the kind `Below g N` for each N (PM/WithoutRed/Induction/Formulas.lean). `sysOrders` and `sysOwn` are such systems
  (`orders_not_89`, `own_not_89`), and so are those of PM/WithoutRed/Induction/Page55.lean. In all of them ✱13·101 for functions of every
  order and extensionality are added (`Ext`). `no_formula` has the main theorem in one sentence. It is about one formula for the
  properties of every order. A formula that changes with the order is not excluded: R∗ₖ has both for the properties of order k.

  Myhill's paper of 1974 is called "The Undefinability of the Set of Natural Numbers in the Ramified Principia". We have not read it, and
  do not know whether it has a theorem of this form for the numbers. PM/WithoutRed/Induction/Refuted.lean says what Linsky (2011)
  reports of it.
-/
namespace PM
namespace WithoutRed
open QF

section
variable {V : Ty → Type}
/-- Places for R, x and y. -/
abbrev RXY : List Ty := [Ty.pred2 .ind .ind, .ind, .ind]
/-- T(R, x, y) is written out in variables of order N at most. Parts without R, x and y may be of any order. -/
abbrev Out3 (g : Bool) (N : Nat) (T : V (Ty.pred2 .ind .ind) → V .ind → V .ind → QF V) : Prop :=
  Wide g N (N + 1) (Γ := RXY) fun v => T v.1 v.2.1 v.2.2.1
/-- The implication from left to right in ✱90·12, and closure under R (✱90·16) for x in the field, asked of T for one-one R:
    `x ∈ C‘R . ⊃ : xTx : xTz . zRw . ⊃_{z,w} . xTw`. PM proves more of R∗: ✱90·12 is an equivalence, ✱90·16 has no condition on x, and
    both are for every R. -/
abbrev Steps (T : V (Ty.pred2 .ind .ind) → V .ind → V .ind → QF V) : QF V :=
  .all (τ := Ty.pred2 .ind .ind) fun R => .all fun x =>
    imp (QF.and (oneMany R) (manyOne R)) (imp (fld R x) (QF.and (T R x x) (Closed R (T R x))))
/-- ✱90·112 asked of T, for one-one R and for the properties μ of order i + 1:
    `xTy . ⊃ :. μz . zRw . ⊃_{z,w} . μw : μx : ⊃_μ . μy`. -/
abbrev Induct (T : V (Ty.pred2 .ind .ind) → V .ind → V .ind → QF V) (i : Nat) : QF V :=
  .all (τ := Ty.pred2 .ind .ind) fun R => .all fun x => .all fun y =>
    imp (QF.and (oneMany R) (manyOne R)) (imp (T R x y) (.all (τ := .fn1 .ind i) fun μ => Here R (fun z => .app1 μ z) x y))
/-- The same for the properties `(∃φ) . F!(φ!û, z)`, φ! predicative and of order i; they are of order i + 1 too. -/
abbrev InductP (T : V (Ty.pred2 .ind .ind) → V .ind → V .ind → QF V) (i : Nat) : QF V :=
  .all (τ := Ty.pred2 .ind .ind) fun R => .all fun x => .all fun y =>
    imp (QF.and (oneMany R) (manyOne R)) (imp (T R x y) (.all (τ := Ty.pred2 (PT i) .ind) fun F => Here R (exP i F) x y))
/-- What is reached by the properties of the two forms of p. 56 with φ! of order i is reached by those with φ! of order i', for a
    one-one R. -/
abbrev reachP (i i' : Nat) : QF V := .all (τ := Ty.pred2 .ind .ind) fun R => .all fun x => .all fun y =>
  imp (QF.and (oneMany R) (manyOne R)) (imp (ancP i R x y) (ancP i' R x y))
end

/-! ## The main theorem -/
section
variable {g : Bool} {N : Nat}
/-- Let T be written out in variables of order N at most. If it is true in the structure that what T reaches contains x and is closed
    under R, then T reaches the last members from the first: induction by the classes of order N holds at T, as T has the values of one. -/
theorem T_reaches (hN : 0 < N) (T : denC g N (Ty.pred2 .ind .ind) → denC g N .ind → denC g N .ind → QF (denC g N))
    (hT : Out3 g N T)
    (h : ((chains g N).eval (Steps T)).Valid) : ((chains g N).eval (T (next hN) (first g N) (lastD g N))).Valid := by
  cases N with
  | zero => exact (Nat.lt_irrefl 0 hN).elim
  | succ n =>
    have hw : Wide g (n + 1) (n + 1 + 1) (Γ := [.ind]) fun v => T (next hN) (first g (n + 1)) v.1 :=
      hT.put (Δ := [.ind]) (fun | _, .z => .con (next hN) | _, .s .z => .con (first g (n + 1)) | _, .s (.s .z) => .plc .z)
    have ind := chains_sound (below_one g (n + 1)) (anc_rep (a := .ind) n (next hN) (first g (n + 1)) (lastD g (n + 1))
      (T (next hN) (first g (n + 1))) (.compr1 rfl _ ⟨⟨_, _, _, hw⟩, fun _ => hw⟩))
    have r := reached (g := g) (Nat.lt_succ_self n) hN
    have st := FV.valid_mp (fun s => ((chains g (n + 1)).and_elim (r s)).1)
      (FV.valid_mp (next_oneOne (g := g) hN) fun s => h s (next hN) (first g (n + 1)))
    exact FV.valid_mp (fun s => have ⟨h1, h2⟩ := (chains g (n + 1)).and_elim (st s); (chains g (n + 1)).and_intro h2 h1)
      (FV.valid_mp r ind)

section
variable {i : Nat} (hN : 0 < N) (hi : N ≤ i) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, Below g N (Sf V))
  (T : ∀ V : Ty → Type, V (Ty.pred2 .ind .ind) → V .ind → V .ind → QF V)
  (hT : ∀ V, Out3 g N (T V)) (h : ∀ V, QThmWith (Sf V) Ext (Steps (T V)))
include hN hi hS hT h
/-- The main theorem. Let S be a system of the kind `Below g N`, N > 0, with ✱13·101 for functions of every order and extensionality
    added, and T(R, x, y) any formula written out in variables of order N at most. Suppose it is a theorem that what T reaches from x
    contains x and is closed under R. Then induction by T is not a theorem for the properties of order i + 1, whatever i ≥ N is. All this
    is about one-one relations between individuals. -/
theorem no_definition : ¬ ∀ V, QThmWith (Sf V) Ext (Induct (T V) i) := fun k =>
  have k := FV.valid_mp (T_reaches hN _ (hT (denC g N)) (ext_sound (hS _) (h _)))
    (FV.valid_mp (next_oneOne hN) fun s => ext_sound (hS _) (k (denC g N)) s (next hN) (first g N) (lastD g N))
  here_false (ψ := fun z => .app1 (bnd hi) z) (fun z => FV.Eqv.of_eq (ap_bnd hi z)) hN (k every (bnd hi))
/-- Nor is it one for the properties `(∃φ) . F!(φ!û, z)`, φ! predicative and of order i. -/
theorem no_definitionP : ¬ ∀ V, QThmWith (Sf V) Ext (InductP (T V) i) := fun k =>
  have k := FV.valid_mp (T_reaches hN _ (hT (denC g N)) (ext_sound (hS _) (h _)))
    (FV.valid_mp (next_oneOne hN) fun s => ext_sound (hS _) (k (denC g N)) s (next hN) (first g N) (lastD g N))
  not_hereP hi hN (k every)
end
end

/-! ## R∗ₖ is one of these formulas -/
section
variable {V : Ty → Type} {S : Sys V} {g : Bool} {N M : Nat} {Γ : List Ty} {a : Ty}
/-- `xRu` and `uRx`, u a further variable, R and x as before. -/
theorem app2_under (hR : (Ty.pred2 a a).ord ≤ N) (R : Arg V Γ (Ty.pred2 a a)) (x : Arg V Γ a) :
    Wide g N M (Γ := a :: Γ) (fun v => .app2 (R.get v.2) (x.get v.2) v.1) ∧
      Wide g N M (Γ := a :: Γ) fun v => .app2 (R.get v.2) v.1 (x.get v.2) :=
  ⟨.congr (fun v => congr (congr (congrArg QF.app2 (shift_get v.1 v.2 R).symm) (shift_get v.1 v.2 x).symm) rfl)
      (.app2 (shift R) (shift x) (.plc .z) hR),
   .congr (fun v => congr (congr (congrArg QF.app2 (shift_get v.1 v.2 R).symm) rfl) (shift_get v.1 v.2 x).symm)
      (.app2 (shift R) (.plc .z) (shift x) hR)⟩
theorem fld_written (ha : a.ord < M) (hR : (Ty.pred2 a a).ord ≤ N) (R : Arg V Γ (Ty.pred2 a a)) (x : Arg V Γ a) :
    Wide g N M fun v => fld (R.get v) (x.get v) :=
  .ex (φ := fun v => .or (.app2 (R.get v.2) (x.get v.2) v.1) (.app2 (R.get v.2) v.1 (x.get v.2))) ha
    ((app2_under hR R x).1.or (app2_under hR R x).2)
/-- Induction from x to y for a property that is written out is written out. -/
theorem here_written (ha : a.ord < M) (hR : (Ty.pred2 a a).ord ≤ N) (R : Arg V Γ (Ty.pred2 a a)) {ψ : Env V (a :: Γ) → QF V}
    (h : Wide g N M ψ) (x y : Arg V Γ a) : Wide g N M fun v => Here (R.get v) (fun z => ψ (z, v)) (x.get v) (y.get v) :=
  have at' {Δ : List Ty} (σ : Put V Γ Δ) (k : Env V Δ → Env V Γ) (e : ∀ v, putEnv σ v = k v) (z : Arg V Δ a) :
      Wide g N M fun v => ψ (z.get v, k v) :=
    .congr (fun v => congrArg (fun w => ψ (z.get v, w)) (e v).symm) (h.put fun | _, .z => z | τ, .s i => σ τ i)
  have in2 (z : Arg V (a :: a :: Γ) a) : Wide g N M fun v => ψ (z.get v, v.2.2) :=
    at' (fun _ i => .plc (.s (.s i))) (fun v => v.2.2) (fun _ => putEnv_eq _ _ fun _ _ => rfl) z
  have rw : Wide g N M (Γ := a :: a :: Γ) fun v => .app2 (R.get v.2.2) v.2.1 v.1 :=
    .congr (fun v => congrArg (fun q => QF.app2 q v.2.1 v.1) ((shift_get v.1 v.2 (shift R)).trans (shift_get v.2.1 v.2.2 R)).symm)
      (.app2 (shift (shift R)) (.plc (.s .z)) (.plc .z) hR)
  have cl : Wide g N M fun v => Closed (R.get v) fun z => ψ (z, v) :=
    .all (φ := fun v => .all fun w => imp (QF.and (ψ v) (.app2 (R.get v.2) v.1 w)) (ψ (w, v.2))) ha
      (.all (φ := fun v => imp (QF.and (ψ v.2) (.app2 (R.get v.2.2) v.2.1 v.1)) (ψ (v.1, v.2.2))) ha
        (((in2 (.plc (.s .z))).and rw).imp (in2 (.plc .z))))
  have pt (t : Arg V Γ a) : Wide g N M fun v => ψ (t.get v, v) :=
    at' (fun _ i => .plc i) (fun v => v) (fun _ => putEnv_eq _ _ fun _ _ => rfl) t
  (cl.and (pt x)).imp (pt y)
/-- xR∗ₖy is written out in variables of order k at most, k = j + 1. -/
theorem anc_written (j : Nat) : Out3 (V := V) g (j + 1) (anc j) :=
  have o1 : (Ty.fn1 .ind j).ord ≤ j + 1 := ord_mu (Nat.lt_succ_self j)
  have o2 : (Ty.pred2 .ind .ind).ord ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
  have z0 : (Ty.ind).ord < j + 2 := Nat.succ_pos _
  .and (fld_written z0 o2 (.plc .z) (.plc (.s .z)))
    (.all (φ := fun v : Env V (.fn1 .ind j :: RXY) => Here v.2.1 (fun z => .app1 v.1 z) v.2.2.1 v.2.2.2.1) (Nat.lt_succ_of_le o1)
      (here_written (Γ := .fn1 .ind j :: RXY) (ψ := fun v => .app1 v.2.1 v.1) z0 o2 (.plc (.s .z)) (.app1 (.plc (.s .z)) (.plc .z) o1)
        (.plc (.s (.s .z))) (.plc (.s (.s (.s .z))))))
/-- So is xR∗ₖy with predicative apparent variables only, k = i + 1. -/
theorem ancP_written (i : Nat) : Out3 (V := V) g (i + 1) (ancP i) :=
  have o1 : (Ty.pred2 (PT i) .ind).ord ≤ i + 1 := Nat.succ_le_succ (max_le' (Nat.le_of_eq (pt_ord i)) (Nat.zero_le i))
  have o2 : (Ty.pred2 .ind .ind).ord ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
  have o3 : (PT i).ord < i + 2 := Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_of_eq (pt_ord i)))
  have z0 : (Ty.ind).ord < i + 2 := Nat.succ_pos _
  let Γ : List Ty := Ty.pred2 (PT i) .ind :: RXY
  have f : Wide g (i + 1) (i + 2) (Γ := PT i :: .ind :: Γ) fun v => .app2 (V := V) v.2.2.1 v.1 v.2.1 :=
    .app2 (.plc (.s (.s .z))) (.plc .z) (.plc (.s .z)) o1
  .and (fld_written z0 o2 (.plc .z) (.plc (.s .z)))
    (.all (φ := fun v : Env V Γ => QF.and (Here v.2.1 (exP i v.1) v.2.2.1 v.2.2.2.1) (Here v.2.1 (allP i v.1) v.2.2.1 v.2.2.2.1))
      (Nat.lt_succ_of_le o1)
      (.and
        (here_written (Γ := Γ) (ψ := fun v => exP i v.2.1 v.1) z0 o2 (.plc (.s .z)) (.ex o3 f)
          (.plc (.s (.s .z))) (.plc (.s (.s (.s .z)))))
        (here_written (Γ := Γ) (ψ := fun v => allP i v.2.1 v.1) z0 o2 (.plc (.s .z)) (.all o3 f)
          (.plc (.s (.s .z))) (.plc (.s (.s (.s .z)))))))
/-- What R∗ₖ reaches from a member x of the field contains x and is closed under R (half of ✱90·12, ✱90·16), without the axiom. -/
theorem anc_steps (j : Nat) : QThm S (Steps (anc j)) := q10_11 fun R => q10_11 fun x =>
  underE _ (qcomp (anc_self j R x) (underE _ (q11_11 fun z w => anc_step j R x z w)))
theorem ancP_steps (i : Nat) : QThm S (Steps (ancP i)) := q10_11 fun R => q10_11 fun x =>
  underE _ (qcomp (qcomp (idE _) (q10_11_21 fun _ => qcomp (underE _ (QL.t3_27 _ _)) (underE _ (QL.t3_27 _ _))))
    (underE _ (q11_11 fun z w => qcomp (fstE (QL.t3_26 _ _)) (q10_11_21 fun F =>
      have h : QThm S (imp (QF.and (ancP i R x z) (.app2 R z w)) (QF.and (Here R (exP i F) x z) (Here R (allP i F) x z))) :=
        fstE (sndE (q10_1 (fun F => QF.and (Here R (exP i F) x z) (Here R (allP i F) x z)) F))
      qcomp (qsyl (qcomp (qsyl h (QL.t3_26 _ _)) (QL.t3_27 _ _)) (here_step R _ x z w))
        (qsyl (qcomp (qsyl h (QL.t3_27 _ _)) (QL.t3_27 _ _)) (here_step R _ x z w))))))
end

/-! ## The equation R∗ₖ = R∗ₖ -/
section
variable {g : Bool} {N : Nat} {a b : Ty}
/-- For ψ written out in variables of order N at most, `x̂ŷψ(x, y) = x̂ŷψ(x, y)` as ✱21·01 defines it is true in the structure, though it
    need not be a theorem without ✱12·11 (✱21·2). -/
theorem relEq_self_true (hN : (Ty.pred2 a b).ord ≤ N) {ψ : denC g N a → denC g N b → QF (denC g N)}
    (h : Wide g N (N + 1) (Γ := [a, b]) fun v => ψ v.1 v.2.1) : ((chains g N).eval (relEq ψ ψ)).Valid := by
  refine fun s => FV.reg _ fun t ht hn => ?_
  refine tr_wide h t fun r hr ⟨b, l⟩ => ?_
  have ⟨f, m⟩ := table2 (g := g) hN fun n x y => b n (x, y, ())
  have q : ((chains g N).eval (fiff2 (fun x y => .app2 f x y) ψ)).val r :=
    fun x y => (chains g N).iff_intro (((l (x, y, ())).trans (m x y).symm.at).symm)
  refine hn r hr fun u hu k => k f u (infConds.refl u) ((chains g N).and_intro (FV.mono _ hu q) fun u' hu' k' => ?_)
  exact k' f u' (infConds.refl u') ((chains g N).and_intro (FV.mono _ (infConds.trans hu hu') q)
    ((chainsEq g N).ident_iff.mpr (EqS.refl f u')))
/-- So `R∗ₖ = R∗ₖ` is true in the structure in which `R∗₍ₖ₊ₘ₎ = R∗ₖ` is not (N = k = j + 1): that ✱89·33 is not a theorem does not come from
    ✱21·2. -/
theorem same_true (j : Nat) (R : denC g (j + 1) (Ty.pred2 .ind .ind)) :
    ((chains g (j + 1)).eval (relEq (anc (a := .ind) j R) (anc (a := .ind) j R))).Valid :=
  relEq_self_true (Nat.succ_le_succ (Nat.zero_le j)) (ψ := anc (a := .ind) j R)
    ((anc_written j).put (Δ := [.ind, .ind]) fun | _, .z => .con R | _, .s .z => .plc .z | _, .s (.s .z) => .plc (.s .z))
end

/-! ## No order is enough -/
/-- With the properties of the two forms of p. 56 alone, whose apparent function variables are predicative: for k < m, "what is reached by
    those of order k is reached by those of order m" is not a theorem, not even of one-one relations; k = i + 1 and m = i' + 1. -/
theorem not_reachP {g : Bool} {i i' : Nat} (h : i < i') (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, Below g (i + 1) (Sf V)) :
    ¬ ∀ V, QThmWith (Sf V) Ext (reachP i i') := fun k =>
  no_definitionP (Nat.succ_pos i) h Sf hS (fun _ => ancP i) (fun _ => ancP_written i) (fun _ => .base (ancP_steps i)) fun V =>
    .mp (k V) (.base (q10_11_27 fun R => q10_11_27 fun x => q10_11_27 fun y => QThm.mp (QThm.mp
      (qsyl (QL.t3_27 (fld R x) _) (q10_11_27 fun F => QL.t3_26 (Here R (exP i' F) x y) (Here R (allP i' F) x y)))
        (QL.t2_05 (ancP i R x y) _ _)) (QL.t2_05 _ _ _)))
/-- In the system S, with ✱13·101 for functions of every order and with extensionality, no order of classes is enough for mathematical
    induction, for relations between individuals. -/
structure NoOrderEnough (Sf : (V : Ty → Type) → Sys V) : Prop where
  /-- PM's ✱89·29, ✱89·33 and ✱89·34 are not theorems, whatever number stands for 3 and for 5, and whatever m > 0 is. PM's are
      `p89_29 2 m`, `p89_33 4 m` and `p89_34 4 (4 + m)`. -/
  s89_29 : ∀ j m, 0 < m → ¬ ∀ V, QThmWith (Sf V) Ext (p89_29 j m)
  s89_33 : ∀ j m, 0 < m → ¬ ∀ V, QThmWith (Sf V) Ext (p89_33 j m)
  s89_34 : ∀ j m, 0 < m → ¬ ∀ V, QThmWith (Sf V) Ext (p89_34 j (j + m))
  /-- Nor are the first two if the equation is read as "is reached by the one if and only if by the other". -/
  s89_29' : ∀ j m, 0 < m → ¬ ∀ V, QThmWith (Sf V) Ext (p89_29' j m)
  s89_33' : ∀ j m, 0 < m → ¬ ∀ V, QThmWith (Sf V) Ext (p89_33' j m)
  /-- Nor is it one, for the properties of the two forms of p. 56 alone, that a higher order reaches as much. -/
  predicative : ∀ j m, 0 < m → ¬ ∀ V, QThmWith (Sf V) Ext (reachP j (j + m))
  /-- And no other formula T(R, x, y) does better. If T is written out in variables of order N at most, and it is a theorem that what T
      reaches contains x and is closed under R, then induction by T is not a theorem for the properties of an order above N. -/
  definition : ∀ N, 0 < N → ∀ T : ∀ V : Ty → Type, V (Ty.pred2 .ind .ind) → V .ind → V .ind → QF V, (∀ V, Out3 false N (T V)) →
    (∀ V, QThmWith (Sf V) Ext (Steps (T V))) → ∀ i, N ≤ i →
      (¬ ∀ V, QThmWith (Sf V) Ext (Induct (T V) i)) ∧ ¬ ∀ V, QThmWith (Sf V) Ext (InductP (T V) i)
/-- That is so in every system that is of the kind `Below g N` for each N. -/
theorem no_order_enough {g : Bool} (Sf : (V : Ty → Type) → Sys V) (hS : ∀ N V, Below g N (Sf V)) : NoOrderEnough Sf :=
  have l {j m : Nat} (h : 0 < m) : j + 1 ≤ j + m := Nat.add_le_add_left h j
  { s89_29 := fun j _ h => not_89_29 (Nat.lt_succ_self j) (l h) Sf (hS _)
    s89_33 := fun j _ h => not_89_33 (Nat.lt_succ_self j) (l h) Sf (hS _)
    s89_34 := fun j _ h => not_89_34 (Nat.lt_succ_self j) (l h) Sf (hS _)
    s89_29' := fun j _ h => not_89_29' (Nat.lt_succ_self j) (l h) Sf (hS _)
    s89_33' := fun j _ h => not_89_33' (Nat.lt_succ_self j) (l h) Sf (hS _)
    predicative := fun _ _ h => not_reachP (l h) Sf (hS _)
    definition := fun _ hN T hT h _ hi =>
      ⟨no_definition hN hi Sf (hS _) T (fun V => (hT V).any) h, no_definitionP hN hi Sf (hS _) T (fun V => (hT V).any) h⟩ }
/-- In short: in such a system no single formula T(R, x, y), written out with R, x and y for its only places, has both as theorems: the
    implication from left to right in ✱90·12 together with closure under R for x in the field, and induction for the properties of every
    order. So it is already for one-one relations between individuals. -/
theorem no_formula {Sf : (V : Ty → Type) → Sys V} (h : NoOrderEnough Sf) {N M : Nat}
    (T : ∀ V : Ty → Type, V (Ty.pred2 .ind .ind) → V .ind → V .ind → QF V) (hT : ∀ V, Wr N M (Γ := RXY) fun v => T V v.1 v.2.1 v.2.2.1) :
    ¬ ((∀ V, QThmWith (Sf V) Ext (Steps (T V))) ∧ ∀ i V, QThmWith (Sf V) Ext (Induct (T V) i)) := fun ⟨k1, k2⟩ =>
  (h.definition (N + M + 1) (Nat.succ_pos _) T
    (fun V => ((hT V).mono (Nat.le_succ_of_le (Nat.le_add_right N M)) (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_add_left M N)))).wide)
    k1 _ (Nat.le_refl _)).1 (k2 _)
/-- So in the system with comprehension at every order for the formulas written out, and without ✱12·1 and ✱12·11; also with apparent
    variables of the type's own order admitted (`sysOwn`). -/
theorem orders_not_89 : NoOrderEnough fun V => sysOrders (V := V) := no_order_enough _ fun N _ => below_sys N
theorem own_not_89 : NoOrderEnough fun V => sysOwn (V := V) := no_order_enough _ fun N _ => below_own N
end WithoutRed
end PM

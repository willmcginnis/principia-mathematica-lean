import PM.WithoutRed.OneStep.Similar
/-!
  How far the relative products `LU` and `LB` go (PM/WithoutRed/OneStep/Statement.lean), and where they stop.

  `ind112 i` is ✱90·112, `xR∗y : φz . zRw . ⊃_{z,w} . φw : φx : ⊃ . φy`, for relations R between individuals and all functions φ of
  individuals of order i + 1, R∗ being defined with predicative classes. For predicative φ it is a theorem without any supposition
  (`ind112_zero`). With comprehension by orders `LU` gives it for φ of order 2 (`lu_ind112`), and `LU` and `LB` together, if φ respects
  identity, for φ of order 3 (`lu_lb_ind112`).

  They give it no further. `sysGap N` (PM/WithoutRed/Induction/Formulas.lean) has comprehension by orders, so all that is granted by p. 57 and
  by p. 56. `sysGap 2` has `LU` as a theorem (`gap_lAt`) and not ✱90·112 for φ of order 3 (`lu_not_ind112`). `sysGap 3` has `LU` and
  `LB`, and besides the sum of a class of relations between relations (`RB₀`) and the similarity of classes of individuals (`GU`, which needs
  no axiom if one goes by orders: PM/WithoutRed/OneStep/Similar.lean) as predicative functions, and not ✱90·112 for φ of order 4
  (`four_not_ind112`). So `LU` and `LB` do not give ✱12·1 for the functions of order 4 either (`four_not_red1`). This holds with ✱13·101 for
  functions of every order and extensionality added (`Ext`, PM/WithoutRed/Induction/Extensional.lean). The axiom of infinity is not granted.

  Nothing is claimed here for a wider comprehension than that of `Below g N`, nor for a wider notion of type
  (PM/WithoutRed/Induction/Refuted.lean says what these systems are).
-/
namespace PM
namespace WithoutRed
open QF
section statements
variable {V : Ty → Type}
/-- ✱90·112 for all φ of order i + 1, with R bound -/
abbrev ind112 (i : Nat) : QF V := .all (τ := Rl .ind) fun R => .all (τ := .fn1 .ind i) fun φ => .all fun x => .all fun y =>
  imp (anc 0 R x y) (Here R (fun z => .app1 φ z) x y)
/-- ✱12·1 for all functions of a member of a whose order is k above the lowest -/
abbrev red1For (a : Ty) (k : Nat) : QF V := .all (τ := .fn1 a k) fun φ => ex fun f : V (Ty.pred1 a) => fiff (fun x => .app1 φ x) fun x => .app1 f x
/-- For every predicative class λ of relations some predicative relation agrees with its sum ṡ‘λ (✱41·02): `(∃M) . M ∈ λ . xMy`. -/
abbrev sumAt (a b : Ty) : QF V := .all fun l : V (Ty.pred1 (Ty.pred2 a b)) => red2At fun (x : V a) (y : V b) => ex fun M => QF.and (.app1 l M)
    (.app2 M x y)
/-- `sumAt` for relations between relations of individuals -/
abbrev RB₀ : QF V := sumAt (Rl .ind) (Rl .ind)
end statements

variable {V : Ty → Type} {S : Sys V} {a b c : Ty} {N : Nat}
/-! ## What `sysGap N` has -/
theorem gap_two (ψ : V a → V b → QF V) (h : Wr N (N + 1) (Γ := [a, b]) fun v => ψ v.1 v.2.1) : QThm (sysGap N) (red2At ψ) :=
  .compr2 rfl _ ⟨⟨false, N, N + 1, h.wide⟩, fun _ => h.wide⟩
theorem gap_prod (h1 : (Ty.pred2 a c).ord ≤ N) (h2 : (Ty.pred2 c b).ord ≤ N) : QThm (sysGap (V := V) N) (prodAt a c b) :=
  q10_11 fun P => q10_11 fun Q => gap_two _ (relProd_wr P Q h1 h2
    (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_trans (le_max_right' _ _) (Nat.le_succ _)) h1)))
/-- `LAt a` is a theorem of `sysGap N` if the order of a is N − 2 at most. -/
theorem gap_lAt (h : a.ord + 2 ≤ N) : QThm (sysGap (V := V) N) (LAt a) :=
  gap_prod (Nat.le_trans (Nat.le_of_eq mix_ord) h) (Nat.le_trans (Nat.le_of_eq ((congrArg (· + 1) (max_swap _ _)).trans mix_ord)) h)
theorem gap_sum (h : (Ty.pred1 (Ty.pred2 a b)).ord ≤ N) : QThm (sysGap (V := V) N) (sumAt a b) :=
  have h' : (Ty.pred2 a b).ord ≤ N := Nat.le_trans (Nat.le_succ _) h
  q10_11 fun l => gap_two _ (.ex (Nat.lt_succ_of_le h') (.and (.app1 (.con l) (.plc .z) h) (.app2 (.plc .z) (.plc (.s .z)) (.plc (.s (.s .z))) h')))
/-! ## Induction for functions of higher order: how far it goes -/
/-- For predicative φ ✱90·112 needs nothing. -/
theorem ind112_zero : QThm S (ind112 0) := q10_11 fun R => q10_11 fun φ => q10_11 fun x => q10_11 fun y => anc_same 0 R x y φ
/-- It follows from ✱12·1 for the functions of the order of φ. -/
theorem ind112_of_red1 (i : Nat) : QThm S (imp (red1For .ind i) (ind112 i)) :=
  Under.one fun h => .all fun R => .all fun φ => .all fun x => .all fun y => .mp (.lift (anc_rep_imp 0 R x y _)) (h.at_ φ)
theorem ord_ge (a : Ty) (k : Nat) : a.ord < (Ty.fn1 a k).ord := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
/-- With comprehension by orders `LAt a` gives ✱12·1 for the functions whose order is one above the lowest. -/
theorem lAt_red1 (hS : Orders S) (a : Ty) : QThm S (imp (LAt a) (red1For a 1)) :=
  have o : (Ty.fn1 a 1).ord ≤ (Ty.pred2 a (Rl a)).ord := Nat.le_of_eq mix_ord.symm
  have o' : (Rl a).ord ≤ (Ty.pred2 a (Rl a)).ord := by rw [mix_ord, rl_ord]; exact Nat.le_succ _
  Under.one fun l => .all fun F => Under.mp (.lift (one_given (hS.presupposes _) (fun x => .app1 F x)
    (.compr2 hS.compr _ (hS.two (j := 0) _ (.iff (.app2 (.plc (.s .z)) (.plc .z) (.plc .z) o') (.app1 (.con F) (.plc .z) o)))))) l
/-- `LU` gives ✱90·112 for φ of order 2. -/
theorem lu_ind112 (hS : Orders S) : QThm S (imp LU (ind112 1)) := qsyl (lAt_red1 hS .ind) (ind112_of_red1 1)
/-- φ respects identity (✱13·101 at φ) -/
abbrev respects {k : Nat} (φ : V (.fn1 a k)) : QF V := .all fun x => .all fun y => imp (ident x y) (imp (.app1 φ x) (.app1 φ y))
/-- `LAt a` and `LAt (Rl a)` give ✱12·1 for the functions whose order is two above the lowest and which respect identity: φ is first put as
    a class of relations, "every x with xDx has φ", which `LAt (Rl a)` lowers, and then φx is "some such D has x". -/
theorem lAt_two_red1 (hS : Orders S) (φ : V (.fn1 a 2)) :
    QThm S (imp (LAt a) (imp (LAt (Rl a)) (imp (respects φ) (ex fun f : V (Ty.pred1 a) => fiff (fun x => .app1 φ x) fun x => .app1 f x)))) :=
  have h3 := hS.presupposes .presupposed
  have e : (Ty.pred2 (Rl a) (Rl (Rl a))).ord = a.ord + 3 := mix_ord.trans (congrArg (· + 2) (rl_ord a))
  have hK := one_given (a := Rl a) h3 (fun D => .all fun x => imp (.app2 D x x) (.app1 φ x)) (.compr2 hS.compr _ (hS.two (j := 0) _
    (.iff (.app2 (.plc (.s .z)) (.plc .z) (.plc .z) (by rw [e, rl_ord, rl_ord]; exact Nat.le_succ _))
    (.all (by rw [e]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ 2)) (.or (.neg (.app2 (.plc (.s .z)) (.plc .z) (.plc .z)
      (by rw [e, rl_ord]; exact Nat.le_add_right _ 2))) (.app1 (.con φ) (.plc .z) (Nat.le_of_eq e.symm)))))))
  have oK : (Ty.fn1 (Rl a) 0).ord ≤ a.ord + 2 := Nat.le_of_eq (congrArg (· + 1) (rl_ord a))
  have h (κ : V (Ty.pred1 (Rl a))) := fm_one h3 (.ex .rel (.and (.app1 κ (.rel .z) oK (.inr rfl)) (.rl .z (.el (.s .z)) (.el (.s .z)))))
  Under.one fun l => .lam fun m => .lam fun r => (Under.mp (.lift hK) m.up).take fun κ k => (Under.mp (.lift (ident_given h3)) l.up).take fun i j =>
    (Under.mp (.lift (h κ)) l.up).take fun f g => .ex f (.all fun x => .trans (.iff
      (fun e => (Under.lift (rep1_built h3.low _ (.right i x (Nat.le_refl _)))).take fun u hu => (Under.lift (square h3 u)).take fun D d =>
        have xt (t : V a) : Under S _ (iff (ident x t) (.app2 D t t)) := (((j.up.at_ x).at_ t).trans (hu.up.at_ t)).trans (d.at_ t)
        .ex D (.and ((k.up.at_ D).to (.all fun t => .lam fun c => .mp (.mp ((r.up.at_ x).at_ t) ((xt t).up.back c)) e.up))
            ((xt x).to (.lift (q13_15 x)))))
      fun e => e.take fun D e => (((k.up.at_ D).back e.left).at_ x).mp e.right) (g.at_ x))
/-- So `LU` and `LB` give ✱90·112 for those φ of order 3 that respect identity. With ✱13·101 for functions of every order all of them do. -/
theorem lu_lb_ind112 (hS : Orders S) : QThm S (imp LU (imp LB (.all (τ := Rl .ind) fun R => .all (τ := .fn1 .ind 2) fun φ => imp (respects φ)
    (.all fun x => .all fun y => imp (anc 0 R x y) (Here R (fun z => .app1 φ z) x y))))) :=
  Under.one fun l => .lam fun m => .all fun R => .all fun φ => .lam fun r => .all fun x => .all fun y =>
    .mp (.lift (anc_rep_imp 0 R x y _)) (.mp (.mp (.mp (.lift (lAt_two_red1 hS φ)) l.up) m.up) r)

/-! ## Where it stops -/
theorem reach_of_ind112 (i : Nat) : QThm S (imp (ind112 i) (reach 0 i)) :=
  Under.one fun h => .all fun R => .all fun x => .all fun y => .lam fun _ => .lam fun e =>
    .and e.left (.all fun μ => ((((h.up.at_ R).at_ μ).at_ x).at_ y).mp e)
/-- ✱90·112 for functions of order i + 1 is not a theorem of the systems of the kind `Below g N`, N ≤ i, not even with ✱13·101 for functions of
    every order and extensionality added. -/
theorem not_ind112 {g : Bool} {i : Nat} (hN : 0 < N) (hi : N ≤ i) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, Below g N (Sf V)) :
    ¬ ∀ V, QThmWith (Sf V) Ext (ind112 i) := fun h => refute_reach hN hi (hS _) (reach_of_ind112 i) (h _)
/-- Nor is ✱12·1 for the functions of individuals of that order. -/
theorem not_red1 {g : Bool} {i : Nat} (hN : 0 < N) (hi : N ≤ i) (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, Below g N (Sf V)) :
    ¬ ∀ V, QThmWith (Sf V) Ext (red1For .ind i) := fun h => not_ind112 hN hi Sf hS fun V => .mp (h V) (.base (ind112_of_red1 i))
theorem with_mono {S S' : Sys V} {A : QF V → Prop} (h : ∀ {p}, QThm S p → QThm S' p) {p : QF V} (k : QThmWith S A p) : QThmWith S' A p := by
  induction k with
  | base k => exact .base (h k)
  | ax k => exact .ax k
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen _ ih => exact .gen ih
/-- What is granted by p. 57, and by orders (p. 56), is granted in `sysGap N`. -/
theorem within_gap (w : Apparent) (N : Nat) {p : QF V} (h : QThm (sysWithin w) p) : QThm (sysGap N) p :=
  QThm.mono (S := sysWithin w) (S' := sysGap N) (fun _ => rfl) (fun k => k)
    (fun ψ k => by cases k.1; exact (orders_gap N).one ψ k.2.wr) (fun ψ k => by cases k.1; exact (orders_gap N).two ψ k.2.wr) h
/-- `LU` supposed, ✱90·112 for functions of order 3 does not follow, neither with what p. 57 grants (w = `presupposed`, the third reading) nor
    with what goes by orders (w = `orders`). -/
theorem lu_not_ind112 (w : Apparent) : ¬ ∀ V, QThmWith (sysWithin (V := V) w) Ext (imp LU (ind112 2)) := fun h =>
  not_ind112 (N := 2) (Nat.succ_pos _) (Nat.le_refl _) (fun _ => sysGap 2) (fun _ => below_gap 2) fun V =>
    .mp (.base (gap_lAt (a := .ind) (Nat.le_refl _))) (with_mono (within_gap w 2) (h V))
/-- `LU`, `LB`, the sum of a class of relations between relations and the similarity of classes of individuals -/
abbrev four : QF V := QF.and (QF.and LU LB) (QF.and RB₀ GU)
theorem gap_four : QThm (sysGap (V := V) 3) four := qandI (qandI (gap_lAt (a := .ind) (Nat.le_succ _)) (gap_lAt (a := Rl .ind) (Nat.le_refl _)))
  (qandI (gap_sum (a := Rl .ind) (b := Rl .ind) (Nat.le_refl _)) (sim_orders' (orders_gap 3) .ind))
/-- All four supposed, ✱90·112 for functions of order 4 does not follow, on either clause, -/
theorem four_not_ind112 (w : Apparent) : ¬ ∀ V, QThmWith (sysWithin (V := V) w) Ext (imp four (ind112 3)) := fun h =>
  not_ind112 (N := 3) (Nat.succ_pos _) (Nat.le_refl _) (fun _ => sysGap 3) (fun _ => below_gap 3) fun V =>
    .mp (.base gap_four) (with_mono (within_gap w 3) (h V))
/-- and so neither does ✱12·1 for the functions of individuals of order 4. -/
theorem four_not_red1 (w : Apparent) : ¬ ∀ V, QThmWith (sysWithin (V := V) w) Ext (imp four (red1For .ind 3)) := fun h =>
  not_red1 (N := 3) (Nat.succ_pos _) (Nat.le_refl _) (fun _ => sysGap 3) (fun _ => below_gap 3) fun V =>
    .mp (.base gap_four) (with_mono (within_gap w 3) (h V))
end WithoutRed
end PM

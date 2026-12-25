import PM.WithoutRed.OneStep.Powers
/-!
  Similarity of classes, `α sm β`, as a predicative function of α and β; and the sign I taken by the letter.

  By ✱73·02 α sm β says that there is a correlator, a relation R ∈ 1 → 1 with α = D‘R and β = ᗡ‘R. This function of α and β has a relation as
  apparent variable. For classes of members of a type a, R is of the same order as α and β.

  Which clause grants it. If a function has several arguments, "and the highest order of function occurring among the arguments is the
  nth, we call the function predicative if it is of the n + 1th order" (Introduction, p. 56). By that this function is predicative as it
  stands, and no axiom is needed: `sim_orders` is about every system that grants formulas by orders (`Presupposes .orders S`), so about
  every one with comprehension by orders (`sim_orders'`). By p. 57 a predicative function is one "which can be specified without introducing
  new kinds of variables not necessarily presupposed by the variable which is the argument", and a class of members of a does not
  presuppose the relations between them. So the third reading, as PM/WithoutRed/Presupposed.lean has it, does not grant it as it stands.
  There it is one relative product more, through the relations (`sim_of_prod`): ✱12·11 at one more function.

  Two forms of 1 → 1. `simBody` has it with x = y written out, as ✱71·172 does. ✱70·01 and ✱71·03 have it with unit classes,
  `R⃗“ᗡ‘R ⊂ 1 . R⃖“D‘R ⊂ 1`; ι‘x is I⃗‘x (✱51·01) and I is x̂ŷ(x = y) (✱50·01), a relation, which by ✱21·01 has terms only if a predicative
  function gives it. `litI` is that: xIy by the letter. `simBody'` is similarity with 1 → 1 so. If identity is given the two agree (`simBody_iff`);
  if it is not, only the empty relation is in 1 → 1 by the letter. So `SimAt` gives `SimAt'` with nothing supposed (`sim'_of_sim`), and over
  `LAt a` they are equivalent (`sim_iff`). Whether `SimAt'` gives `SimAt` with nothing supposed is not settled here.

  The same letter in ✱91·04, Potid‘R = R⃗_ts‘(I↾C‘R): `potid` (PM/WithoutRed/OneStep/Powers.lean) has x = y for I, `potid'` has `litI`. If identity
  is given they agree (`potid_iff`); if it is not, I↾C‘R is by the letter the empty relation, and `potid'` starts from that.
-/
namespace PM
namespace WithoutRed
open QF
section defs
variable {V : Ty → Type} {a : Ty}
/-- xIy by the letter of ✱50·01 and ✱21·01: some predicative i has the values of x = y, and x has i to y. -/
abbrev litI (x y : V a) : QF V := ex fun i : V (Rl a) => QF.and (fiff2 ident fun u v => .app2 i u v) (.app2 i x y)
/-- R⃗“ᗡ‘R ⊂ 1 (✱71·1): whatever has a term with R to it has just one, the unit class being taken by the letter -/
abbrev oneMany' (R : V (Rl a)) : QF V := .all fun y => imp (ex fun x => .app2 R x y) (ex fun x => .all fun t => iff (.app2 R t y) (litI t x))
/-- R⃖“D‘R ⊂ 1 (✱71·101) -/
abbrev manyOne' (R : V (Rl a)) : QF V := .all fun x => imp (ex fun y => .app2 R x y) (ex fun y => .all fun t => iff (.app2 R x t) (litI t y))
/-- α = D‘R . β = ᗡ‘R -/
abbrev ends (R : V (Rl a)) (α β : V (Ty.pred1 a)) : QF V :=
  QF.and (fiff (fun x => .app1 α x) fun x => ex fun y => .app2 R x y) (fiff (fun y => .app1 β y) fun y => ex fun x => .app2 R x y)
/-- α sm β (✱73·02), R being predicative and one-one in the form of ✱71·172 -/
abbrev simBody (α β : V (Ty.pred1 a)) : QF V := ex fun R : V (Rl a) => QF.and (QF.and (oneMany R) (manyOne R)) (ends R α β)
/-- The same with 1 → 1 by the letter of ✱71·03 -/
abbrev simBody' (α β : V (Ty.pred1 a)) : QF V := ex fun R : V (Rl a) => QF.and (QF.and (oneMany' R) (manyOne' R)) (ends R α β)
/-- α sm β is given as a function of α and β, classes of members of a. -/
abbrev SimAt (a : Ty) : QF V := red2At (simBody (V := V) (a := a))
abbrev SimAt' (a : Ty) : QF V := red2At (simBody' (V := V) (a := a))
/-- `SimAt` for classes of individuals -/
abbrev GU : QF V := SimAt .ind
/-- E is I↾C‘R with I by the letter: `xEy . ≡ . xIy . y ∈ C‘R` -/
abbrev isId' (R E : V (Rl a)) : QF V := fiff2 (fun x y => .app2 E x y) fun x y => QF.and (litI x y) (fld R y)
/-- P ∈ Potid‘R (✱91·04) with I by the letter -/
abbrev potid' (R P : V (Rl a)) : QF V := ex fun E => QF.and (isId' R E) (ancOf (byRight R) P E)
end defs
variable {V : Ty → Type} {S : Sys V} {a : Ty}

/-! ## What is granted, by p. 56 and by p. 57 -/
section formulas
variable {Γ : List Ty}
/-- `(φ) : φ!x . ⊃ . φ!y`, as a formula -/
abbrev Frm.ident (x y : Term V Γ a) : Frm V Γ := .all (Ty.pred1 a) (.imp (.app1 (.place .z) x.shift) (.app1 (.place .z) y.shift))
abbrev Frm.oneOne (R : Term V Γ (Rl a)) : Frm V Γ :=
  .and
    (.all a (.all a (.all a (.imp (.and (.app2 R.shift.shift.shift (.place (.s (.s .z))) (.place .z))
        (.app2 R.shift.shift.shift (.place (.s .z)) (.place .z)))
      (.ident (.place (.s (.s .z))) (.place (.s .z)))))))
    (.all a (.all a (.all a (.imp (.and (.app2 R.shift.shift.shift (.place (.s (.s .z))) (.place (.s .z)))
        (.app2 R.shift.shift.shift (.place (.s (.s .z))) (.place .z)))
      (.ident (.place (.s .z)) (.place .z))))))
abbrev Frm.dom (α : Term V Γ (Ty.pred1 a)) (R : Term V Γ (Rl a)) : Frm V Γ :=
  .all a (.iff (.app1 α.shift (.place .z)) (.ex a (.app2 R.shift.shift (.place (.s .z)) (.place .z))))
abbrev Frm.cod (β : Term V Γ (Ty.pred1 a)) (R : Term V Γ (Rl a)) : Frm V Γ :=
  .all a (.iff (.app1 β.shift (.place .z)) (.ex a (.app2 R.shift.shift (.place .z) (.place (.s .z)))))
variable {P : Ty → Bool} {n : Nat}
theorem Frm.ident_ok {x y : Term V Γ a} (hc : P (Ty.pred1 a) = true) (o : (Ty.pred1 a).ord ≤ n + 1) : (Frm.ident x y).Ok P n :=
    ⟨hc, ⟨o, .inr rfl⟩, ⟨o, .inr rfl⟩⟩
theorem Frm.oneOne_ok {R : Term V Γ (Rl a)} (ha : P a = true) (hc : P (Ty.pred1 a) = true) (o : (Rl a).ord ≤ n + 1) (o' : (Ty.pred1 a).ord ≤ n + 1) :
    (Frm.oneOne R).Ok P n :=
  ⟨⟨ha, ha, ha, ⟨⟨o, .inr rfl⟩, ⟨o, .inr rfl⟩⟩, ident_ok hc o'⟩, ⟨ha, ha, ha, ⟨⟨o, .inr rfl⟩, ⟨o, .inr rfl⟩⟩, ident_ok hc o'⟩⟩
theorem Frm.dom_ok {α : Term V Γ (Ty.pred1 a)} {R : Term V Γ (Rl a)} (ha : P a = true) (o : (Rl a).ord ≤ n + 1) (o' : (Ty.pred1 a).ord ≤ n + 1) :
    (Frm.dom α R).Ok P n := ⟨ha, ⟨⟨o', .inr rfl⟩, ⟨ha, ⟨o, .inr rfl⟩⟩⟩, ⟨⟨ha, ⟨o, .inr rfl⟩⟩, ⟨o', .inr rfl⟩⟩⟩
theorem Frm.cod_ok {β : Term V Γ (Ty.pred1 a)} {R : Term V Γ (Rl a)} (ha : P a = true) (o : (Rl a).ord ≤ n + 1) (o' : (Ty.pred1 a).ord ≤ n + 1) :
    (Frm.cod β R).Ok P n := ⟨ha, ⟨⟨o', .inr rfl⟩, ⟨ha, ⟨o, .inr rfl⟩⟩⟩, ⟨⟨ha, ⟨o, .inr rfl⟩⟩, ⟨o', .inr rfl⟩⟩⟩
end formulas
theorem orders_at {a τ : Ty} (h : τ.ord ≤ a.ord) : Apparent.orders.at_ a τ = true := by
  show (isInd τ || Nat.ble τ.ord a.ord) = true
  rw [Nat.ble_eq_true_of_le h]; cases isInd τ <;> rfl
theorem orders_at2 {a τ : Ty} (h : τ.ord ≤ a.ord) : (Apparent.orders.at_ a τ || Apparent.orders.at_ a τ) = true := by rw [orders_at h]; rfl
/-- By orders (p. 56) α sm β is predicative as it stands: `⊢ : (∃g) : α sm β . ≡_{α,β} . g!(α, β)`, for classes of members of any type, and
    with no part of ✱12·1 or ✱12·11. -/
theorem sim_orders (hS : Presupposes .orders S) (a : Ty) : QThm S (SimAt a) :=
  have oR : (Rl a).ord ≤ (Ty.pred1 a).ord := Nat.le_of_eq (rl_ord a)
  have n : max (Ty.pred1 a).ord (Ty.pred1 a).ord = (Ty.pred1 a).ord := max_self _
  have ha := orders_at2 (Nat.le_succ a.ord : a.ord ≤ (Ty.pred1 a).ord)
  have o := Nat.le_succ_of_le oR
  have o' : (Ty.pred1 a).ord ≤ (Ty.pred1 a).ord + 1 := Nat.le_succ _
  rep2_within hS _ ⟨.ex (Rl a) (.and (.oneOne (.place .z)) (.and (.dom (.place (.s .z)) (.place .z)) (.cod (.place (.s (.s .z))) (.place .z)))),
    n.symm ▸ ⟨orders_at2 oR, Frm.oneOne_ok ha (orders_at2 (Nat.le_refl _)) o o', Frm.dom_ok ha o o', Frm.cod_ok ha o o'⟩, rfl⟩
/-- So in every system with comprehension by orders -/
theorem sim_orders' (hS : Orders S) (a : Ty) : QThm S (SimAt a) := sim_orders (hS.presupposes .orders) a

/-! ## On the third reading: one product more -/
theorem brings_pred1 : brings (Ty.pred1 a) a = true := by
  show (decide (Ty.pred1 a = a) || brings a a) = true
  rw [brings_self]; cases decide (Ty.pred1 a = a) <;> rfl
theorem at_brings {b τ : Ty} (h : brings b τ = true) : Apparent.presupposed.at_ b τ = true := by
  show (isInd τ || brings b τ) = true
  rw [h]; cases isInd τ <;> rfl
/-- `⊢ : prodAt (classes of members of a) (relations between them) (the classes) . ⊃ : (∃g) : α sm β . ≡_{α,β} . g!(α, β)`: α sm β is the product of
    "R is one-one and α is its domain" and "β is the converse domain of R", which the third reading grants. -/
theorem sim_of_prod (hS : Presupposes .presupposed S) (a : Ty) : QThm S (imp (prodAt (Ty.pred1 a) (Rl a) (Ty.pred1 a)) (SimAt a)) :=
  have oR : (Rl a).ord = (Ty.pred1 a).ord := rl_ord a
  have n : max (Ty.pred1 a).ord (Rl a).ord = (Ty.pred1 a).ord := by rw [oR]; exact max_self _
  have n' : max (Rl a).ord (Ty.pred1 a).ord = (Ty.pred1 a).ord := by rw [oR]; exact max_self _
  have o : (Rl a).ord ≤ (Ty.pred1 a).ord + 1 := Nat.le_succ_of_le (Nat.le_of_eq oR)
  have o' : (Ty.pred1 a).ord ≤ (Ty.pred1 a).ord + 1 := Nat.le_succ _
  have l {p q : Bool} (h : p = true) : (p || q) = true := by rw [h]; rfl
  have r {p q : Bool} (h : q = true) : (p || q) = true := by rw [h]; cases p <;> rfl
  have hP := rep2_within hS (fun (α : V (Ty.pred1 a)) (R : V (Rl a)) => QF.and (QF.and (oneMany R) (manyOne R))
      (fiff (fun x => .app1 α x) fun x => ex fun y => .app2 R x y))
    ⟨.and (.oneOne (.place (.s .z))) (.dom (.place .z) (.place (.s .z))),
      n.symm ▸ ⟨Frm.oneOne_ok (l (at_brings brings_pred1)) (l (at_self _)) o o', Frm.dom_ok (l (at_brings brings_pred1)) o o'⟩, rfl⟩
  have hQ := rep2_within hS (fun (R : V (Rl a)) (β : V (Ty.pred1 a)) => fiff (fun y => .app1 β y) fun y => ex fun x => .app2 R x y)
    ⟨.cod (.place (.s .z)) (.place .z), n'.symm ▸ Frm.cod_ok (r (at_brings brings_pred1)) o o', rfl⟩
  Under.one fun h => (Under.lift hP).take fun P p => (Under.lift hQ).take fun Q q => ((h.up.at_ P).at_ Q).take fun g k => .ex g
      (.all fun α => .all fun β => .trans
    (.iff (fun e => e.take fun R e => .ex R (.and (((p.up.at_ α).at_ R).to (.and e.left e.right.left)) (((q.up.at_ R).at_ β).to e.right.right)))
      fun e => e.take fun R e =>
        have d := ((p.up.at_ α).at_ R).back e.left
        .ex R (.and d.left (.and d.right (((q.up.at_ R).at_ β).back e.right)))) ((k.at_ α).at_ β))

/-! ## I by the letter -/
/-- If identity is given, xIy is x = y. -/
theorem litI_iff {Γ : List (QF V)} (h : Under S Γ (red2At (a := a) ident)) (x y : V a) : Under S Γ (iff (litI x y) (ident x y)) :=
  .iff (fun e => e.take fun _ e => ((e.left.at_ x).at_ y).back e.right) fun e => h.up.take fun i k => .ex i (.and k (((k.at_ x).at_ y).to e.up))
/-- If identity is not given, xIy holds of nothing, and a relation that is 1 → Cls by the letter is empty. -/
theorem none_of {Γ : List (QF V)} (i : Under S Γ (.neg (red2At (a := a) ident))) {R : V (Rl a)} (h : Under S Γ (oneMany' R)) (x y : V a) :
    Under S Γ (.neg (.app2 R x y)) :=
  .no fun m => ((h.up.at_ y).mp (.ex x m)).take fun _ v => ((v.at_ x).to m.up).take fun j n => .absurd (.ex j n.left) i.up
theorem none_in {Γ : List (QF V)} {O : V (Rl a)} (h : Under S Γ (fiff2 (fun _ _ => Fm) fun x y => .app2 O x y)) (x y : V a) : Under S Γ
    (.neg (.app2 O x y)) :=
  .no fun m => .absurd (((h.up.at_ x).at_ y).back m) (.lift Fm_thm)
section
variable (hS : Low false S)
include hS
/-- xRy gives zRy if z = x, and xRz if z = y; no supposition is needed. -/
theorem rel_left {Γ : List (QF V)} (R : V (Rl a)) {x z y : V a} (h : Under S Γ (ident x z)) (k : Under S Γ (.app2 R x y)) : Under S Γ (.app2 R z y) :=
  .mp (.mp (.lift (mono_rep _ (rep1_built hS _ (.left R y (Nat.le_refl _))) x z)) h) k
theorem rel_right {Γ : List (QF V)} (R : V (Rl a)) {x y z : V a} (h : Under S Γ (ident y z)) (k : Under S Γ (.app2 R x y)) : Under S Γ
    (.app2 R x z) :=
  .mp (.mp (.lift (mono_rep _ (rep1_built hS _ (.right R x (Nat.le_refl _))) y z)) h) k
theorem ident_symm {Γ : List (QF V)} {x y : V a} (h : Under S Γ (ident x y)) : Under S Γ (ident y x) :=
  .all fun φ => .mp (.lift (mono_rep_neg (fun z => .app1 φ z) (rep1_built hS _ (.neg (.app1 φ))) x y)) h
theorem oneMany_iff {Γ : List (QF V)} (h : Under S Γ (red2At (a := a) ident)) (R : V (Rl a)) : Under S Γ (iff (oneMany R) (oneMany' R)) :=
  .iff (fun e => .all fun y => .lam fun k => k.take fun x k => .ex x (.all fun t => .iff
      (fun l => (litI_iff h.up t x).back ((((e.up.at_ t).at_ x).at_ y).mp (.and l k.up)))
      fun l => rel_left hS R (ident_symm hS ((litI_iff h.up t x).to l)) k.up))
    fun e => .all fun x => .all fun z => .all fun y => .lam fun k => ((e.up.at_ y).mp (.ex x k.left)).take fun u l =>
      have hx := (litI_iff h.up x u).to ((l.at_ x).to k.up.left)
      have hz := (litI_iff h.up z u).to ((l.at_ z).to k.up.right)
      .all fun φ => .lam fun f => .mp ((ident_symm hS hz).up.at_ φ) (.mp (hx.up.at_ φ) f)
theorem manyOne_iff {Γ : List (QF V)} (h : Under S Γ (red2At (a := a) ident)) (R : V (Rl a)) : Under S Γ (iff (manyOne R) (manyOne' R)) :=
  .iff (fun e => .all fun x => .lam fun k => k.take fun y k => .ex y (.all fun t => .iff
      (fun l => (litI_iff h.up t y).back ((((e.up.at_ x).at_ t).at_ y).mp (.and l k.up)))
      fun l => rel_right hS R (ident_symm hS ((litI_iff h.up t y).to l)) k.up))
    fun e => .all fun x => .all fun y => .all fun z => .lam fun k => ((e.up.at_ x).mp (.ex y k.left)).take fun u l =>
      have hy := (litI_iff h.up y u).to ((l.at_ y).to k.up.left)
      have hz := (litI_iff h.up z u).to ((l.at_ z).to k.up.right)
      .all fun φ => .lam fun f => .mp ((ident_symm hS hz).up.at_ φ) (.mp (hy.up.at_ φ) f)
/-- If identity is given, the two forms of α sm β agree. -/
theorem simBody_iff {Γ : List (QF V)} (h : Under S Γ (red2At (a := a) ident)) (α β : V (Ty.pred1 a)) : Under S Γ (iff (simBody α β) (simBody' α β)) :=
  .iff (fun e => e.take fun R e => .ex R (.and (.and ((oneMany_iff hS h.up R).to e.left.left) ((manyOne_iff hS h.up R).to e.left.right)) e.right))
    fun e => e.take fun R e => .ex R (.and (.and ((oneMany_iff hS h.up R).back e.left.left) ((manyOne_iff hS h.up R).back e.left.right)) e.right)
end
section
variable (hS : Presupposes .presupposed S)
include hS
/-- Over `LAt a` it is the same whether 1 → 1 is taken with x = y or by the letter: `⊢ : LAt a . ⊃ : SimAt a . ≡ . SimAt′ a`. -/
theorem sim_iff (a : Ty) : QThm S (imp (LAt a) (iff (SimAt a) (SimAt' a))) :=
  Under.one fun l =>
    have i := Under.mp (.lift (ident_given hS)) l
    .iff (fun e => e.take fun g k => .ex g (.all fun α => .all fun β => .trans (.symm (simBody_iff hS.low i.up α β)) ((k.at_ α).at_ β)))
      fun e => e.take fun g k => .ex g (.all fun α => .all fun β => .trans (simBody_iff hS.low i.up α β) ((k.at_ α).at_ β))
/-- With nothing supposed, the form with x = y gives the form by the letter: if identity is not given, only the empty relation is in 1 → 1
    by the letter, and α sm β says that both are empty. -/
theorem sim'_of_sim (a : Ty) : QThm S (imp (SimAt a) (SimAt' a)) :=
  have hO : Rep2 S fun (_ _ : V a) => Fm := rep2_built hS.low _
    (.neg (.or (.const (.atom (Nat.succ_pos _)) fun _ => .atom) (.neg (.const (.atom (Nat.succ_pos _)) fun _ => .atom))))
  have o : (Ty.pred1 a).ord ≤ max (Ty.pred1 a).ord (Ty.pred1 a).ord + 1 := Nat.le_succ_of_le (le_max_left' _ _)
  have b : (Apparent.presupposed.at_ (Ty.pred1 a) a || Apparent.presupposed.at_ (Ty.pred1 a) a) = true := by rw [at_brings brings_pred1]; rfl
  have hE := rep2_within hS (fun (α β : V (Ty.pred1 a)) => QF.and (.all fun x => .neg (.app1 α x)) (.all fun x => .neg (.app1 β x)))
    ⟨.and (.all a (.neg (.app1 (.place (.s .z)) (.place .z)))) (.all a (.neg (.app1 (.place (.s (.s .z))) (.place .z)))),
        ⟨⟨b, ⟨o, .inr rfl⟩⟩, ⟨b, ⟨o, .inr rfl⟩⟩⟩, rfl⟩
  Under.one fun e => .ofOr (.lift (QL.t2_11 (red2At (a := a) ident)))
    (fun i => e.up.take fun g k => .ex g (.all fun α => .all fun β => .trans (.symm (simBody_iff hS.low i.up α β)) ((k.at_ α).at_ β)))
    fun i => (Under.lift hE).take fun g k => .ex g (.all fun α => .all fun β => .trans (.iff
      (fun f => f.take fun R f =>
        .and (.all fun x => .no fun m => ((f.up.right.left.at_ x).to m).take fun y n => .absurd n (none_of i.up f.up.left.left x y))
          (.all fun y => .no fun m => ((f.up.right.right.at_ y).to m).take fun x n => .absurd n (none_of i.up f.up.left.left x y)))
      fun f => (Under.lift hO).take fun O z =>
        .ex O (.and (.and (.all fun y => .lam fun m => m.take fun x n => .absurd n (none_in z.up x y))
            (.all fun x => .lam fun m => m.take fun y n => .absurd n (none_in z.up x y)))
          (.and (.all fun x => .iff (fun m => .absurd m (f.up.left.at_ x)) fun m => m.take fun y n => .absurd n (none_in z.up x y))
            (.all fun y => .iff (fun m => .absurd m (f.up.right.at_ y)) fun m => m.take fun x n => .absurd n (none_in z.up x y)))))
      ((k.at_ α).at_ β))
end

/-! ## Potid‘R with I by the letter -/
/-- If identity is given, both ways of taking ✱91·04 give the same Potid‘R; -/
theorem potid_iff {Γ : List (QF V)} (h : Under S Γ (red2At (a := a) ident)) (R P : V (Rl a)) : Under S Γ (iff (potid R P) (potid' R P)) :=
  .iff (fun e => e.take fun E e => .ex E (.and (.all fun x => .all fun y => ((e.left.at_ x).at_ y).trans (.iff
      (fun k => .and ((litI_iff h.up x y).back k.left) k.right) fun k => .and ((litI_iff h.up x y).to k.left) k.right)) e.right))
    fun e => e.take fun E e => .ex E (.and (.all fun x => .all fun y => ((e.left.at_ x).at_ y).trans (.iff
      (fun k => .and ((litI_iff h.up x y).to k.left) k.right) fun k => .and ((litI_iff h.up x y).back k.left) k.right)) e.right)
/-- so they do over `LAt a`. -/
theorem potid_lAt (hS : Presupposes .presupposed S) (R P : V (Rl a)) : QThm S (imp (LAt a) (iff (potid R P) (potid' R P))) :=
  Under.one fun l => potid_iff (.mp (.lift (ident_given hS)) l) R P
/-- And Potid‘R by the letter is given, both products being supposed. -/
theorem potid'_given (hS : Presupposes .presupposed S) (R : V (Rl a)) :
    QThm S (imp (LAt a) (imp (LAt (Rl a)) (ex fun κ : V (Ty.pred1 (Rl a)) => fiff (potid' R) fun P => .app1 κ P))) :=
  Under.two fun l m => (Under.mp (.mp (.lift (potid_given hS R)) l) m).take fun κ k => .ex κ (.all fun P =>
    .trans (.symm (.mp (.lift (potid_lAt hS R P)) l.up)) (k.at_ P))
end WithoutRed
end PM

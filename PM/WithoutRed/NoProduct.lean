import PM.WithoutRed.Closed
import PM.WithoutRed.NotGiven
/-!
  Propositions of ✱34 to ✱37 that are no theorems when predicative functions of individuals are matrices, because the product `R | S` of two relations
  that are given need not be given: the first of two files (docs/REDUCIBILITY_MAP_RELATIONS.md).

  The individuals stand in circles of three: pₙ, qₙ and rₙ, for each n. Every function of one individual is predicative, so that every class of individuals
  is given. A function of two is predicative if its value for x and y is settled by three things: whether y comes next after x in a circle, whether x comes
  next after y, and of which kind each of them is, for some division of the individuals into kinds. The division may be any for which, among any infinitely
  many pₙ, infinitely many are of one kind (`C`). All matrices keep to this.

  N is the relation of each individual to the two others in its circle, and is predicative. Everything has the relation N | N to itself, and nothing to an
  individual of another circle. So N | N is not predicative: some pₘ and pₙ are of one kind, stand alike to pₘ in the other two respects, and only one of them has the
  relation to pₘ (`not_two`). What ✱34 says of products fails for this relation, or for a part of it. For ✱34·52 the relation of each to
  the next is taken, whose square is its converse, and whose cube is not predicative.

  Sixteen are refuted also for systems that grant statements about classes and relations as functions of individuals (`MatrixContexts`). Eleven have D, ᗡ or C in a
  premiss, which has to be given for the premiss to be true. In a system that grants all such statements they are theorems (PM/WithoutRed/WithContexts.lean).
  They are refuted for systems whose predicative functions of two individuals are matrices, whatever else is granted (`MatrixPairs`): so also if F!{x̂(xRy)}
  is granted as a function of y, but no statement as a function of two individuals.
-/
namespace PM
namespace WithoutRed
open QF PStruct
open Far (Eqv all1 none1 some1 hasAll1 hasNone1 all2 none2)
namespace NoProduct
open Closed
variable {m : Bool}

/-! ## The structure -/
-- No injectivity lemmas are generated: none is used, and Lean's would use an axiom.
set_option genInjectivity false in
/-- the individuals -/
inductive Pt where
  | p (n : Nat)
  | q (n : Nat)
  | r (n : Nat)
def num : Pt → Nat
  | .p n => n
  | .q n => n
  | .r n => n
/-- pₙ to qₙ, qₙ to rₙ, and rₙ to pₙ: the individuals stand in circles of three -/
def Next : Pt → Pt → Prop
  | .p n, .q m => n = m
  | .q n, .r m => n = m
  | .r n, .p m => n = m
  | .p _, .p _ => False
  | .p _, .r _ => False
  | .q _, .p _ => False
  | .q _, .q _ => False
  | .r _, .q _ => False
  | .r _, .r _ => False
/-- infinitely many numbers -/
def Big (S : Nat → Prop) : Prop := ∀ n, ¬¬ ∃ m, n ≤ m ∧ S m
/-- a relation that, of any infinitely many pₙ, holds between all of some infinitely many -/
def Wide (E : Pt → Pt → Prop) : Prop := ∀ S, Big S → ¬¬ ∃ S', Big S' ∧ (∀ m, S' m → S m) ∧ ∀ m m', S' m → S' m' → E (.p m) (.p m')
theorem Wide.and {E E' : Pt → Pt → Prop} (h : Wide E) (k : Wide E') : Wide fun x y => E x y ∧ E' x y := fun S hS c => h S hS fun ⟨S', h1, h2, h3⟩ =>
  k S' h1 fun ⟨S'', k1, k2, k3⟩ => c ⟨S'', k1, fun m hm => h2 m (k2 m hm), fun m m' hm hm' => ⟨h3 m m' (k2 m hm) (k2 m' hm'), k3 m m' hm hm'⟩⟩
/-- Of infinitely many things infinitely many have a property, or infinitely many do not have it. -/
theorem Wide.one (χ : Pt → Prop) : Wide fun x x' => Eqv (χ x) (χ x') := fun S hS c =>
  have h : ¬ Big fun m => S m ∧ χ (.p m) := fun h => c ⟨_, h, fun _ h => h.1, fun _ _ h h' => ⟨fun n => (n h.2).elim, fun n => (n h'.2).elim⟩⟩
  have k : ¬ Big fun m => S m ∧ ¬ χ (.p m) := fun h => c ⟨_, h, fun _ h => h.1, fun _ _ h h' => ⟨fun _ => h'.2, fun _ => h.2⟩⟩
  k fun n d => h fun n' e => hS (n + n') fun ⟨m, hm, s⟩ =>
    d ⟨m, Nat.le_trans (Nat.le_add_right n n') hm, s, fun x => e ⟨m, Nat.le_trans (Nat.le_add_left n' n) hm, s, x⟩⟩
theorem Wide.all : Wide fun _ _ => True := fun S hS c => c ⟨S, hS, fun _ h => h, fun _ _ _ _ => trivial⟩
/-- Every function of one individual is predicative. A function of two is, if its value depends on whether xTy, on whether yTx, and on some properties
    of x and of y that divide the individuals into finitely many classes. -/
def C : Choice where
  I := Pt
  one := fun _ => True
  two := fun ρ => ¬¬ ∃ E, Wide E ∧ ∀ x x' y y', E x x' → E y y' → (Next x y ↔ Next x' y') → (Next y x ↔ Next y' x') → Eqv (ρ x y) (ρ x' y')
theorem fit : Fit C where
  congr1 := fun _ _ => trivial
  congr2 := fun h k c => k fun ⟨E, hE, k⟩ => c ⟨E, hE, fun x x' y y' e e' t t' => (h x y).symm.trans ((k x x' y y' e e' t t').trans (h x' y'))⟩
  const := fun _ => trivial
  neg1 := fun _ => trivial
  neg2 := fun k c => k fun ⟨E, hE, k⟩ => c ⟨E, hE, fun x x' y y' e e' t t' => (k x x' y y' e e' t t').neg⟩
  and1 := fun _ _ => trivial
  and2 := fun k l c => k fun ⟨_, hE, k⟩ => l fun ⟨_, hE', l⟩ => c ⟨_, hE.and hE', fun x x' y y' e e' t t' => (k x x' y y' e.1 e'.1 t t').and (l x x' y y' e.2 e'.2 t t')⟩
  fst := fun {χ} _ c => c ⟨_, .one χ, fun _ _ _ _ e _ _ _ => e⟩
  swap := fun k c => k fun ⟨E, hE, k⟩ => c ⟨E, hE, fun x x' y y' e e' t t' => k y y' x x' e' e t' t⟩
  left := fun _ _ => trivial
  both := fun _ => trivial
theorem fitAll : FitAll C := ⟨fit, fun _ => trivial⟩
/-- A relation is not predicative if each pₘ has it to itself and to no other pₙ; identity, for one. -/
theorem not_two {ρ : Pt → Pt → Prop} (h1 : ∀ m, ρ (.p m) (.p m)) (h2 : ∀ m n, ρ (.p m) (.p n) → m = n) : ¬ C.two ρ := fun k => k fun ⟨_, hE, k⟩ =>
  hE (fun _ => True) (fun n c => c ⟨n, Nat.le_refl n, trivial⟩) fun ⟨_, h, _, e⟩ => h 0 fun ⟨m, _, hm⟩ => h (m + 1) fun ⟨n, hn, hn'⟩ =>
    (k (.p m) (.p m) (.p m) (.p n) (e m m hm hm) (e m n hm hn') Iff.rfl Iff.rfl).mpr (fun h => Nat.not_succ_le_self m (h2 m n h ▸ hn)) (h1 m)
theorem two_Next : C.two Next := fun c => c ⟨_, .all, fun _ _ _ _ _ _ t _ => Eqv.of t⟩
/-- what stands next to x in its circle -/
def N (x y : Pt) : Prop := Next x y ∨ Next y x
theorem two_or {ρ σ : Pt → Pt → Prop} (h : C.two ρ) (k : C.two σ) : C.two fun x y => ρ x y ∨ σ x y :=
  fit.congr2 (fun _ _ => ⟨fun c a => c fun b => a.elim b.1 b.2, fun c n => n ⟨fun h => c (.inl h), fun h => c (.inr h)⟩⟩) (fit.neg2 (fit.and2 (fit.neg2 h) (fit.neg2 k)))
theorem two_N : C.two N := two_or two_Next (fit.swap two_Next)
theorem two_const (P : Prop) : C.two fun _ _ => P := fit.fst (fit.const P)
/-- a relation of what has one property to what has another -/
theorem two_box (χ χ' : Pt → Prop) : C.two fun x y => χ x ∧ χ' y := fit.and2 (fit.fst (χ := χ) trivial) (fit.swap (fit.fst (χ := χ') trivial))
/-! ## The relations used, and their products -/
abbrev N2 : den m C (Ty.pred2 .ind .ind) := re fit N two_N
theorem N_symm (x y : Pt) (h : N x y) : N y x := h.symm
theorem N_all (x : Pt) : ∃ y, N x y := match x with
  | .p n => ⟨.q n, .inl rfl⟩
  | .q n => ⟨.r n, .inl rfl⟩
  | .r n => ⟨.p n, .inl rfl⟩
/-- What stands next to something that stands next to pₘ is in the circle of pₘ. -/
theorem N_same {m n : Nat} : (y : Pt) → N (.p m) y → N y (.p n) → m = n
  | .p _, h, _ => h.elim False.elim False.elim
  | .q _, h, k => h.elim (fun h => k.elim False.elim fun k => h.trans k.symm) False.elim
  | .r _, h, k => h.elim False.elim fun h => k.elim (fun k => h.symm.trans k) False.elim
/-- So the product of N with itself is not predicative, -/
theorem NN : ¬ C.two fun x z => ∃ y, N x y ∧ N y z := not_two (fun m => ⟨.q m, .inl rfl, .inr rfl⟩) fun _ _ ⟨y, h, k⟩ => N_same y h k
theorem N_noProd : holds (m := m) (noProd N2 N2) := noProd_true fit NN
theorem N_dom : holds (m := m) (allDom N2) := allDom_true N_all
theorem N_cdom : holds (m := m) (allCdom N2) := allCdom_true fun y => have ⟨x, h⟩ := N_all y; ⟨x, h.symm⟩
theorem N_some : holds (m := m) (some2 N2) := some2_true (.p 0) (.q 0) (.inl rfl)
abbrev V1 : den m C (Ty.pred1 .ind) := univ fit
theorem V1_all : holds (m := m) (all1 V1) := univ_all fit
theorem V1_has : holds (m := m) (hasAll1 (den m C) .ind) := ex_is V1 V1_all
theorem no_has : holds (m := m) (hasNone1 (den m C) .ind) := ex_is (null fit) (null_none fit)
/-- A product that goes by way of p₀ and q₀ only is predicative. -/
theorem two_by {ρ σ : Pt → Pt → Prop} (h : ∀ x y z, ρ x y → σ y z → y = .p 0 ∨ y = .q 0) : C.two fun x z => ∃ y, ρ x y ∧ σ y z :=
  fit.congr2 (fun x z => Eqv.of ⟨fun h => h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩, fun ⟨y, h1, h2⟩ => match y, h x y z h1 h2, h1, h2 with
    | _, .inl rfl, h1, h2 => .inl ⟨h1, h2⟩
    | _, .inr rfl, h1, h2 => .inr ⟨h1, h2⟩⟩) (two_or (two_box (ρ · (.p 0)) (σ (.p 0))) (two_box (ρ · (.q 0)) (σ (.q 0))))
/-- the relation of q₀ to p₀ alone; p₀ and q₀; what is next in the circle, or p₀ itself; the null relation -/
abbrev E2 : den m C (Ty.pred2 .ind .ind) := re fit (fun x y => x = .q 0 ∧ y = .p 0) (two_box _ _)
def Two (x : Pt) : Prop := x = .p 0 ∨ x = .q 0
abbrev A1 : den m C (Ty.pred1 .ind) := cl Two trivial
abbrev A2 : den m C (Ty.pred2 .ind .ind) := re fit (fun x y => Two x ∧ Two y) (two_box _ _)
def L (x y : Pt) : Prop := N x y ∨ (x = .p 0 ∧ y = .p 0)
abbrev L2 : den m C (Ty.pred2 .ind .ind) := re fit L (two_or two_N (two_box _ _))
abbrev O2 : den m C (Ty.pred2 .ind .ind) := re fit (fun _ _ => False) (two_const False)
theorem O2_none : holds (m := m) (none2 O2) := fun _ _ n => n id
theorem L_same {m n : Nat} (y : Pt) (h : L (.p m) y) (k : L y (.p n)) : m = n := match h, k with
  | .inl h, .inl k => N_same y h k
  | .inl h, .inr ⟨e, _⟩ => by subst e; exact h.elim False.elim False.elim
  | .inr ⟨_, e⟩, .inl k => by subst e; exact k.elim False.elim False.elim
  | .inr ⟨e, _⟩, .inr ⟨_, e'⟩ => (congrArg num e).trans (congrArg num e').symm
/-- the relation Next itself, and its converse -/
abbrev Next2 : den m C (Ty.pred2 .ind .ind) := re fit Next two_Next
abbrev Prev2 : den m C (Ty.pred2 .ind .ind) := re fit (fun x y => Next y x) (fit.swap two_Next)
/-- Next goes on, in three steps, to where it began: its square is its converse, -/
theorem Next_sq (x z : Pt) : (∃ y, Next x y ∧ Next y z) ↔ Next z x := by
  constructor
  · intro ⟨y, h, k⟩
    cases x <;> cases y <;> first | exact h.elim | (cases z <;> first | exact k.elim | exact (h.trans k).symm)
  · intro h
    cases x with
    | p n => cases z with | r m => exact ⟨.q n, rfl, (show m = n from h).symm⟩ | p => exact h.elim | q => exact h.elim
    | q n => cases z with | p m => exact ⟨.r n, rfl, (show m = n from h).symm⟩ | r => exact h.elim | q => exact h.elim
    | r n => cases z with | q m => exact ⟨.p n, rfl, (show m = n from h).symm⟩ | p => exact h.elim | r => exact h.elim
/-- and the product of the converse with Next is identity, which is not predicative. -/
theorem not_id : ¬ C.two fun x z => ∃ y, Next y x ∧ Next y z := not_two (fun m => ⟨.r m, rfl, rfl⟩) fun _ _ ⟨y, h, k⟩ => match y, h, k with
  | .r _, h, k => (show _ = _ from h).symm.trans k
  | .p _, h, _ => h.elim
  | .q _, h, _ => h.elim
theorem ident_at (x : den m C .ind) (u : Pt) : holds (m := m) (ident x (pt u)) ↔ ¬¬ x.1 = u := ident_pt fit trivial x
/-- rₙ and nothing else has Next to pₙ, and Next to pₙ and nothing else -/
theorem to_p (x : Pt) : Next x (.p 0) ↔ x = .r 0 := match x with
  | .r _ => ⟨fun h => congrArg Pt.r h, fun h => congrArg num h⟩
  | .p _ => ⟨fun h => h.elim, fun h => nomatch h⟩
  | .q _ => ⟨fun h => h.elim, fun h => nomatch h⟩
theorem of_r (x : Pt) : Next (.r 0) x ↔ x = .p 0 := match x with
  | .p _ => ⟨fun h => congrArg Pt.p (Eq.symm h), fun h => (congrArg num h).symm⟩
  | .q _ => ⟨fun h => h.elim, fun h => nomatch h⟩
  | .r _ => ⟨fun h => h.elim, fun h => nomatch h⟩
theorem only_Q : holds (m := m) (only Next2 (pt (.p 0)) (pt (.r 0))) := fun x => iff_of Iff.rfl (ident_at x _) (to_p x.1)
theorem only_P : holds (m := m) (only Prev2 (pt (.r 0)) (pt (.p 0))) := fun x => iff_of Iff.rfl (ident_at x _) (of_r x.1)
theorem id_noProd : holds (m := m) (noProd Prev2 Next2) := noProd_true fit not_id
/-- `x = Next̆‘Next̆‘p₀` is true of p₀ alone. -/
theorem two_steps (x : den m C .ind) : holds (m := m) (ex fun w => QF.and (only Next2 (pt (.p 0)) w) (.app2 Prev2 x w)) ↔ ¬¬ x.1 = .p 0 :=
  ⟨fun h c => (struct m C).holds_ex.mp h fun ⟨w, h⟩ => have ⟨h1, h2⟩ := (struct m C).holds_and.mp h
      h2 fun h2 => (ident_at (pt (.r 0)) w.1).mp ((struct m C).holds_iff.mp (h1 (pt (.r 0))) |>.mp fun n => n rfl) fun (e : Pt.r 0 = w.1) =>
        c ((of_r _).mp (e ▸ h2)),
   fun h => ex_is (pt (.r 0)) (and_is only_Q fun n => h fun e => n ((of_r _).mpr e))⟩
end NoProduct
open NoProduct Closed
/-! ## Propositions of ✱34 -/
/-- ✱34·23 `P | (Q ∩̇ R) ⪽ (P | Q) ∩̇ (P | R)` -/
theorem not_34_23_either : (notTheorem% q34_23 MatrixIndividuals) ∧ notTheorem% q34_23 MatrixContexts := lacksBoth% q34_23 fit [N2, N2, E2]
  (fun V P Q R => QF.and (noProd P Q) (QF.and
    (ex fun T : V (Ty.pred2 .ind .ind) => .all fun x => .all fun z => iff (.app2 T x z) (ex fun y => QF.and (.app2 P x y) (QF.and (.app2 Q y z) (.app2 R y z))))
    (ex fun x => ex fun y => ex fun z => QF.and (.app2 P x y) (QF.and (.app2 Q y z) (.app2 R y z)))))
  (and_is N_noProd (and_is (has_two fit (ρ := fun x z => ∃ y, N x y ∧ N y z ∧ y = Pt.q 0 ∧ z = Pt.p 0)
      (fun x z => by refine ex_at (C := C) (P := fun y => N x.1 y ∧ N y z.1 ∧ y = Pt.q 0 ∧ z.1 = Pt.p 0) fun _ => ?_; exact and_of Iff.rfl (and_of Iff.rfl Iff.rfl)) (two_by fun _ _ _ _ h => .inr h.2.1))
    (ex_is (pt (.p 0)) (ex_is (pt (.q 0)) (ex_is (pt (.p 0)) (and_is (fun n => n (.inl rfl)) (and_is (fun n => n (.inr rfl)) fun n => n ⟨rfl, rfl⟩)))))))
/-- ✱34·35 `∃̇!R . ᗡ‘R ⊂ D‘P . ⊃ . ∃̇!R | P` -/
theorem not_34_35_pairs : notTheorem% q34_35 MatrixPairs := lacksOfPairs% q34_35 fitAll [N2, N2]
  (fun V R P => QF.and (QF.and (noProd R P) (QF.and (allCdom R) (allDom P))) (QF.and (QF.and (GivenD V .ind .ind) (GivenConvD V .ind .ind)) (QF.and (some2 R) (hasAll1 V .ind))))
  (and_is (and_is N_noProd (and_is N_cdom N_dom)) (and_is (and_is (D_true fit) (convD_true fit)) (and_is N_some V1_has)))
/-- ✱34·351 `∃̇!R . D‘R ⊂ ᗡ‘P . ⊃ . ∃̇!P | R` -/
theorem not_34_351_pairs : notTheorem% q34_351 MatrixPairs := lacksOfPairs% q34_351 fitAll [N2, N2]
  (fun V R P => QF.and (QF.and (noProd P R) (QF.and (allCdom P) (allDom R))) (QF.and (QF.and (GivenD V .ind .ind) (GivenConvD V .ind .ind)) (QF.and (some2 R) (hasAll1 V .ind))))
  (and_is (and_is N_noProd (and_is N_cdom N_dom)) (and_is (and_is (D_true fit) (convD_true fit)) (and_is N_some V1_has)))
/-- ✱34·361 `∃̇!R . D‘R ⊂ ᗡ‘P . ᗡ‘R ⊂ D‘Q . ⊃ . ∃̇!P | R | Q` -/
theorem not_34_361_pairs : notTheorem% q34_361 MatrixPairs := lacksOfPairs% q34_361 fitAll [N2, N2, N2]
  (fun V P R Q => QF.and (QF.and (noProd P R) (QF.and (QF.and (allCdom P) (allDom Q)) (QF.and (allDom R) (allCdom R))))
    (QF.and (QF.and (GivenD V .ind .ind) (GivenConvD V .ind .ind)) (QF.and (some2 R) (hasAll1 V .ind))))
  (and_is (and_is N_noProd (and_is (and_is N_cdom N_dom) (and_is N_dom N_cdom))) (and_is (and_is (D_true fit) (convD_true fit)) (and_is N_some V1_has)))
/-- ✱34·4 `b = P‘c . c = Q‘z . ⊃ . b = (P | Q)‘z` -/
theorem not_34_4_either : (notTheorem% q34_4 MatrixIndividuals) ∧ notTheorem% q34_4 MatrixContexts := lacksBoth% q34_4 fit [Prev2, Next2, pt (.p 0), pt (.r 0), pt (.p 0)]
  (fun _ P Q u w z => QF.and (noProd P Q) (QF.and (only P w u) (only Q z w))) (and_is id_noProd (and_is only_P only_Q))
/-- ✱34·41 `E!P‘Q‘z . ⊃ . P‘Q‘z = (P | Q)‘z` -/
theorem not_34_41_either : (notTheorem% q34_41 MatrixIndividuals) ∧ notTheorem% q34_41 MatrixContexts := lacksBoth% q34_41 fit [Prev2, Next2, pt (.p 0)]
  (fun _ P Q z => QF.and (noProd P Q) (ex fun c => .all fun x => iff (ex fun w => QF.and (only Q z w) (.app2 P x w)) (ident x c)))
  (and_is id_noProd (ex_is (pt (.p 0)) fun x => iff_of (two_steps x) (ident_at x _) Iff.rfl))
/-- ✱34·5 `xR²y . ≡ . (∃z) . xRz . zRy` -/
theorem not_34_5_either : (notTheorem% q34_5 MatrixIndividuals) ∧ notTheorem% q34_5 MatrixContexts := lacksBoth% q34_5 fit [N2, pt (.p 0), pt (.p 0)]
  (fun _ R x y => QF.and (noProd R R) (ex fun z => QF.and (.app2 R x z) (.app2 R z y))) (and_is N_noProd (ex_is (pt (.q 0)) (and_is (fun n => n (.inl rfl)) fun n => n (.inr rfl))))
/-- ✱34·51 `xR³y . ≡ . (∃z, w) . xRz . zRw . wRy` -/
theorem not_34_51_either : (notTheorem% q34_51 MatrixIndividuals) ∧ notTheorem% q34_51 MatrixContexts := lacksBoth% q34_51 fit [N2, pt (.p 0), pt (.p 0)]
  (fun _ R x y => QF.and (noProd R R) (ex fun z => ex fun w => QF.and (.app2 R x z) (QF.and (.app2 R z w) (.app2 R w y))))
  (and_is N_noProd (ex_is (pt (.q 0)) (ex_is (pt (.r 0)) (and_is (fun n => n (.inl rfl)) (and_is (fun n => n (.inl rfl)) fun n => n (.inl rfl))))))
/-- ✱34·52 `R³ = R | R²`: here R² is given, and R³ is not. -/
theorem not_34_52_either : (notTheorem% q34_52 MatrixIndividuals) ∧ notTheorem% q34_52 MatrixContexts := lacksBoth% q34_52 fit [Next2]
  (fun V R => .neg (ex fun W : V (Ty.pred2 .ind .ind) => .all fun x => .all fun z => iff (.app2 W x z) (ex fun y => QF.and (ex fun U => QF.and (isProd R R U) (.app2 U x y)) (.app2 R y z))))
  (no_two fit (ρ := fun x z => ∃ y, Next y x ∧ Next y z) (fun x z => ex_at (P := fun y => Next y x.1 ∧ Next y z.1) fun y => and_of
    ⟨fun h c => (struct _ C).holds_ex.mp h fun ⟨U, h⟩ => have ⟨h1, h2⟩ := (struct _ C).holds_and.mp h
        (prod_at Next2 Next2 x y).mp (((struct _ C).holds_iff.mp (h1 x y)).mp h2) fun h => c ((Next_sq _ _).mp h),
     fun h => by refine ex_is Prev2 (and_is (fun x z => ?_) h); exact iff_of Iff.rfl (prod_at Next2 Next2 x z) (Next_sq x.1 z.1).symm⟩ Iff.rfl) not_id)
/-- ✱34·54 `xRx . ⊃ . xR²x` -/
theorem not_34_54_either : (notTheorem% q34_54 MatrixIndividuals) ∧ notTheorem% q34_54 MatrixContexts := lacksBoth% q34_54 fit [L2, pt (.p 0)]
  (fun _ R x => QF.and (noProd R R) (.app2 R x x)) (and_is (noProd_true fit (not_two (fun m => ⟨.q m, .inl (.inl rfl), .inl (.inr rfl)⟩) fun _ _ ⟨y, h, k⟩ => L_same y h k))
    fun n => n (.inr ⟨rfl, rfl⟩))
/-- ✱34·55 `R² ⪽ S . ≡ : xRy . yRz . ⊃_{x,y,z} . xSz` -/
theorem not_34_55_either : (notTheorem% q34_55 MatrixIndividuals) ∧ notTheorem% q34_55 MatrixContexts := lacksBoth% q34_55 fit [N2, O2]
  (fun _ R S => QF.and (noProd R R) (ex fun x => ex fun y => ex fun z => QF.and (.app2 R x y) (QF.and (.app2 R y z) (.neg (.app2 S x z)))))
  (and_is N_noProd (ex_is (pt (.p 0)) (ex_is (pt (.q 0)) (ex_is (pt (.r 0)) (and_is (fun n => n (.inl rfl)) (and_is (fun n => n (.inl rfl)) (O2_none _ _)))))))
/-- ✱34·6 `(R ∩̇ S)² ⪽ R² ∩̇ S²` -/
theorem not_34_6_either : (notTheorem% q34_6 MatrixIndividuals) ∧ notTheorem% q34_6 MatrixContexts := lacksBoth% q34_6 fit [N2, A2]
  (fun V R S => QF.and (noProd R R) (QF.and (ex fun T : V (Ty.pred2 .ind .ind) => .all fun x => .all fun z =>
      iff (.app2 T x z) (ex fun y => QF.and (QF.and (.app2 R x y) (.app2 S x y)) (QF.and (.app2 R y z) (.app2 S y z))))
    (ex fun x => ex fun y => ex fun z => QF.and (QF.and (.app2 R x y) (.app2 S x y)) (QF.and (.app2 R y z) (.app2 S y z)))))
  (and_is N_noProd (and_is (has_two fit (ρ := fun x z => ∃ y, (N x y ∧ Two x ∧ Two y) ∧ N y z ∧ Two y ∧ Two z)
      (fun x z => by refine ex_at (C := C) (P := fun y => (N x.1 y ∧ Two x.1 ∧ Two y) ∧ N y z.1 ∧ Two y ∧ Two z.1) fun _ => ?_; exact and_of (and_of Iff.rfl Iff.rfl) (and_of Iff.rfl Iff.rfl))
      (two_by fun _ _ _ h _ => h.2.2))
    (ex_is (pt (.p 0)) (ex_is (pt (.q 0)) (ex_is (pt (.p 0)) (and_is (and_is (fun n => n (.inl rfl)) fun n => n ⟨.inl rfl, .inr rfl⟩)
      (and_is (fun n => n (.inr rfl)) fun n => n ⟨.inr rfl, .inl rfl⟩)))))))
/-- ✱34·62 `(R ⊍ S)² = R² ⊍ R | S ⊍ S | R ⊍ S²` -/
theorem not_34_62_either : (notTheorem% q34_62 MatrixIndividuals) ∧ notTheorem% q34_62 MatrixContexts := lacksBoth% q34_62 fit [N2, N2]
  (fun V R S => .neg (ex fun T : V (Ty.pred2 .ind .ind) => .all fun x => .all fun z =>
    iff (.app2 T x z) (ex fun y => QF.and (.or (.app2 R x y) (.app2 S x y)) (.or (.app2 R y z) (.app2 S y z)))))
  (no_two fit (ρ := fun x z => ∃ y, (N x y ∨ N x y) ∧ (N y z ∨ N y z)) (fun x z => by refine ex_at (C := C) (P := fun y => (N x.1 y ∨ N x.1 y) ∧ (N y z.1 ∨ N y z.1)) fun _ => ?_; exact and_of (or_of Iff.rfl Iff.rfl) (or_of Iff.rfl Iff.rfl))
    (not_two (fun m => ⟨.q m, .inl (.inl rfl), .inl (.inr rfl)⟩) fun _ _ ⟨y, h, k⟩ => N_same y (h.elim id id) (k.elim id id)))
/-- ✱34·73 `C‘P ∩ C‘Q = Λ . ⊃ . (P ⊍ Q)² = P² ⊍ Q²` -/
theorem not_34_73_pairs : notTheorem% q34_73 MatrixPairs := lacksOfPairs% q34_73 fitAll [N2, O2]
  (fun V P Q => QF.and (.neg (ex fun T : V (Ty.pred2 .ind .ind) => .all fun x => .all fun z =>
      iff (.app2 T x z) (ex fun y => QF.and (.or (.app2 P x y) (.app2 Q x y)) (.or (.app2 P y z) (.app2 Q y z)))))
    (QF.and (QF.and (GivenC V .ind) (QF.and (hasAll1 V .ind) (hasNone1 V .ind))) (QF.and (allDom P) (none2 Q))))
  (and_is (no_two fit (ρ := fun x z => ∃ y, (N x y ∨ False) ∧ (N y z ∨ False)) (fun x z => by refine ex_at (C := C) (P := fun y => (N x.1 y ∨ False) ∧ (N y z.1 ∨ False)) fun _ => ?_; exact and_of (or_of Iff.rfl Iff.rfl) (or_of Iff.rfl Iff.rfl))
    (not_two (fun m => ⟨.q m, .inl (.inl rfl), .inl (.inr rfl)⟩) fun _ _ ⟨y, h, k⟩ => N_same y (h.elim id False.elim) (k.elim id False.elim)))
    (and_is (and_is (C_true fit) (and_is V1_has no_has)) (and_is N_dom O2_none)))
/-- ✱34·8 `R = R̆ . R² ⪽ R . ⊃ . R = R² = R | R̆` -/
theorem not_34_8_either : (notTheorem% q34_8 MatrixIndividuals) ∧ notTheorem% q34_8 MatrixContexts := lacksBoth% q34_8 fit [N2]
  (fun _ R => QF.and (noProd R R) (symm2 R)) (and_is N_noProd (symm2_true N_symm))
/-- ✱34·81 `R = R̆ . R² ⪽ R . ≡ . R = R̆ . R² = R` -/
theorem not_34_81_either : (notTheorem% q34_81 MatrixIndividuals) ∧ notTheorem% q34_81 MatrixContexts := lacksBoth% q34_81 fit [N2]
  (fun _ R => QF.and (noProd R R) (symm2 R)) (and_is N_noProd (symm2_true N_symm))
namespace NoProduct
variable {m : Bool}
/-- x and y have R to the same, and x has it not to y -/
abbrev alike (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (x y : V .ind) : QF V := QF.and (noProd R R) (QF.and (symm2 R) (QF.and (GivenD V .ind .ind)
  (QF.and (hasAll1 V .ind) (QF.and (allDom R) (QF.and (GivenFrom (pf2 R)) (QF.and (.all fun z => iff (.app2 R x z) (.app2 R y z)) (.neg (.app2 R x y))))))))
theorem alike_true : holds (alike (den false C) N2 (pt (.p 0)) (pt (.p 0))) := and_is N_noProd (and_is (symm2_true N_symm) (and_is (D_true fit) (and_is V1_has (and_is N_dom
  (and_is (from_true fit N2 fun _ _ => trivial) (and_is (fun _ => (struct false C).holds_iff.mpr Iff.rfl) fun n => n fun h => h.elim False.elim False.elim))))))
end NoProduct
/-- ✱34·84 `R = R̆ . R² ⪽ R . y ∈ D‘R . R⃖‘x = R⃖‘y . ⊃ . xRy` -/
theorem not_34_84_pairs : notTheorem% q34_84 MatrixPairs := lacksOfPairs% q34_84 fitAll [N2, pt (.p 0), pt (.p 0)] alike alike_true
/-- ✱34·841 `R = R̆ . R² ⪽ R . x ∈ D‘R . R⃖‘x = R⃖‘y . ⊃ . xRy` -/
theorem not_34_841_pairs : notTheorem% q34_841 MatrixPairs := lacksOfPairs% q34_841 fitAll [N2, pt (.p 0), pt (.p 0)] alike alike_true

/-! ## Propositions of ✱35 to ✱37 about products -/
/-- ✱35·26, whose first equation is `(α ↿ R) | (S ↾ β) = α ↿ (R | S) ↾ β` -/
theorem not_35_26_either : (notTheorem% q35_26 MatrixIndividuals) ∧ notTheorem% q35_26 MatrixContexts := lacksBoth% q35_26 fit [V1, N2, N2, V1]
  (fun V α R S β => .neg (ex fun T : V (Ty.pred2 .ind .ind) => .all fun x => .all fun z =>
    iff (.app2 T x z) (ex fun y => QF.and (QF.and (.app1 α x) (.app2 R x y)) (QF.and (.app2 S y z) (.app1 β z)))))
  (no_two fit (ρ := fun x z => ∃ y, (True ∧ N x y) ∧ N y z ∧ True) (fun x z => by refine ex_at (C := C) (P := fun y => (True ∧ N x.1 y) ∧ N y z.1 ∧ True) fun _ => ?_; exact and_of (and_of Iff.rfl Iff.rfl) (and_of Iff.rfl Iff.rfl))
    (not_two (fun m => ⟨.q m, ⟨trivial, .inl rfl⟩, .inr rfl, trivial⟩) fun _ _ ⟨y, h, k⟩ => N_same y h.2 k.1))
/-- ✱35·48 `ᗡ‘P ⊂ α . ⊃ . P | (α ↿ R) = P | R` -/
theorem not_35_48_pairs : notTheorem% q35_48 MatrixPairs := lacksOfPairs% q35_48 fitAll [N2, V1, N2]
  (fun V P α R => QF.and (noProd P R) (QF.and (all1 α) (QF.and (allCdom P) (GivenConvD V .ind .ind)))) (and_is N_noProd (and_is V1_all (and_is N_cdom (convD_true fit))))
/-- ✱35·481 `D‘R ⊂ β . ⊃ . (P ↾ β) | R = P | R` -/
theorem not_35_481_pairs : notTheorem% q35_481 MatrixPairs := lacksOfPairs% q35_481 fitAll [N2, V1, N2]
  (fun V P β R => QF.and (noProd P R) (QF.and (all1 β) (QF.and (allDom R) (GivenD V .ind .ind)))) (and_is N_noProd (and_is V1_all (and_is N_dom (D_true fit))))
namespace NoProduct
variable {m : Bool}
/-- the product of P and Q, both limited to α: that it is given, and that it is not null -/
abbrev within (V : Ty → Type) (P Q : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) (x y z : V .ind) : QF V :=
  QF.and (QF.and (QF.and (.app1 α x) (.app2 P x y)) (.app1 α y)) (QF.and (QF.and (.app1 α y) (.app2 Q y z)) (.app1 α z))
abbrev limited (V : Ty → Type) (P Q : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) : QF V := QF.and (noProd P Q)
  (QF.and (ex fun T : V (Ty.pred2 .ind .ind) => .all fun x => .all fun z => iff (.app2 T x z) (ex fun y => within V P Q α x y z)) (ex fun x => ex fun y => ex fun z => within V P Q α x y z))
theorem limited_true : holds (m := m) (limited (den m C) N2 N2 A1) := and_is N_noProd (and_is
  (has_two fit (ρ := fun x z => ∃ y, ((Two x ∧ N x y) ∧ Two y) ∧ (Two y ∧ N y z) ∧ Two z)
    (fun x z => by refine ex_at (C := C) (P := fun y => ((Two x.1 ∧ N x.1 y) ∧ Two y) ∧ (Two y ∧ N y z.1) ∧ Two z.1) fun _ => ?_; exact and_of (and_of (and_of Iff.rfl Iff.rfl) Iff.rfl) (and_of (and_of Iff.rfl Iff.rfl) Iff.rfl))
    (two_by fun _ _ _ h _ => h.2))
  (ex_is (pt (.p 0)) (ex_is (pt (.q 0)) (ex_is (pt (.p 0)) (and_is (and_is (and_is (fun n => n (.inl rfl)) fun n => n (.inl rfl)) fun n => n (.inr rfl))
    (and_is (and_is (fun n => n (.inr rfl)) fun n => n (.inr rfl)) fun n => n (.inl rfl)))))))
end NoProduct
/-- ✱36·22 `(P ⥏ α) | (Q ⥏ α) ⪽ (P | Q) ⥏ α` -/
theorem not_36_22_either : (notTheorem% q36_22 MatrixIndividuals) ∧ notTheorem% q36_22 MatrixContexts := lacksBoth% q36_22 fit [N2, N2, A1] limited limited_true
/-- ✱36·35 `(P ⥏ α)² ⪽ (P²) ⥏ α` -/
theorem not_36_35_either : (notTheorem% q36_35 MatrixIndividuals) ∧ notTheorem% q36_35 MatrixContexts := lacksBoth% q36_35 fit [N2, A1] (fun V P α => limited V P P α) limited_true
/-- ✱37·321 `ᗡ‘P ⊂ D‘Q . ⊃ . D‘(P | Q) = D‘P` -/
theorem not_37_321_pairs : notTheorem% q37_321 MatrixPairs := lacksOfPairs% q37_321 fitAll [N2, N2]
  (fun V P Q => QF.and (QF.and (noProd P Q) (QF.and (allCdom P) (allDom P))) (QF.and (allDom Q) (QF.and (QF.and (GivenD V .ind .ind) (GivenConvD V .ind .ind)) (hasAll1 V .ind))))
  (and_is (and_is N_noProd (and_is N_cdom N_dom)) (and_is N_dom (and_is (and_is (D_true fit) (convD_true fit)) V1_has)))
/-- ✱37·322 `D‘Q ⊂ ᗡ‘P . ⊃ . ᗡ‘(P | Q) = ᗡ‘Q` -/
theorem not_37_322_pairs : notTheorem% q37_322 MatrixPairs := lacksOfPairs% q37_322 fitAll [N2, N2]
  (fun V P Q => QF.and (QF.and (noProd P Q) (QF.and (allCdom P) (allCdom Q))) (QF.and (allDom Q) (QF.and (QF.and (GivenD V .ind .ind) (GivenConvD V .ind .ind)) (hasAll1 V .ind))))
  (and_is (and_is N_noProd (and_is N_cdom N_cdom)) (and_is N_dom (and_is (and_is (D_true fit) (convD_true fit)) V1_has)))
/-- ✱37·323 `ᗡ‘P = D‘Q . ⊃ . D‘(P | Q) = D‘P . ᗡ‘(P | Q) = ᗡ‘Q` -/
theorem not_37_323_pairs : notTheorem% q37_323 MatrixPairs := lacksOfPairs% q37_323 fitAll [N2, N2]
  (fun V P Q => QF.and (QF.and (noProd P Q) (QF.and (allCdom P) (allDom P))) (QF.and (allDom Q) (QF.and (QF.and (GivenD V .ind .ind) (GivenConvD V .ind .ind)) (hasAll1 V .ind))))
  (and_is (and_is N_noProd (and_is N_cdom N_dom)) (and_is N_dom (and_is (and_is (D_true fit) (convD_true fit)) V1_has)))
/-- ✱37·39 `R²‘‘α = R‘‘R‘‘α` -/
theorem not_37_39_either : (notTheorem% q37_39 MatrixIndividuals) ∧ notTheorem% q37_39 MatrixContexts := lacksBoth% q37_39 fit [N2, V1]
  (fun V R α => QF.and (QF.and (noProd R R) (SameMembers V))
    (ex fun x => ex fun y => QF.and (ex fun φ : V (Ty.pred1 .ind) => QF.and (.all fun x => iff (.app1 φ x) (ex fun y => QF.and (.app1 α y) (.app2 R x y))) (.app1 φ y)) (.app2 R x y)))
  (and_is (and_is N_noProd (same_members_true fit)) (ex_is (pt (.p 0)) (ex_is (pt (.q 0)) (and_is (ex_is V1 (and_is
    (fun x => iff_of Iff.rfl (ex_at (P := fun y => True ∧ N x.1 y) fun _ => and_of Iff.rfl Iff.rfl) ⟨fun _ => have ⟨y, h⟩ := N_all x.1; ⟨y, trivial, h⟩, fun _ => trivial⟩) fun n => n trivial))
    fun n => n (.inl rfl)))))
end WithoutRed
end PM

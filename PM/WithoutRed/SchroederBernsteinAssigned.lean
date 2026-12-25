import PM.WithoutRed.SchroederBernsteinOrder
/-!
  What would be enough for the Schröder-Bernstein theorem, ✱73·88, with a predicative correlation (docs/SCHROEDER_BERNSTEIN.md).

  Where matrices are granted, it is enough that the chain of PM/WithoutRed/SchroederBernsteinOrder.lean, which is made as Zermelo makes p‘κ, agrees with a predicative function (`from_chain`).

  A case in which it does. PM says of f!(φ!ẑ, x): "if f!(φ!ẑ, x) contains a first-order function as apparent variable, the assignment of a value to φ!ẑ gives us a second-order function of x" (Introduction, p. 55). This is about the
  order of the function that results. Whether some predicative function agrees with it is another question, which PM keeps apart (p. 59). Let it be granted that one does: `sysWithinAssigned` grants what the system of the third reading does, and
  also that for every predicative F and every c some predicative function of x agrees with F!(c, x). On the third reading (μ) : κ!μ . ⊃ . μ!x is a predicative function of κ and x. Its apparent variable is of the kind that κ presupposes. So, with
  κ assigned, it has a predicative representative as a function of x, that is, p‘κ is given (`chain_assigned`), and ✱73·88 with a predicative correlation is a theorem (`assigned_73_88`).

  The rule is an instance of ✱12·1, and a strong one. With it, (φ) . F!(φ!ẑ, x) and (∃φ) . F!(φ!ẑ, x) agree with predicative functions of x (`assigned_all`, `assigned_ex`), and these are the forms to which PM brings the second-order functions of x
  (p. 56). It gives ✱12·1 for every function of one argument that is written out with predicative letters (`assigned_12_1`, PM/WithoutRed/SchroederBernsteinRule.lean), since it gives
  the domain of every predicative relation. Whether it gives ✱12·11 in this system, or ✱12·1 for a letter for a second-order function, is not asked here.

  In this system too no predicative function of one or of two individuals has an apparent variable other than for individuals, if F!(c, x) counts as having none (`assigned_only_individuals`). So the theorem does not fail
  in every system of which that is true. The bound `IndividualsOnly` of `fails_73_88` asks more: on the second reading of F! it leaves F!(c, x) out, and on the first it limits F!(φ!ẑ, x) in the same way for each φ.
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type} {S : Sys V}
/-! ## If the chain is given -/
/-- what follows from each, if there is one -/
theorem from_ex {τ : Ty} {A : V τ → QF V} {q : QF V} (h : QThm S (ex A)) (k : ∀ d, QThm S (imp (A d) q)) : QThm S q := QThm.mp h (QThm.mp (q10_11 k) (qiffMp (q10_23 A q)))
theorem from_ex_imp {τ : Ty} {A : V τ → QF V} {p q : QF V} (h : QThm S (ex A)) (k : ∀ d, QThm S (imp p (imp (A d) q))) : QThm S (imp p q) :=
  from_ex h fun d => QThm.mp (k d) (QL.t2_04 _ _ _)
section
variable (U ρ E : V .ind → V .ind → QF V) (a : V .ind → QF V)
/-! A relation that agrees with one that correlates α with β does so too. -/
theorem agree_left : QThm S (imp (fiff2 U ρ) (imp (.all fun x => .all fun x' => .all fun y => imp (U x y) (imp (U x' y) (E x x')))
    (.all fun x => .all fun x' => .all fun y => imp (ρ x y) (imp (ρ x' y) (E x x'))))) := byLogic% 20000
theorem agree_right : QThm S (imp (fiff2 U ρ) (imp (.all fun x => .all fun y => .all fun y' => imp (U x y) (imp (U x y') (E y y')))
    (.all fun x => .all fun y => .all fun y' => imp (ρ x y) (imp (ρ x y') (E y y'))))) := byLogic% 20000
theorem agree_dom : QThm S (imp (fiff2 U ρ) (imp (.all fun x => iff (a x) (ex fun y => U x y)) (.all fun x => iff (a x) (ex fun y => ρ x y)))) := byLogic% 20000
theorem agree_cdom : QThm S (imp (fiff2 U ρ) (imp (.all fun y => iff (a y) (ex fun x => U x y)) (.all fun y => iff (a y) (ex fun x => ρ x y)))) := byLogic% 20000
theorem agree_four (h p q r s p' q' r' s' : QF V) : QThm S (imp (imp h (imp p p')) (imp (imp h (imp q q')) (imp (imp h (imp r r')) (imp (imp h (imp s s'))
    (imp h (imp (QF.and (QF.and (QF.and p q) r) s) (QF.and (QF.and (QF.and p' q') r') s'))))))) := byLogic% 20000
end
theorem agree_correlates (U : V .ind → V .ind → QF V) (ρ : V (Ty.pred2 .ind .ind)) (α β : V (Ty.pred1 .ind)) :
    QThm S (imp (fiff2 U fun x y => .app2 ρ x y) (imp (correlatesBy U α β) (correlates ρ α β))) :=
  QThm.mp (agree_cdom U (fun x y => .app2 ρ x y) fun y => .app1 β y) (QThm.mp (agree_dom U (fun x y => .app2 ρ x y) fun x => .app1 α x)
    (QThm.mp (agree_right U (fun x y => .app2 ρ x y) ident) (QThm.mp (agree_left U (fun x y => .app2 ρ x y) ident) (agree_four _ _ _ _ _ _ _ _ _))))
theorem joined_step (c f r a t ρ : QF V) : QThm S (imp (iff (.or (QF.and f r) (QF.and (QF.and a (.neg f)) t)) ρ) (imp (iff c f)
    (iff (.or (QF.and c r) (QF.and (QF.and a (.neg c)) t)) ρ))) := byLogic% 20000
variable (R T : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind))
/-- Where matrices are granted, the correlation agrees with a predicative relation if the chain agrees with a predicative class. -/
theorem joined_of_chain (hS : Low false S) (h : Rep1 S (chain R T α)) : Rep2 S (joined R T α) := from_ex h fun f =>
  have m : Rep2 S fun x y => .or (QF.and (.app1 f x) (.app2 R x y)) (QF.and (QF.and (.app1 α x) (.neg (.app1 f x))) (.app2 T y x)) := rep2_built hS _
    (.or (.neg (.or (.neg (.fst f)) (.neg (.app2 R)))) (.neg (.or (.neg (.neg (.or (.neg (.fst α)) (.neg (.neg (.fst f)))))) (.neg (.swap T)))))
  from_ex_imp m fun ρ =>
    have each : QThm S (imp (QF.and (fiff (chain R T α) fun x => .app1 f x)
        (fiff2 (fun x y => .or (QF.and (.app1 f x) (.app2 R x y)) (QF.and (QF.and (.app1 α x) (.neg (.app1 f x))) (.app2 T y x))) fun x y => .app2 ρ x y))
        (fiff2 (joined R T α) fun x y => .app2 ρ x y)) :=
      q10_11_21 fun x => q10_11_21 fun y => of_both (qsyl (QL.t3_27 _ _) (q11_1 _ x y)) (qsyl (QL.t3_26 _ _) (q10_1 _ x))
        (joined_step (chain R T α x) (.app1 f x) (.app2 R x y) (.app1 α x) (.app2 T y x) (.app2 ρ x y))
    QThm.mp (qsyl each (q10_24 (fun ρ : V (Ty.pred2 .ind .ind) => fiff2 (joined R T α) fun x y => .app2 ρ x y) ρ)) (QL.t3_3 _ _ _)
/-- ✱73·88 with a predicative correlation, where matrices are granted and the chain agrees with a predicative function -/
theorem from_chain (hS : Low false S) (h : Rep1 S (chain R T α)) (β γ δ : V (Ty.pred1 .ind)) : QThm S (written_73_88 R T α β γ δ) := from_ex (joined_of_chain R T α hS h) fun ρ =>
  QThm.mp (qsyl (of_both (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (second_order_73_88 hS R T γ δ)) (agree_correlates (joined R T α) ρ α β))
    (q10_24 (fun U : V (Ty.pred2 .ind .ind) => correlates U α β) ρ)) (QL.t3_3 _ _ _)
end

/-! ## A system in which it is -/
section
variable {V : Ty → Type}
/-- ψ is F!(c, x) for some predicative F and some c. -/
def Assigned {a : Ty} (ψ : V a → QF V) : Prop := ∃ (b : Ty) (F : V (Ty.pred2 b a)) (c : V b), ψ = fun x => .app2 F c x
/-- The system of the third reading, and besides, for each predicative F and each c, a predicative function of x that agrees with F!(c, x). -/
abbrev sysWithinAssigned : Sys V := Sys.predicative ⟨fun k ψ => k = 0 ∧ (Within .presupposed ψ ∨ Assigned ψ), fun k ψ => k = 0 ∧ Within2 .presupposed ψ⟩
theorem presupposes_withinAssigned : Presupposes .presupposed (sysWithinAssigned (V := V)) := ⟨rfl, fun _ h => ⟨rfl, .inl h⟩, fun _ h => ⟨rfl, h⟩⟩
variable (R T : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind))
/-- κ, the class of the predicative classes over which the chain is taken, is given: its apparent variables are individuals. -/
theorem kappa_given : Rep1 (sysWithinAssigned (V := V)) (closedUnder R T α) := rep1_frm presupposes_withinAssigned
  (.neg (.or (.neg (.all .ind (.or (.neg (.app1 (.var α) (.place .z))) (.or (.neg (.neg (.neg (.all .ind (.neg (.app2 (.var T) (.place .z) (.place (.s .z)))))))) (.app1 (.place (.s .z)) (.place .z))))))
    (.neg (.all .ind (.all .ind (.all .ind (.or (.neg (.app1 (.place (.s (.s (.s .z)))) (.place (.s (.s .z))))) (.or (.neg (.app2 (.var R) (.place (.s (.s .z))) (.place (.s .z))))
      (.or (.neg (.app2 (.var T) (.place (.s .z)) (.place .z))) (.app1 (.place (.s (.s (.s .z)))) (.place .z)))))))))) ) rfl
/-- So is x ∈ p‘κ as a function of κ and x: its apparent variable is what κ presupposes. -/
theorem common_given : Rep2 (sysWithinAssigned (V := V)) fun (κ : V (Ty.pred1 (Ty.pred1 .ind))) (x : V .ind) => .all fun μ : V (Ty.pred1 .ind) => imp (.app1 κ μ) (.app1 μ x) :=
  rep2_frm presupposes_withinAssigned (.all (Ty.pred1 .ind) (.or (.neg (.app1 (.place (.s .z)) (.place .z))) (.app1 (.place .z) (.place (.s (.s .z)))))) rfl
theorem chain_step {S : Sys V} (C κ : V (Ty.pred1 .ind) → QF V) (F f : QF V) (x : V .ind) :
    QThm S (imp (iff (.all fun μ : V (Ty.pred1 .ind) => imp (κ μ) (.app1 μ x)) F) (imp (iff F f) (imp (.all fun μ => iff (C μ) (κ μ))
      (iff (.all fun μ => imp (C μ) (.app1 μ x)) f)))) := byLogic% 20000
/-- With κ assigned it agrees with a predicative function of x. So the chain agrees with a predicative class. -/
theorem chain_assigned : Rep1 (sysWithinAssigned (V := V)) (chain R T α) :=
  from_ex (kappa_given R T α) fun κ => from_ex_imp common_given fun F =>
    have sec : Rep1 (sysWithinAssigned (V := V)) fun x => .app2 F κ x := .compr1 rfl _ ⟨rfl, .inr ⟨_, F, κ, rfl⟩⟩
    from_ex sec fun f =>
      have each (x : V .ind) := of_both (S := sysWithinAssigned (V := V)) (H := QF.and (QF.and (fiff (fun x : V .ind => QF.app2 F κ x) fun x => .app1 f x) (fiff (closedUnder R T α) fun μ => .app1 κ μ))
          (fiff2 (fun (κ : V (Ty.pred1 (Ty.pred1 .ind))) (x : V .ind) => QF.all fun μ : V (Ty.pred1 .ind) => imp (.app1 κ μ) (.app1 μ x)) fun κ x => .app2 F κ x))
        (qsyl (QL.t3_27 _ _) (q11_1 _ κ x)) (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (q10_1 _ x)) (chain_step (closedUnder R T α) (fun μ => .app1 κ μ) (.app2 F κ x) (.app1 f x) x)
      have h := qsyl (q10_11_21 fun x => qimpMpH (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (each x)) (q10_24 (fun f : V (Ty.pred1 .ind) => fiff (chain R T α) fun x => .app1 f x) f)
      QThm.mp (QThm.mp h (QL.t3_3 _ _ _)) (QL.t3_3 _ _ _)
/-- In this system, which has neither axiom of reducibility as a primitive proposition, ✱73·88, written out, is a theorem with a predicative correlation. -/
theorem assigned_73_88 (β γ δ : V (Ty.pred1 .ind)) : QThm (sysWithinAssigned (V := V)) (written_73_88 R T α β γ δ) :=
  from_chain R T α presupposes_withinAssigned.low (chain_assigned R T α) β γ δ

/-! ## What else the rule gives -/
section
variable {V : Ty → Type}
theorem assigned_step (p q r : QF V) : QThm (sysWithinAssigned (V := V)) (imp (iff p q) (imp (iff q r) (iff p r))) := byLogic% 2000
/-- If A(H, x) is granted as a function of H and x, then with F for H it agrees with a predicative function of x. -/
theorem assigned_form {A : V (Ty.pred2 (Ty.pred1 .ind) .ind) → V .ind → QF V} (g : Rep2 (sysWithinAssigned (V := V)) A) (F : V (Ty.pred2 (Ty.pred1 .ind) .ind)) :
    Rep1 (sysWithinAssigned (V := V)) (A F) := from_ex g fun G =>
  have sec : Rep1 (sysWithinAssigned (V := V)) fun x => .app2 G F x := .compr1 rfl _ ⟨rfl, .inr ⟨_, G, F, rfl⟩⟩
  from_ex_imp sec fun f =>
    have each : QThm (sysWithinAssigned (V := V)) (imp (QF.and (fiff2 A fun H x => .app2 G H x) (fiff (fun x => .app2 G F x) fun x => .app1 f x)) (fiff (A F) fun x => .app1 f x)) :=
      q10_11_21 fun x => of_both (qsyl (QL.t3_26 _ _) (q11_1 _ F x)) (qsyl (QL.t3_27 _ _) (q10_1 _ x)) (assigned_step _ _ _)
    QThm.mp (qsyl each (q10_24 (fun f : V (Ty.pred1 .ind) => fiff (A F) fun x => .app1 f x) f)) (QL.t3_3 _ _ _)
/-- Of a function (φ) . F!(φ!ẑ, x) of an individual x, F being predicative, the rule gives what ✱12·1 says: a predicative function agrees with it. -/
theorem assigned_all (F : V (Ty.pred2 (Ty.pred1 .ind) .ind)) : Rep1 (sysWithinAssigned (V := V)) fun x : V .ind => .all fun φ : V (Ty.pred1 .ind) => .app2 F φ x :=
  assigned_form (rep2_frm presupposes_withinAssigned (.all (Ty.pred1 .ind) (.app2 (.place (.s .z)) (.place .z) (.place (.s (.s .z))))) rfl) F
/-- So it does of (∃φ) . F!(φ!ẑ, x). These are the two forms to which PM brings the second-order functions of x (p. 56). -/
theorem assigned_ex (F : V (Ty.pred2 (Ty.pred1 .ind) .ind)) : Rep1 (sysWithinAssigned (V := V)) fun x : V .ind => ex fun φ : V (Ty.pred1 .ind) => .app2 F φ x :=
  assigned_form (rep2_frm presupposes_withinAssigned (.neg (.all (Ty.pred1 .ind) (.neg (.app2 (.place (.s .z)) (.place .z) (.place (.s (.s .z))))))) rfl) F
end

/-! ## Its predicative functions of individuals -/
/-- a formula whose apparent variables are all individuals; what is applied, and to what, is not limited -/
inductive OnlyIndividuals : QF V → Prop where
  | atom (P : String) (xs : List (V .ind)) : OnlyIndividuals (.atom P xs)
  | app1 {a : Ty} {k : Nat} (f : V (.fn1 a k)) (x : V a) : OnlyIndividuals (.app1 f x)
  | app2 {a b : Ty} {k : Nat} (f : V (.fn2 a b k)) (x : V a) (y : V b) : OnlyIndividuals (.app2 f x y)
  | neg {p : QF V} : OnlyIndividuals p → OnlyIndividuals (.neg p)
  | or {p q : QF V} : OnlyIndividuals p → OnlyIndividuals q → OnlyIndividuals (.or p q)
  | all {φ : V .ind → QF V} : (∀ z, OnlyIndividuals (φ z)) → OnlyIndividuals (.all φ)
theorem Frm.onlyIndividuals {P : Ty → Bool} (hP : ∀ τ, P τ = true → τ.ord ≤ 0) {n : Nat} : {Γ : List Ty} → (A : Frm V Γ) → A.Ok P n → ∀ e, OnlyIndividuals (A.den e)
  | _, .atom _ _, _, _ => .atom _ _
  | _, .app1 _ _, _, _ => .app1 _ _
  | _, .app2 _ _ _, _, _ => .app2 _ _ _
  | _, .neg A, h, e => .neg (onlyIndividuals hP A h e)
  | _, .or A B, h, e => .or (onlyIndividuals hP A h.1 e) (onlyIndividuals hP B h.2 e)
  | _, .all .ind A, h, e => .all fun z => onlyIndividuals hP A h.2 (z, e)
  | _, .all (.fn1 _ _) _, h, _ => nomatch ind_of_ord (hP _ h.1)
  | _, .all (.fn2 _ _ _) _, h, _ => nomatch ind_of_ord (hP _ h.1)
/-- The system has neither ✱12·1 nor ✱12·11, and what it grants as a predicative function of one or of two individuals has no apparent variables but individuals. -/
theorem assigned_only_individuals : (sysWithinAssigned (V := V)).red = false ∧ (∀ ψ : V .ind → QF V, sysWithinAssigned.style.adm1 0 ψ → ∀ x, OnlyIndividuals (ψ x)) ∧
    ∀ ψ : V .ind → V .ind → QF V, sysWithinAssigned.style.adm2 0 ψ → ∀ x y, OnlyIndividuals (ψ x y) :=
  ⟨rfl, fun _ h x => h.2.elim (fun ⟨A, k, e⟩ => e ▸ A.onlyIndividuals (fun _ => Apparent.ord _) k (x, ())) fun ⟨_, _, _, e⟩ => e ▸ .app2 _ _ _,
    fun _ ⟨_, A, k, e⟩ x y => e ▸ A.onlyIndividuals (fun _ => Apparent.ord2 _) k (x, y, ())⟩
end
end WithoutRed
end PM

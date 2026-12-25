import PM.WithoutRed.AllTypes
import PM.WithoutRed.Tableau
import PM.WithoutRed.Written
/-!
  The sum of a class of classes, granted at all types, gives back ✱12·1 for formulas about classes. After Marcel Crabbé.

  If s'κ is given for every predicative class of classes κ, at all types (`Sums`; ✱40·11 asserts it),
    (∃f) : (∃α) . α ∈ κ . x ∈ α . ≡ₓ . f!x
  then ✱12·1 holds of every formula in one place that is written out with predicative letters and in which no function of two arguments is applied
  (`rep1_of_sums`), if the system grants at least the formulas of PM/WithoutRed/Presupposed.lean that go by order (p. 56). For "matrix", as ✱12 has
  it (p. 172), nothing is shown here.

  The theorem is in substance Crabbé's, for his theory of classes: "La prédicativité dans les théories élémentaires", Logique et Analyse 1976,
  theorem 3a, p. 263. So is the proof: his lemma 5 (p. 263) is the same induction on how far the order is too high, by which the order is lowered by
  one, as PM says on p. 61. He has the class of the unit classes of the x with φx where the class of all α with α ⊂ φ is taken here; he asks for the
  sums of classes of unit classes only; and he shows that with n types only, n at least 3, sums are not enough (theorem 3b). What is different here: PM's
  orders, no axiom of extensionality, no identity of classes, and x = y as in ✱13·01.

  In detail. Let P(x) be written out, and κ the class of the α with α ⊂ P. If P is not granted, κ is nearer to being so, since its argument is of the
  next order; by induction it is given, and s'κ is P. For x is a member of s'κ if P(x), because the unit class of x is given: it is the complement of the
  sum of the classes to which x does not belong (`rep_unit`). That it is contained in P is that P(x) and x = y give P(y), and this is had from matrices
  (`mono_noApp2`).

  No function of two arguments is applied, since P(x) might then be F!(φ!ẑ, x), and whether this is a predicative function of x is what the readings of
  F! differ on (p. 55). Where it is granted, they may be applied (`rep1_of_sums_matrices`).
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V} {a b c : Ty}

/-- The sum of a predicative class of classes is given by a predicative function: x̂{(∃α) . α ∈ κ . x ∈ α}. -/
def Sums (S : Sys V) : Prop := ∀ (a : Ty) (K : V (Ty.pred1 (Ty.pred1 a))), Rep1 S fun x => ex fun α => QF.and (.app1 K α) (.app1 α x)
theorem Sums.of_rep {F : V (Ty.pred1 a) → QF V} (h : Sums S) (hF : Rep1 S F) : Rep1 S fun x => ex fun α => QF.and (F α) (.app1 α x) :=
  ex_use hF fun K => ex_use (h a K) fun f =>
    let P : V a → QF V := fun x => ex fun α => QF.and (F α) (.app1 α x)
    let Q : V a → QF V := fun x => ex fun α => QF.and (.app1 K α) (.app1 α x)
    have k : QThm S (imp (fiff F fun α => .app1 K α) (fiff P Q)) := q10_11_21 fun _ => ex_congr fun α =>
      and_congr' (q10_1 (fun α => iff (F α) (.app1 K α)) α) (imp_refl' _ _)
    QThm.mp (qimpImpTransR (qsyl k (QThm.mp (q10_301 P Q fun x => .app1 f x) (QL.t3_3 _ _ _))) (q10_24 (fun f => fiff P fun x => .app1 f x) f)) (QL.t2_04 _ _ _)

/-! ## The unit class of x -/
theorem rep1_not (hS : Low false S) {ψ : V a → QF V} (h : Rep1 S ψ) : Rep1 S fun x => .neg (ψ x) :=
  ex_use h fun f => ex_use (rep1_built hS _ (.neg (.app1 f))) fun g =>
    have k : QThm S (imp (fiff ψ fun x => .app1 f x) (fiff (fun x => .neg (ψ x)) fun x => .neg (.app1 f x))) :=
      q10_11_27 fun _ => qiffMp (QL.t4_11 _ _)
    QThm.mp (qimpImpTransR (qsyl k (QThm.mp (q10_301 _ _ fun x => .app1 g x) (QL.t3_3 _ _ _)))
      (q10_24 (fun f => fiff (fun x => .neg (ψ x)) fun x => .app1 f x) g)) (QL.t2_04 _ _ _)
/-- ŷ(x = y) is given, since y is not x if some predicative function is true of y and not of x. -/
theorem rep_unit (hS : Low false S) (h : Sums S) (x : V a) : Rep1 S fun y => ident x y :=
  have hs := rep1_not hS (h.of_rep (F := fun α : V (Ty.pred1 a) => .neg (.app1 α x)) (rep1_built hS _ (.neg (.arg1 x))))
  rep1_congr _ _ (fun y => qiffI
    -- α!y . ∼α!x would give, with x = y, what contradicts it
    (QThm.mp (QThm.mp (q10_11 fun α => QThm.mp (mono_rep_neg (fun x => .app1 α x) (rep1_built hS _ (.neg (.app1 α))) x y) (clash _ _ _)) (qiffMp (q10_23 _ _))) (QL.t2_03 _ _))
    -- φ!x . ∼φ!y would give an α, to wit ∼φ, that is true of y and not of x
    (q10_11_21 fun φ => ex_use (rep1_built hS _ (.neg (.app1 φ))) fun α =>
      (byLogic% 2000 : QThm S (imp (fiff (fun z => .neg (.app1 φ z)) fun z => .app1 α z)
        (imp (.neg (ex fun α : V (Ty.pred1 a) => QF.and (.neg (.app1 α x)) (.app1 α y))) (imp (.app1 φ x) (.app1 φ y))))))) hs
where
  clash (e p q : QF V) : QThm S (imp (imp e (imp q p)) (imp (QF.and (.neg p) q) (.neg e))) := byLogic% 1000

/-! ## Identical terms -/
/-- No function of two arguments is applied in it. There may be arguments and apparent variables of the types of such functions. -/
def Frm.NoApp2 : {Γ : List Ty} → Frm V Γ → Prop
  | _, .atom _ _ => True
  | _, .app1 _ _ => True
  | _, .app2 _ _ _ => False
  | _, .neg A => A.NoApp2
  | _, .or A B => A.NoApp2 ∧ B.NoApp2
  | _, .all _ A => A.NoApp2
theorem Frm.NoApp2.put : {Γ Δ : List Ty} → {A : Frm V Γ} → A.NoApp2 → (ρ : TermsIn V Γ Δ) → (A.put ρ).NoApp2
  | _, _, .atom _ _, _, _ => trivial
  | _, _, .app1 _ _, _, _ => trivial
  | _, _, .app2 _ _ _, h, _ => h.elim
  | _, _, .neg A, h, ρ => put (A := A) h ρ
  | _, _, .or _ _, h, ρ => ⟨h.1.put ρ, h.2.put ρ⟩
  | _, _, .all τ _, h, ρ => Frm.NoApp2.put (Γ := τ :: _) h (ρ.under τ)
/-- `x = y . ⊃ : ψx . ≡ . ψy` -/
abbrev KeepsIdent (S : Sys V) (ψ : V a → QF V) : Prop := ∀ x y, QThm S (imp (ident x y) (iff (ψ x) (ψ y)))
theorem keeps_built (hS : Low false S) {ψ : V a → QF V} (h : Built false ψ) : KeepsIdent S ψ := fun x y =>
  iff_of_imp (mono_rep ψ (rep1_built hS ψ h) x y) (mono_rep_neg ψ (rep1_built hS _ h.neg) x y)
theorem keeps_app1 (hS : Low false S) {b : Ty} {k : Nat} {F : V a → V (.fn1 b k)} {X : V a → V b} (hF : View a F) (hX : View a X)
    (h : (∃ c, X = fun _ => c) ∨ k = 0) : KeepsIdent S fun x => .app1 (F x) (X x) := by
  cases hF with
  | const f => cases hX with
    | const c => exact fun _ _ => imp_refl' _ _
    | id => cases h with
      | inl h =>
        have ⟨c, h⟩ := h
        exact Eq.subst (motive := fun g : V a → V a => KeepsIdent S fun x => .app1 f (g x)) h.symm fun _ _ => imp_refl' _ _
      | inr h => subst h; exact keeps_built hS (.app1 f)
  | id =>
    have ⟨c, e⟩ := hX.const_of_ord (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))
    exact Eq.subst (motive := fun X : V (.fn1 b k) → V b => KeepsIdent S fun x => .app1 x (X x)) e.symm (keeps_built hS (.arg1 c))
theorem keeps_atom (hS : Low false S) {P : String} {F : V a → List (V .ind)} : ViewL F → KeepsIdent S fun x => .atom P (F x)
  | .const _ => fun _ _ => imp_refl' _ _
  | .opt os => keeps_built hS (.atom P os)
theorem keeps_den (hS : Low false S) : {Γ : List Ty} → (A : Frm V Γ) → A.PredLetters → A.NoApp2 → (e : V a → Env V Γ) →
    (∀ {b : Ty} (i : Place Γ b), View a fun x => i.get (e x)) → KeepsIdent S fun x => A.den (e x)
  | _, .atom _ xs, _, _, _, he => keeps_atom hS (view_list he xs)
  | _, .app1 f x, h, _, e, he => keeps_app1 hS (view_term he f) (view_term he x) (h.imp (Term.const_of e) id)
  | _, .app2 _ _ _, _, h, _, _ => h.elim
  | _, .neg A, h, u, e, he => fun x y => impIff_neg (keeps_den hS A h u e he x y)
  | _, .or A B, h, u, e, he => fun x y => impIff_or (keeps_den hS A h.1 u.1 e he x y) (keeps_den hS B h.2 u.2 e he x y)
  | _, .all τ A, h, u, e, he => fun x y => impIff_all fun z => keeps_den (Γ := τ :: _) hS A h u (fun x => (z, e x)) (fun
      | .z => .const z
      | .s i => he i) x y
/-- `x = y . ⊃ : ψx . ≡ . ψy`, for such a ψ written out with predicative letters, by comprehension for matrices. -/
theorem mono_noApp2 (hS : Low false S) (A : Frm V [a]) (h : A.PredLetters) (u : A.NoApp2) : KeepsIdent S fun x => A.den (x, ()) :=
  keeps_den hS A h u (fun x => (x, ())) fun
    | .z => .id

/-! ## ✱12·1 -/
/-- α ⊂ P, as a function of α -/
def Frm.within (A : Frm V [a]) : Frm V [Ty.pred1 a] := .all a (.or (.neg (.app1 (.place (.s .z)) (.place .z))) (A.put (term1 (.place .z))))
theorem Frm.PredLetters.within {A : Frm V [a]} (h : A.PredLetters) : A.within.PredLetters :=
  show (¬ True ∨ 0 = 0) ∧ (A.put (term1 (.place .z)) : Frm V [a, Ty.pred1 a]).PredLetters from ⟨.inr rfl, h.put _⟩
theorem Frm.NoApp2.within {A : Frm V [a]} (h : A.NoApp2) : A.within.NoApp2 :=
  show True ∧ (A.put (term1 (.place .z)) : Frm V [a, Ty.pred1 a]).NoApp2 from ⟨trivial, h.put _⟩
theorem sum_within (hS : Low false S) (h : Sums S) {ψ : V a → QF V} (k : KeepsIdent S ψ) (x : V a) :
    QThm S (iff (ψ x) (ex fun α : V (Ty.pred1 a) => QF.and (.all fun z => imp (.app1 α z) (ψ z)) (.app1 α x))) :=
  qiffI
    (ex_use (rep_unit hS h x) fun α =>
      have k1 : QThm S (imp (fiff (fun z => ident x z) fun z => .app1 α z) (imp (ψ x) (.all fun z => imp (.app1 α z) (ψ z)))) :=
        QThm.mp (q10_11_21 fun z => QThm.mp (qandI (q10_1 (fun z => iff (ident x z) (.app1 α z)) z) (k x z)) (into _ _ _ _ _)) (QL.t3_3 _ _ _)
      have k2 : QThm S (imp (fiff (fun z => ident x z) fun z => .app1 α z) (.app1 α x)) :=
        QThm.mp (q13_15 x) (QThm.mp (qsyl (q10_1 (fun z => iff (ident x z) (.app1 α z)) x) (QL.t3_26 _ _)) (QL.t2_04 _ _ _))
      qimpImpTransR (QThm.mp (qandI k1 k2) (both _ _ _ _)) (q10_24 (fun α => QF.and (.all fun z => imp (.app1 α z) (ψ z)) (.app1 α x)) α))
    (QThm.mp (q10_11 fun α => QThm.mp (q10_1 (fun z => imp (.app1 α z) (ψ z)) x) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _)))
where
  into (c e p q r : QF V) : QThm S (imp (QF.and (imp c (iff e q)) (imp e (iff p r))) (imp (QF.and c p) (imp q r))) := byLogic% 2000
  both (c p q r : QF V) : QThm S (imp (QF.and (imp c (imp p q)) (imp c r)) (imp c (imp p (QF.and q r)))) := byLogic% 2000
/-- The induction: k says by how much the order of x falls short of n, the order of what is in P. C is a condition on P that α ⊂ P inherits, and by
    which P(x) and x = y give P(y). -/
theorem rep1_of_sums_by (C : (a : Ty) → Frm V [a] → Prop) (hC : ∀ (a : Ty) (A : Frm V [a]), C a A → C (Ty.pred1 a) A.within)
    (hK : ∀ (a : Ty) (A : Frm V [a]), C a A → KeepsIdent S fun x => A.den (x, ())) (hS : Presupposes .orders S) (h : Sums S) (n : Nat) :
    (k : Nat) → (a : Ty) → (A : Frm V [a]) → C a A → A.Ok (fun τ => Nat.ble τ.ord n) n → n ≤ a.ord + k → Rep1 S fun x => A.den (x, ())
  | 0, _, A, _, ok, hn => rep1_within hS _ ⟨A, ok.wide (fun _ t => ofOrd (Nat.le_trans (Nat.le_of_ble_eq_true t) hn)) hn, rfl⟩
  | k + 1, a, A, hA, ok, hn => match Nat.le_total n a.ord with
    | .inl hn => rep1_within hS _ ⟨A, ok.wide (fun _ t => ofOrd (Nat.le_trans (Nat.le_of_ble_eq_true t) hn)) hn, rfl⟩
    | .inr ha =>
      have ok' : A.within.Ok (fun τ => Nat.ble τ.ord n) n := ⟨Nat.ble_eq_true_of_le ha, ⟨Nat.succ_le_succ ha, .inr rfl⟩, ok.put _⟩
      have hk := rep1_of_sums_by C hC hK hS h n k (Ty.pred1 a) A.within (hC a A hA) ok' (Nat.le_trans hn (Nat.le_of_eq (Nat.succ_add_eq_add_succ a.ord k).symm))
      rep1_congr _ _ (fun x => qiffTrans (sum_within hS.low h (hK a A hA) x)
        (q10_11_281 fun α => and_iff (iff_all' _ _ fun z => iff_or' (iff_refl' _) (qiffSymm (den_put1 A _ _))))) (h.of_rep hk)
where
  ofOrd {a τ : Ty} (h : τ.ord ≤ a.ord) : Apparent.orders.at_ a τ = true := by
    show (isInd τ || Nat.ble τ.ord a.ord) = true
    cases isInd τ with
    | true => rfl
    | false => exact Nat.ble_eq_true_of_le h
  and_iff {p q r : QF V} (h : QThm S (iff p q)) : QThm S (iff (QF.and p r) (QF.and q r)) := iff_neg' (iff_or' (iff_neg' h) (iff_refl' _))
theorem Frm.ok_orders {Γ : List Ty} {A : Frm V Γ} (hA : A.PredLetters) : A.Ok (fun τ => Nat.ble τ.ord A.idle.ord) A.idle.ord :=
  (ok_idle hA).mono fun _ h => Nat.ble_eq_true_of_le (brings_ord h)
/-- **✱12·1 from sums** (after Crabbé). If s'κ is given for every predicative class of classes κ, at all types, then `(∃f) : φx . ≡ₓ . f!x` for every φ
    that is written out with predicative letters, no function of two arguments being applied in it. -/
theorem rep1_of_sums (hS : Presupposes .orders S) (h : Sums S) (A : Frm V [a]) (hA : A.PredLetters) (hu : A.NoApp2) : Rep1 S fun x => A.den (x, ()) :=
  rep1_of_sums_by (fun _ A => A.PredLetters ∧ A.NoApp2) (fun _ _ h => ⟨h.1.within, h.2.within⟩)
    (fun _ A h => mono_noApp2 hS.low A h.1 h.2) hS h _ _ a A ⟨hA, hu⟩ (Frm.ok_orders hA) (Nat.le_add_left _ _)
/-- **The same with functions of two arguments applied**, where matrices are granted too, F!(φ!ẑ, x) among them. -/
theorem rep1_of_sums_matrices (hS : Presupposes .orders S) (hM : Matrices S) (h : Sums S) (A : Frm V [a]) (hA : A.PredLetters) :
    Rep1 S fun x => A.den (x, ()) :=
  rep1_of_sums_by (fun _ A => A.PredLetters) (fun _ _ h => h.within)
    (fun _ A h => iff_written hM (written_den A (Frm.ok_orders h) (fun x => (x, ())) fun
      | .z => .id)) hS h _ _ a A hA (Frm.ok_orders hA) (Nat.le_add_left _ _)
end WithoutRed
end PM

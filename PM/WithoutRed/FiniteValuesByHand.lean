import PM.WithoutRed.FiniteValuesRelations
import PM.WithoutRed.EveryReading
/-!
  Further propositions that fail in the structure of PM/WithoutRed/FiniteValues.lean (docs/REDUCIBILITY_MAP_RELATIONS.md).

  They are ones for which the search of `falls%` finds no proof within its limits. All fail for one reason: a description, or a statement, that needs one of D, ᗡ, C, R⃗, R⃖ and R_∈ to
  be given is false there, whatever else is said of it. ✱38·31 is refuted for classes.
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type} {S : Sys V}
theorem relCC_given (Ψ : (V .ind → QF V) → (V .ind → QF V) → QF V) (f : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)) → QF V) : QThm S (imp (relCC Ψ f) (relCC Ψ fun _ => T)) :=
  have l (t : QF V) : QThm S (imp t (imp (relCC Ψ f) (relCC Ψ fun _ => t))) := byLogic% 10000
  QThm.mp T_thm (l T)
/-- D‘Φ and ᗡ‘Φ for a relation Φ between classes: what answers the description takes Φ for given. -/
theorem descCC_given (Ψ : ((V .ind → QF V) → QF V) → ((V .ind → QF V) → (V .ind → QF V) → QF V) → QF V) (Q : (V .ind → QF V) → (V .ind → QF V) → QF V) (κ : (V .ind → QF V) → QF V) :
    QThm S (imp (clsClsDescFunCC Ψ Q κ) (relCC Q fun _ => T)) :=
  have l (t : QF V) : QThm S (imp t (imp (clsClsDescFunCC Ψ Q κ) (relCC Q fun _ => t))) := byLogic% 10000
  QThm.mp T_thm (l T)
theorem descCI_given (Ψ : ((V .ind → QF V) → QF V) → ((V .ind → QF V) → V .ind → QF V) → QF V) (Q : (V .ind → QF V) → V .ind → QF V) (κ : (V .ind → QF V) → QF V) :
    QThm S (imp (clsClsDescFunCI Ψ Q κ) (relCI Q fun _ => T)) :=
  have l (t : QF V) : QThm S (imp t (imp (clsClsDescFunCI Ψ Q κ) (relCI Q fun _ => t))) := byLogic% 10000
  QThm.mp T_thm (l T)
theorem none_descClsCls (Φ G : ((V .ind → QF V) → QF V) → QF V) :
    QThm S (imp (.all fun κ : V (Ty.pred1 (Ty.pred1 .ind)) => .neg (Φ fun α => clsApp κ α)) (.neg (descClsCls Φ G))) := byLogic% 10000
theorem mem_letter (θ : V (Ty.pred1 .ind)) (x : V .ind) : QThm S (iff (x ∈ pf θ) (.app1 θ x)) := byLogic% 10000
theorem clsApp_letter (F : V (Ty.pred1 (Ty.pred1 .ind))) (θ : V (Ty.pred1 .ind)) : QThm S (imp (.all fun χ => .app1 F χ) (clsApp F (pf θ))) := byLogic% 10000
end
namespace FiniteValues
/-! Equivalent parts may be put for each other. -/
theorem ex_iff {τ : Ty} {p q : den τ → QF den} (h : ∀ d, holds (p d) ↔ holds (q d)) : holds (ex p) ↔ holds (ex q) :=
  ⟨fun k => struct.holds_ex.mpr fun c => struct.holds_ex.mp k fun ⟨d, hd⟩ => c ⟨d, (h d).mp hd⟩, fun k => struct.holds_ex.mpr fun c => struct.holds_ex.mp k fun ⟨d, hd⟩ => c ⟨d, (h d).mpr hd⟩⟩
theorem all_iff {τ : Ty} {p q : den τ → QF den} (h : ∀ d, holds (p d) ↔ holds (q d)) : holds (.all p) ↔ holds (.all q) := ⟨fun k d => (h d).mp (k d), fun k d => (h d).mpr (k d)⟩
theorem and_iff {p q p' q' : QF den} (h : holds p ↔ holds p') (k : holds q ↔ holds q') : holds (QF.and p q) ↔ holds (QF.and p' q') :=
  struct.holds_and.trans (Iff.trans ⟨fun ⟨a, b⟩ => ⟨h.mp a, k.mp b⟩, fun ⟨a, b⟩ => ⟨h.mpr a, k.mpr b⟩⟩ struct.holds_and.symm)
theorem iff_iff {p q p' q' : QF den} (h : holds p ↔ holds p') (k : holds q ↔ holds q') : holds (iff p q) ↔ holds (iff p' q') :=
  struct.holds_iff.trans (Iff.trans ⟨fun e => h.symm.trans (e.trans k), fun e => h.trans (e.trans k.symm)⟩ struct.holds_iff.symm)
theorem clsEq_iff (θ : den (Ty.pred1 .ind)) {A B : den .ind → QF den} (h : ∀ x, holds (A x) ↔ holds (B x)) : holds (clsEq (pf θ) A) ↔ holds (clsEq (pf θ) B) :=
  ex_iff fun _ => and_iff Iff.rfl (ex_iff fun _ => and_iff (all_iff fun x => iff_iff Iff.rfl (h x)) Iff.rfl)
/-- Every relation x̂ŷψ(x, y) of individuals is given there. -/
theorem some_letter (N : den .ind → den .ind → QF den) : ∃ R : den (Ty.pred2 .ind .ind), ∀ x y, holds (N x y) ↔ holds (relHolds x (pf2 R) y) :=
  have ⟨R, h⟩ := lam_ind2 fun x y => holds (N x y)
  ⟨R, fun x y => ⟨fun k => (FiniteValues.letter R x y).mpr fun c => c ((h x y).mp k), fun k => struct.stable _ fun c => (FiniteValues.letter R x y).mp k fun k => c ((h x y).mpr k)⟩⟩
/-- What is said of X⃗, of X⃖ or of X_∈ is false, whatever relation of individuals X is. -/
theorem no_to_any (X : den .ind → den .ind → QF den) (f) : holds (.neg (relCI X⃗ f)) :=
  have ⟨R, h⟩ := some_letter fun x y => relHolds x X y
  fun k => no_to R ((ex_iff fun _ => and_iff (all_iff fun θ => all_iff fun y => iff_iff (clsEq_iff θ fun x => h x y) Iff.rfl) Iff.rfl).mp (by_rules (relCI_given _ _) k))
theorem no_from_any (X : den .ind → den .ind → QF den) (f) : holds (.neg (relCI X⃖ f)) :=
  have ⟨R, h⟩ := some_letter fun x y => relHolds x X y
  fun k => no_from R ((ex_iff fun _ => and_iff (all_iff fun θ => all_iff fun x => iff_iff (clsEq_iff θ fun y => h x y) Iff.rfl) Iff.rfl).mp (by_rules (relCI_given _ _) k))
theorem no_eps_any (X : den .ind → den .ind → QF den) (f) : holds (.neg (relCC X₍∈₎ f)) :=
  have ⟨R, h⟩ := some_letter fun x y => relHolds x X y
  fun k => no_eps R ((ex_iff fun _ => and_iff (all_iff fun θ => all_iff fun _ => iff_iff (clsEq_iff θ fun x => ex_iff fun y => and_iff Iff.rfl (h x y)) Iff.rfl) Iff.rfl).mp (by_rules (relCC_given _ _) k))
theorem no_convD_of (R : den .ind → den .ind → QF den) (G) : holds (.neg (descCls (ᗡ ʻ R) G)) := by_rules (none_descCls _ G) fun _ => not_of (relCR_given _ _) no_convD
theorem no_C_of (R : den .ind → den .ind → QF den) (G) : holds (.neg (descCls (𝐂 ʻ R) G)) := by_rules (none_descCls _ G) fun _ => not_of (relCR_given _ _) no_C
theorem no_to_of (X : den .ind → den .ind → QF den) (y : den .ind) (G) : holds (.neg (descCls (X⃗ ʻ y) G)) := by_rules (none_descCls _ G) fun _ => no_to_any X _
theorem no_from_of (X : den .ind → den .ind → QF den) (x : den .ind) (G) : holds (.neg (descCls (X⃖ ʻ x) G)) := by_rules (none_descCls _ G) fun _ => no_from_any X _
/-! What is true of the values that are true of everything -/
abbrev V2 : den (Ty.pred2 .ind .ind) := top _
abbrev V1 : den (Ty.pred1 .ind) := top _
abbrev W1 : den (Ty.pred1 (Ty.pred1 .ind)) := top _
abbrev o : den .ind := top _
theorem all2 (x y : den .ind) : holds (relHolds x (pf2 V2) y) := (FiniteValues.letter V2 x y).mpr fun n => n trivial
theorem all2c (x y : den .ind) : holds (relHolds x (pf2 V2)̆ y) := (struct.holds_iff.mp (FiniteValues.sound base (holds_conv base'.low V2 x y))).mpr fun n => n trivial
theorem all1 (x : den .ind) : holds (x ∈ pf V1) := (struct.holds_iff.mp (FiniteValues.sound base (mem_letter V1 x))).mpr fun n => n trivial
theorem allK (θ : den (Ty.pred1 .ind)) : holds (clsApp W1 (pf θ)) := by_rules (clsApp_letter W1 θ) fun _ n => n trivial
theorem memK (θ : den (Ty.pred1 .ind)) : holds (clsClsMem (pf θ) fun α => clsApp W1 α) := has W1 (hand (fun _ => struct.holds_iff.mpr Iff.rfl) (allK θ))
/-- what is a member of a class of classes answers to its definition -/
theorem mem_def {Ψ : (den .ind → QF den) → QF den} {θ : den (Ty.pred1 .ind)} (h : holds (clsClsMem (pf θ) Ψ)) : holds (Ψ (pf θ)) := struct.stable _ fun c =>
  struct.holds_ex.mp h fun ⟨_, h⟩ => have ⟨h1, h2⟩ := struct.holds_and.mp h; c ((struct.holds_iff.mp (h1 θ)).mpr h2)
theorem both {p q : QF den} (h : holds p) (k : holds q) : holds (iff p q) := struct.holds_iff.mpr ⟨fun _ => k, fun _ => h⟩
/-- α = x̂φx for the universal α, if φ is true of everything -/
theorem eqV1 {φ : den .ind → QF den} (h : ∀ x, holds (φ x)) : holds (clsEq (pf V1) φ) := by_rules (qiffMpr (clsEq_rep base'.low _ _ (rep1_var V1))) fun x => both (fun n => n trivial) (h x)
theorem eqV2 {φ : den .ind → den .ind → QF den} (h : ∀ x y, holds (φ x y)) : holds (relEq (pf2 V2) φ) := by_rules (qiffMpr (relEq_rep base'.low _ _ (rep2_var V2))) fun x y => both (fun n => n trivial) (h x y)
theorem img (x : den .ind) : holds ((pf2 V2 ʻʻ pf V1) x) := has o (hand (all1 o) (all2 x o))
theorem imgc (x : den .ind) : holds (((pf2 V2)̆ ʻʻ pf V1) x) := has o (hand (all1 o) (all2c x o))
end FiniteValues
open FiniteValues
/-- ✱34·83 `R = R̆ . R² ⪽ R . xRy . ⊃ . R⃖‘x = R⃖‘y` -/
theorem not_34_83_classes : notTheorem% q34_83 ClassesOnly := fun _ hS h =>
  no_from_of _ _ _ (struct.holds_imp.mp (FiniteValues.sound (hS _) (h _ V2 o o)) (hand (hand (eqV2 fun x y => all2 y x) fun x y => struct.holds_imp.mpr fun _ => all2 x y) (all2 o o)))
/-- ✱35·931 `(R) . φ(ᗡ‘R) . ≡ . (α) . φα` -/
theorem not_35_931_classes : notTheorem% q35_931 ClassesOnly := fun _ hS h => no_convD_of _ _ ((struct.holds_iff.mp (FiniteValues.sound (hS _) (h _ W1 (clsExt_cls _)))).mpr (fun θ => allK θ) V2)
/-- ✱35·932 `(R) . φ(C‘R) . ≡ . (α) . φα` -/
theorem not_35_932_classes : notTheorem% q35_932 ClassesOnly := fun _ hS h => no_C_of _ _ ((struct.holds_iff.mp (FiniteValues.sound (hS _) (h _ W1 (clsExt_cls _)))).mpr (fun θ => allK θ) V2)
/-- ✱35·94 `(∃R) . φ(D‘R) . ≡ . (∃α) . φα` -/
theorem not_35_94_classes : notTheorem% q35_94 ClassesOnly := fun _ hS h =>
  struct.holds_ex.mp ((struct.holds_iff.mp (FiniteValues.sound (hS _) (h _ W1))).mpr (has V1 (allK V1))) fun ⟨_, k⟩ => no_desc_D _ _ k
/-- ✱35·941 `(∃R) . φ(ᗡ‘R) . ≡ . (∃α) . φα` -/
theorem not_35_941_classes : notTheorem% q35_941 ClassesOnly := fun _ hS h =>
  struct.holds_ex.mp ((struct.holds_iff.mp (FiniteValues.sound (hS _) (h _ W1))).mpr (has V1 (allK V1))) fun ⟨_, k⟩ => no_convD_of _ _ k
/-- ✱35·942 `(∃R) . φ(C‘R) . ≡ . (∃α) . φα` -/
theorem not_35_942_classes : notTheorem% q35_942 ClassesOnly := fun _ hS h =>
  struct.holds_ex.mp ((struct.holds_iff.mp (FiniteValues.sound (hS _) (h _ W1))).mpr (has V1 (allK V1))) fun ⟨_, k⟩ => no_C_of _ _ k
/-- ✱37·102 `α(R̆)_∈β . ≡ . α = R̆‘‘β` -/
theorem not_37_102_classes : notTheorem% q37_102 ClassesOnly := fun _ hS h => no_eps_any _ _ ((struct.holds_iff.mp (FiniteValues.sound (hS _) (h _ V2 V1 V1))).mpr (eqV1 imgc))
/-- ✱37·103 `α ∈ R‘‘‘κ . ≡ . (∃β) . β ∈ κ . α = R‘‘β . ≡ . α ∈ R_∈‘‘κ` -/
theorem not_37_103_classes : notTheorem% q37_103 ClassesOnly := fun _ hS h =>
  have k := (struct.holds_iff.mp (struct.holds_and.mp (FiniteValues.sound (hS _) (h _ V2 V1 W1))).2).mp (has V1 (hand (memK V1) (eqV1 img)))
  struct.holds_ex.mp (mem_def (Ψ := relImgCC (pf2 V2)₍∈₎ fun α => clsApp W1 α) (θ := V1) k) fun ⟨_, k⟩ => no_eps_any _ _ (struct.holds_and.mp k).2
/-- ✱37·131 `P = Q . ⊃ . P_∈ = Q_∈` -/
theorem not_37_131_classes : notTheorem% q37_131 ClassesOnly := fun _ hS h => no_eps_any _ _ (struct.holds_imp.mp (FiniteValues.sound (hS _) (h _ V2 V2)) (eqV2 fun _ _ n => n trivial))
/-- ✱37·14 `P = Q . ≡ . P_∈ = Q_∈` -/
theorem not_37_14_classes : notTheorem% q37_14 ClassesOnly := fun _ hS h => no_eps_any _ _ ((struct.holds_iff.mp (FiniteValues.sound (hS _) (h _ V2 V2))).mp (eqV2 fun _ _ n => n trivial))
/-- ✱37·23 `D‘R_∈ = α̂{(∃β) . α = R‘‘β}` -/
theorem not_37_23_classes : notTheorem% q37_23 ClassesOnly := fun _ hS h =>
  by_rules (none_descClsCls _ _) (fun _ => not_of (descCC_given _ _ _) (no_eps_any _ _)) (FiniteValues.sound (hS _) (h _ V2))
/-- ✱37·231 `ᗡ‘R_∈ = Cls` -/
theorem not_37_231_classes : notTheorem% q37_231 ClassesOnly := fun _ hS h =>
  by_rules (none_descClsCls _ _) (fun _ => not_of (descCC_given _ _ _) (no_eps_any _ _)) (FiniteValues.sound (hS _) (h _ V2))
/-- ✱37·302 `R = P | Q . ⊃ . R⃗‘z = P‘‘Q⃗‘z . R⃖‘x = Q̆‘‘P⃖‘x` -/
theorem not_37_302_classes : notTheorem% q37_302 ClassesOnly := fun _ hS h =>
  no_to_of _ _ _ (struct.holds_and.mp (struct.holds_imp.mp (FiniteValues.sound (hS _) (h _ V2 V2 V2 o o)) (eqV2 fun x y => has o (hand (all2 x o) (all2 o y))))).1
/-- ✱37·34 `(P | Q)_∈ = P_∈ | Q_∈` -/
theorem not_37_34_classes : notTheorem% q37_34 ClassesOnly := fun _ hS h => no_eps_any _ _ (FiniteValues.sound (hS _) (h _ V2 V2))
/-- ✱37·37 `(R²)_∈ = (R_∈)²` -/
theorem not_37_37_classes : notTheorem% q37_37 ClassesOnly := fun _ hS h => no_eps_any _ _ (FiniteValues.sound (hS _) (h _ V2))
/-- ✱37·38 `R²⃗‘x = R‘‘R⃗‘x` -/
theorem not_37_38_classes : notTheorem% q37_38 ClassesOnly := fun _ hS h => no_to_of _ _ _ (FiniteValues.sound (hS _) (h _ V2 o))
/-- ✱37·46 `x ∈ R‘‘α . ≡ . ∃!α ∩ R⃖‘x` -/
theorem not_37_46_classes : notTheorem% q37_46 ClassesOnly := fun _ hS h =>
  no_from_of _ _ _ ((struct.holds_iff.mp (FiniteValues.sound (hS _) (h _ V2 V1 o))).mp ((struct.holds_ex.mpr fun c => c ⟨V1, hand (fun x => both (fun n => n trivial) (img x)) fun n => n trivial⟩)))
/-- ✱37·773 `Λ ∼∈ R⃖‘‘D‘R` -/
theorem not_37_773_classes : notTheorem% q37_773 ClassesOnly := fun _ hS h => no_desc_D _ _ (FiniteValues.sound (hS _) (h _ V2))
/-- ✱37·772 `Λ ∼∈ R⃗‘‘ᗡ‘R` -/
theorem not_37_772_classes : notTheorem% q37_772 ClassesOnly := fun _ hS h => no_convD_of _ _ (FiniteValues.sound (hS _) (h _ V2))
/-- ✱37·78 `D‘R⃗ = R⃗‘‘V` -/
theorem not_37_78_classes : notTheorem% q37_78 ClassesOnly := fun _ hS h =>
  by_rules (none_descClsCls _ _) (fun _ => not_of (descCI_given _ _ _) (no_to_any _ _)) (FiniteValues.sound (hS _) (h _ V2))
/-- ✱37·781 `D‘R⃖ = R⃖‘‘V` -/
theorem not_37_781_classes : notTheorem% q37_781 ClassesOnly := fun _ hS h =>
  by_rules (none_descClsCls _ _) (fun _ => not_of (descCI_given _ _ _) (no_from_any _ _)) (FiniteValues.sound (hS _) (h _ V2))
section
variable {V : Ty → Type} {S : Sys V}
theorem none_descIC (Φ G : (V .ind → (V .ind → QF V) → QF V) → QF V) :
    QThm S (imp (.all fun χ : V (Ty.pred2 .ind (Ty.pred1 .ind)) => .neg (Φ (relICApp χ))) (.neg (descIC Φ G))) := byLogic% 10000
/-- What answers the description Cnv‘Q, for a relation Q of a class to an individual, takes Q for given. -/
theorem descIC_given (Q : (V .ind → QF V) → V .ind → QF V) (T' : V .ind → (V .ind → QF V) → QF V) : QThm S (imp (relDescFunCI Q T') (relCI Q fun _ => T)) :=
  have l (Ψ : (V .ind → (V .ind → QF V) → QF V) → ((V .ind → QF V) → V .ind → QF V) → QF V) (t : QF V) :
      QThm S (imp t (imp (Kind.holds relIC relCI (Kind.relOf relICApp relIC relCIApp relCI) T' Ψ Q) (relCI Q fun _ => t))) := byLogic% 10000
  QThm.mp T_thm (l CnvCI T)
end
namespace FiniteValues
open Far (Eqv)
/-- x ∈ ẑφz comes to φx there. -/
theorem mem_iff (φ : den .ind → QF den) (x : den .ind) : holds (x ∈ φ) ↔ holds (φ x) :=
  have ⟨θ, hθ⟩ := lam_ind fun z => holds (φ z)
  have e := cls_iff φ (fun χ => .app1 χ x) θ hθ fun _ k => have ⟨n, hn⟩ := small_some x; (k n x hn).neg.neg
  ⟨fun h => struct.stable _ fun c => e.mpr (fun k => k fun p => c ((hθ x).mpr p)) h, fun h => struct.stable _ fun c => e.mp c fun k => k ((hθ x).mp h)⟩
/-- Nothing is a member of R‘‘‘κ, nor of R⃗‘‘β or R⃖‘‘β. -/
theorem no_imgE (X : den .ind → den .ind → QF den) (κ : (den .ind → QF den) → QF den) (θ : den (Ty.pred1 .ind)) : ¬ holds (clsClsMem (pf θ) (relImgCC X₍∈₎ κ)) := fun k =>
  struct.holds_ex.mp (mem_def (Ψ := relImgCC X₍∈₎ κ) (θ := θ) k) fun ⟨_, k⟩ => no_eps_any _ _ (struct.holds_and.mp k).2
theorem no_imgTo (X : den .ind → den .ind → QF den) (β : den .ind → QF den) (θ : den (Ty.pred1 .ind)) : ¬ holds (relImgCI X⃗ β (pf θ)) := fun k =>
  struct.holds_ex.mp k fun ⟨_, k⟩ => no_to_any _ _ (struct.holds_and.mp k).2
theorem no_imgFrom (X : den .ind → den .ind → QF den) (β : den .ind → QF den) (θ : den (Ty.pred1 .ind)) : ¬ holds (relImgCI X⃖ β (pf θ)) := fun k =>
  struct.holds_ex.mp k fun ⟨_, k⟩ => no_from_any _ _ (struct.holds_and.mp k).2
/-- the empty class of classes -/
abbrev W0 : den (Ty.pred1 (Ty.pred1 .ind)) := bot _
theorem noK (θ : den (Ty.pred1 .ind)) : ¬ holds (clsApp W0 (pf θ)) := fun k => struct.holds_ex.mp k fun ⟨_, k⟩ => (struct.holds_and.mp k).2 id
theorem refl_cls (θ : den (Ty.pred1 .ind)) : holds (clsEq (pf θ) (pf θ)) := by_rules (qiffMpr (clsEq_rep base'.low _ _ (rep1_var θ))) fun _ => struct.holds_iff.mpr Iff.rfl
theorem neither {p q : QF den} (h : ¬ holds p) (k : ¬ holds q) : holds (iff p q) := struct.holds_iff.mpr ⟨fun p => (h p).elim, fun q => (k q).elim⟩
/-- κ = Λ, if κ has no members and is so given -/
theorem eqEmpty {Ψ : (den .ind → QF den) → QF den} (h : ∀ θ : den (Ty.pred1 .ind), ¬ holds (Ψ (pf θ))) : holds (clsClsEq Ψ clsClsEmpty) :=
  have all_ (θ : den (Ty.pred1 .ind)) : holds (clsClsMem (pf θ) (clsClsUniv : (den .ind → QF den) → QF den)) := has W1 (hand (fun χ => both (refl_cls χ) (allK χ)) (allK θ))
  has W0 (hand (fun θ => neither (h θ) (noK θ)) (has W0 (hand (fun θ => neither (fun k => k (all_ θ)) (noK θ)) fun _ => struct.holds_imp.mpr id)))
/-- the relation of the individual 0 to every class -/
def E0 : den (Ty.pred2 .ind (Ty.pred1 .ind)) := ⟨fun x _ => x = (top .ind).1, fun _ _ _ c => c ⟨0, fun _ _ h _ => ind_eq h ▸ Eqv.refl _⟩⟩
theorem at_E0 (x : den .ind) (β : den .ind → QF den) : holds (relICHolds x (relICApp E0) β) ↔ x.1 = (top .ind).1 := by
  have app (χ : den (Ty.pred2 .ind (Ty.pred1 .ind))) (θ : den (Ty.pred1 .ind)) (h : holds (.app2 χ x θ)) : holds (relICApp χ x (pf θ)) := has θ (hand (fun _ => struct.holds_iff.mpr Iff.rfl) h)
  constructor
  · intro h
    refine @Decidable.of_not_not (x.1 = (top .ind).1) (Nat.decEq _ _) fun c => struct.holds_ex.mp h fun ⟨φ, h⟩ => ?_
    have ⟨h1, h2⟩ := struct.holds_and.mp h
    exact struct.holds_ex.mp h2 fun ⟨θ, h2⟩ => struct.holds_ex.mp ((struct.holds_iff.mp (h1 x θ)).mpr (app φ θ (struct.holds_and.mp h2).2)) fun ⟨_, k⟩ => (struct.holds_and.mp k).2 c
  · intro h
    have ⟨θ, hθ⟩ := lam_ind fun z => holds (β z)
    exact has E0 (hand (fun _ _ => struct.holds_iff.mpr Iff.rfl) (has θ (hand (fun z => struct.holds_iff.mpr
      ⟨fun k => struct.stable _ fun c => k fun k => c ((hθ z).mpr k), fun k n => n ((hθ z).mp k)⟩) fun n => n h)))
theorem desc_o {φ : den .ind → QF den} (h : ∀ x, holds (φ x) ↔ x.1 = (top .ind).1) (G : den .ind → QF den) : holds (desc φ G) ↔ holds (G o) :=
  ⟨fun k => struct.stable _ fun c => struct.holds_ex.mp k fun ⟨b, k⟩ => have ⟨k1, k2⟩ := struct.holds_and.mp k
      have e : o = b := Subtype.ext ((ident_iff o b).mp ((struct.holds_iff.mp (k1 o)).mp ((h o).mpr rfl)))
      c (e ▸ k2),
    fun k => has o (hand (fun x => struct.holds_iff.mpr ((h x).trans (ident_iff x o).symm)) k)⟩
end FiniteValues
open FiniteValues
/-- ✱37·461 `x ∼∈ R‘‘α . ≡ . α ∩ R⃖‘x = Λ . ≡ . R⃖‘x ⊂ −α` -/
theorem not_37_461_classes : notTheorem% q37_461 ClassesOnly := fun _ hS h =>
  no_from_of _ _ _ ((struct.holds_iff.mp (struct.holds_and.mp (FiniteValues.sound (hS _) (h _ V2 (bot _) o))).1).mp fun k => struct.holds_ex.mp ((mem_iff _ _).mp k) fun ⟨_, k⟩ =>
    (mem_iff _ _).mp (struct.holds_and.mp k).1 id)
/-- ✱37·47 `∃!α . ≡ . ∃!R‘‘‘α . ≡ . ∃!R̆‘‘‘α` -/
theorem not_37_47_classes : notTheorem% q37_47 ClassesOnly := fun _ hS h =>
  struct.holds_ex.mp ((struct.holds_iff.mp (struct.holds_and.mp (FiniteValues.sound (hS _) (h _ V2 W1))).1).mp (has V1 (memK V1))) fun ⟨θ, k⟩ => no_imgE (pf2 V2) (fun α => clsApp W1 α) θ k
/-- ✱37·703 `R⃖‘‘β ⊂ κ . ≡ : x ∈ β . ⊃ₓ . R⃖‘x ∈ κ` -/
theorem not_37_703_classes : notTheorem% q37_703 ClassesOnly := fun _ hS h =>
  no_from_of _ _ _ (struct.holds_imp.mp ((struct.holds_iff.mp (FiniteValues.sound (hS _) (h _ V2 V1 W1))).mp (fun θ => struct.holds_imp.mpr fun k =>
    (no_imgFrom (pf2 V2) (pf V1) θ (mem_def (Ψ := relImgCI (pf2 V2)⃖ (pf V1)) (θ := θ) k)).elim) o) (all1 o))
/-- ✱37·705 `x ∈ α . ⊃ . R⃖‘x ∈ R⃖‘‘α` -/
theorem not_37_705_classes : notTheorem% q37_705 ClassesOnly := fun _ hS h => no_from_of _ _ _ (struct.holds_imp.mp (FiniteValues.sound (hS _) (h _ V2 V1 o)) (all1 o))
/-- ✱37·707 `β ∈ R⃖‘‘α . ⊃_β . ψβ : ≡ : x ∈ α . ⊃ₓ . ψ(R⃖‘x)` -/
theorem not_37_707_classes : notTheorem% q37_707 ClassesOnly := fun _ hS h =>
  no_from_of _ _ _ (struct.holds_imp.mp ((struct.holds_iff.mp (FiniteValues.sound (hS _) (h _ V2 V1 W1 (clsExt_cls _)))).mp (fun θ => struct.holds_imp.mpr fun k =>
    (no_imgFrom (pf2 V2) (pf V1) θ (mem_def (Ψ := relImgCI (pf2 V2)⃖ (pf V1)) (θ := θ) k)).elim) o) (all1 o))
/-- ✱37·71 `κ ⊂ R⃗‘‘β . ⊃ . κ = R⃗‘‘{(Cnv‘R⃗)‘‘κ ∩ β}` -/
theorem not_37_71_classes : notTheorem% q37_71 ClassesOnly := fun _ hS h =>
  by_rules (none_descIC _ _) (fun _ => not_of (descIC_given _ _) (no_to_any _ _)) (struct.holds_imp.mp (FiniteValues.sound (hS _) (h _ V2 V1 W0 (clsExt_cls _))) fun θ => struct.holds_imp.mpr fun k =>
    (noK θ (mem_def (Ψ := fun α => clsApp W0 α) (θ := θ) k)).elim)
/-- ✱37·711 `κ ⊂ R⃖‘‘β . ⊃ . κ = R⃖‘‘{(Cnv‘R⃖)‘‘κ ∩ β}` -/
theorem not_37_711_classes : notTheorem% q37_711 ClassesOnly := fun _ hS h =>
  by_rules (none_descIC _ _) (fun _ => not_of (descIC_given _ _) (no_from_any _ _)) (struct.holds_imp.mp (FiniteValues.sound (hS _) (h _ V2 V1 W0 (clsExt_cls _))) fun θ => struct.holds_imp.mpr fun k =>
    (noK θ (mem_def (Ψ := fun α => clsApp W0 α) (θ := θ) k)).elim)
/-- ✱37·731 `β = Λ . ≡ . R⃗‘‘β = Λ . ≡ . R⃖‘‘β = Λ` -/
theorem not_37_731_classes : notTheorem% q37_731 ClassesOnly := fun _ hS h =>
  have k := (struct.holds_iff.mp (struct.holds_and.mp (FiniteValues.sound (hS _) (h _ V2 V1))).1).mpr (eqEmpty (no_imgTo (pf2 V2) (pf V1)))
  (struct.holds_iff.mp (by_rules (s20_14 base'.low _ _) k o)).mp (fun n => n trivial) ((mem_iff _ _).mpr ((ident_iff o o).mpr rfl))
/-- ✱37·75 `α ⊂ D‘R . ≡ : β ∈ R⃖‘‘α . ⊃_β . ∃!β` -/
theorem not_37_75_classes : notTheorem% q37_75 ClassesOnly := fun _ hS h =>
  no_desc_D _ _ ((struct.holds_iff.mp (FiniteValues.sound (hS _) (h _ V2 V1))).mpr fun θ => struct.holds_imp.mpr fun k =>
    (no_imgFrom (pf2 V2) (pf V1) θ (mem_def (Ψ := relImgCI (pf2 V2)⃖ (pf V1)) (θ := θ) k)).elim)
/-- ✱37·351 `(α) . R‘α = P‘Q‘‘α . ⊃ . (κ) . R‘‘κ = P‘‘Q‘‘‘κ` -/
theorem not_37_351_classes : notTheorem% q37_351 ClassesOnly := fun _ hS h =>
  have k := struct.holds_imp.mp (FiniteValues.sound (hS _) (h _ E0 E0 V2)) fun _ => (desc_o (fun x => at_E0 x _) _).mpr ((desc_o (fun x => at_E0 x _) _).mpr ((ident_iff o o).mpr rfl))
  struct.holds_ex.mp ((struct.holds_iff.mp (by_rules (s20_14 base'.low _ _) (k W1) o)).mp (has V1 (hand (memK V1) ((at_E0 o _).mpr rfl)))) fun ⟨θ, k⟩ =>
    no_imgE (pf2 V2) (fun α => clsApp W1 α) θ (struct.holds_and.mp k).1
/-- ✱37·354 `(α) . R‘S‘α = P‘Q‘‘α . ⊃ . (κ) . R‘‘S‘‘κ = P‘‘Q‘‘‘κ` -/
theorem not_37_354_classes : notTheorem% q37_354 ClassesOnly := fun _ hS h =>
  have at_ (x : den .ind) : holds (relHolds x (pf2 same) o) ↔ x.1 = (top .ind).1 :=
    (FiniteValues.letter same x o).trans ⟨fun c => congrArg Subtype.val (show x = o from Subtype.ext (@Decidable.of_not_not (x.1 = o.1) (Nat.decEq _ _) c)), fun e n => n e⟩
  have k := struct.holds_imp.mp (FiniteValues.sound (hS _) (h _ same E0 E0 V2)) fun _ =>
    (desc_o (fun x => (desc_o (fun x => at_E0 x _) _).trans (at_ x)) _).mpr ((desc_o (fun x => at_E0 x _) _).mpr ((ident_iff o o).mpr rfl))
  struct.holds_ex.mp ((struct.holds_iff.mp (by_rules (s20_14 base'.low _ _) (k W1) o)).mp (has o (hand ((mem_iff _ _).mpr (has V1 (hand (memK V1) ((at_E0 o _).mpr rfl)))) ((at_ o).mpr rfl)))) fun ⟨θ, k⟩ =>
    no_imgE (pf2 V2) (fun α => clsApp W1 α) θ (struct.holds_and.mp k).1
section
open Arg (Sym)
open Exchange (I K)
/-- ✱38·31 `♀,,y‘‘κ = γ̂{(∃α) . α ∈ κ . γ = α ♀,, y} = γ̂{(∃α) . α ∈ κ . γ = ♀y‘‘α} = ♀y‘‘‘κ`. `γ = α ♀,, y`, as a function of γ and α, is given by none, and so ♀,,y‘‘κ has no
    members. But Λ = Λ ♀,, y. Here x ♀ y = c, and κ is the class of all classes. -/
theorem not_38_31_classes (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, ClassesOnly (Sf V)) :
    ¬ ∀ (V : Ty → Type) (op : Sym V I → Sym V I → Sym V I), Double (Sf V) op → ∀ (κ : V (Ty.pred1 (Ty.pred1 .ind))) (y : Sym V I),
      QThm (Sf V) (QF.and (QF.and
        (symEq (symImg (opRight (opImg op) y) (Arg.app (.cls K) κ)) fun γ => symEx fun α => QF.and (symMem α (Arg.app (.cls K) κ)) (symEq γ (opImg op α y)))
        (symEq (k := .cls K) (fun γ => symEx fun α => QF.and (symMem α (Arg.app (.cls K) κ)) (symEq γ (opImg op α y)))
          fun γ => symEx fun α => QF.and (symMem α (Arg.app (.cls K) κ)) (symEq γ (symImg (opRight op y) α))))
        (symEq (k := .cls K) (fun γ => symEx fun α => QF.and (symMem α (Arg.app (.cls K) κ)) (symEq γ (symImg (opRight op y) α)))
          (symImgEps (opRight op y) (Arg.app (.cls K) κ)))) := fun h =>
  let o : den .ind := top .ind
  let J : den .ind → den .ind → QF den := fun u _ => ident u o
  let low := low_built (V := den) false
  have none_ := not_given (EmptyGiven.of_given (V := den) base'.low (σ := Ty.pred1 .ind) (Nat.le_refl _) (fun θ β => fiff (fun x => .app1 θ x) fun x => .app1 β x) Null1
    (fun χ θ => clsEq (pf χ) (J ʻʻ pf θ)) (null1_given base'.low) (fun _ _ => byLogic% 10000)
    (fun χ θ => qimpIffTransL (clsEq_rep base'.low (pf χ) (J ʻʻ pf θ) (rep1_var χ)) (byLogic% 100000)) fun _ => byLogic% 1000)
  have none' : holds (.neg (ex fun φ => clsAll fun χ => clsAll fun η => iff (clsEq χ (J ʻʻ η)) (relCCApp φ χ η))) := fun h =>
    none_ (struct.holds_ex.mpr fun c => struct.holds_ex.mp h fun ⟨φ, h⟩ => c ⟨φ, hand h T_true⟩)
  let X : (den .ind → QF den) → QF den := symImg (k := K) (l := K) (fun γ α => clsEq γ (J ʻʻ α)) (clsApp (top (Ty.pred1 (Ty.pred1 .ind))))
  let Y : (den .ind → QF den) → QF den := fun γ => clsEx fun α => QF.and (clsClsMem α (clsApp (top (Ty.pred1 (Ty.pred1 .ind))))) (clsEq γ (J ʻʻ α))
  have at_ (q r : QF den) : QThm (sysBuilt false) (imp (QF.and (QF.and (clsClsEq X Y) q) r) (iff (X (pf (bot (Ty.pred1 .ind)))) (Y (pf (bot (Ty.pred1 .ind)))))) :=
    qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (clsClsEq_at low X Y _)
  refute () (hS _) (qsyl (no_iff_of (qsyl (QL.t3_26 _ _) (no_left_img J (clsApp (top (Ty.pred1 (Ty.pred1 .ind)))) (bot (Ty.pred1 .ind)))) (qsyl (QL.t3_27 _ _) (empty_img J (top (Ty.pred1 (Ty.pred1 .ind))) (bot (Ty.pred1 .ind)))))
      (QThm.mp (at_ _ _) (QL.t2_16 _ _)))
    (hand none' (hand (bot1 .ind 0) (top1 (Ty.pred1 .ind) 0))) (h den (fun _ _ => o) (double_const o) (top _) o)
end
end WithoutRed
end PM

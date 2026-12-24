import PM.WithoutRed.FiniteValues
/-!
  sg, gs and Cnv in the structure of PM/WithoutRed/FiniteValues.lean (docs/REDUCIBILITY_MAP_RELATIONS.md).

  No R⃗ and no R⃖ is given there. So nothing is R⃗ for any R, and sg, which is the relation of R⃗ to R, holds between nothing. As such it is given; but every description sg‘R is false,
  and so with gs. And Cnv is not given, so that every description Cnv‘R is false. Here are the propositions that say something of sg‘R, gs‘R or Cnv‘R, or of D‘R, R⃗‘y and the like,
  and for which the search of `falls%` finds no proof.
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type} {S : Sys V}
/-- What holds between nothing, given or not, holds between no A and R. -/
theorem none_holds (Ψ : ((V .ind → QF V) → V .ind → QF V) → (V .ind → V .ind → QF V) → QF V) (A : (V .ind → QF V) → V .ind → QF V) (R : V .ind → V .ind → QF V) :
    QThm S (imp (.all fun χ : V (Ty.pred2 (Ty.pred1 .ind) .ind) => .all fun θ : V (Ty.pred2 .ind .ind) => .neg (Ψ (relCIApp χ) (pf2 θ))) (.neg (relARHolds A Ψ R))) := byLogic% 100000
/-- A description fails if nothing answers it. -/
theorem none_desc (Φ G : ((V .ind → QF V) → V .ind → QF V) → QF V) :
    QThm S (imp (.all fun χ : V (Ty.pred2 (Ty.pred1 .ind) .ind) => .neg (Φ (relCIApp χ))) (.neg (descCI Φ G))) := byLogic% 100000
theorem none_desc_exists (Φ : ((V .ind → QF V) → V .ind → QF V) → QF V) :
    QThm S (imp (.all fun χ : V (Ty.pred2 (Ty.pred1 .ind) .ind) => .neg (Φ (relCIApp χ))) (.neg (exists1CI Φ))) := byLogic% 100000
theorem none_descCls (Φ G : (V .ind → QF V) → QF V) :
    QThm S (imp (.all fun χ : V (Ty.pred1 .ind) => .neg (Φ (pf χ))) (.neg (descCls Φ G))) := byLogic% 100000
theorem sg_given (A : (V .ind → QF V) → V .ind → QF V) (R : V .ind → V .ind → QF V) : QThm S (imp (sg A R) (GivenTo R)) :=
  have l (t : QF V) : QThm S (imp t (imp (sg A R) (relCI R⃗ fun _ => t))) := byLogic% 100000
  QThm.mp T_thm (l T)
theorem gs_given (A : (V .ind → QF V) → V .ind → QF V) (R : V .ind → V .ind → QF V) : QThm S (imp (gs A R) (GivenFrom R)) :=
  have l (t : QF V) : QThm S (imp t (imp (gs A R) (relCI R⃖ fun _ => t))) := byLogic% 100000
  QThm.mp T_thm (l T)
end
namespace FiniteValues
/-- what follows from something true by the rules -/
theorem by_rules {p q : QF den} (h : QThm (withClasses (sysBuilt (V := den) false)) (imp p q)) (k : holds p) : holds q := struct.holds_imp.mp (sound base h) k
theorem not_of {p q : QF den} (h : QThm (withClasses (sysBuilt (V := den) false)) (imp p q)) (k : holds (.neg q)) : holds (.neg p) := fun c => k (by_rules h c)
theorem no_sg (R : den .ind → den .ind → QF den) (χ : den (Ty.pred2 (Ty.pred1 .ind) .ind)) : holds (.neg ((sg ʻ R) (relCIApp χ))) :=
  by_rules (none_holds sg _ R) fun _ θ => not_of (sg_given _ _) (no_to θ)
theorem no_gs (R : den .ind → den .ind → QF den) (χ : den (Ty.pred2 (Ty.pred1 .ind) .ind)) : holds (.neg ((gs ʻ R) (relCIApp χ))) :=
  by_rules (none_holds gs _ R) fun _ θ => not_of (gs_given _ _) (no_from θ)
theorem no_desc_sg (R : den .ind → den .ind → QF den) (G) : holds (.neg (descCI (sg ʻ R) G)) := by_rules (none_desc _ G) (no_sg R)
theorem no_desc_gs (R : den .ind → den .ind → QF den) (G) : holds (.neg (descCI (gs ʻ R) G)) := by_rules (none_desc _ G) (no_gs R)
theorem no_sg_at (R : den .ind → den .ind → QF den) (y : den .ind) (G) : holds (.neg (descCls ((sg ʻ R) ʻ y) G)) := by_rules (none_descCls _ G) fun _ => no_desc_sg R _
theorem no_gs_at (R : den .ind → den .ind → QF den) (y : den .ind) (G) : holds (.neg (descCls ((gs ʻ R) ʻ y) G)) := by_rules (none_descCls _ G) fun _ => no_desc_gs R _
end FiniteValues
open FiniteValues
/-- ✱32·21 `R⃗ = sg‘R` -/
theorem not_32_21_classes : notTheorem% q32_21 ClassesOnly := fun _ hS h => no_desc_sg _ _ (FiniteValues.sound (hS _) (h _ (top _)))
/-- ✱32·211 `R⃖ = gs‘R` -/
theorem not_32_211_classes : notTheorem% q32_211 ClassesOnly := fun _ hS h => no_desc_gs _ _ (FiniteValues.sound (hS _) (h _ (top _)))
/-- ✱32·22 `E!sg‘R` -/
theorem not_32_22_classes : notTheorem% q32_22 ClassesOnly := fun _ hS h => by_rules (none_desc_exists _) (no_sg _) (FiniteValues.sound (hS _) (h _ (top _)))
/-- ✱32·221 `E!gs‘R` -/
theorem not_32_221_classes : notTheorem% q32_221 ClassesOnly := fun _ hS h => by_rules (none_desc_exists _) (no_gs _) (FiniteValues.sound (hS _) (h _ (top _)))
/-- ✱32·23 `sg‘R = R⃗` -/
theorem not_32_23_classes : notTheorem% q32_23 ClassesOnly := fun _ hS h => no_desc_sg _ _ (FiniteValues.sound (hS _) (h _ (top _)))
/-- ✱32·231 `gs‘R = R⃖` -/
theorem not_32_231_classes : notTheorem% q32_231 ClassesOnly := fun _ hS h => no_desc_gs _ _ (FiniteValues.sound (hS _) (h _ (top _)))
/-- ✱32·24 `sg‘R̆ = gs‘R` -/
theorem not_32_24_classes : notTheorem% q32_24 ClassesOnly := fun _ hS h => no_desc_sg _ _ (FiniteValues.sound (hS _) (h _ (top _)))
/-- ✱32·241 `gs‘R̆ = sg‘R` -/
theorem not_32_241_classes : notTheorem% q32_241 ClassesOnly := fun _ hS h => no_desc_gs _ _ (FiniteValues.sound (hS _) (h _ (top _)))
/-- ✱32·3 `{sg‘(R ∩ S)}‘y = R⃗‘y ∩ S⃗‘y` -/
theorem not_32_3_classes : notTheorem% q32_3 ClassesOnly := fun _ hS h => no_sg_at _ _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _) (top _)))
/-- ✱32·31 `{gs‘(R ∩ S)}‘x = R⃖‘x ∩ S⃖‘x` -/
theorem not_32_31_classes : notTheorem% q32_31 ClassesOnly := fun _ hS h => no_gs_at _ _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _) (top _)))
/-- ✱32·32 `{sg‘(R ∪ S)}‘y = R⃗‘y ∪ S⃗‘y` -/
theorem not_32_32_classes : notTheorem% q32_32 ClassesOnly := fun _ hS h => no_sg_at _ _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _) (top _)))
/-- ✱32·33 `{gs‘(R ∪ S)}‘x = R⃖‘x ∪ S⃖‘x` -/
theorem not_32_33_classes : notTheorem% q32_33 ClassesOnly := fun _ hS h => no_gs_at _ _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _) (top _)))
/-- ✱32·34 `{sg‘(−R)}‘y = −R⃗‘y` -/
theorem not_32_34_classes : notTheorem% q32_34 ClassesOnly := fun _ hS h => no_sg_at _ _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _)))
/-- ✱32·35 `{gs‘(−R)}‘x = −R⃖‘x` -/
theorem not_32_35_classes : notTheorem% q32_35 ClassesOnly := fun _ hS h => no_gs_at _ _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _)))
/-- ✱37·3 `{sg‘(P | Q)}‘z = P‘‘Q⃗‘z` -/
theorem not_37_3_classes : notTheorem% q37_3 ClassesOnly := fun _ hS h => no_sg_at _ _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _) (top _)))
/-- ✱37·301 `{gs‘(P | Q)}‘x = Q̆‘‘P⃖‘x` -/
theorem not_37_301_classes : notTheorem% q37_301 ClassesOnly := fun _ hS h => no_gs_at _ _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _) (top _)))
/-- ✱37·31 `sg‘(P | Q) = P_∈ | Q⃗` -/
theorem not_37_31_classes : notTheorem% q37_31 ClassesOnly := fun _ hS h => no_desc_sg _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _)))
/-- ✱37·311 `gs‘(P | Q) = (Q̆)_∈ | P⃖` -/
theorem not_37_311_classes : notTheorem% q37_311 ClassesOnly := fun _ hS h => no_desc_gs _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _)))
section
variable {V : Ty → Type} {S : Sys V}
theorem no_32_16 (R : V (Ty.pred2 .ind .ind)) :
    QThm S (imp (.neg (GivenFrom (pf2 R))) (.neg (QF.and (iff (relCIEq (pf2 R)⃗ (pf2 R)⃗) (relCIEq (pf2 R)⃖ (pf2 R)⃖)) (iff (relCIEq (pf2 R)⃖ (pf2 R)⃖) (relEq (pf2 R) (pf2 R)))))) :=
  have l (g a b : QF V) : QThm S (imp (imp b g) (imp (.neg g) (.neg (QF.and (iff a b) (iff b (relEq (pf2 R) (pf2 R))))))) := byLogic% 1000000
  QThm.mp (gs_given (pf2 R)⃖ (pf2 R)) (l _ _ _)
end
/-- ✱32·16 `R⃗ = S⃗ . ≡ . R⃖ = S⃖ . ≡ . R = S` -/
theorem not_32_16_classes : notTheorem% q32_16 ClassesOnly := fun _ hS h => by_rules (no_32_16 _) (FiniteValues.no_from _) (FiniteValues.sound (hS _) (h _ (top _) (top _)))
section
variable {V : Ty → Type} {S : Sys V}
/-- What is said of a relation defined by ✱21·08 implies that it is given. -/
theorem relRel_given (Ψ : (V .ind → V .ind → QF V) → (V .ind → V .ind → QF V) → QF V) (f : V (Ty.pred2 (Ty.pred2 .ind .ind) (Ty.pred2 .ind .ind)) → QF V) :
    QThm S (imp (relRel Ψ f) (relRel Ψ fun _ => T)) :=
  have l (t : QF V) : QThm S (imp t (imp (relRel Ψ f) (relRel Ψ fun _ => t))) := byLogic% 100000
  QThm.mp T_thm (l T)
theorem relCI_given (Ψ : (V .ind → QF V) → V .ind → QF V) (f : V (Ty.pred2 (Ty.pred1 .ind) .ind) → QF V) : QThm S (imp (relCI Ψ f) (relCI Ψ fun _ => T)) :=
  have l (t : QF V) : QThm S (imp t (imp (relCI Ψ f) (relCI Ψ fun _ => t))) := byLogic% 100000
  QThm.mp T_thm (l T)
theorem relCR_given (Ψ : (V .ind → QF V) → (V .ind → V .ind → QF V) → QF V) (f : V (Ty.pred2 (Ty.pred1 .ind) (Ty.pred2 .ind .ind)) → QF V) :
    QThm S (imp (relCR Ψ f) (relCR Ψ fun _ => T)) :=
  have l (t : QF V) : QThm S (imp t (imp (relCR Ψ f) (relCR Ψ fun _ => t))) := byLogic% 100000
  QThm.mp T_thm (l T)
theorem none_descRel (Φ G : (V .ind → V .ind → QF V) → QF V) :
    QThm S (imp (.all fun χ : V (Ty.pred2 .ind .ind) => .neg (Φ (pf2 χ))) (.neg (descRel Φ G))) := byLogic% 100000
end
namespace FiniteValues
/-- A description Cnv‘R fails. -/
theorem no_desc_Cnv (R : den .ind → den .ind → QF den) (G) : holds (.neg (descRel (Cnv ʻ R) G)) := by_rules (none_descRel _ G) fun _ => not_of (relRel_given _ _) no_Cnv
theorem no_desc_D (R : den .ind → den .ind → QF den) (G) : holds (.neg (descCls (𝐃 ʻ R) G)) := by_rules (none_descCls _ G) fun _ => not_of (relCR_given _ _) no_D
theorem no_desc_to (R : den (Ty.pred2 .ind .ind)) (y : den .ind) (G) : holds (.neg (descCls ((pf2 R)⃗ ʻ y) G)) := by_rules (none_descCls _ G) fun _ => not_of (relCI_given _ _) (no_to R)
theorem no_desc_from (R : den (Ty.pred2 .ind .ind)) (x : den .ind) (G) : holds (.neg (descCls ((pf2 R)⃖ ʻ x) G)) := by_rules (none_descCls _ G) fun _ => not_of (relCI_given _ _) (no_from R)
end FiniteValues
open FiniteValues
/-- ✱34·2 `Cnv‘(R | S) = S̆ | R̆` -/
theorem not_34_2_classes : notTheorem% q34_2 ClassesOnly := fun _ hS h => no_desc_Cnv _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _)))
/-- ✱34·202 `R | S = (Cnv‘R̆) | S` -/
theorem not_34_202_classes : notTheorem% q34_202 ClassesOnly := fun _ hS h => no_desc_Cnv _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _)))
/-- ✱34·203 `R | S = R | (Cnv‘S̆)` -/
theorem not_34_203_classes : notTheorem% q34_203 ClassesOnly := fun _ hS h => no_desc_Cnv _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _)))
/-- ✱34·63 `Cnv‘(R²) = (Cnv‘R)²` -/
theorem not_34_63_classes : notTheorem% q34_63 ClassesOnly := fun _ hS h => no_desc_Cnv _ _ (FiniteValues.sound (hS _) (h _ (top _)))
/-- ✱34·7 `Cnv‘(S | S̆) = S | S̆` -/
theorem not_34_7_classes : notTheorem% q34_7 ClassesOnly := fun _ hS h => no_desc_Cnv _ _ (FiniteValues.sound (hS _) (h _ (top _)))
/-- ✱34·701 `Cnv‘(S̆ | S) = S̆ | S` -/
theorem not_34_701_classes : notTheorem% q34_701 ClassesOnly := fun _ hS h => no_desc_Cnv _ _ (FiniteValues.sound (hS _) (h _ (top _)))
/-- ✱35·51 `Cnv‘(α ↿ R) = R̆ ↾ α` -/
theorem not_35_51_classes : notTheorem% q35_51 ClassesOnly := fun _ hS h => no_desc_Cnv _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _)))
/-- ✱35·52 `Cnv‘(R ↾ β) = β ↿ R̆` -/
theorem not_35_52_classes : notTheorem% q35_52 ClassesOnly := fun _ hS h => no_desc_Cnv _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _)))
/-- ✱35·53 `Cnv‘(α ↿ R ↾ β) = β ↿ R̆ ↾ α` -/
theorem not_35_53_classes : notTheorem% q35_53 ClassesOnly := fun _ hS h => no_desc_Cnv _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _) (top _)))
/-- ✱35·84 `Cnv‘(α ↑ β) = β ↑ α` -/
theorem not_35_84_classes : notTheorem% q35_84 ClassesOnly := fun _ hS h => no_desc_Cnv _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _)))
/-- ✱36·34 `Cnv‘P ⥏ α = (P̆) ⥏ α` -/
theorem not_36_34_classes : notTheorem% q36_34 ClassesOnly := fun _ hS h => no_desc_Cnv _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _)))
/-- ✱37·341 `{Cnv‘(P | Q)}_∈ = (Q̆)_∈ | (P̆)_∈` -/
theorem not_37_341_classes : notTheorem% q37_341 ClassesOnly := fun _ hS h => no_desc_Cnv _ _ (FiniteValues.sound (hS _) (h _ (top _) (top _)))
/-- ✱34·12 `R | S = x̂ẑ{∃!(R⃖‘x ∩ S⃗‘z)}` -/
theorem not_34_12_classes : notTheorem% q34_12 ClassesOnly := fun _ hS h =>
  let R := top (Ty.pred2 .ind .ind)
  let o : den .ind := top .ind
  have k := struct.holds_iff.mp (by_rules (s21_14 base'.low _ _) (FiniteValues.sound (hS _) (h _ R R)) o o)
  no_desc_from R o _ (k.mp (struct.holds_ex.mpr fun c => c ⟨o, struct.holds_and.mpr ⟨(FiniteValues.letter R o o).mpr fun n => n trivial, (FiniteValues.letter R o o).mpr fun n => n trivial⟩⟩))
/-- ✱34·85 `R = R̆ . R² ⪽ R . ⊃ : xRy . ≡ . x ∈ D‘R . R⃖‘x = R⃖‘y` -/
theorem not_34_85_classes : notTheorem% q34_85 ClassesOnly := fun _ hS h =>
  let R := top (Ty.pred2 .ind .ind)
  let o : den .ind := top .ind
  have all_ (x y) : holds (relHolds x (pf2 R) y) := (FiniteValues.letter R x y).mpr fun n => n trivial
  have e : holds (relEq (pf2 R) (pf2 R)̆) := by_rules (qiffMpr (relEq_rep base'.low _ _ (rep2_var R))) fun x y => struct.holds_iff.mpr ⟨fun _ => all_ y x, fun _ n => n trivial⟩
  have l : holds ((pf2 R)² ⪽ pf2 R) := fun x y => struct.holds_imp.mpr fun _ => all_ x y
  have k := struct.holds_iff.mp (struct.holds_imp.mp (FiniteValues.sound (hS _) (h _ R o o)) (struct.holds_and.mpr ⟨e, l⟩))
  no_desc_D _ _ (struct.holds_and.mp (k.mp (all_ o o))).1
/-- ✱33·44 `E!R̆‘x . ⊃ . x ∈ D‘R . R̆‘x ∈ ᗡ‘R` -/
theorem not_33_44_classes : notTheorem% q33_44 ClassesOnly := fun _ hS h =>
  let o : den .ind := top .ind
  have at_ (x y) : holds (relHolds x (pf2 same) y) ↔ ¬¬ x.1 = y.1 := FiniteValues.letter same x y
  have conv (y) : holds (relHolds y (pf2 same)̆ o) ↔ holds (relHolds o (pf2 same) y) :=
    struct.holds_iff.mp (FiniteValues.sound base (qiffTrans (holds_conv base'.low same y o) (qiffSymm (holds_letter same o y))))
  have e : holds (exists1 ((pf2 same)̆ ʻ o)) := has o fun y => struct.holds_iff.mpr ⟨fun k => (ident_iff y o).mpr
      (@Decidable.of_not_not (y.1 = o.1) (Nat.decEq y.1 o.1) fun c => (at_ o y).mp ((conv y).mp k) fun e => c e.symm), fun k => (conv y).mpr ((at_ o y).mpr fun c => c ((ident_iff y o).mp k).symm)⟩
  no_desc_D _ _ (struct.holds_and.mp (struct.holds_imp.mp (FiniteValues.sound (hS _) (h _ same o)) e)).1
end WithoutRed
end PM

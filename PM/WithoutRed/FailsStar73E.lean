import PM.WithoutRed.SimilarNotGiven
import PM.WithoutRed.GivesSimilar
import PM.WithoutRed.Letters
/-!
  ✱73: 28 propositions that are not theorems of the systems whose predicative functions, of one and of two arguments, are within the words of page 57 of the Introduction (`OnPage57`), by the structure of PM/WithoutRed/Blocks.lean
  (docs/REDUCIBILITY_MAP_RELATIONS.md). Each gives at certain letters that "sm" is a predicative relation between classes of individuals (PM/WithoutRed/GivesSimilar.lean), and in the structure it is not.

  By the count of orders on page 56 "sm" is predicative, and there is no such family. And it hangs on the number of arguments: in our extension of the reading of page 57 to a third argument, held constant, "sm" is given (PM/WithoutRed/ThreePlaces.lean).
-/
namespace PM.WithoutRed
open QF Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Lean Meta Elab Term Letters in
/-- It is not a theorem, for all letters, of systems that grant in functions of what is of order 1 at most no more than page 57 has. -/
elab "pmFailsOnPage57% " c:ident : term => do
  let c ← realizeGlobalConstNoOverload c
  let Fam ← withLocalDeclD `V (← types) fun V => mkForallFVars #[V] (mkApp (mkConst ``Sys) V)
  withLocalDeclD `Sf Fam fun Sf => do
    let hS ← withLocalDeclD `V (← types) fun V => mkForallFVars #[V] (mkAppN (mkConst ``OnPage57) #[V, mkApp Sf V])
    withLocalDeclD `hS hS fun hS => do
      let all ← withLocalDeclD `V (← types) fun V => do mkForallFVars #[V] (← library V (mkApp Sf V) c)
      mkForallFVars #[Sf, hS] (mkNot all)
namespace Blocks
/-! ## The letters -/
def i0 : den .ind := ((0, .a 0) : Pt)
def none1 : Cl := ⟨fun _ => False, fun _ _ q => q ⟨0, fun _ _ _ _ _ => Iff.rfl⟩⟩
def none2 : Rl := ⟨fun _ _ => False, fun _ => ⟨fun _ _ q => q ⟨0, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩, fun _ _ h => nomatch h⟩⟩
theorem is_true : holds T := fun h => h.2 h.1
theorem is_none1 : holds (Nowhere1 none1) := fun _ => holds_iff.mpr ⟨fun h => (h is_true).elim, fun h => (h id).elim⟩
theorem is_none2 : holds (Nowhere2 none2) := fun _ _ => holds_iff.mpr ⟨fun h => (h is_true).elim, fun h => (h id).elim⟩
theorem is_unit : holds (.all fun x : den .ind => iff (AnyKind.EqI x i0) (.app1 (unit i0) x)) := fun _ => holds_iff.mpr (holds_eqI.trans ⟨fun h k => k h, pt_stable⟩)
theorem is_same : holds (.all fun x : den .ind => .all fun y : den .ind => iff (AnyKind.EqI x y) (.app2 same x y)) := fun _ _ => holds_iff.mpr (holds_eqI.trans ⟨fun h k => k h, pt_stable⟩)
/-- If the proposition p held, for these letters, what it gives would hold. -/
theorem refute {S : Sys den} (hS : OnPage57 S) {p q : QF den} (h : QThm S p) (g : QThm S57 (imp p q)) : holds q := holds_imp.mp (sound onPage57_within g) (sound hS h)
end Blocks
/-- ✱73·04 -/
theorem fails_73_04 : pmFailsOnPage57% q73_04 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none1 none1) (gives_73_04 S57.is none1 none1)) is_none1) is_none1)
/-- ✱73·1 -/
theorem fails_73_1 : pmFailsOnPage57% q73_1 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none1 none1) (gives_73_1 S57.is none1 none1)) is_none1) is_none1)
/-- ✱73·11 -/
theorem fails_73_11 : pmFailsOnPage57% q73_11 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none1 none1) (gives_73_11 S57.is none1 none1)) is_none1) is_none1)
/-- ✱73·12 -/
theorem fails_73_12 : pmFailsOnPage57% q73_12 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none1 none1) (gives_73_12 S57.is none1 none1)) is_none1) is_none1)
/-- ✱73·13 -/
theorem fails_73_13 : pmFailsOnPage57% q73_13 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none1 none1) (gives_73_13 S57.is none1 none1)) is_none1) is_none1)
/-- ✱73·131 -/
theorem fails_73_131 : pmFailsOnPage57% q73_131 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none1 none1) (gives_73_131 S57.is none1 none1)) is_none1) is_none1)
/-- ✱73·14 -/
theorem fails_73_14 : pmFailsOnPage57% q73_14 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none1 none1) (gives_73_14 S57.is none1 none1)) is_none1) is_none1)
/-- ✱73·141 -/
theorem fails_73_141 : pmFailsOnPage57% q73_141 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none1 none1) (gives_73_141 S57.is none1 none1)) is_none1) is_none1)
/-- ✱73·15 -/
theorem fails_73_15 : pmFailsOnPage57% q73_15 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none1 none1) (gives_73_15 S57.is none1 none1)) is_none1) is_none1)
/-- ✱73·2 -/
theorem fails_73_2 : pmFailsOnPage57% q73_2 := fun _ hS h => not_given (holds_imp.mp (refute (hS _) (letters% h den none2) (gives_73_2 S57.is none2)) is_none2)
/-- ✱73·21 -/
theorem fails_73_21 : pmFailsOnPage57% q73_21 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none2 none1) (gives_73_21 S57.is none2 none1)) is_none2) is_none1)
/-- ✱73·22 -/
theorem fails_73_22 : pmFailsOnPage57% q73_22 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none2 none1) (gives_73_22 S57.is none2 none1)) is_none2) is_none1)
/-- ✱73·23 -/
theorem fails_73_23 : pmFailsOnPage57% q73_23 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none2 none1) (gives_73_23 S57.is none2 none1)) is_none2) is_none1)
/-- ✱73·231 -/
theorem fails_73_231 : pmFailsOnPage57% q73_231 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none2 none1) (gives_73_231 S57.is none2 none1)) is_none2) is_none1)
/-- ✱73·24 -/
theorem fails_73_24 : pmFailsOnPage57% q73_24 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none2 none1) (gives_73_24 S57.is none2 none1)) is_none2) is_none1)
/-- ✱73·241 -/
theorem fails_73_241 : pmFailsOnPage57% q73_241 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den none2 none1) (gives_73_241 S57.is none2 none1)) is_none2) is_none1)
/-- ✱73·33 -/
theorem fails_73_33 : pmFailsOnPage57% q73_33 := fun _ hS h => not_given (refute (hS _) (letters% h den) (gives_73_33 S57.is))
/-- ✱73·34 -/
theorem fails_73_34 : pmFailsOnPage57% q73_34 := fun _ hS h => not_given (refute (hS _) (letters% h den) (gives_73_34 S57.is))
/-- ✱73·44 -/
theorem fails_73_44 : pmFailsOnPage57% q73_44 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den (unit i0) (unit i0)) (gives_73_44 S57.is (unit i0) (unit i0) i0)) is_unit) is_unit)
/-- ✱73·45 -/
theorem fails_73_45 : pmFailsOnPage57% q73_45 := fun _ hS h => not_given (refute (hS _) (letters% h den i0) (gives_73_45 S57.is i0))
/-- ✱73·46 -/
theorem fails_73_46 : pmFailsOnPage57% q73_46 := fun _ hS h => not_given (refute (hS _) (letters% h den) (gives_73_46 S57.is))
/-- ✱73·47 -/
theorem fails_73_47 : pmFailsOnPage57% q73_47 := fun _ hS h => not_given (holds_imp.mp (refute (hS _) (letters% h den none1) (gives_73_47 S57.is none1)) is_none1)
/-- ✱73·48 -/
theorem fails_73_48 : pmFailsOnPage57% q73_48 := fun _ hS h => not_given (refute (hS _) (letters% h den) (gives_73_48 S57.is))
/-- ✱73·43 -/
theorem fails_73_43 : pmFailsOnPage57% q73_43 := fun _ hS h => not_given (refute (hS _) (letters% h den i0 i0) (gives_73_43 S57.is i0 i0))
/-- ✱73·5 -/
theorem fails_73_5 : pmFailsOnPage57% q73_5 := fun _ hS h => not_given (holds_imp.mp (refute (hS _) (letters% h den none2) (gives_73_5 S57.is none2)) is_none2)
/-- ✱73·501 -/
theorem fails_73_501 : pmFailsOnPage57% q73_501 := fun _ hS h => not_given (holds_imp.mp (refute (hS _) (letters% h den none2) (gives_73_501 S57.is none2)) is_none2)
/-- ✱73·26 -/
theorem fails_73_26 : pmFailsOnPage57% q73_26 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den same none1) (gives_73_26 S57.is same none1)) ident_given) is_same) is_none1)
/-- ✱73·27 -/
theorem fails_73_27 : pmFailsOnPage57% q73_27 := fun _ hS h => not_given (holds_imp.mp (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h den same none1) (gives_73_27 S57.is same none1)) ident_given) is_same) is_none1)
end PM.WithoutRed

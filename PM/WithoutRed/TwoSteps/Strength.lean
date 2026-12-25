import PM.WithoutRed.TwoSteps.Chapters
import PM.WithoutRed.TwoSteps.Links
import PM.WithoutRed.TwoSteps.Hand37
import PM.WithoutRed.TwoSteps.Hand40
import PM.WithoutRed.TwoSteps.Hand41
import PM.WithoutRed.TwoSteps.Hand42
import PM.WithoutRed.TwoSteps.Chain
import PM.WithoutRed.TwoSteps.Rows38x
import PM.WithoutRed.TwoSteps.Rows38y
import PM.WithoutRed.TwoSteps.Rows38c
import PM.WithoutRed.TwoSteps.Rows40a
import PM.WithoutRed.TwoSteps.Rows40b
import PM.WithoutRed.TwoSteps.Rows41a
import PM.WithoutRed.TwoSteps.Rows41b
import PM.WithoutRed.TwoSteps.Rows42
import PM.WithoutRed.TwoSteps.Rows43
import PM.WithoutRed.TwoSteps.Rows52
import PM.WithoutRed.Star50Identity
import PM.WithoutRed.Star51Identity
import PM.WithoutRed.Star52Identity
import PM.WithoutRed.Star53Identity
import PM.WithoutRed.Star54Identity
import PM.WithoutRed.Star55Identity
import PM.WithoutRed.Star56Identity
/-!
  The propositions of ✱30 to ✱56 that are not theorems without the axiom of reducibility, at the lowest types: what they come to
  (docs/REDUCIBILITY_AT_THE_LOWEST_TYPES.md).

  The propositions are PM's as this library states them, ✱40·18 and ✱43·491 as corrected, at the lowest types that make sense (individuals for terms)
  and with letters for predicative functions. Of 981 numbered assertions ten have proofs that never use the axiom. Of the other 971, 677 are theorems
  of the systems `sysWithin w`, which grant just what p. 57 (w = `presupposed`) or p. 56 (w = `orders`) calls predicative, and 294 are not
  (scripts/reducibility_map/lowest_types_count.py counts). The proofs of ✱38·22, ✱38·23 and ✱38·3 ask the condition on the supply and renaming of
  letters that docs/REDUCIBILITY_MAP_RELATIONS.md states (`Lettered`). `The294 S` says that these 294 are theorems of S; that they are not theorems of
  `sysWithin w` is proved elsewhere (`fails_…`, `notWithin_…`, `needs_…`, `sums_…`), and nothing here says it. Ten of them, eight of ✱38 and ✱40·7 and
  ✱40·71, are about any double function x ♀ y; it is taken to be x, then y, then one individual c. PM's own examples (p. 311) give classes and
  relations, and are not treated.

      `strength`: The294 S, if and only if `HU` and `HB` are theorems of S.

  This is for every S of the calculus of PM/Quant.lean with at least those grants (`Presupposes .presupposed S`, or `Presupposes .orders S` for
  `strength_orders`); S may have more, even the axiom. `HU` says of every class λ of relations between individuals that ṡ‘λ is given, and `HB` says it
  of every class of relations between such relations, λ and the relations being applied as ✱20·01 and ✱21·01 say. By ✱41·02 each is ✱12·11 for one
  function with the letter λ. (`RU` and `RB`, in Links.lean, are for raw letters: `HU` is equivalent to `RU`, but of `HB` and `RB` only `RB ⊃ HB` is
  proved.)

  That ✱41·11 and ✱42·21 use the two sums is plain from what they say. What the file adds is that the other 292 follow.
-/

namespace PM
namespace WithoutRed
chapter Star37 "the 6 propositions of ✱37 among the 294" : sum_37_351 sum_37_354 sum_37_71 sum_37_711 sum_37_712 sum_37_713
chapter Star38 "the 8 propositions of ✱38 among the 294, for x ♀ y = x, for x ♀ y = y and for x ♀ y = c" : sum_38_1_x sum_38_1_y sum_38_1_c sum_38_101_x
  sum_38_101_y sum_38_101_c sum_38_11_x sum_38_11_y sum_38_11_c sum_38_12_x sum_38_12_y sum_38_12_c sum_38_13_x sum_38_13_y sum_38_13_c sum_38_131_x
  sum_38_131_y sum_38_131_c sum_38_21_x sum_38_21_y sum_38_21_c sum_38_24_x sum_38_24_y sum_38_24_c
chapter Star40 "the 37 propositions of ✱40 among the 294, ✱40·7 and ✱40·71 being for the same three x ♀ y" : sum_40_1 sum_40_11 sum_40_13 sum_40_141
  sum_40_15 sum_40_151 sum_40_16 sum_40_161 sum_40_17 sum_40_171 sum_40_18 sum_40_181 sum_40_19 sum_40_23 sum_40_24 sum_40_25 sum_40_26 sum_40_27
  sum_40_3 sum_40_31 sum_40_32 sum_40_33 sum_40_35 sum_40_36 sum_40_37 sum_40_38 sum_40_4 sum_40_41 sum_40_42 sum_40_43 sum_40_44 sum_40_45 sum_40_451
  sum_40_56 sum_40_57 sum_40_7_x sum_40_7_y sum_40_7_c sum_40_71_x sum_40_71_y sum_40_71_c
chapter Star41 "the 37 propositions of ✱41 among the 294" : sum_41_1 sum_41_11 sum_41_13 sum_41_141 sum_41_15 sum_41_151 sum_41_16 sum_41_161 sum_41_17
  sum_41_171 sum_41_18 sum_41_181 sum_41_19 sum_41_23 sum_41_24 sum_41_25 sum_41_26 sum_41_27 sum_41_3 sum_41_31 both_41_32 both_41_33 sum_41_34
  sum_41_341 sum_41_342 sum_41_35 sum_41_351 sum_41_4 sum_41_41 sum_41_42 sum_41_43 sum_41_44 sum_41_45 sum_41_5 sum_41_51 sum_41_52 sum_41_6
chapter Star42 "the 9 propositions of ✱42" : both_42_1 both_42_11 both_42_12 both_42_13 sum_42_2 both_42_21 both_42_22 sum_42_3 sum_42_31
chapter Star43 "the 6 propositions of ✱43 among the 294" : sum_43_42 sum_43_421 sum_43_43 sum_43_49 sum_43_491 sum_43_51
chapter Star50 "the 33 propositions of ✱50 among the 294" : identity_50_1 identity_50_11 identity_50_12 identity_50_13 identity_50_14 identity_50_15
  identity_50_16 identity_50_2 identity_50_24 identity_50_3 identity_50_31 identity_50_32 identity_50_4 identity_50_41 identity_50_42 identity_50_43
  identity_50_47 identity_50_52 identity_50_55 identity_50_56 identity_50_59 identity_50_6 identity_50_61 identity_50_62 identity_50_63 identity_50_64
  identity_50_65 identity_50_7 identity_50_71 identity_50_72 identity_50_73 identity_50_74 identity_50_75
chapter Star51 "the 42 propositions of ✱51 among the 294" : identity_51_1 identity_51_11 identity_51_13 identity_51_14 identity_51_141 identity_51_15
  identity_51_16 identity_51_161 identity_51_2 identity_51_21 identity_51_211 identity_51_22 identity_51_221 identity_51_222 identity_51_23
  identity_51_231 identity_51_232 identity_51_233 identity_51_234 identity_51_235 identity_51_236 identity_51_237 identity_51_238 identity_51_239
  identity_51_24 identity_51_3 identity_51_31 identity_51_34 identity_51_35 identity_51_36 identity_51_37 identity_51_4 identity_51_41 identity_51_42
  identity_51_43 identity_51_51 identity_51_511 identity_51_54 identity_51_55 identity_51_56 identity_51_57 identity_51_59
chapter Star52 "the 23 propositions of ✱52 among the 294" : identity_52_11 identity_52_12 identity_52_15 identity_52_16 identity_52_17 identity_52_171
  identity_52_173 identity_52_18 identity_52_181 identity_52_21 identity_52_41 identity_52_42 identity_52_43 identity_52_44 identity_52_46
  identity_52_6 identity_52_601 identity_52_602 identity_52_61 identity_52_62 identity_52_172 identity_52_4 sum_52_31
chapter Star53 "the 20 propositions of ✱53 among the 294" : identity_53_221 identity_53_231 identity_53_3 identity_53_301 identity_53_302 identity_53_4
  identity_53_31 identity_53_22 identity_53_222 sum_53_14 sum_53_15 sum_53_16 sum_53_17 sum_53_18 sum_53_181 sum_53_23 sum_53_25 sum_53_33 sum_53_34
  sum_53_35
chapter Star54 "the 18 propositions of ✱54 among the 294" : identity_54_21 identity_54_22 identity_54_25 identity_54_3 identity_54_44 identity_54_441
  identity_54_442 identity_54_443 identity_54_45 identity_54_451 identity_54_452 identity_54_46 identity_54_531 identity_54_54 identity_54_6
  identity_54_26 identity_54_55 identity_54_56
chapter Star55 "the 34 propositions of ✱55 among the 294" : identity_55_13 identity_55_132 identity_55_134 identity_55_2 identity_55_201 identity_55_202
  identity_55_233 identity_55_28 identity_55_281 identity_55_282 identity_55_283 identity_55_3 identity_55_31 identity_55_32 identity_55_33
  identity_55_34 identity_55_35 identity_55_36 identity_55_37 identity_55_4 identity_55_41 identity_55_42 identity_55_43 identity_55_431
  identity_55_44 identity_55_521 identity_55_53 identity_55_572 identity_55_573 identity_55_62 identity_55_621 identity_55_6 identity_55_232
  identity_55_262
chapter Star56 "the 21 propositions of ✱56 among the 294" : identity_56_103 identity_56_122 identity_56_15 identity_56_19 identity_56_191 identity_56_2
  identity_56_21 identity_56_22 identity_56_262 identity_56_28 identity_56_31 identity_56_13 identity_56_39 identity_56_151 identity_56_17
  identity_56_18 identity_56_26 identity_56_27 identity_56_281 identity_56_3 sum_56_4
open QF
open PM.Arg (Sym)
variable {V : Ty → Type} {S : Sys V}
/-- The 294 propositions of ✱30 to ✱56, at the lowest types, that are not theorems of `sysWithin w`: that they are theorems of S -/
def The294 (S : Sys V) : Prop :=
  (Star37 S ∧ Star38 S) ∧ (Star40 S ∧ Star41 S ∧ Star42 S ∧ Star43 S) ∧ Star50 S ∧ Star51 S ∧ Star52 S ∧ Star53 S ∧ Star54 S ∧ Star55 S ∧ Star56 S
/-- They are theorems if and only if the sums of classes of relations between individuals, and of relations between those, are given. The first is had from ✱41·11, the second from ✱42·21. -/
theorem strength (hS : Presupposes .presupposed S) : The294 S ↔ (QThm S (HU V) ∧ QThm S (HB V)) :=
  ⟨fun ⟨_, ⟨_, h41, h42, _⟩, _⟩ => ⟨QThm.mp (q10_11 fun lam => q10_11 fun x => q10_11 fun y => h41.2.1 lam x y) (sums_of_41_11 hS), QThm.mp (q10_11 h42.2.2.2.2.2.1) (sums_of_42_21 hS)⟩,
   fun ⟨hU, hB⟩ => ⟨⟨Star37_given hS hU, Star38_given hS hU⟩, ⟨Star40_given hS hU, Star41_given hS hU hB, Star42_given hS hU hB, Star43_given hS hU⟩,
    Star50_given hS hU, Star51_given hS hU, Star52_given hS hU, Star53_given hS hU, Star54_given hS hU, Star55_given hS hU, Star56_given hS hU⟩⟩
/-- By p. 56 more is granted than by p. 57. -/
theorem Presupposes.of_orders (hS : Presupposes .orders S) : Presupposes .presupposed S := ⟨hS.compr, fun ψ h => hS.b1 ψ h.wide, fun ψ h => hS.b2 ψ h.wide⟩
/-- The same on the reading of p. 56, on which the order alone decides which apparent variables a predicative function may have -/
theorem strength_orders (hS : Presupposes .orders S) : The294 S ↔ (QThm S (HU V) ∧ QThm S (HB V)) := strength hS.of_orders
/-- With the axiom of reducibility both are given: they are ✱12·11 at two functions. -/
theorem sums_red [Reducibility S] : QThm S (HU V) ∧ QThm S (HB V) := ⟨q10_11 fun _ => qgivenRSum _, q10_11 fun _ => qgivenRSum _⟩
/-- The relative products of raw functions, `LU` and `LB`, give all 294. -/
theorem strength_raw (hS : Presupposes .presupposed S) (hU : QThm S LU) (hB : QThm S LB) : The294 S :=
  (strength hS).mpr ⟨QThm.mp (QThm.mp hU (sumAt_of_lAt hS _)) (hu_of_raw hS), QThm.mp (QThm.mp hB (sumAt_of_lAt hS _)) (hb_of_raw hS)⟩
/-- With ✱62·44 beside the 294 come `LU`, and `LB` for relations applied by ✱20·01 and ✱21·01 (`LBh`) -/
theorem strength_with_62_44 (hS : Presupposes .presupposed S) (h : The294 S)
    (h62 : ∀ R : V (PM.Arg.rel (.ind .ind) (.cls (.ind .ind))).ty, QThm S (iff ((PM.Arg.app (.rel (.ind .ind) (.cls (.ind .ind))) R) ⪽ₖ ϵₖ)
      (symAll fun α => symDesc ((PM.Arg.app (.rel (.ind .ind) (.cls (.ind .ind))) R)⃗ₖ ʻₖ α) fun β => β ⊂ₖ α))) : QThm S LU ∧ QThm S (LBh V) :=
  have ⟨hU, hB⟩ := (strength hS).mp h
  ⟨QThm.mp (qandI (q10_11 h62) hU) (lu_of_62_44 hS), QThm.mp hB (lbh_of_hb hS)⟩
end WithoutRed
end PM


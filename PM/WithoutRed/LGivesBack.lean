import PM.WithoutRed.FromL
import PM.WithoutRed.Reads
import PM.WithoutRed.IfItHeld
import PM.WithoutRed.GrantedIdentity
import PM.Star40
import PM.Star41
import PM.Star60
import PM.Star61
import PM.Star62
import PM.Star73
/-!
  What the principle LU gives back (docs/REDUCIBILITY_MAP_RELATIONS.md): failures of ✱40, ✱41 and of ✱60 to ✱73 on the third reading of "predicative" that hold in every system, as that reading
  asks, in which each relative product through relations of individuals is given (PM/WithoutRed/FromL.lean). First each follows from what it needs, identity of individuals or the sums and
  products of classes of classes and of classes of relations (`granted_`, here and in PM/WithoutRed/GrantedIdentity.lean); and these follow from `LU` (`byL_`).
-/
namespace PM.WithoutRed
open QF Given FromL
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- identity of individuals, and the sum and the product of each class of classes, and of each class of relations, of individuals -/
abbrev Repaired (V : Ty → Type) : QF V := QF.and (IdentGiven V) (QF.and (QF.and (ClassSums V) (ClassProducts V)) (QF.and (RelationSums V) (RelationProducts V)))
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
include hS
theorem l_classes : QThm S (imp LU (QF.and (ClassSums V) (ClassProducts V))) := QThm.mp (class_sums hS) (QThm.mp (class_products hS) (byLogic% 1000))
theorem l_relations : QThm S (imp LU (QF.and (RelationSums V) (RelationProducts V))) := QThm.mp (relation_sums hS) (QThm.mp (relation_products hS) (byLogic% 1000))
theorem l_all : QThm S (imp LU (Repaired V)) := QThm.mp (FromL.identity hS) (QThm.mp (l_classes hS) (QThm.mp (l_relations hS) (byLogic% 1500)))
end
open Lean Meta Elab Term in
/-- `byL% r g`: from r, that LU gives G, and g, that G gives the proposition, that LU gives it -/
elab "byL% " r:ident g:ident : term <= ty => do
  forallTelescope (← instantiateMVars ty) fun xs _ => do
    let some hS ← xs.findM? fun x => return (← whnfR (← inferType x)).isAppOf ``Presupposes | throwError "no premise about the system"
    let h ← mkAppM (← realizeGlobalConstNoOverloadWithInfo r) #[hS]
    let g ← mkConstWithLevelParams (← realizeGlobalConstNoOverloadWithInfo g)
    let (``Presupposes, #[V, _, S]) := (← whnfR (← inferType hS)).getAppFnArgs | throwError "no premise about the system"
    let ys := if xs.contains V then xs else #[V, S] ++ xs
    -- a theorem of every system does not ask for `hS`
    let asks ← forallTelescope (← inferType g) fun zs _ => zs.anyM fun z => return (← whnfR (← inferType z)).isAppOf ``Presupposes
    let g := mkAppN g (if asks then ys else ys.filter (· != hS))
    mkLambdaFVars xs (← mkAppM ``chain2 #[h, g])
open Lean Meta Elab Term in
/-- `provedAlways% l n`: as `proved%`, for a proposition that holds in every system. The search asks for what is granted; the proof found may not use it. -/
elab "provedAlways% " l:num n:num : term <= ty => do
  withOptions (fun o => maxRecDepth.set o 100000) <| forallTelescope (← instantiateMVars ty) fun xs p => do
    let (``QThm, #[V, S, p]) := (← whnfR p).getAppFnArgs | throwError "no theorem of a system: {p}"
    withLocalDeclD `hS (mkAppN (mkConst ``Presupposes) #[V, mkConst ``Apparent.presupposed, S]) fun hS => do
      let r ← instantiateMVars (← SpareRed.provedByForms hS p #[] n.getNat 600 l.getNat)
      if r.containsFVar hS.fvarId! then throwError "it uses what is granted"
      mkLambdaFVars xs r
/-- ✱40·1 -/
theorem granted_40_1 : pmGrantedAlways% q40_1 (fun V => QF.and (ClassSums V) (ClassProducts V)) := provedAlways% 9 600
theorem byL_40_1 : pmGranted% q40_1 (fun V => LU (V := V)) := byL% l_classes granted_40_1
/-- ✱40·11 -/
theorem granted_40_11 : pmGrantedAlways% q40_11 (fun V => QF.and (ClassSums V) (ClassProducts V)) := provedAlways% 9 600
theorem byL_40_11 : pmGranted% q40_11 (fun V => LU (V := V)) := byL% l_classes granted_40_11
/-- ✱40·13 -/
theorem granted_40_13 : pmGrantedAlways% q40_13 (fun V => QF.and (ClassSums V) (ClassProducts V)) := provedAlways% 9 600
theorem byL_40_13 : pmGranted% q40_13 (fun V => LU (V := V)) := byL% l_classes granted_40_13
/-- ✱40·141 -/
theorem granted_40_141 : pmGrantedAlways% q40_141 (fun V => QF.and (ClassSums V) (ClassProducts V)) := provedAlways% 9 600
theorem byL_40_141 : pmGranted% q40_141 (fun V => LU (V := V)) := byL% l_classes granted_40_141
/-- ✱40·15 -/
theorem granted_40_15 : pmGrantedAlways% q40_15 (fun V => QF.and (ClassSums V) (ClassProducts V)) := provedAlways% 9 600
theorem byL_40_15 : pmGranted% q40_15 (fun V => LU (V := V)) := byL% l_classes granted_40_15
/-- ✱40·151 -/
theorem granted_40_151 : pmGrantedAlways% q40_151 (fun V => QF.and (ClassSums V) (ClassProducts V)) := provedAlways% 9 600
theorem byL_40_151 : pmGranted% q40_151 (fun V => LU (V := V)) := byL% l_classes granted_40_151
/-- ✱40·16 -/
theorem granted_40_16 : pmGrantedAlways% q40_16 (fun V => QF.and (ClassSums V) (ClassProducts V)) := provedAlways% 9 600
theorem byL_40_16 : pmGranted% q40_16 (fun V => LU (V := V)) := byL% l_classes granted_40_16
/-- ✱40·161 -/
theorem granted_40_161 : pmGrantedAlways% q40_161 (fun V => QF.and (ClassSums V) (ClassProducts V)) := provedAlways% 9 600
theorem byL_40_161 : pmGranted% q40_161 (fun V => LU (V := V)) := byL% l_classes granted_40_161
/-- ✱40·19 -/
theorem granted_40_19 : pmGrantedAlways% q40_19 ClassSums := provedAlways% 9 700
theorem byL_40_19 : pmGranted% q40_19 (fun V => LU (V := V)) := byL% class_sums granted_40_19
/-- ✱40·23 -/
theorem granted_40_23 : pmGrantedAlways% q40_23 (fun V => QF.and (ClassSums V) (ClassProducts V)) := provedAlways% 9 700
theorem byL_40_23 : pmGranted% q40_23 (fun V => LU (V := V)) := byL% l_classes granted_40_23
/-- ✱40·24 -/
theorem granted_40_24 : pmGrantedAlways% q40_24 ClassSums := provedAlways% 9 700
theorem byL_40_24 : pmGranted% q40_24 (fun V => LU (V := V)) := byL% class_sums granted_40_24
/-- ✱40·25 -/
theorem granted_40_25 : pmGranted% q40_25 ClassSums := proved% 9 700
theorem byL_40_25 : pmGranted% q40_25 (fun V => LU (V := V)) := byL% class_sums granted_40_25
/-- ✱40·26 -/
theorem granted_40_26 : pmGrantedAlways% q40_26 ClassSums := provedAlways% 9 700
theorem byL_40_26 : pmGranted% q40_26 (fun V => LU (V := V)) := byL% class_sums granted_40_26
/-- ✱40·27 -/
theorem granted_40_27 : pmGranted% q40_27 ClassSums := proved% 9 700
theorem byL_40_27 : pmGranted% q40_27 (fun V => LU (V := V)) := byL% class_sums granted_40_27
/-- ✱41·1 -/
theorem granted_41_1 : pmGrantedAlways% q41_1 (fun V => QF.and (RelationSums V) (RelationProducts V)) := provedAlways% 9 600
theorem byL_41_1 : pmGranted% q41_1 (fun V => LU (V := V)) := byL% l_relations granted_41_1
/-- ✱41·11 -/
theorem granted_41_11 : pmGrantedAlways% q41_11 (fun V => QF.and (RelationSums V) (RelationProducts V)) := provedAlways% 9 600
theorem byL_41_11 : pmGranted% q41_11 (fun V => LU (V := V)) := byL% l_relations granted_41_11
/-- ✱41·13 -/
theorem granted_41_13 : pmGrantedAlways% q41_13 (fun V => QF.and (RelationSums V) (RelationProducts V)) := provedAlways% 9 600
theorem byL_41_13 : pmGranted% q41_13 (fun V => LU (V := V)) := byL% l_relations granted_41_13
/-- ✱41·141 -/
theorem granted_41_141 : pmGrantedAlways% q41_141 (fun V => QF.and (RelationSums V) (RelationProducts V)) := provedAlways% 9 600
theorem byL_41_141 : pmGranted% q41_141 (fun V => LU (V := V)) := byL% l_relations granted_41_141
/-- ✱41·15 -/
theorem granted_41_15 : pmGrantedAlways% q41_15 (fun V => QF.and (RelationSums V) (RelationProducts V)) := provedAlways% 9 600
theorem byL_41_15 : pmGranted% q41_15 (fun V => LU (V := V)) := byL% l_relations granted_41_15
/-- ✱41·151 -/
theorem granted_41_151 : pmGrantedAlways% q41_151 (fun V => QF.and (RelationSums V) (RelationProducts V)) := provedAlways% 9 600
theorem byL_41_151 : pmGranted% q41_151 (fun V => LU (V := V)) := byL% l_relations granted_41_151
/-- ✱41·16 -/
theorem granted_41_16 : pmGrantedAlways% q41_16 (fun V => QF.and (RelationSums V) (RelationProducts V)) := provedAlways% 9 600
theorem byL_41_16 : pmGranted% q41_16 (fun V => LU (V := V)) := byL% l_relations granted_41_16
/-- ✱41·161 -/
theorem granted_41_161 : pmGrantedAlways% q41_161 (fun V => QF.and (RelationSums V) (RelationProducts V)) := provedAlways% 9 600
theorem byL_41_161 : pmGranted% q41_161 (fun V => LU (V := V)) := byL% l_relations granted_41_161
/-- ✱41·19 -/
theorem granted_41_19 : pmGrantedAlways% q41_19 RelationSums := provedAlways% 9 700
theorem byL_41_19 : pmGranted% q41_19 (fun V => LU (V := V)) := byL% relation_sums granted_41_19
/-- ✱41·23 -/
theorem granted_41_23 : pmGrantedAlways% q41_23 (fun V => QF.and (RelationSums V) (RelationProducts V)) := provedAlways% 9 700
theorem byL_41_23 : pmGranted% q41_23 (fun V => LU (V := V)) := byL% l_relations granted_41_23
/-- ✱41·24 -/
theorem granted_41_24 : pmGrantedAlways% q41_24 RelationSums := provedAlways% 9 700
theorem byL_41_24 : pmGranted% q41_24 (fun V => LU (V := V)) := byL% relation_sums granted_41_24
/-- ✱41·25 -/
theorem granted_41_25 : pmGranted% q41_25 RelationSums := proved% 9 700
theorem byL_41_25 : pmGranted% q41_25 (fun V => LU (V := V)) := byL% relation_sums granted_41_25
/-- ✱41·26 -/
theorem granted_41_26 : pmGrantedAlways% q41_26 RelationSums := provedAlways% 9 700
theorem byL_41_26 : pmGranted% q41_26 (fun V => LU (V := V)) := byL% relation_sums granted_41_26
/-- ✱41·27 -/
theorem granted_41_27 : pmGranted% q41_27 RelationSums := proved% 9 700
theorem byL_41_27 : pmGranted% q41_27 (fun V => LU (V := V)) := byL% relation_sums granted_41_27
/-- ✱60·52 -/
theorem granted_60_52 : pmGranted% q60_52 ClassSums := proved% 9 700
theorem byL_60_52 : pmGranted% q60_52 (fun V => LU (V := V)) := byL% class_sums granted_60_52
/-- ✱60·53 -/
theorem granted_60_53 : pmGranted% q60_53 ClassProducts := proved% 9 700
theorem byL_60_53 : pmGranted% q60_53 (fun V => LU (V := V)) := byL% class_products granted_60_53
/-- ✱60·54 -/
theorem granted_60_54 : pmGranted% q60_54 ClassProducts := proved% 9 700
theorem byL_60_54 : pmGranted% q60_54 (fun V => LU (V := V)) := byL% class_products granted_60_54
/-- ✱61·52 -/
theorem granted_61_52 : pmGranted% q61_52 RelationSums := proved% 9 700
theorem byL_61_52 : pmGranted% q61_52 (fun V => LU (V := V)) := byL% relation_sums granted_61_52
/-- ✱61·53 -/
theorem granted_61_53 : pmGranted% q61_53 RelationProducts := proved% 9 700
theorem byL_61_53 : pmGranted% q61_53 (fun V => LU (V := V)) := byL% relation_products granted_61_53
/-- ✱61·54 -/
theorem granted_61_54 : pmGranted% q61_54 RelationProducts := proved% 9 700
theorem byL_61_54 : pmGranted% q61_54 (fun V => LU (V := V)) := byL% relation_products granted_61_54
/-- ✱62·3 -/
theorem granted_62_3 : pmGranted% q62_3 ClassSums := proved% 9 700
theorem byL_62_3 : pmGranted% q62_3 (fun V => LU (V := V)) := byL% class_sums granted_62_3
/-- ✱62·31 -/
theorem granted_62_31 : pmGranted% q62_31 ClassSums := proved% 9 700
theorem byL_62_31 : pmGranted% q62_31 (fun V => LU (V := V)) := byL% class_sums granted_62_31
/-- ✱62·43 -/
theorem granted_62_43 : pmGranted% q62_43 ClassSums := proved% 9 700
theorem byL_62_43 : pmGranted% q62_43 (fun V => LU (V := V)) := byL% class_sums granted_62_43
/-- ✱72·3 -/
theorem granted_72_3 : pmGranted% q72_3 Repaired := proved% 9 600
theorem byL_72_3 : pmGranted% q72_3 (fun V => LU (V := V)) := byL% l_all granted_72_3
/-- ✱72·301 -/
theorem granted_72_301 : pmGranted% q72_301 Repaired := proved% 9 600
theorem byL_72_301 : pmGranted% q72_301 (fun V => LU (V := V)) := byL% l_all granted_72_301
/-- ✱72·302 -/
theorem granted_72_302 : pmGranted% q72_302 Repaired := proved% 9 600
theorem byL_72_302 : pmGranted% q72_302 (fun V => LU (V := V)) := byL% l_all granted_72_302
/-- ✱72·303 -/
theorem granted_72_303 : pmGranted% q72_303 Repaired := proved% 9 600
theorem byL_72_303 : pmGranted% q72_303 (fun V => LU (V := V)) := byL% l_all granted_72_303
/-- ✱73·801 -/
theorem granted_73_801 : pmGranted% q73_801 Repaired := proved% 9 600
theorem byL_73_801 : pmGranted% q73_801 (fun V => LU (V := V)) := byL% l_all granted_73_801
/-- ✱71·16 -/
theorem byL_71_16 : pmGranted% q71_16 (fun V => LU (V := V)) := byL% FromL.identity granted_71_16
/-- ✱71·161 -/
theorem byL_71_161 : pmGranted% q71_161 (fun V => LU (V := V)) := byL% FromL.identity granted_71_161
/-- ✱71·162 -/
theorem byL_71_162 : pmGranted% q71_162 (fun V => LU (V := V)) := byL% FromL.identity granted_71_162
/-- ✱71·163 -/
theorem byL_71_163 : pmGranted% q71_163 (fun V => LU (V := V)) := byL% FromL.identity granted_71_163
/-- ✱71·164 -/
theorem byL_71_164 : pmGranted% q71_164 (fun V => LU (V := V)) := byL% FromL.identity granted_71_164
/-- ✱71·165 -/
theorem byL_71_165 : pmGranted% q71_165 (fun V => LU (V := V)) := byL% FromL.identity granted_71_165
/-- ✱71·17 -/
theorem byL_71_17 : pmGranted% q71_17 (fun V => LU (V := V)) := byL% FromL.identity granted_71_17
/-- ✱71·171 -/
theorem byL_71_171 : pmGranted% q71_171 (fun V => LU (V := V)) := byL% FromL.identity granted_71_171
/-- ✱71·172 -/
theorem byL_71_172 : pmGranted% q71_172 (fun V => LU (V := V)) := byL% FromL.identity granted_71_172
/-- ✱71·18 -/
theorem byL_71_18 : pmGranted% q71_18 (fun V => LU (V := V)) := byL% FromL.identity granted_71_18
/-- ✱71·181 -/
theorem byL_71_181 : pmGranted% q71_181 (fun V => LU (V := V)) := byL% FromL.identity granted_71_181
/-- ✱71·182 -/
theorem byL_71_182 : pmGranted% q71_182 (fun V => LU (V := V)) := byL% FromL.identity granted_71_182
/-- ✱71·166 -/
theorem byL_71_166 : pmGranted% q71_166 (fun V => LU (V := V)) := byL% FromL.identity granted_71_166
/-- ✱71·167 -/
theorem byL_71_167 : pmGranted% q71_167 (fun V => LU (V := V)) := byL% FromL.identity granted_71_167
/-- ✱71·52 -/
theorem byL_71_52 : pmGranted% q71_52 (fun V => LU (V := V)) := byL% FromL.identity granted_71_52
/-- ✱71·521 -/
theorem byL_71_521 : pmGranted% q71_521 (fun V => LU (V := V)) := byL% FromL.identity granted_71_521
/-- ✱71·571 -/
theorem byL_71_571 : pmGranted% q71_571 (fun V => LU (V := V)) := byL% FromL.identity granted_71_571
/-- ✱71·572 -/
theorem byL_71_572 : pmGranted% q71_572 (fun V => LU (V := V)) := byL% FromL.identity granted_71_572
/-- ✱71·58 -/
theorem byL_71_58 : pmGranted% q71_58 (fun V => LU (V := V)) := byL% FromL.identity granted_71_58
/-- ✱71·59 -/
theorem byL_71_59 : pmGranted% q71_59 (fun V => LU (V := V)) := byL% FromL.identity granted_71_59
/-- ✱60·37 -/
theorem byL_60_37 : pmGranted% q60_37 (fun V => LU (V := V)) := byL% FromL.identity granted_60_37
/-- ✱60·38 -/
theorem byL_60_38 : pmGranted% q60_38 (fun V => LU (V := V)) := byL% FromL.identity granted_60_38
/-- ✱60·6 -/
theorem byL_60_6 : pmGranted% q60_6 (fun V => LU (V := V)) := byL% FromL.identity granted_60_6
/-- ✱60·61 -/
theorem byL_60_61 : pmGranted% q60_61 (fun V => LU (V := V)) := byL% FromL.identity granted_60_61
/-- ✱60·62 -/
theorem byL_60_62 : pmGranted% q60_62 (fun V => LU (V := V)) := byL% FromL.identity granted_60_62
/-- ✱61·37 -/
theorem byL_61_37 : pmGranted% q61_37 (fun V => LU (V := V)) := byL% FromL.identity granted_61_37
/-- ✱61·6 -/
theorem byL_61_6 : pmGranted% q61_6 (fun V => LU (V := V)) := byL% FromL.identity granted_61_6
/-- ✱61·62 -/
theorem byL_61_62 : pmGranted% q61_62 (fun V => LU (V := V)) := byL% FromL.identity granted_61_62
/-- ✱62·5 -/
theorem byL_62_5 : pmGranted% q62_5 (fun V => LU (V := V)) := byL% FromL.identity granted_62_5
/-- ✱62·52 -/
theorem byL_62_52 : pmGranted% q62_52 (fun V => LU (V := V)) := byL% FromL.identity granted_62_52
/-- ✱62·53 -/
theorem byL_62_53 : pmGranted% q62_53 (fun V => LU (V := V)) := byL% FromL.identity granted_62_53
/-- ✱62·54 -/
theorem byL_62_54 : pmGranted% q62_54 (fun V => LU (V := V)) := byL% FromL.identity granted_62_54
/-- ✱62·55 -/
theorem byL_62_55 : pmGranted% q62_55 (fun V => LU (V := V)) := byL% FromL.identity granted_62_55
/-- ✱62·56 -/
theorem byL_62_56 : pmGranted% q62_56 (fun V => LU (V := V)) := byL% FromL.identity granted_62_56
/-- ✱62·57 -/
theorem byL_62_57 : pmGranted% q62_57 (fun V => LU (V := V)) := byL% FromL.identity granted_62_57
/-- ✱72·17 -/
theorem byL_72_17 : pmGranted% q72_17 (fun V => LU (V := V)) := byL% FromL.identity granted_72_17
/-- ✱72·18 -/
theorem byL_72_18 : pmGranted% q72_18 (fun V => LU (V := V)) := byL% FromL.identity granted_72_18
/-- ✱72·181 -/
theorem byL_72_181 : pmGranted% q72_181 (fun V => LU (V := V)) := byL% FromL.identity granted_72_181
/-- ✱72·184 -/
theorem byL_72_184 : pmGranted% q72_184 (fun V => LU (V := V)) := byL% FromL.identity granted_72_184
/-- ✱72·93 -/
theorem byL_72_93 : pmGranted% q72_93 (fun V => LU (V := V)) := byL% FromL.identity granted_72_93
/-- ✱72·931 -/
theorem byL_72_931 : pmGranted% q72_931 (fun V => LU (V := V)) := byL% FromL.identity granted_72_931
end PM.WithoutRed

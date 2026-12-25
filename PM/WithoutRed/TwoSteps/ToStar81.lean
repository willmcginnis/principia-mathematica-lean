import PM.WithoutRed.TwoSteps.Chapters
import PM.WithoutRed.TwoSteps.Rows60
import PM.WithoutRed.TwoSteps.Rows71
import PM.WithoutRed.TwoSteps.Rows72
import PM.WithoutRed.TwoSteps.Rows73
import PM.WithoutRed.TwoSteps.Cols
import PM.WithoutRed.TwoSteps.Sim73a
import PM.WithoutRed.TwoSteps.Sim73b
import PM.WithoutRed.TwoSteps.Sim73c
import PM.WithoutRed.TwoSteps.Sim73d
import PM.WithoutRed.TwoSteps.Sim73e
import PM.WithoutRed.TwoSteps.Sim73f
import PM.WithoutRed.TwoSteps.Sim73g
import PM.WithoutRed.TwoSteps.Back73a
import PM.WithoutRed.TwoSteps.SimOrders
import PM.WithoutRed.TwoSteps.IdentGiven
import PM.WithoutRed.TwoSteps.Apart
import PM.WithoutRed.TwoSteps.SimUp
import PM.WithoutRed.TwoSteps.SimBridge
import PM.WithoutRed.TwoSteps.Pairings
import PM.WithoutRed.TwoSteps.SimOnly73
import PM.WithoutRed.TwoSteps.SimForms
import PM.WithoutRed.TwoSteps.Back41
import PM.WithoutRed.TwoSteps.Carried
import PM.WithoutRed.FromOneProduct
import PM.WithoutRed.GrantedSimilar
import PM.WithoutRed.SimilarGranted
import PM.WithoutRed.SimilarGrantedB
import PM.WithoutRed.ThreePlaces
/-!
  ✱30 to ✱81 without the axiom of reducibility, at the lowest types: what the propositions that fail come to (docs/REDUCIBILITY_AT_THE_LOWEST_TYPES.md).

  The chapters are ✱30 to ✱38, ✱40 to ✱43, ✱50 to ✱56, ✱60 to ✱62, ✱70 to ✱74, ✱80 and ✱81. The propositions are PM's as this library corrects and states them, at the lowest types that make sense, with letters for
  predicative functions, as in Strength.lean. Elsewhere it is proved of each proposition below that it is not a theorem of the systems that grant no more than the page does (`fails_…`, `needs_…`,
  `sums_…`, `notWithin_…`), and of the others that they are (`pred_…`; of ✱38·22·23·3 for a system with `Lettered`).

      `The294`  ✱30 to ✱56 (Strength.lean)          `The85`  ✱60 to ✱62 and ✱70 to ✱73
      `The32`   ✱74, ✱80 and ✱81                    `The28`  of ✱73, that turn on whether "sm" is given; these fail on p. 57 only.

  Both products are `LU` and `LBh`: P | Q through relations, for individuals, and one type up for relations applied by ✱21·01. "sm" is given: `SimF`, or `SimGiven` for the printed sign (SimForms.lean).

      `strength_products_to_81`  on the reading of p. 57: all 439 are theorems if and only if both products and "sm" are given;
      `strength_to_81_orders`    on the reading of p. 56: the 294, the 85 and the 32 are if and only if both products are;
      `strength_third`           on that of p. 57 applied to functions of three arguments, one of them constant: all 439 are if and only if both products are;
      `strength_to_81`           on that of p. 57, by what the proofs use: if and only if `HU`, `HB`, `ColsF` and `SimF` are.

  The first two are for functions of one and two arguments, as this calculus has them. Neither product, nor "sm", follows from the other two: `lbh_sim_not_lu`, `lu_sim_not_lbh`, `lu_lbh_not_sim` (by Carried.lean).

  `HU` alone gives 72 of the 85 and all of the 32, and with it, on p. 57, four that speak of "sm" one type up, where it is given (SimUp.lean, SimBridge.lean). ✱62·44 and ✱72·26 take `ColsF` as well, and each gives
  it back. Seven of the 85, and the 28, take `SimF`. ✱72·14 is for x ♀ y = x, y and an individual c.
-/
namespace SymbolReader
open Lean Meta Elab Command PM PM.WithoutRed
/-- the proposition of c in S, and its proof, from proofs of the formulas hs -/
def itemFrom (hs : Array (Expr × Expr)) (c : Name) (V S hS : Expr) : MetaM (Expr × Expr) := do
  let h := mkApp3 (mkConst c) V S hS
  forallTelescope (← instantiateMVars (← inferType h)) fun xs t => do
    let (``QThm, #[_, _, p]) := t.getAppFnArgs | throwError "{c}: no theorem"
    let (``QF.imp, #[_, a, r]) := p.getAppFnArgs | throwError "{c}: no implication"
    let find (a : Expr) : MetaM Expr := match hs.find? (·.1 == a) with | some (_, h) => pure h | none => throwError "{c}: from {a}"
    let pr ← match a.getAppFnArgs with
      | (``QF.and, #[_, u, b]) => mkAppM ``PM.qandI #[← find u, ← find b]
      | _ => find a
    return (← mkForallFVars xs (mkApp3 (mkConst ``QThm) V S r), ← mkLambdaFVars xs (← mkAppM ``QThm.mp #[pr, mkAppN h xs]))
/-- `group N "…" from P … : c …`: the statement `N S`, that the propositions c are theorems of S, and `N_given`, that they are if the formulas P are -/
elab "group " n:ident d:str " from" ps:(ppSpace ident)* " : " cs:(ppSpace ident)+ : command => liftTermElabM do
  let cs ← cs.mapM fun c => realizeGlobalConstNoOverloadWithInfo c
  let ps ← ps.mapM fun c => realizeGlobalConstNoOverloadWithInfo c
  let n := `PM.WithoutRed ++ n.getId
  let (d', dt, p, pt) ← withLocalDecl `V .implicit famT fun V => withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S => do
    withLocalDeclD `hS (mkApp3 (mkConst ``Presupposes) V (mkConst ``Apparent.presupposed) S) fun hS => do
      let decls := ps.mapIdx fun i P => (Name.mkSimple s!"h{i}", fun (_ : Array Expr) => (pure (mkApp3 (mkConst ``QThm) V S (mkApp (mkConst P) V)) : TermElabM Expr))
      withLocalDeclsD decls fun hs => do
        let fs := hs.mapIdx fun i h => (mkApp (mkConst ps[i]!) V, h)
        let is ← cs.mapM fun c => itemFrom fs c V S hS
        let mut (t, p) := is.back!
        for (t1, p1) in is.pop.reverse do p := mkApp4 (mkConst ``And.intro) t1 t p1 p; t := mkAnd t1 t
        return (← mkLambdaFVars #[V, S] t, ← mkForallFVars #[V, S] (mkSort .zero), ← mkLambdaFVars (#[V, S, hS] ++ hs) p, ← mkForallFVars (#[V, S, hS] ++ hs) (mkApp2 (mkConst n) V S))
  let dt := match dt with | .forallE n a (.forallE m b r _) i => .forallE n a (.forallE m b r .default) i | t => t
  addDecl (.defnDecl { name := n, levelParams := [], type := ← instantiateMVars dt, value := ← instantiateMVars d', hints := .abbrev, safety := .safe })
  -- where they are written: at the command that makes them
  addDeclarationRangesFromSyntax n (← getRef)
  setReducibleAttribute n
  addDocStringCore n s!"{d.getString} ({cs.size})"
  let g := n.appendAfter "_given"
  addDecl (.thmDecl { name := g, levelParams := [], type := ← instantiateMVars pt, value := ← instantiateMVars p })
  addDeclarationRangesFromSyntax g (← getRef)
  let ax ← collectAxioms g
  unless ax.isEmpty do throwError "{g} uses {ax}"
end SymbolReader
namespace PM
namespace WithoutRed
group Fail60 "the 9 propositions of ✱60 among the 85" from HU IdentGiven : sum_60_37 granted_60_38 sum_60_52 sum_60_53 sum_60_54 sum_60_57 sum_60_6 sum_60_61 sum_60_62
group Fail61 "the 7 propositions of ✱61 among the 85" from HU : sum_61_37 sum_61_38 sum_61_52 sum_61_53 sum_61_54 sum_61_6 sum_61_62
group Fail62 "the 10 propositions of ✱62 among the 85, besides ✱62·44" from HU : sum_62_3 sum_62_31 sum_62_43 sum_62_5 sum_62_52 sum_62_53 sum_62_54 sum_62_55 sum_62_56 sum_62_57
group Fail71 "the 20 propositions of ✱71 among the 85" from HU IdentGiven : sum_71_16 sum_71_161 sum_71_162 granted_71_163 granted_71_164 granted_71_165 sum_71_166 sum_71_167 granted_71_17 granted_71_171
  granted_71_172 granted_71_18 granted_71_181 granted_71_182 granted_71_52 granted_71_521 granted_71_571 granted_71_572 granted_71_58 granted_71_59
group Fail72 "the 18 propositions of ✱72 among the 85, besides ✱72·26, ✱72·14 being for x ♀ y = x, for x ♀ y = y and for x ♀ y = c" from HU IdentGiven : sum_72_14_x sum_72_14_y sum_72_14_c sum_72_17
  granted_72_18 granted_72_181 granted_72_184 sum_72_185 sum_72_3 sum_72_301 sum_72_302 sum_72_303 sum_72_32 sum_72_321 sum_72_322 sum_72_323 sum_72_34 sum_72_341 granted_72_93 granted_72_931
group Fail73 "the 8 propositions of ✱73 among the 85 that are proved directly from HU" from HU : sum_73_69 sum_73_7 sum_73_801 sum_73_81 sum_73_82 sum_73_83 sum_73_84 sum_73_88
group FailCols "✱62·44 and ✱72·26" from HU ColsF : cols_62_44 cols_72_26
group FailSim "7 propositions of ✱73 among the 85 about \"sm\" between classes of individuals, proved from HU and SimF" from HU SimF : sim_73_25 sim_73_28 sim_73_3 sim_73_35 sim_73_841 sim_73_85 sim_73_87
group FailSimC "✱73·41 and ✱73·42, on a class of classes and a class of individuals" from HU SimCF : simC_73_41 simC_73_42
group FailSimL "✱73·61 and ✱73·611, on a class of relations and a class of individuals" from HU SimLF : simL_73_61 simL_73_611
group Fail74 "the 20 propositions of ✱74 among the 32" from UnitIdentity ExclusiveSums SumsGiven : with_unit_74_11 with_unit_74_12 with_unit_74_62 with_exclusive_74_63 with_exclusive_74_631 with_exclusive_74_632
  with_sums_74_73 with_sums_74_731 with_sums_74_75 with_sums_74_751 with_sums_74_77 with_sums_74_771 with_sums_74_773 with_sums_74_775 with_sums_74_81 with_sums_74_811 with_sums_74_84 with_sums_74_841 with_sums_74_842
  with_sums_74_843
group Fail80 "the 9 propositions of ✱80 among the 32" from Identity : identity_80_43 identity_80_44 identity_80_45 identity_80_46 identity_80_9 identity_80_91 identity_80_92 identity_80_93 identity_80_94
group Fail81 "the 3 propositions of ✱81 among the 32" from Identity : identity_81_212 identity_81_22 identity_81_3
group The28 "the 28 propositions of ✱73 that turn on whether \"sm\" is given" from SimGiven SimF : granted_73_04 granted_73_1 granted_73_11 granted_73_12 granted_73_13 granted_73_131 granted_73_14 granted_73_141 granted_73_15
  granted_73_2 granted_73_21 granted_73_22 granted_73_23 granted_73_231 granted_73_24 granted_73_241 granted_73_26 granted_73_27
  granted_73_33 granted_73_43 granted_73_44 granted_73_45 granted_73_46 granted_73_47 granted_73_48 sim_only_73_34 sim_only_73_5
  sim_only_73_501
open QF
variable {V : Ty → Type} {S : Sys V}
/-- the 72 of the 85 that are proved from `HU` without the four lemmas on "sm" at higher types; with these, four more are (`the11_given`) -/
def The72 (S : Sys V) : Prop := Fail60 S ∧ Fail61 S ∧ Fail62 S ∧ Fail71 S ∧ Fail72 S ∧ Fail73 S
/-- eleven propositions about "sm": seven between classes of individuals; and two with a class of classes, and two with a class of relations, on the left -/
def The11 (S : Sys V) : Prop := FailSim S ∧ FailSimC S ∧ FailSimL S
/-- The 85 propositions of ✱60 to ✱62 and ✱70 to ✱73, at the lowest types, that are shown not to be theorems of `sysWithin w`, on either page: that they are theorems of S -/
def The85 (S : Sys V) : Prop := The72 S ∧ FailCols S ∧ The11 S
/-- The same for the 32 of ✱74, ✱80 and ✱81 -/
def The32 (S : Sys V) : Prop := Fail74 S ∧ Fail80 S ∧ Fail81 S
theorem the72_given (hS : Presupposes .presupposed S) (h : QThm S (HU V)) : The72 S :=
  have i := QThm.mp h (identGiven_of_hu hS)
  ⟨Fail60_given hS h i, Fail61_given hS h, Fail62_given hS h, Fail71_given hS h i, Fail72_given hS h i, Fail73_given hS h⟩
/-- The four of these on "sm" one type up follow from `HU` alone, on the reading of p. 57 as well. -/
theorem the11_given (hS : Presupposes .presupposed S) (h : QThm S (HU V)) (g : QThm S (SimF V)) : The11 S :=
  ⟨FailSim_given hS h g, FailSimC_given hS h (simCF_given hS h), FailSimL_given hS h (simLF_given hS)⟩
/-- "sm" being given, the 28 follow, with no sum. -/
theorem the28_given (hS : Presupposes .presupposed S) (g : QThm S (SimF V)) : The28 S := The28_given hS (QThm.mp g (printed_of_simF hS)) g
/-- All 32 follow from the first sum. -/
theorem the32_given (hS : Presupposes .presupposed S) (h : QThm S (HU V)) : The32 S :=
  have i : QThm S (Identity V) := QThm.mp h (identity_of_hu hS)
  have s : QThm S (SumsGiven V) := QThm.mp h (sums_of_hu hS)
  ⟨Fail74_given hS (QThm.mp i (QL.t2_02 _ _)) (QThm.mp s sums_exclusive) s, Fail80_given hS i, Fail81_given hS i⟩
/-- On the reading of p. 57, with functions of one and two arguments: the 294, the 85, the 28 and the 32 are theorems if and only if there are given ṡ‘λ, at both types; `û(uRα)`, for R between
    individuals and classes; and "sm" between classes of individuals. -/
theorem strength_to_81 (hS : Presupposes .presupposed S) : (The294 S ∧ The85 S ∧ The28 S ∧ The32 S) ↔ (QThm S (HU V) ∧ QThm S (HB V) ∧ QThm S (ColsF V) ∧ QThm S (SimF V)) :=
  ⟨fun ⟨h, ⟨_, k, s, _⟩, _⟩ => have ⟨hU, hB⟩ := (strength hS).mp h
    ⟨hU, hB, QThm.mp (q10_11 k.1) (cols_of_62_44 hS), QThm.mp (q10_11 s.2.2.1) (QThm.mp hU (Back73_3_of_hu hS))⟩,
   fun ⟨hU, hB, k, s⟩ => ⟨(strength hS).mpr ⟨hU, hB⟩, ⟨the72_given hS hU, FailCols_given hS hU k, the11_given hS hU s⟩, the28_given hS s, the32_given hS hU⟩⟩
/-- `ColsF` and `HU` give `LU`; -/
theorem lu_of_cols (hS : Presupposes .presupposed S) : QThm S (imp (QF.and (HU V) (ColsF V)) LU) :=
  qsyl (qcomp (q10_11_21 fun R => cols_62_44 hS R) (QL.t3_26 _ _)) (lu_of_62_44 hS)
/-- and the other way: the first product is as much as the first sum and the columns, on either page. -/
theorem lu_iff (hS : Presupposes .presupposed S) : QThm S LU ↔ (QThm S (HU V) ∧ QThm S (ColsF V)) :=
  ⟨fun h => ⟨QThm.mp (QThm.mp h (sumAt_of_lAt hS _)) (hu_of_raw hS), QThm.mp h (cols_of_lu hS)⟩, fun h => QThm.mp (qandI h.1 h.2) (lu_of_cols hS)⟩
/-- On the reading of p. 57, with functions of one and two arguments: the 439 are theorems if and only if both relative products are given, and "sm" between classes of individuals. -/
theorem strength_products_to_81 (hS : Presupposes .presupposed S) : (The294 S ∧ The85 S ∧ The28 S ∧ The32 S) ↔ (QThm S LU ∧ QThm S (LBh V) ∧ QThm S (SimF V)) :=
  (strength_to_81 hS).trans ⟨fun ⟨a, b, c, d⟩ => ⟨(lu_iff hS).mpr ⟨a, c⟩, QThm.mp b (lbh_of_hb hS), d⟩, fun ⟨a, b, d⟩ => have ⟨u, c⟩ := (lu_iff hS).mp a; ⟨u, QThm.mp b (hb_of_lbh hS), c, d⟩⟩
/-- The same with the printed sign "sm" -/
theorem strength_printed_to_81 (hS : Presupposes .presupposed S) : (The294 S ∧ The85 S ∧ The28 S ∧ The32 S) ↔ (QThm S LU ∧ QThm S (LBh V) ∧ QThm S (SimGiven V)) :=
  (strength_products_to_81 hS).trans ⟨fun ⟨a, b, d⟩ => ⟨a, b, QThm.mp d (printed_of_simF hS)⟩, fun ⟨a, b, d⟩ => ⟨a, b, QThm.mp d (QThm.mp ((lu_iff hS).mp a).1 (simF_of_printed hS))⟩⟩
/-- On the reading of p. 56 the 28 are theorems, -/
theorem the28_orders (hS : Presupposes .orders S) : The28 S := the28_given hS.of_orders (simF_orders hS)
/-- and the 294, the 85 and the 32 are if and only if both products are given. -/
theorem strength_to_81_orders (hS : Presupposes .orders S) : (The294 S ∧ The85 S ∧ The32 S) ↔ (QThm S LU ∧ QThm S (LBh V)) :=
  ⟨fun ⟨a, b, d⟩ => have ⟨l, m, _⟩ := (strength_products_to_81 hS.of_orders).mp ⟨a, b, the28_orders hS, d⟩; ⟨l, m⟩,
   fun ⟨l, m⟩ => have ⟨a, b, _, d⟩ := (strength_products_to_81 hS.of_orders).mpr ⟨l, m, simF_orders hS⟩; ⟨a, b, d⟩⟩
/-- If p. 57 is applied to functions of three arguments, and one that is of no higher order than one of the others is held constant, "sm" is given; -/
theorem simF_third (hS : Presupposes .presupposed S) (h : ThirdPlace S) : QThm S (SimF V) :=
  have all (s : V (Ty.pred2 .ind .ind)) : QThm S (SimF V) := .compr2 h.compr _ (h.b2 (fun α β _ => SimT V α β) s (Nat.le_refl 1)
    ⟨formula% fun (α β : V (Ty.pred1 .ind)) (_ : V (Ty.pred2 .ind .ind)) => SimT V α β, Frm.ok_iff rfl, rfl⟩)
  have some_ : QThm S (ex fun s : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (.neg T) (.app2 s x y)) := given% hS (.rel (.ind .ind) (.ind .ind)) fun _ _ => .neg T
  QThm.mp some_ (qiffMp (q10_23 _ _) |> QThm.mp (q10_11 fun s => QThm.mp (all s) (QL.t2_02 _ _)))
/-- and then all 439 are theorems if and only if both products are given. -/
theorem strength_third (hS : Presupposes .presupposed S) (h : ThirdPlace S) : (The294 S ∧ The85 S ∧ The28 S ∧ The32 S) ↔ (QThm S LU ∧ QThm S (LBh V)) :=
  (strength_products_to_81 hS).trans ⟨fun ⟨l, m, _⟩ => ⟨l, m⟩, fun ⟨l, m⟩ => ⟨l, m, simF_third hS h⟩⟩
/-- All of these but ✱62·44 and ✱72·26 are if and only if `HU` and `HB` are. -/
theorem strength_but_two_orders (hS : Presupposes .orders S) : (The294 S ∧ The72 S ∧ The11 S ∧ The32 S) ↔ (QThm S (HU V) ∧ QThm S (HB V)) :=
  have hP := hS.of_orders
  ⟨fun h => (strength hP).mp h.1, fun h => ⟨(strength hP).mpr h, the72_given hP h.1, the11_given hP h.1 (simF_orders hS), the32_given hP h.1⟩⟩
/-- The two sums, `HU` and `HB`, do not give `ColsF`, on either page; -/
theorem sums_not_cols {w : Apparent} (hw : ∀ V, Presupposes .presupposed (sysWithin (V := V) w)) : ¬ ∀ V, QThm (sysWithin (V := V) w) (imp (QF.and (HU V) (HB V)) (ColsF V)) := fun h =>
  sums_not_lu w fun V => qsyl (qcomp (QL.t3_26 _ _) (h V)) (lu_of_cols (hw V))
/-- nor, therefore, ✱62·44 -/
theorem sums_not_62_44 {w : Apparent} (hw : ∀ V, Presupposes .presupposed (sysWithin (V := V) w)) : ¬ ∀ (V : Ty → Type) (R : V (PM.Arg.rel (.ind .ind) (.cls (.ind .ind))).ty),
    QThm (sysWithin (V := V) w) (imp (QF.and (HU V) (HB V)) (iff ((PM.Arg.app (.rel (.ind .ind) (.cls (.ind .ind))) R) ⪽ₖ ϵₖ)
      (symAll fun α => symDesc ((PM.Arg.app (.rel (.ind .ind) (.cls (.ind .ind))) R)⃗ₖ ʻₖ α) fun β => β ⊂ₖ α))) := fun h =>
  sums_not_cols hw fun V => qsyl (q10_11_21 fun R => h V R) (cols_of_62_44 (hw V))
/-- or ✱72·26. -/
theorem sums_not_72_26 {w : Apparent} (hw : ∀ V, Presupposes .presupposed (sysWithin (V := V) w)) : ¬ ∀ (V : Ty → Type) (R : V (PM.Arg.rel (.cls (.ind .ind)) (.ind .ind)).ty),
    QThm (sysWithin (V := V) w) (imp (QF.and (HU V) (HB V)) (imp (symAll fun y => symE ((PM.Arg.app (.rel (.cls (.ind .ind)) (.ind .ind)) R) ʻₖ y))
      ((PM.Arg.app (.rel (.cls (.ind .ind)) (.ind .ind)) R) =ₖ (ϵₖ ❘ₖ (PM.Arg.app (.rel (.cls (.ind .ind)) (.ind .ind)) R))⃗ₖ))) := fun h =>
  sums_not_cols hw fun V => qsyl (q10_11_21 fun R => h V R) (cols_of_72_26 (hw V))
/-! ### Neither product, nor "sm", follows from the other two -/
/-- "sm" is a theorem of the system of p. 56, and so true in a structure in which all such theorems are. -/
theorem simF_by_orders : QThm (sysWithin (V := V) .orders) (SimF V) := simF_orders (presupposes_within .orders)
namespace Pairings
theorem high {a b : Ty} (h : isInd a = false) (ψ : den a → den b → QF den) : holds (ex fun f : den (Ty.pred2 a b) => .all fun x => .all fun y => iff (ψ x y) (.app2 f x y)) :=
  holds_ex.mpr fun c => c ⟨⟨fun x y => holds (ψ x y), fun _ e => nomatch h.symm.trans e⟩, fun _ _ => holds_iff.mpr (nn _)⟩
theorem hb_holds : holds (HB den) := holds_imp.mp (third (hb_of_raw (presupposes_within .presupposed))) fun _ => high rfl _
theorem cols_hold : holds (ColsF den) := fun R α => holds_ex.mpr fun c => c ⟨fun u => holds (ex fun χ : den (Ty.pred1 .ind) => QF.and (.all fun t => iff (.app1 χ t) (.app1 α t)) (.app2 R u χ)), fun _ => holds_iff.mpr (nn _).symm⟩
end Pairings
/-- On either page: the first sum does not follow from the second, the columns and "sm" together; -/
theorem three_not_hu (w : Apparent) : ¬ ∀ V, QThm (sysWithin (V := V) w) (imp (QF.and (QF.and (HB V) (ColsF V)) (SimF V)) (HU V)) := fun h =>
  Pairings.hu_fails (Pairings.holds_imp.mp (Pairings.third (h _)) (Pairings.holds_and.mpr ⟨Pairings.holds_and.mpr ⟨Pairings.hb_holds, Pairings.cols_hold⟩, Pairings.third simF_by_orders⟩))
/-- nor, therefore, the first product from the second and "sm"; -/
theorem lbh_sim_not_lu (w : Apparent) : ¬ ∀ V, QThm (sysWithin (V := V) w) (imp (QF.and (LBh V) (SimF V)) LU) := fun h =>
  have hP := presupposes_within (V := Pairings.den) .presupposed
  Pairings.hu_fails (Pairings.holds_imp.mp (Pairings.third (qsyl (sumAt_of_lAt hP .ind) (hu_of_raw hP))) (Pairings.holds_imp.mp (Pairings.third (h _))
    (Pairings.holds_and.mpr ⟨Pairings.holds_imp.mp (Pairings.third (lbh_of_hb hP)) Pairings.hb_holds, Pairings.third simF_by_orders⟩)))
/-- nor the second product from the first and "sm"; -/
theorem lu_sim_not_lbh (w : Apparent) : ¬ ∀ V, QThm (sysWithin (V := V) w) (imp (QF.and LU (SimF V)) (LBh V)) := fun h =>
  have hP := presupposes_within (V := Supports.den) .presupposed
  Supports.hb_fails (Supports.holds_imp.mp (Supports.sound (upToOne_within _) (qsyl (sumAt_of_lAt hP .ind) (hu_of_raw hP))) Supports.lu_holds)
    (Supports.holds_imp.mp (Supports.sound (upToOne_within _) (hb_of_lbh hP)) (Supports.holds_imp.mp (Supports.sound (upToOne_within _) (h _)) (Supports.holds_and.mpr ⟨Supports.lu_holds, Supports.sound (upToOne_within _) simF_by_orders⟩)))
/-- nor the columns from the two sums and "sm". -/
theorem three_not_cols (w : Apparent) : ¬ ∀ V, QThm (sysWithin (V := V) w) (imp (QF.and (QF.and (HU V) (HB V)) (SimF V)) (ColsF V)) := fun h =>
  have hP := presupposes_within (V := Twins.den) .presupposed
  have u := Twins.holds_imp.mp (Twins.third (hu_of_raw hP)) Twins.ru_holds
  have b := Twins.holds_imp.mp (Twins.third (hb_of_raw hP)) Twins.rb_holds
  Twins.lu_fails (Twins.holds_imp.mp (Twins.third (lu_of_cols hP)) (Twins.holds_and.mpr ⟨u, Twins.holds_imp.mp (Twins.third (h _)) (Twins.holds_and.mpr ⟨Twins.holds_and.mpr ⟨u, b⟩, Twins.third simF_by_orders⟩)⟩))
/-- On p. 57, "sm" does not follow from the two products (Carried.lean has it with the second for raw letters, which is more), -/
theorem lu_lbh_not_sim : ¬ ∀ V, QThm (sysWithin (V := V) .presupposed) (imp (QF.and LU (LBh V)) (SimGiven V)) := fun h => products_not_sim fun V =>
  have hP := presupposes_within (V := V) .presupposed
  have b : QThm (sysWithin (V := V) .presupposed) (imp LB (LBh V)) := qsyl (qsyl (sumAt_of_lAt hP _) (hb_of_raw hP)) (lbh_of_hb hP)
  qsyl (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) b)) (h V)
/-- nor in the form written out. -/
theorem lu_lbh_not_simF : ¬ ∀ V, QThm (sysWithin (V := V) .presupposed) (imp (QF.and LU (LBh V)) (SimF V)) := fun h => lu_lbh_not_sim fun V => qsyl (h V) (printed_of_simF (presupposes_within _))
end WithoutRed
end PM

import PM.WithoutRed.TwoSteps.ThirdWithin
/-!
  The bound in `ThirdPlace` (ThreePlaces.lean) is needed. Page 57 said of functions of three arguments too, and what is left of such a function when any constant is put for the third counted as predicative, of whatever order the
  constant is (`ThirdPlaceAny`): then both relative products are theorems without ✱12·1 and ✱12·11 (`lu_by_third_any`, `lbh_by_third_any`), and none of the 439 propositions fails (`all_to_81_any`). For `(∃S) . P!(x, S) . Q!(S, y)`
  is granted as a function of x, y and a relation S′ like S on which nothing depends. With the bound neither product is given (`third_not_lu`, `third_not_lbh`).

  S′ is of the next order above x and y. By the count of orders of page 56 a function of x, y and such a relation is of too high an order to be predicative for x and y.
-/
namespace PM.WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V}
/-- A formula with three arguments whose apparent variables one of them presupposes is granted as a predicative function of the first two, whatever is put for the third. -/
structure ThirdPlaceAny (S : Sys V) : Prop where
  compr : S.compr = true
  b2 : ∀ {a b c : Ty} (ψ : V a → V b → V c → QF V) (z : V c), Within3 ψ → S.style.adm2 0 fun x y => ψ x y z
/-- the system that grants these besides those of page 57 for one and two arguments; it has neither ✱12·1 nor ✱12·11 -/
abbrev sysThirdAny : Sys V := Sys.predicative ⟨fun k ψ => k = 0 ∧ Within .presupposed ψ,
  fun {a b} k ψ => k = 0 ∧ (Within2 .presupposed ψ ∨ ∃ (c : Ty) (χ : V a → V b → V c → QF V) (z : V c), Within3 χ ∧ ψ = fun x y => χ x y z)⟩
theorem sysThirdAny_has : Presupposes .presupposed (sysThirdAny (V := V)) ∧ ThirdPlaceAny (sysThirdAny (V := V)) :=
  ⟨⟨rfl, fun _ h => ⟨rfl, h⟩, fun _ h => ⟨rfl, .inl h⟩⟩, ⟨rfl, fun {_ _ c} χ z h => ⟨rfl, .inr ⟨c, χ, z, h, rfl⟩⟩⟩⟩
/-- P | Q as a function of x, y and an idle relation between individuals -/
theorem relProd_third (P : V (Ty.pred2 .ind (Rl .ind))) (Q : V (Ty.pred2 (Rl .ind) .ind)) : Within3 fun (x y : V .ind) (_ : V (Rl .ind)) => relProd P Q x y :=
  ⟨formula% fun (x y : V .ind) (_ : V (Rl .ind)) => relProd P Q x y, Frm.ok_iff rfl, rfl⟩
theorem lu_by_third_any (hS : Presupposes .presupposed S) (h : ThirdPlaceAny S) : QThm S (LU (V := V)) :=
  have all (s : V (Rl .ind)) : QThm S (LU (V := V)) := q10_11 fun P => q10_11 fun Q => .compr2 h.compr _ (h.b2 _ s (relProd_third P Q))
  have some_ : QThm S (ex fun s : V (Rl .ind) => .all fun x => .all fun y => iff (.neg T) (.app2 s x y)) := given% hS (.rel (.ind .ind) (.ind .ind)) fun _ _ => .neg T
  QThm.mp some_ (qiffMp (q10_23 _ _) |> QThm.mp (q10_11 fun s => QThm.mp (all s) (QL.t2_02 _ _)))
/-- P | Q one type up, and an idle relation between such relations -/
theorem relProd_third_up (P : V (Ty.pred2 (Rl .ind) (Rl (Rl .ind)))) (Q : V (Ty.pred2 (Rl (Rl .ind)) (Rl .ind))) : Within3 fun (x y : V (Rl .ind)) (_ : V (Rl (Rl .ind))) => relProd P Q x y :=
  ⟨formula% fun (x y : V (Rl .ind)) (_ : V (Rl (Rl .ind))) => relProd P Q x y, Frm.ok_iff rfl, rfl⟩
theorem lb_by_third_any (hS : Presupposes .presupposed S) (h : ThirdPlaceAny S) : QThm S (LB (V := V)) :=
  have all (s : V (Rl (Rl .ind))) : QThm S (LB (V := V)) := q10_11 fun P => q10_11 fun Q => .compr2 h.compr _ (h.b2 _ s (relProd_third_up P Q))
  have some_ : QThm S (ex fun s : V (Rl (Rl .ind)) => .all fun x => .all fun y => iff (.neg T) (.app2 s x y)) :=
    .compr2 h.compr _ (hS.b2 _ ⟨formula% fun (_ _ : V (Rl .ind)) => (.neg T : QF V), Frm.ok_iff rfl, rfl⟩)
  QThm.mp some_ (qiffMp (q10_23 _ _) |> QThm.mp (q10_11 fun s => QThm.mp (all s) (QL.t2_02 _ _)))
theorem lbh_by_third_any (hS : Presupposes .presupposed S) (h : ThirdPlaceAny S) : QThm S (LBh V) :=
  QThm.mp (QThm.mp (QThm.mp (lb_by_third_any hS h) (sumAt_of_lAt hS _)) (hb_of_raw hS)) (lbh_of_hb hS)
theorem ThirdPlaceAny.bounded (h : ThirdPlaceAny S) : ThirdPlace S := ⟨h.compr, fun ψ z _ w => h.b2 ψ z w⟩
/-- With functions of three arguments, any constant being put for the third, all of the 439 are theorems without ✱12·1 and ✱12·11. -/
theorem all_to_81_any (hS : Presupposes .presupposed S) (h : ThirdPlaceAny S) : The294 S ∧ The85 S ∧ The28 S ∧ The32 S :=
  (strength_third hS h.bounded).mpr ⟨lu_by_third_any hS h, lbh_by_third_any hS h⟩
/-- the first product, in the system with just these; -/
theorem lu_sysThirdAny : QThm (sysThirdAny (V := V)) (LU (V := V)) := lu_by_third_any sysThirdAny_has.1 sysThirdAny_has.2
/-- and so is what follows from it. -/
theorem of_product_any {p : QF V} (h : QThm (sysThirdAny (V := V)) (imp LU p)) : QThm (sysThirdAny (V := V)) p := .mp lu_sysThirdAny h
end PM.WithoutRed

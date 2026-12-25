import PM.WithoutRed.OneProduct
/-!
  Which of two clauses of the Introduction decides a verdict: that a function is predicative if it is of the order next above that of its arguments (p. 56), or that, besides, its apparent variables are
  "all of them presupposed by any one of the possible arguments" (p. 57). In Lean: `Apparent.orders` and `Apparent.presupposed` (PM/WithoutRed/Presupposed.lean).

  - `presupposed_of_orders`: what is granted by the clause of p. 57 is granted by that of p. 56. So a proposition proved for every system with `Presupposes .presupposed`, as `granted_c` and `with_…_c` are,
    holds on p. 56 as well.
  - `orders_in_bounds`: a function of individuals, of one or of two, may by either clause have only individuals for its apparent variables, since nothing else is of the order 0. So the system that grants
    all that p. 56 does is within the bounds of the third reading; and `exclusive_not_by_orders`, `sums_not_by_orders`, `product_not_by_orders`: it does not give
    `ExclusiveSums` nor `SumsGiven` nor `LU`, not even from the premiss that identity is predicative; nor does it give that premiss (`identity_not_by_orders`). What gives back one of them is no theorem on p. 56 either: `none_from_identity`.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V}
theorem presupposed_of_orders (hS : Presupposes .orders S) : Presupposes .presupposed S :=
  ⟨hS.compr, fun ψ h => hS.b1 ψ h.wide, fun ψ h => hS.b2 ψ h.wide⟩
/-- the system that grants what p. 56 does, and no more -/
abbrev byOrders (V : Ty → Type) : Sys V := sysWithin (V := V) .orders
theorem presupposes_byOrders : Presupposes .orders (byOrders V) := presupposes_within .orders
theorem orders_in_bounds : IndividualsOnly .second (byOrders V) := individualsOnly_within .orders
/-- If Q gives `ExclusiveSums` by what the third reading grants, a system within the bounds does not give Q, not even from `Identity`. -/
theorem none_from_identity {Q : (V : Ty → Type) → QF V} (n : ∀ {V : Ty → Type} {S : Sys V}, Presupposes .presupposed S → QThm S (imp (Q V) (ExclusiveSums V)))
    {Sf : (V : Ty → Type) → Sys V} (hS : ∀ V, IndividualsOnly .second (Sf V)) : ¬ ∀ V, QThm (Sf V) (imp (Identity V) (Q V)) := fun h =>
  false_by_exclusive n (Shuffle.sound_identity (hS _) (h _))
theorem exclusive_not_from_identity {Sf : (V : Ty → Type) → Sys V} (hS : ∀ V, IndividualsOnly .second (Sf V)) : ¬ ∀ V, QThm (Sf V) (imp (Identity V) (ExclusiveSums V)) :=
  none_from_identity (fun _ => QL.t2_08 _) hS
theorem exclusive_not_by_orders : ¬ ∀ V, QThm (byOrders V) (imp (Identity V) (ExclusiveSums V)) := exclusive_not_from_identity fun _ => orders_in_bounds
theorem sums_not_by_orders : ¬ ∀ V, QThm (byOrders V) (imp (Identity V) (SumsGiven V)) := none_from_identity (fun _ => sums_exclusive) fun _ => orders_in_bounds
theorem product_not_by_orders : ¬ ∀ V, QThm (byOrders V) (imp (Identity V) LU) := none_from_identity product_exclusive fun _ => orders_in_bounds
theorem identity_not_by_orders : ¬ ∀ V, QThm (byOrders V) (Identity V) := fun h =>
  Exchange.no_identity .second (Exchange.sound orders_in_bounds (h _))
end WithoutRed
end PM
